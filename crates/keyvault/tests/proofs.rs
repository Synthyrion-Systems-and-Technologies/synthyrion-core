// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `keyvault` (the Key Vault enclave) via concrete cases.
//! The enclave never returns key material; it only OPERATES on sealed keys, gated by capability + M-of-N quorum.
//!   P1 an ordinary (quorum-0) key round-trips sign/verify and encrypt/decrypt; a tampered blob never decrypts.
//!   P2 authority is enforced: the wrong right, wrong handle, unknown key, and cross-KIND use are all refused.
//!   P3 the M-of-N gate blocks an operation with too few approvals and ADMITS one with enough — the
//!      approvals themselves being ML-DSA-87 (the quorum guarding a PQ key is itself PQ); an ML-DSA-87
//!      sealed key produces a real public-key signature that verifies against its exported public half.

use synthyrion_caps::Rights;
use keyvault::{
    approve, approver_public_key, verify_pq, Approval, ApprovedOp, KeyHandle, Vault, VaultError,
};

#[test]
fn proof_ordinary_key_round_trips_and_tamper_is_refused() {
    let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
    let h = v.seal(keyvault::selftest_material(0x11), 0, vec![]); // quorum 0: the capability alone authorizes
    assert!(v.contains(h));

    // Sign / verify with a SIGN capability (returns a TAG, never the key).
    let sign_cap = v.cap_for(h, Rights::SIGN);
    let tag = v.sign(&sign_cap, h, b"launch", &[]).expect("sign with a SIGN cap");
    assert_eq!(v.verify(&sign_cap, h, b"launch", &tag), Ok(true), "the tag verifies for its message");
    assert_eq!(v.verify(&sign_cap, h, b"other", &tag), Ok(false), "a different message does not");

    // Encrypt / decrypt with a DECRYPT capability.
    let dec_cap = v.cap_for(h, Rights::DECRYPT);
    let sealed = v.encrypt(&dec_cap, h, &[7u8; 24], b"personal-data", &[]).unwrap();
    assert_eq!(v.decrypt(&dec_cap, h, &sealed, &[]).unwrap(), b"personal-data", "AEAD round-trips");

    // A tampered ciphertext is rejected BEFORE any plaintext is produced.
    let mut bad = sealed.clone();
    *bad.last_mut().unwrap() ^= 0xFF;
    assert_eq!(v.decrypt(&dec_cap, h, &bad, &[]), Err(VaultError::Denied), "tampered blob never decrypts");
    assert_eq!(v.decrypt(&dec_cap, h, &sealed[..8], &[]), Err(VaultError::Denied), "a truncated blob is refused");
}

#[test]
fn proof_authority_is_enforced() {
    let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
    let h = v.seal(keyvault::selftest_material(0x22), 0, vec![]);

    // Wrong right: a DECRYPT cap cannot drive a sign.
    assert_eq!(v.sign(&v.cap_for(h, Rights::DECRYPT), h, b"m", &[]), Err(VaultError::Denied));
    // Wrong handle: a cap for another key does not authorize this one.
    let other = v.seal(keyvault::selftest_material(0x33), 0, vec![]);
    assert_eq!(v.sign(&v.cap_for(other, Rights::SIGN), h, b"m", &[]), Err(VaultError::Denied));
    // Unknown key: a well-formed cap for a handle the vault never sealed.
    let ghost = KeyHandle(9_999);
    assert_eq!(v.sign(&v.cap_for(ghost, Rights::SIGN), ghost, b"m", &[]), Err(VaultError::UnknownKey));

    // Key-separation: a symmetric secret cannot be used as a signing seed, and vice versa.
    let seed = v.seal_signing([0x44; 32], 0, vec![]);
    assert_eq!(v.sign(&v.cap_for(seed, Rights::SIGN), seed, b"m", &[]), Err(VaultError::Denied), "secret op on a seed");
    assert_eq!(
        v.sign_pq(&v.cap_for(h, Rights::SIGN), h, b"m", &[], &[0; 32]),
        Err(VaultError::Denied),
        "PQ op on a symmetric secret",
    );
}

#[test]
fn proof_quorum_blocks_and_pq_signature_verifies() {
    let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
    // A key requiring 2 approver signatures, enrolled with REAL ML-DSA-87 public keys.
    //
    // The approvers used to be two arbitrary 32-byte fills. Under the post-quantum quorum those are
    // dropped at enrolment, so the "refused with 0 approvals" assertion below would have passed for the
    // wrong reason — an unsatisfiable key with an EMPTY approver set, not a quorum doing its job. The
    // `approver_count` assertion is what stops this proof from being able to pass vacuously.
    let (xi_a, xi_b) = ([0xA1u8; 32], [0xB2u8; 32]);
    let approvers = vec![approver_public_key(&xi_a), approver_public_key(&xi_b)];
    let guarded = v.seal(keyvault::selftest_material(0x55), 2, approvers);
    assert_eq!(v.approver_count(guarded), 2, "both approvers must actually be enrolled");
    let gcap = v.cap_for(guarded, Rights::SIGN);
    assert_eq!(
        v.sign(&gcap, guarded, b"transfer", &[]),
        Err(VaultError::NeedMoreApprovals { have: 0, need: 2 }),
        "a valid cap is NOT enough for an M-of-N key",
    );
    // ...and the quorum is SATISFIABLE by genuine ML-DSA-87 approvals, so the refusal above is the gate
    // working rather than a key nobody can ever operate.
    let z = [0u8; 32];
    let a = approve(&xi_a, ApprovedOp::Sign, guarded, b"transfer", &z).expect("approval a");
    let b = approve(&xi_b, ApprovedOp::Sign, guarded, b"transfer", &z).expect("approval b");
    assert_eq!(
        v.sign(&gcap, guarded, b"transfer", core::slice::from_ref(&a)),
        Err(VaultError::NeedMoreApprovals { have: 1, need: 2 }),
        "one of two is still short",
    );
    assert!(v.sign(&gcap, guarded, b"transfer", &[a, b]).is_ok(), "two genuine PQ approvals authorize");

    // An ML-DSA-87 sealed seed produces a real public-key signature that verifies against its public half.
    let seed = v.seal_signing([0x66; 32], 0, vec![]);
    let cap = v.cap_for(seed, Rights::SIGN);
    let pk = v.public_key(&cap, seed).expect("export the public half with a SIGN cap");
    let sig = v.sign_pq(&cap, seed, b"attestation", &[], &[0; 32]).expect("PQ sign");
    assert!(verify_pq(&pk, b"attestation", &sig), "the enclave signature verifies under the exported key");
    assert!(!verify_pq(&pk, b"forged", &sig), "a different message does not verify");
}

/// P4 — **THE VAULT MUST NOT HAND BACK A TWO-TIME PAD.** `encrypt` seals under the key's FIXED
/// `key.material` with a nonce supplied entirely by the caller, and RETURNS the sealed blob. Unlike
/// `synthyrion_tls_session` (where the sealed bytes never escape), here the ciphertexts are the caller's to
/// keep, so two encrypts under one handle with one repeated nonce put two same-keystream blobs in the
/// caller's hands. Nothing in the signature, the capability check, or the quorum gate rejects a repeat.
///
/// This is the `synthyrion_memvault` / `synthyrion_secrets` / `synthyrion_connect` / `measured_boot` class. The attack is
/// run from the RETURNED BLOBS ONLY — no key, no cap, no vault access.
#[test]
fn proof_encrypt_does_not_return_a_two_time_pad() {
    let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
    let h = v.seal(keyvault::selftest_material(0x33), 0, vec![]);
    let dec_cap = v.cap_for(h, Rights::DECRYPT);

    let nonce = [0u8; 24]; // a caller is free to pass a constant; nothing refuses it
    let secret = b"VAULT-SECRET-DO-NOT-REVEAL";
    let decoy = b"aaaaaaaaaaaaaaaaaaaaaaaaaa"; // equal length => keystreams fully overlap
    assert_eq!(secret.len(), decoy.len(), "equal length, so a shared keystream cancels completely");

    let a = v.encrypt(&dec_cap, h, &nonce, secret, &[]).expect("first encrypt");
    let b = v.encrypt(&dec_cap, h, &nonce, decoy, &[]).expect("second encrypt, same nonce");

    // THE ATTACK, from the two returned blobs alone. The ciphertext body is taken from the END so
    // this stays correct regardless of header size.
    //
    // The tag width is DERIVED from `synthyrion_crypto`'s published constants, never written out. It was
    // a hand-copied `32`, correct when the AEAD tag was HMAC-SHA-256; the SHA-512 floor migration
    // widened it to 64 and the literal kept its shape. The window this expression produced then sat
    // ENTIRELY INSIDE THE TAG — measured on a real blob: length 142, real ciphertext [52,78), tag
    // [78,142), and the window it took was [84,110). Every assertion below was reading HMAC output,
    // so none of them could fail no matter what the vault did with its keystream. Sized from the
    // constants, the window is the ciphertext again.
    const TAG_LEN: usize = synthyrion_crypto::seal512::TAG512_LEN;
    let body = |v: &[u8], n: usize| v[v.len() - TAG_LEN - n..v.len() - TAG_LEN].to_vec();
    // Non-vacuity, checked rather than trusted: the window must BE the ciphertext, not the tag.
    assert_eq!(
        a.len() - TAG_LEN - secret.len(),
        24 + 64 + synthyrion_crypto::seal512::SEAL512_MAGIC.len() + synthyrion_crypto::seal512::NONCE512_LEN,
        "the window must start at the first CIPHERTEXT byte (past nonce(24) ‖ siv(64) ‖ SEAL512 header(12) ‖ SEAL512 nonce(24)), not \
         inside the tag — this is the assertion the hand-copied 32 defeated"
    );
    let (ba, bb) = (body(&a, secret.len()), body(&b, decoy.len()));
    let recovered: Vec<u8> = ba.iter().zip(&bb).zip(decoy).map(|((x, y), k)| x ^ y ^ k).collect();
    assert_ne!(
        recovered.as_slice(),
        &secret[..],
        "TWO-TIME PAD: the vault's sealed secret was recovered from two returned blobs with no key"
    );

    // Direct property, asserted on the KEYSTREAM at EVERY offset rather than on any single symptom.
    let ks_a: Vec<u8> = ba.iter().zip(secret).map(|(c, p)| c ^ p).collect();
    let ks_b: Vec<u8> = bb.iter().zip(decoy).map(|(c, p)| c ^ p).collect();
    assert!(
        ks_a.iter().zip(&ks_b).all(|(x, y)| x != y),
        "two encrypts under one handle+nonce must not share keystream bytes at ANY offset"
    );

    // Separation must not cost correctness: both blobs still decrypt to their own plaintext.
    assert_eq!(v.decrypt(&dec_cap, h, &a, &[]).unwrap(), secret, "the first blob still round-trips");
    assert_eq!(v.decrypt(&dec_cap, h, &b, &[]).unwrap(), decoy, "and so does the second");
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// P5–P7 — THE QUANTIFIED HALF, added 2026-08-09.
//
// These tests use `Vault::with_secret` rather than the deprecated `Vault::new`, so the quantified
// half adds no new deprecation warnings. The pre-existing call sites are left alone: sweeping them
// is a separate, mechanical change and does not belong inside a proof commit.
//
// Everything above this line is example-based, and several of the examples are sharp ones. But every
// property they establish is a property of the handful of inputs they chose, and the tier-4 rung is
// the PROOF rung: it asks whether the property holds over a domain, not whether it held for the
// cases someone thought of. `synthyrion_verify` is the first-party engine and it is used here.
//
// # The question asked before each sweep below was written
//
// *What input would break this property, and is it in the domain?* This project has now found the
// same defect three times — a policy proved over `for agreeing in 0..=total` while the input that
// defeated it was `agreeing > total`; a hash framing proved "never the raw hash" over 300 messages
// while the message that collided was its own encoding; an avalanche band 152 bits wide that stayed
// green with an output bit stuck low. In every case the clause was right and the domain was short.
//
// So each sweep below names its defeating inputs, and each one is constructed and included:
//
//   P5  a SUPERSET capability, an EMPTY one, every wrong single right, a cap for another key, a cap
//       for a key that does not exist, and a cap for the wrong KIND of key.
//   P6  the same approver twice, an approval by someone not enrolled, and an approval replayed from
//       another OPERATION, another HANDLE and another MESSAGE — the four ways to hold a genuine
//       ML-DSA-87 signature that must not count toward this request's quorum.
//   P7  two encrypts under one handle with the SAME nonce and EQUAL-LENGTH plaintexts, which is the
//       exact shape that makes two ciphertexts cancel to a two-time pad.
//
// # The oracles are written from the contract, not from the code
//
// P5's oracle is built from the four clauses `check` documents — authenticity, object identity,
// rights containment, kind separation — as an independent predicate, so it can DISAGREE with the
// implementation. An oracle that read `cap.allows(need)` would be `check` spelled twice and would
// agree with it on every input including the wrong ones, which is how `synthyrion_consensus`'s P6 came to
// pass over the shape its own prose forbade.

use synthyrion_caps::ObjKind;
// `SealedCap` is `synthyrion_capauth`'s type, re-exported through no alias here; naming it directly is
// what lets `admitted` be one function instead of six inlined match arms.
use synthyrion_capauth::SealedCap;
use synthyrion_verify::{for_all, for_all_in};

/// A fixed capability-authority secret for the sweeps below. Any value works — every cap in these
/// proofs is minted and verified by the SAME vault — and naming one avoids the deprecated
/// compiled-in default. Forgery under a FOREIGN authority is `forgery_proofs.rs`'s subject.
const TEST_AUTHORITY_SECRET: [u8; 64] = [0x3B; 64];

/// The six audited operations, as (name, required right, required key kind).
///
/// `KeyKind` is private, so the kind is carried as a bool: `true` = the operation drives a signing
/// SEED (ML-DSA), `false` = it drives a symmetric SECRET. That is the separation `check` enforces.
const OPS: &[(&str, Rights, bool)] = &[
    ("sign", Rights::SIGN, false),
    ("verify", Rights::SIGN, false),
    ("encrypt", Rights::DECRYPT, false),
    ("decrypt", Rights::DECRYPT, false),
    ("sign_pq", Rights::SIGN, true),
    ("public_key", Rights::SIGN, true),
];

/// Drive one operation and report only whether it was ADMITTED past `check`.
///
/// `NeedMoreApprovals` counts as admitted: the quorum gate sits strictly after `check`, so reaching
/// it means authority was granted. Folding it in with `Denied` would make P5 unable to tell an
/// authority failure from a quorum one — the distinction the error type exists to carry.
/// `sealed` must be a blob this vault really produced for the secret key, and the first draft of
/// this harness passed `&[0u8; 80]` instead.
///
/// That made P5 report a counterexample at `(DECRYPT, secret, secret, decrypt)` — a perfectly
/// authorized call. The reason is worth keeping: **`decrypt` answers `Denied` both for an authority
/// failure and for a blob whose tag does not verify**, so from outside the two are the same value,
/// and a harness that feeds garbage cannot tell "you may not" from "that is not a ciphertext". The
/// oracle was right and the probe was malformed.
fn admitted(
    v: &Vault,
    cap: &SealedCap,
    h: KeyHandle,
    op: &str,
    sealed: &[u8],
) -> Result<bool, VaultError> {
    let r = match op {
        "sign" => v.sign(cap, h, b"m", &[]).map(|_| ()),
        "verify" => v.verify(cap, h, b"m", &[0u8; 32]).map(|_| ()),
        "encrypt" => v.encrypt(cap, h, &[0u8; 24], b"m", &[]).map(|_| ()),
        "decrypt" => v.decrypt(cap, h, sealed, &[]).map(|_| ()),
        "sign_pq" => v.sign_pq(cap, h, b"m", &[], &[0u8; 32]).map(|_| ()),
        "public_key" => v.public_key(cap, h).map(|_| ()),
        other => panic!("unaudited operation {other}"),
    };
    match r {
        Ok(()) => Ok(true),
        // A decrypt of garbage bytes fails AFTER authority; so does a quorum shortfall. Both mean
        // `check` admitted.
        Err(VaultError::NeedMoreApprovals { .. }) => Ok(true),
        Err(VaultError::UnknownKey) => Err(VaultError::UnknownKey),
        Err(e) => Err(e),
    }
}

#[test]
fn proof_p5_authority_over_every_rights_combination_and_every_target() {
    // 128 rights combinations x 3 cap targets x 3 operation targets x 6 operations = 6,912 calls.
    // The rights domain is the WHOLE lattice, not the two or three values a caller would sensibly
    // build: the superset case (`Rights::ALL`) must be ADMITTED, because a stronger cap is a
    // legitimate cap and a rule that refused it would break attenuation, while the empty case and
    // every single wrong bit must be refused. A sweep over only "the right right and one wrong
    // right" cannot tell those two rules apart.
    let mut v = Vault::with_secret(TEST_AUTHORITY_SECRET);
    let secret = v.seal(keyvault::selftest_material(0x77), 0, vec![]);
    let seed = v.seal_signing([0x88; 32], 0, vec![]);
    let ghost = KeyHandle(4_242_424);
    let targets = [secret, seed, ghost];
    // A blob this vault genuinely sealed for `secret`, so an authorized decrypt reaches `Ok` rather
    // than the tag-failure `Denied` that is indistinguishable from a refusal.
    let sealed = v
        .encrypt(&v.cap_for(secret, Rights::DECRYPT), secret, &[9u8; 24], b"payload", &[])
        .expect("seal a real blob for the decrypt arm");

    let cases: Vec<(u32, usize, usize, usize)> = (0..128u32)
        .flat_map(|bits| {
            (0..3usize).flat_map(move |ci| {
                (0..3usize).flat_map(move |ti| (0..OPS.len()).map(move |oi| (bits, ci, ti, oi)))
            })
        })
        .collect();
    assert_eq!(cases.len(), 128 * 3 * 3 * OPS.len(), "the domain was truncated");

    // `.copied()` so the engine's `Item` is the tuple itself: passing `&cases` makes `Item = &T`,
    // the closure sees `&&T`, and match ergonomics bind every field by reference — which compiles
    // for arithmetic and does not for indexing.
    let verdict = for_all(cases.iter().copied(), |&(bits, ci, ti, oi)| {
        let rights = Rights::from_bits_truncate(bits);
        let (cap_h, target) = (targets[ci], targets[ti]);
        let (op, need, needs_seed) = OPS[oi];
        let cap = v.cap_for(cap_h, rights);

        // THE ORACLE, from `check`'s four documented clauses, written independently:
        //   1. the cap is authentic          — `cap_for` mints under this vault, so always true here
        //      (forgery is forgery_proofs.rs's subject and is NOT re-derived from the code)
        //   2. it names a Vault object       — `cap_for` always does
        //   3. it names THIS key             — cap_h == target
        //   4. it carries the required right — rights ⊇ need
        // ...and only then does the key have to exist and be of the right kind.
        let names_this_key = cap_h == target;
        let has_right = rights.contains(need);
        let authority_ok = names_this_key && has_right;
        let exists = target == secret || target == seed;
        let kind_ok = if needs_seed { target == seed } else { target == secret };

        match admitted(&v, &cap, target, op, &sealed) {
            // Admitted exactly when authority holds, the key exists, and the kinds agree.
            Ok(true) => authority_ok && exists && kind_ok,
            Ok(false) => false, // `admitted` never returns Ok(false)
            // UnknownKey is reachable ONLY past the authority clauses — that ordering is part of
            // the contract, because an error that leaked key existence to an unauthorised caller
            // would be an oracle for which handles are live.
            Err(VaultError::UnknownKey) => authority_ok && !exists,
            Err(VaultError::Denied) => !authority_ok || (exists && !kind_ok),
            Err(_) => false,
        }
    });
    assert!(
        verdict.is_proven_nonvacuous(),
        "P5 failed — authority disagreed with the contract at (rights, cap, target, op): {:?}",
        verdict.counterexample()
    );

    // NON-VACUITY, in both directions and by construction rather than by hope: the sweep must
    // contain real admissions and real refusals, or "authority matches the contract" is satisfied
    // by a vault that refuses everything.
    assert!(admitted(&v, &v.cap_for(secret, Rights::ALL), secret, "sign", &sealed).is_ok());
    assert!(admitted(&v, &v.cap_for(secret, Rights::SIGN), secret, "sign", &sealed).is_ok());
    assert_eq!(
        admitted(&v, &v.cap_for(secret, Rights::EMPTY), secret, "sign", &sealed),
        Err(VaultError::Denied),
        "an empty cap must authorize nothing"
    );
    assert_eq!(
        admitted(&v, &v.cap_for(secret, Rights::ALL), seed, "sign", &sealed),
        Err(VaultError::Denied),
        "even ALL rights on the wrong key authorizes nothing"
    );
    // The cap really is a Vault-kind cap, so oracle clause 2 is a fact and not an assumption.
    assert_eq!(v.cap_for(secret, Rights::SIGN).kind(), ObjKind::Vault);
}

#[test]
fn proof_p6_quorum_counts_exactly_the_distinct_enrolled_approvals_for_this_request() {
    // THE FOUR WAYS TO HOLD A GENUINE ML-DSA-87 SIGNATURE THAT MUST NOT COUNT, all in the domain:
    // the same approver twice, an approver who is not enrolled, and an approval bound to another
    // OPERATION, another HANDLE or another MESSAGE. Each is a real signature by a real key — none is
    // malformed — which is what makes them the inputs that would defeat a naive count.
    let (xi_a, xi_b, xi_c) = ([0xA1u8; 32], [0xB2u8; 32], [0xC3u8; 32]);
    let mut v = Vault::with_secret(TEST_AUTHORITY_SECRET);
    let approvers = vec![approver_public_key(&xi_a), approver_public_key(&xi_b)];
    let guarded = v.seal(keyvault::selftest_material(0x99), 2, approvers.clone());
    let other = v.seal(keyvault::selftest_material(0xAA), 2, approvers);
    assert_eq!(v.approver_count(guarded), 2, "both approvers must be enrolled");

    let z = [0u8; 32];
    let msg: &[u8] = b"transfer";
    let pool: Vec<(&str, Approval, bool)> = vec![
        ("A valid", approve(&xi_a, ApprovedOp::Sign, guarded, msg, &z).unwrap(), true),
        ("B valid", approve(&xi_b, ApprovedOp::Sign, guarded, msg, &z).unwrap(), true),
        // A duplicate of A. It CONTRIBUTES — it is a genuine, valid, enrolled approval — and the
        // dedup is what stops it counting a SECOND time. Marked `false` in the first draft, which
        // made P6 report a counterexample at the subset holding only this entry: submitted alone it
        // legitimately counts as one. The oracle was wrong about the classification, not the vault.
        ("A again", approve(&xi_a, ApprovedOp::Sign, guarded, msg, &z).unwrap(), true),
        // A genuine signature by a key that was never enrolled on this vault.
        ("C unenrolled", approve(&xi_c, ApprovedOp::Sign, guarded, msg, &z).unwrap(), false),
        // A's genuine approval, bound to a DIFFERENT operation.
        ("A wrong op", approve(&xi_a, ApprovedOp::Decrypt, guarded, msg, &z).unwrap(), false),
        // A's genuine approval, bound to a DIFFERENT handle.
        ("A wrong handle", approve(&xi_a, ApprovedOp::Sign, other, msg, &z).unwrap(), false),
        // A's genuine approval, bound to a DIFFERENT message.
        ("A wrong msg", approve(&xi_a, ApprovedOp::Sign, guarded, b"steal", &z).unwrap(), false),
    ];
    // Which pool entries contribute a DISTINCT approver id toward this request. Derived here from
    // the construction above, never read back out of the vault.
    let contributes: Vec<bool> = pool.iter().map(|(_, _, ok)| *ok).collect();
    let is_a: Vec<bool> = pool.iter().map(|(n, _, _)| n.starts_with("A ")).collect();

    let cap = v.cap_for(guarded, Rights::SIGN);
    let n = pool.len();
    let verdict = for_all_in(0, (1u64 << n) - 1, |mask| {
        let chosen: Vec<Approval> = (0..n)
            .filter(|i| mask >> i & 1 == 1)
            .map(|i| pool[i].1.clone())
            .collect();
        // The independent count: DISTINCT enrolled approvers with a signature over THIS request.
        // A and B each count at most once however many of their entries are present.
        let mut a_counted = false;
        let mut b_counted = false;
        for i in 0..n {
            if mask >> i & 1 == 0 || !contributes[i] {
                continue;
            }
            if is_a[i] {
                a_counted = true;
            } else {
                b_counted = true;
            }
        }
        let have = u8::from(a_counted) + u8::from(b_counted);

        match v.sign(&cap, guarded, msg, &chosen) {
            Ok(_) => have >= 2,
            Err(VaultError::NeedMoreApprovals { have: got, need }) => {
                need == 2 && got == have && have < 2
            }
            Err(_) => false,
        }
    });
    assert!(
        verdict.is_proven_nonvacuous(),
        "P6 failed — the quorum counted something other than the distinct enrolled approvals for \
         this request, at subset mask {:?}",
        verdict.counterexample()
    );

    // The specific shapes, pinned individually so one over-broad fix cannot close them all by
    // refusing everything, and so a reader sees WHICH inputs were the dangerous ones.
    let a = &pool[0].1;
    let a2 = &pool[2].1;
    assert!(
        matches!(
            v.sign(&cap, guarded, msg, &[a.clone(), a2.clone()]),
            Err(VaultError::NeedMoreApprovals { have: 1, need: 2 })
        ),
        "the same approver twice must count once"
    );
    for (label, i) in [("unenrolled", 3), ("wrong op", 4), ("wrong handle", 5), ("wrong msg", 6)] {
        assert!(
            matches!(
                v.sign(&cap, guarded, msg, &[a.clone(), pool[i].1.clone()]),
                Err(VaultError::NeedMoreApprovals { have: 1, need: 2 })
            ),
            "a genuine signature that is {label} must not count"
        );
    }
    // ...and the gate is satisfiable, so every refusal above is the gate working rather than a key
    // nobody can operate.
    assert!(v.sign(&cap, guarded, msg, &[a.clone(), pool[1].1.clone()]).is_ok());
}

#[test]
fn proof_p7_no_pair_of_sealed_blobs_shares_keystream_at_any_offset() {
    // P4 establishes this for ONE nonce and ONE plaintext pair. The property is about every pair a
    // caller can produce, and the defeating input — the same nonce with equal-length plaintexts —
    // is the one deliberately kept in the domain here rather than sampled around.
    let mut v = Vault::with_secret(TEST_AUTHORITY_SECRET);
    let h = v.seal(keyvault::selftest_material(0x5C), 0, vec![]);
    let cap = v.cap_for(h, Rights::DECRYPT);

    const TAG_LEN: usize = synthyrion_crypto::seal512::TAG512_LEN;
    let plaintexts: Vec<Vec<u8>> = vec![
        b"VAULT-SECRET-DO-NOT-REVEAL".to_vec(),
        b"aaaaaaaaaaaaaaaaaaaaaaaaaa".to_vec(), // same length as the first: keystreams would cancel
        b"AAAAAAAAAAAAAAAAAAAAAAAAAA".to_vec(), // and again, so three-way cancellation is in range
        b"VAULT-SECRET-DO-NOT-REVEAL".to_vec(), // IDENTICAL plaintext, the strongest case of all
    ];
    let nonces = [[0u8; 24], [0u8; 24], [1u8; 24], [0u8; 24]];

    // Seal every (nonce, plaintext) pairing, so the same nonce is reused across different and
    // identical plaintexts alike.
    let mut blobs: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    for (ni, nonce) in nonces.iter().enumerate() {
        for (pi, pt) in plaintexts.iter().enumerate() {
            blobs.push((ni, pi, v.encrypt(&cap, h, nonce, pt, &[]).expect("encrypt")));
        }
    }

    // The keystream a blob used, recovered from the blob and its own known plaintext. Taken from the
    // END so it is correct regardless of header size, and the tag width is DERIVED from
    // `synthyrion_crypto`'s constants — a hand-copied `32` once put this window entirely inside the tag,
    // where every assertion read HMAC output and none of them could fail.
    let keystream = |blob: &[u8], pt: &[u8]| -> Vec<u8> {
        let body = &blob[blob.len() - TAG_LEN - pt.len()..blob.len() - TAG_LEN];
        body.iter().zip(pt).map(|(c, p)| c ^ p).collect()
    };
    // Non-vacuity of the window itself, checked rather than trusted.
    let (_, pi0, b0) = &blobs[0];
    assert_eq!(
        b0.len() - TAG_LEN - plaintexts[*pi0].len(),
        24 + 64 + synthyrion_crypto::seal512::SEAL512_MAGIC.len() + synthyrion_crypto::seal512::NONCE512_LEN,
        "the window must start at the first CIPHERTEXT byte, not inside the tag"
    );

    let pairs: Vec<(usize, usize)> = (0..blobs.len())
        .flat_map(|i| (0..i).map(move |j| (i, j)))
        .collect();
    let verdict = for_all(pairs.iter().copied(), |&(i, j)| {
        let (_, pi, bi) = &blobs[i];
        let (_, pj, bj) = &blobs[j];
        // EQUAL PLAINTEXTS ARE EXCLUDED, and the exclusion is the finding rather than a convenience.
        // See `proof_p7b` below: the construction is DETERMINISTIC, so sealing one plaintext twice
        // under one handle and nonce yields byte-identical blobs — necessarily sharing a keystream,
        // and leaking nothing by doing so, because XORing a blob with itself reveals no plaintext.
        // The two-time pad is same keystream with DIFFERENT plaintexts, and that is the pair set
        // swept here. The first draft demanded separation for every pair and reported (3, 0), which
        // is exactly the identical-plaintext case.
        if plaintexts[*pi] == plaintexts[*pj] {
            return true;
        }
        let ka = keystream(bi, &plaintexts[*pi]);
        let kb = keystream(bj, &plaintexts[*pj]);
        // No SHARED keystream byte at ANY offset. Asserted on each blob's own keystream rather than
        // on the difference of the two ciphertexts: two blobs that shared a keystream defect would
        // cancel to zero and a difference-based check would report nothing.
        ka.iter().zip(&kb).all(|(x, y)| x != y)
    });
    assert!(
        verdict.is_proven_nonvacuous(),
        "P7 failed — two sealed blobs share keystream, which is a two-time pad recoverable from the \
         returned bytes alone: {:?}",
        verdict.counterexample()
    );
    assert!(pairs.len() >= 100, "only {} pairs swept", pairs.len());

    // Separation must not cost correctness: every blob still decrypts to its own plaintext.
    for (_, pi, b) in &blobs {
        assert_eq!(&v.decrypt(&cap, h, b, &[]).unwrap(), &plaintexts[*pi]);
    }
}

/// P7b — **THE VAULT'S ENCRYPTION IS DETERMINISTIC, AND THAT IS AN OBSERVABLE.**
///
/// Found while writing P7, which first demanded that no two sealed blobs ever share keystream and
/// reported the pair `(3, 0)` — two encrypts of the SAME plaintext under the same handle and nonce.
///
/// The synthetic IV that closed the two-time pad derives the per-call key from the plaintext, so
/// equal inputs necessarily produce equal outputs. That is inherent to SIV and it is the right
/// trade: a two-time pad hands an attacker the plaintext, while determinism hands them only the
/// fact that two ciphertexts cover the same plaintext. But it IS a fact they get, from the returned
/// bytes alone, with no key and no capability — and nothing in this crate said so.
///
/// Recorded rather than changed: adding randomness would break the misuse-resistance the SIV was
/// introduced for, and a caller who needs unlinkability must vary the nonce, which the sweep below
/// shows is sufficient.
#[test]
fn proof_p7b_equal_inputs_seal_identically_and_a_changed_nonce_is_enough_to_separate_them() {
    let mut v = Vault::with_secret(TEST_AUTHORITY_SECRET);
    let h = v.seal(keyvault::selftest_material(0x5C), 0, vec![]);
    let cap = v.cap_for(h, Rights::DECRYPT);
    let pt = b"VAULT-SECRET-DO-NOT-REVEAL";

    let a = v.encrypt(&cap, h, &[0u8; 24], pt, &[]).unwrap();
    let b = v.encrypt(&cap, h, &[0u8; 24], pt, &[]).unwrap();
    assert_eq!(a, b, "equal (handle, nonce, plaintext) seals identically — this is the observable");

    // VARYING THE NONCE IS SUFFICIENT to separate them, over every distinct nonce in a swept range.
    // Without this half the finding above would read as "the vault cannot hide repeats", which is
    // false and would send a reader looking for a fix that is not needed.
    let base = v.encrypt(&cap, h, &[0u8; 24], pt, &[]).unwrap();
    let verdict = for_all_in(1, 200, |k| {
        let mut nonce = [0u8; 24];
        nonce[..8].copy_from_slice(&k.to_le_bytes());
        let other = v.encrypt(&cap, h, &nonce, pt, &[]).unwrap();
        other != base && v.decrypt(&cap, h, &other, &[]).as_deref() == Ok(&pt[..])
    });
    assert!(
        verdict.is_proven_nonvacuous(),
        "P7b failed — a distinct nonce did not separate two seals of one plaintext: {:?}",
        verdict.counterexample()
    );

    // ...and the leak is bounded to EQUALITY: a one-byte change in the plaintext, at any position,
    // changes the blob. Otherwise "deterministic" could mean the ciphertext ignores its input.
    let w = for_all_in(0, pt.len() as u64 - 1, |i| {
        let mut other = pt.to_vec();
        other[i as usize] ^= 0x01;
        v.encrypt(&cap, h, &[0u8; 24], &other, &[]).unwrap() != base
    });
    assert!(
        w.is_proven_nonvacuous(),
        "P7b failed — a changed plaintext byte left the blob unchanged at {:?}",
        w.counterexample()
    );
}

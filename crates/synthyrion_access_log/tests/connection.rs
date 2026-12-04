// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_access_log` wired to `synthyrion_crypto`. The ledger is a crypto hash-chain of key
//! releases; this proves the tamper-evident contract — each append advances the head, the chain verifies,
//! and accesses to a given object are queryable. Subjects/objects are crypto-hashed identities.

use synthyrion_access_log::{Access, Ledger};
use synthyrion_crypto::sha512::sha512;

/// A 32-byte ledger subject/object id, derived as **SHA-512 truncated to 32 bytes, not SHA-256** —
/// the same discipline `keyvault::key_object_id` uses for this field. 32 bytes is a WIDTH, not a
/// licence to pick a sub-floor primitive.
fn id32(b: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&sha512(b)[..32]);
    out
}

#[test]
fn a_hash_chained_ledger_records_and_verifies() {
    let mut led = Ledger::new();
    let subject = id32(b"alice");
    let key1 = id32(b"key-1");

    let h1 = led.append(subject, key1, Access::Unseal, 100);
    let h2 = led.append(subject, id32(b"key-2"), Access::Seal, 200);
    let h3 = led.append(subject, key1, Access::Denied, 300);

    assert_ne!(h1, h2);
    assert_ne!(h2, h3);
    assert_eq!(led.head(), h3, "head is the latest chain hash");
    assert_eq!(led.len(), 3);
    assert!(led.verify().is_ok(), "the crypto hash-chain is intact");

    // Two events touched key1 (an unseal and a denial).
    assert_eq!(led.accesses_to(&key1).len(), 2);
}

/// T2 NEGATIVE HALF — REFUSES **and** IS SAFE, as two separate claims.
///
/// Claim 1 (refusal): the signed ledger head verifies for NO corrupted head (every single-byte flip
/// of all its bytes), no corrupted signature (disclosed stride), no wrong key — and a stale anchor
/// against a diverged history is refused by `verify_anchor`.
/// Claim 2 (intact): the refusals leave the ledger byte-identical — same head, same length, same
/// entries, chain still verifying — because a release ledger that a failed verification could
/// mutate would let an attacker erase the record of a denial by merely ASKING badly.
#[test]
fn t2_negative_no_tampered_head_signature_or_key_verifies_and_the_ledger_is_untouched() {
    let mut led = Ledger::new();
    let subject = id32(b"mallory");
    led.append(subject, id32(b"key-9"), Access::Denied, 500);
    led.append(subject, id32(b"key-9"), Access::Unseal, 600);

    let head0 = led.head();
    let len0 = led.len();
    let (pk, sk) = synthyrion_mldsa::keygen_internal(&[7u8; 32]);
    let (wrong_pk, _) = synthyrion_mldsa::keygen_internal(&[8u8; 32]);
    let sig = led.sign_head(&sk, &[1u8; 32]).expect("sign");

    let mut candidates = 0usize;
    let mut violations: Vec<String> = Vec::new();

    for i in 0..head0.len() {
        candidates += 1;
        let mut h = head0;
        h[i] ^= 0x01;
        if Ledger::verify_signed_head(&h, &pk, &sig) {
            violations.push(format!("a head flipped at byte {i} VERIFIED"));
        }
    }
    let stride = sig.len().div_ceil(64).max(1);
    let mut sig_positions: Vec<usize> = (0..sig.len()).step_by(stride).collect();
    sig_positions.push(sig.len() - 1);
    for &i in &sig_positions {
        candidates += 1;
        let mut s = sig.clone();
        s[i] ^= 0x01;
        if Ledger::verify_signed_head(&head0, &pk, &s) {
            violations.push(format!("a signature flipped at byte {i} VERIFIED"));
        }
    }
    candidates += 1;
    if Ledger::verify_signed_head(&head0, &wrong_pk, &sig) {
        violations.push("the WRONG key verified the head".into());
    }
    // A checkpoint from a history this ledger does not extend must be refused.
    candidates += 1;
    let mut foreign = Ledger::new();
    foreign.append(id32(b"someone-else"), id32(b"key-x"), Access::Seal, 1);
    let stale = foreign.anchor();
    if led.verify_anchor(&stale).is_ok() {
        violations.push("an anchor from a DIVERGED history was accepted".into());
    }

    // The intact half: the ledger did not move under any refusal.
    if led.head() != head0 || led.len() != len0 || led.verify().is_err() {
        violations.push("refused verifications MUTATED the ledger".into());
    }
    if led.accesses_to(&id32(b"key-9")).len() != 2 {
        violations.push("the recorded denial/unseal history changed under refusals".into());
    }

    let expected = head0.len() + sig_positions.len() + 2;
    assert_eq!(candidates, expected, "denominator: {expected} refusal candidates must run");
    assert!(
        violations.is_empty(),
        "REFUSES-AND-IS-SAFE violated in {} of {candidates} candidates: {violations:?}",
        violations.len()
    );

    // ALIVENESS — the honest triple still verifies, the honest anchor still matches, and the
    // ledger still appends: a verifier that refuses everything cannot pass.
    assert!(Ledger::verify_signed_head(&head0, &pk, &sig), "the honest head must still verify");
    assert!(led.verify_anchor(&led.anchor()).is_ok(), "the ledger's own anchor must still hold");
    let h_next = led.append(subject, id32(b"key-9"), Access::Seal, 700);
    assert_ne!(h_next, head0, "and the chain still advances on a REAL append");
}

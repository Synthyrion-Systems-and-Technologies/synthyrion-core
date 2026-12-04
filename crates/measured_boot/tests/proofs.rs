// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `measured_boot` (attestation + sealing) via `synthyrion_verify`.
//! This is north-star pillar 4: data unlocks ONLY under the genuine boot chain AND the genuine device.
//!   P1 the PCR is a deterministic, ORDER-SENSITIVE, one-way function of the measured chain.
//!   P2 authenticated sealing binds a secret to (boot chain + device): it round-trips only under the exact
//!      PCR and root, and returns None for a wrong measurement, a wrong device root, or a tampered blob.
//!   P3 the XOR seal recovers under the right PCR, stays locked under a wrong PCR, and yields NON-original
//!      bytes without the device root (confidentiality needs the hardware anchor); SealedAead re-serializes.
//!   P5 the PCR hash IS SHA-512 at 64 bytes — pinned by FIPS 180-4 known-answer vectors, because P1–P4
//!      are all satisfied by ANY decent hash and cannot see the crypto floor being crossed.

use measured_boot::{
    measure_chain, seal, seal_aead, unseal, unseal_aead, Digest, Pcr, SealRoot, Sealed, SealedAead, Stage,
    DIGEST_LEN,
};

fn stage(name: &'static str, image: &[u8]) -> Stage {
    Stage { name, image: image.to_vec() }
}

#[test]
fn proof_pcr_is_ordered_and_deterministic() {
    let a = stage("bootloader", b"BL-v1");
    let b = stage("kernel", b"K-v1");
    let c = stage("initrd", b"I-v1");

    // Deterministic: the same chain always measures to the same quote.
    assert_eq!(measure_chain(&[a.clone(), b.clone(), c.clone()]), measure_chain(&[a.clone(), b.clone(), c.clone()]));
    // Order-sensitive: swapping two stages changes the PCR (extend is not commutative).
    assert_ne!(measure_chain(&[a.clone(), b.clone(), c.clone()]), measure_chain(&[b.clone(), a.clone(), c.clone()]));
    // Tamper-sensitive: changing one image byte changes the quote.
    let tampered = stage("kernel", b"K-v2");
    assert_ne!(measure_chain(&[a.clone(), b.clone(), c.clone()]), measure_chain(&[a, tampered, c]));

    // An empty chain is the genesis (all-zero) PCR, distinct from any measured chain.
    assert_eq!(measure_chain(&[]), Pcr::default());
}

#[test]
fn proof_authenticated_seal_binds_to_chain_and_device() {
    let root = SealRoot([0x5A; 64]);
    let pcr = measure_chain(&[stage("bl", b"a"), stage("k", b"b")]);
    let wrong_pcr = measure_chain(&[stage("bl", b"a"), stage("k", b"EVIL")]);
    let secret = b"master-unlock-key";

    let sealed = seal_aead(&root, secret, &pcr, [9u8; 12]);
    assert_eq!(unseal_aead(&root, &sealed, &pcr).as_deref(), Some(&secret[..]), "genuine chain+device unseals");
    assert_eq!(unseal_aead(&root, &sealed, &wrong_pcr), None, "a different boot chain stays locked");
    assert_eq!(unseal_aead(&SealRoot([0xEE; 64]), &sealed, &pcr), None, "a different device cannot unseal");

    // A tampered blob fails the authentication tag.
    let mut bad = sealed.to_bytes();
    *bad.last_mut().unwrap() ^= 0xFF;
    let bad = SealedAead::from_bytes(&bad).expect("still parses");
    assert_eq!(unseal_aead(&root, &bad, &pcr), None, "a tampered blob does not unseal");
}

#[test]
fn proof_xor_seal_needs_pcr_and_root_and_serialization() {
    let root = SealRoot([0x11; 64]);
    let pcr = measure_chain(&[stage("only", b"image")]);
    let secret = b"in-ram-handoff";

    let sealed: Sealed = seal(&root, secret, &pcr, b"t");
    assert_eq!(unseal(&root, &sealed, &pcr, b"t").as_deref(), Some(&secret[..]), "right chain + device recovers it");
    // Wrong PCR -> stays locked entirely.
    assert_eq!(unseal(&root, &sealed, &Pcr::default(), b"t"), None);
    // Right PCR but the WRONG device root -> not None (XOR seal is confidentiality-only), but NOT the secret.
    assert_ne!(unseal(&SealRoot([0x22; 64]), &sealed, &pcr, b"t").as_deref(), Some(&secret[..]), "no root -> no secret");

    // SealedAead round-trips through its on-disk framing.
    let a = seal_aead(&root, secret, &pcr, [1u8; 12]);
    let bytes = a.to_bytes();
    let back = SealedAead::from_bytes(&bytes).expect("re-parses");
    assert_eq!(unseal_aead(&root, &back, &pcr).as_deref(), Some(&secret[..]), "survives serialization");
}

/// P4 — **KEY SEPARATION ACROSS SEALS UNDER ONE (root, PCR).** `seal_aead`'s doc said the nonce "must
/// not repeat for the same (root, PCR) with different plaintexts", and NOTHING enforced it: the key was
/// `aead_key(root, pcr)` alone, so two seals on one device under one boot chain that reused a nonce
/// produced a raw ChaCha20 TWO-TIME PAD. This is the same class as the `synthyrion_connect` onion defect and
/// the `synthyrion_memvault`/`synthyrion_secrets` keystream reuse — a comment as the only enforcement.
///
/// The assertion is on KEY SEPARATION DIRECTLY, not on any single downstream symptom. Asserting merely
/// that two ciphertexts differ, or that XORing them fails to cancel, would pass against a derivation
/// that shifted the keystream without separating it; and a proof that binds only the nonce would go
/// green again if the derivation were reverted whenever the caller happened to vary the nonce anyway.
/// Here: seal the SAME plaintext twice under the SAME (root, PCR) with the SAME nonce and require the
/// ciphertexts to differ — which can only hold if something beyond (root, pcr, nonce) enters the key.
#[test]
fn proof_seal_aead_keys_are_separated_even_under_a_repeated_nonce() {
    let root = SealRoot([0x5A; 64]);
    let pcr = measure_chain(&[stage("bl", b"BL-v1"), stage("k", b"K-v1")]);
    let nonce = [0u8; 12]; // the worst case a caller can pass, and nothing rejects it

    // Two DIFFERENT secrets, sealed on one device under one boot chain, with the SAME nonce.
    // Historically both were XORed with the identical ChaCha20 keystream.
    let secret_a = b"ROOT-UNLOCK-DO-NOT-REVEAL";
    let secret_b = b"aaaaaaaaaaaaaaaaaaaaaaaaa"; // equal length => keystreams would fully overlap
    assert_eq!(secret_a.len(), secret_b.len(), "equal length, so a shared keystream cancels completely");

    let a = seal_aead(&root, secret_a, &pcr, nonce);
    let b = seal_aead(&root, secret_b, &pcr, nonce);

    // THE ATTACK, from PUBLIC DATA ONLY — the two on-disk blobs, no root, no key, no PCR preimage.
    // Under a shared keystream, ct_a XOR ct_b == plain_a XOR plain_b, and knowing/guessing either
    // plaintext yields the other verbatim. `secret_b` is a known/low-entropy record (a decoy enrolment
    // an attacker can create themselves), so this recovers `secret_a`.
    // Ciphertext body starts after the framing header; take it from the end so this stays correct
    // regardless of header size.
    //
    // The tag width is DERIVED from `synthyrion_crypto`'s published constants, never written out. It was
    // a hand-copied `32`, correct while the AEAD tag was HMAC-SHA-256; the SHA-512 floor migration
    // widened it to 64 and the literal kept its shape, its comment, and its green. The window then
    // sat ENTIRELY INSIDE THE TAG — for these 25-byte secrets `to_bytes` is 145 long with the real
    // ciphertext at [56,81) and the tag at [81,145), while the window taken was [88,113). Both the
    // crib attack and the "keystreams differ at EVERY offset" assertion below were reading HMAC
    // output, so neither could fail whatever `seal_aead` did with its keystream. The sibling
    // instance in `keyvault` was demonstrated: with a real keystream reuse planted in `enc_key`,
    // the `- 32` form stayed GREEN and the derived form goes RED.
    let (ct_a, ct_b) = (a.to_bytes(), b.to_bytes());
    const TAG_LEN: usize = synthyrion_crypto::seal512::TAG512_LEN;
    let body_of = |v: &[u8], n: usize| v[v.len() - TAG_LEN - n..v.len() - TAG_LEN].to_vec();
    // Non-vacuity, checked rather than trusted: the window must BE the ciphertext, not the tag.
    // `to_bytes` is magic ‖ nonce ‖ siv ‖ blob_len(u32) ‖ SEAL512(header ‖ nonce ‖ ct ‖ tag).
    assert_eq!(
        ct_a.len() - TAG_LEN - secret_a.len(),
        measured_boot::FRAME_LEN + synthyrion_crypto::seal512::SEAL512_MAGIC.len() + synthyrion_crypto::seal512::NONCE512_LEN,
        "the window must start at the first CIPHERTEXT byte, not inside the tag — this is the \
         assertion the hand-copied 32 defeated"
    );
    let (body_a, body_b) = (body_of(&ct_a, secret_a.len()), body_of(&ct_b, secret_b.len()));
    let recovered: Vec<u8> = body_a.iter().zip(&body_b).zip(secret_b).map(|((x, y), k)| x ^ y ^ k).collect();
    assert_ne!(
        recovered.as_slice(),
        &secret_a[..],
        "TWO-TIME PAD: the sealed secret was recovered from two public blobs with no key"
    );

    // THE DIRECT PROPERTY — key separation, asserted on the KEYSTREAM rather than on any symptom.
    // Recover each seal's keystream at every offset by XORing the known plaintext back out of its own
    // ciphertext. Under the old derivation these two byte strings were IDENTICAL (one key, one nonce);
    // they must now differ at EVERY position, not merely somewhere — a single spot-check would pass
    // against a keystream that had only been shifted.
    let ks_a: Vec<u8> = body_a.iter().zip(secret_a).map(|(c, p)| c ^ p).collect();
    let ks_b: Vec<u8> = body_b.iter().zip(secret_b).map(|(c, p)| c ^ p).collect();
    // RE-STATED 2026-11-17 (CRYPTO-ROOT-CAP-512-1): "differ at EVERY offset" is not a property of two independent keystreams (each byte pair coincides with probability 1/256, so 25 bytes
    // coincide somewhere about one time in ten); it held under the old derivation by the luck of one fixed pair. The property that separates a shared keystream (25 of 25 positions agree)
    // from independent ones (about 0.1 of 25 agree) is the COUNT: at most 3 of 25 may agree (P(more) < 1e-5), and the streams must not be equal.
    let agree = ks_a.iter().zip(&ks_b).filter(|(x, y)| x == y).count();
    assert!(ks_a != ks_b && agree <= 3, "two seals under one (root, pcr, nonce) share keystream: {agree} of {} positions agree", ks_a.len());

    // Determinism is deliberate and is NOT the hole: the SIV is derived from the plaintext, so the same
    // secret sealed twice is byte-identical (this crate is no_std with no entropy source). What must never
    // happen is two DIFFERENT secrets sharing a keystream, which is what the assertion above forbids.
    let c = seal_aead(&root, secret_a, &pcr, nonce);
    assert_eq!(c.to_bytes(), a.to_bytes(), "SIV sealing is deterministic by construction");

    // A grafted salt must be rejected: swapping record b's SIV onto record a's ciphertext must not open,
    // so the public salt cannot be used to move one seal's key onto another's bytes.
    // The SIV's range comes from the crate (`SealedAead::siv_range`), not the literal `12..44` this used
    // to spell. A hardcoded range keeps compiling when a framing field changes width and then grafts the
    // wrong bytes — the graft still "fails to unseal", so the assertion still passes for the wrong reason.
    let mut grafted = a.to_bytes();
    let sr = SealedAead::siv_range();
    let donor = b.to_bytes()[sr.clone()].to_vec();
    grafted[sr].copy_from_slice(&donor);
    let grafted = SealedAead::from_bytes(&grafted).expect("still parses");
    assert_eq!(unseal_aead(&root, &grafted, &pcr), None, "a swapped SIV does not unseal");

    // Separation must not cost correctness: every seal still opens under the genuine chain+device,
    // and still refuses a wrong chain, a wrong device, and a tampered blob.
    for s in [&a, &b, &c] {
        assert!(unseal_aead(&root, s, &pcr).is_some(), "genuine chain+device still unseals");
        assert_eq!(unseal_aead(&SealRoot([0xEE; 64]), s, &pcr), None, "a wrong device still cannot unseal");
        assert_eq!(unseal_aead(&root, s, &Pcr::default()), None, "a wrong boot chain stays locked");
    }
    assert_eq!(unseal_aead(&root, &a, &pcr).as_deref(), Some(&secret_a[..]), "the right secret comes back");
    assert_eq!(unseal_aead(&root, &b, &pcr).as_deref(), Some(&secret_b[..]), "and so does the other one");
}

/// P5 — **THE PCR HASH IS SHA-512, PINNED BY KNOWN ANSWER.**
///
/// `hash` was `synthyrion_crypto::sha256`, defended in its own doc as "exactly what a TPM's PCR bank uses" —
/// true of a TPM, and below this project's floor of *never weaker than SHA-512*. The PCR is the single
/// value the whole boot chain reduces to, so every refusal in this crate was worth exactly SHA-256.
///
/// **The reason it survived undetected is what this proof exists to fix.** P1–P4 above, and all eleven
/// unit tests, assert determinism, order-sensitivity, tamper-sensitivity, root-binding and key
/// separation — every one of which is equally true of SHA-256, of SHA-1, of any decent hash. Reverting
/// `hash` to SHA-256 zero-padded into the 64-byte register was tried, and **all 95 tests across
/// `measured_boot`, `synthyrion_authn` and `hypervisor` stayed green**: the suite was structurally blind to the
/// property it most needed to hold. That is the same class as the six `synthyrion_dice` tests that passed under
/// a full classical regression because every property asserted was equally true of Ed25519.
///
/// So the assertions here are the two kinds that CANNOT be satisfied by the wrong hash:
///
/// 1. **A known-answer vector.** `assert_eq!(hash(b"abc"), <the FIPS 180-4 SHA-512 digest of "abc">)`
///    is true of SHA-512 and of nothing else. Note what is deliberately NOT written here:
///    `hash(x).len() == DIGEST_LEN` pins nothing at all — it is a tautology in terms of the very
///    constant it claims to check, and stays true if both move to 32 together. Nine floors in this
///    project were found "tested" that way.
/// 2. **A literal width.** `DIGEST_LEN == 64`, spelled as the number, so the constant itself is pinned
///    rather than restated.
#[test]
fn proof_pcr_hash_is_sha512_by_known_answer_not_merely_some_hash() {
    // FIPS 180-4 SHA-512("abc"). Copied from the standard, not produced by this crate — a vector
    // generated by the implementation under test proves only that it is deterministic.
    let kat_abc: Digest = [
        0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba, 0xcc, 0x41, 0x73, 0x49, 0xae, 0x20, 0x41, 0x31,
        0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2, 0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55, 0xd3, 0x9a,
        0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8, 0x36, 0xba, 0x3c, 0x23, 0xa3, 0xfe, 0xeb, 0xbd,
        0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e, 0x2a, 0x9a, 0xc9, 0x4f, 0xa5, 0x4c, 0xa4, 0x9f,
    ];
    assert_eq!(
        measured_boot::hash(b"abc"),
        kat_abc,
        "the PCR hash is not SHA-512 — this is the crypto floor, not a style preference"
    );

    // FIPS 180-4 SHA-512(""). A second vector, because a single one can be matched by a lookup.
    let kat_empty: Digest = [
        0xcf, 0x83, 0xe1, 0x35, 0x7e, 0xef, 0xb8, 0xbd, 0xf1, 0x54, 0x28, 0x50, 0xd6, 0x6d, 0x80, 0x07,
        0xd6, 0x20, 0xe4, 0x05, 0x0b, 0x57, 0x15, 0xdc, 0x83, 0xf4, 0xa9, 0x21, 0xd3, 0x6c, 0xe9, 0xce,
        0x47, 0xd0, 0xd1, 0x3c, 0x5d, 0x85, 0xf2, 0xb0, 0xff, 0x83, 0x18, 0xd2, 0x87, 0x7e, 0xec, 0x2f,
        0x63, 0xb9, 0x31, 0xbd, 0x47, 0x41, 0x7a, 0x81, 0xa5, 0x38, 0x32, 0x7a, 0xf9, 0x27, 0xda, 0x3e,
    ];
    assert_eq!(measured_boot::hash(b""), kat_empty, "SHA-512 of the empty string");

    // The width, as a LITERAL. `DIGEST_LEN` is what every bound in the crate is derived from, so it is
    // the one place a number belongs — writing `hash(b"x").len() == DIGEST_LEN` here would assert
    // nothing, since both sides move together.
    assert_eq!(DIGEST_LEN, 64, "the measurement register is 512-bit");
    assert_eq!(core::mem::size_of::<Digest>(), 64, "Digest is a type alias — pin its real width");
    assert_eq!(Pcr::default().0.len(), 64, "the genesis PCR is a full-width register");

    // NO HIGH-HALF PADDING. The specific way this defect could return is a 32-byte hash widened into a
    // 64-byte register — width intact, strength halved, and every P1–P4 property still satisfied. Such a
    // digest has 32 constant bytes; a real SHA-512 does not. Asserted over several inputs so a single
    // lucky digest cannot carry it.
    for input in [&b""[..], b"abc", b"a boot stage image", b"\x00\x00\x00\x00"] {
        let d = measured_boot::hash(input);
        assert!(
            d[32..].iter().any(|&b| b != 0),
            "the high half of the digest is all zero — a narrow hash padded into a wide register"
        );
    }

    // And the chain actually carries the full width: two chains differing only in a byte must differ
    // somewhere in the TOP half too, which a zero-padded narrow hash could never do.
    let p1 = measure_chain(&[stage("k", b"image-A")]);
    let p2 = measure_chain(&[stage("k", b"image-B")]);
    assert!(
        p1.0[32..] != p2.0[32..],
        "the upper 256 bits of the PCR do not respond to the chain — half the register is dead"
    );
}

/// P6 — **REFUSAL SPANS THE FULL 64-BYTE REGISTER, PROVEN ON ADVERSARIAL HALF-MATCHES.**
///
/// The crate's own doc (`DIGEST_LEN`) warns that a literal `32` "keeps compiling and silently
/// covers half a digest while still reporting success" — and a probe that narrowed the PCR
/// comparison to 32 of 64 bytes left ALL pre-existing tests green, because every fixture PCR
/// differs from every other in both halves at once (SHA-512 outputs never half-collide by
/// accident). Nothing behavioural had ever made the width the DECIDING property.
///
/// `Pcr` is a public tuple struct, so the half-collision a hash will never hand us can be
/// CONSTRUCTED: a register agreeing with the genuine one on exactly the low 32 bytes, and one
/// agreeing on exactly the high 32. A comparison (or key derivation) narrowed to either half
/// accepts one of them; the full-width crate must refuse both, on BOTH seal paths.
#[test]
fn proof_p6_seal_refusal_uses_the_full_pcr_width_not_half() {
    let root = SealRoot([0x5A; 64]);
    let genuine = measure_chain(&[stage("bl", b"BL-v1"), stage("k", b"K-v1")]);

    // Adversarial registers: agree on one half, differ on the other.
    let mut low_match = genuine.0; // bytes 0..32 identical, 32..64 all flipped
    for b in &mut low_match[32..] {
        *b ^= 0xFF;
    }
    let mut high_match = genuine.0; // bytes 0..32 all flipped, 32..64 identical
    for b in &mut high_match[..32] {
        *b ^= 0xFF;
    }

    // DENOMINATOR, asserted separately: the constructions are what they claim to be. Without this,
    // a slip above (e.g. flipping the wrong half) would make every refusal below pass vacuously.
    assert_eq!(low_match[..32], genuine.0[..32], "low_match agrees on the low half by construction");
    assert!(low_match[32..] != genuine.0[32..], "low_match differs on the high half by construction");
    assert_eq!(high_match[32..], genuine.0[32..], "high_match agrees on the high half by construction");
    assert!(high_match[..32] != genuine.0[..32], "high_match differs on the low half by construction");

    // The AEAD path: a key derivation reading only pcr.0[..32] would open under low_match.
    let sealed = seal_aead(&root, b"crown-jewel", &genuine, [7u8; 12]);
    assert_eq!(unseal_aead(&root, &sealed, &Pcr(low_match)), None, "low-half agreement must NOT unseal (aead)");
    assert_eq!(unseal_aead(&root, &sealed, &Pcr(high_match)), None, "high-half agreement must NOT unseal (aead)");

    // The XOR path: a `current.0[..32] == sealed.to_pcr[..32]` comparison would accept low_match.
    let xs = seal(&root, b"crown-jewel", &genuine, b"t");
    assert_eq!(unseal(&root, &xs, &Pcr(low_match), b"t"), None, "low-half agreement must NOT unseal (xor)");
    assert_eq!(unseal(&root, &xs, &Pcr(high_match), b"t"), None, "high-half agreement must NOT unseal (xor)");

    // And the refusals are not vacuous: the genuine register still opens both paths.
    assert_eq!(unseal_aead(&root, &sealed, &genuine).as_deref(), Some(&b"crown-jewel"[..]), "genuine still opens (aead)");
    assert_eq!(unseal(&root, &xs, &genuine, b"t").as_deref(), Some(&b"crown-jewel"[..]), "genuine still opens (xor)");
}

/// P7 — **THE PROSE PINS** (PART XIV mechanism): the doc sentences that carry this crate's two
/// security contracts, asserted as literals against the source, plus the code PROPERTIES they
/// describe — so re-planting the old sentence OR the old defect goes RED here by file:line.
///
/// Pinned claims:
///   (a) the width warning — a literal `32` "silently covers half a digest";
///   (b) `Digest` is literally 64 bytes wide and `DIGEST_LEN` derives from the type;
///   (c) `unseal_aead`'s refusal is a DELIBERATE bare `None` — "refusal is indistinguishable
///       ciphertext". This is the pin a later agent needs most: "improving" the `None` into a
///       typed error would tell an attacker WHY the unseal failed (wrong chain vs wrong root vs
///       tampered blob) and destroy the property while every functional test stayed green;
///   (d) `unseal`'s chain comparison covers the full register — no slice narrows it.
///
/// WD-12.3 applied: every anchor below was confirmed a single source line by `grep -c` == 1 before
/// this pin was trusted; the denominator is asserted separately from every identity (P14.5).
#[test]
fn proof_p7_prose_pins_width_and_refusal_shape() {
    let src = include_str!("../src/lib.rs");

    // DENOMINATOR FIRST: the right file, non-empty, containing the functions the pins slice.
    assert!(src.len() > 8_000, "src/lib.rs unexpectedly small ({}) — wrong file?", src.len());
    assert!(src.contains("pub fn unseal_aead"), "unseal_aead missing — wrong file?");
    assert!(src.contains("pub fn unseal("), "unseal missing — wrong file?");

    // (a) the width warning sentence, verbatim.
    assert!(
        src.contains("silently covers **half a digest** while still reporting success."),
        "the DIGEST_LEN width warning was reworded or removed — the doc no longer names the defect it predicted"
    );

    // (b) the width itself, and its derivation.
    assert!(src.contains("pub type Digest = [u8; 64];"), "Digest is no longer literally 64 bytes wide");
    assert!(
        src.contains("pub const DIGEST_LEN: usize = core::mem::size_of::<Digest>();"),
        "DIGEST_LEN no longer derives from the type — a restated literal is exactly what the doc warns about"
    );

    // (c) the refusal-shape sentence, verbatim...
    assert!(
        src.contains("refusal is indistinguishable ciphertext."),
        "the unseal_aead refusal-shape sentence was reworded or removed"
    );
    // ...and the PROPERTY it describes, body-sliced so prose elsewhere cannot satisfy it.
    let a_start = src.find("pub fn unseal_aead").expect("denominator asserted above");
    let a_end = a_start + src[a_start..].find("\nimpl SealedAead").expect("impl block follows unseal_aead");
    let aead_body = &src[a_start..a_end];
    assert!(aead_body.contains("-> Option<Vec<u8>>"), "unseal_aead no longer refuses as Option");
    assert!(aead_body.contains("return None"), "unseal_aead's bare-None refusal is gone");
    assert!(
        !aead_body.contains("Err("),
        "unseal_aead now returns a typed error — a wrong chain, wrong root and tampered blob \
         must stay indistinguishable to the caller; this 'improvement' destroys the property"
    );

    // (d) unseal's comparison spans the whole register: the full-array compare is present in the
    // body and no range slice narrows anything in it.
    let u_start = src.find("pub fn unseal(").expect("denominator asserted above");
    let u_end = u_start + src[u_start..].find("\n}").expect("unseal body closes");
    let unseal_body = &src[u_start..u_end];
    assert!(
        unseal_body.contains("current.0 != sealed.to_pcr"),
        "unseal's full-width PCR comparison is gone"
    );
    assert!(
        !unseal_body.contains("[.."),
        "a range slice inside unseal — the half-digest comparison P6 exists to refuse"
    );
}

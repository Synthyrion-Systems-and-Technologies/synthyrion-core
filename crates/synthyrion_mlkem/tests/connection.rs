// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_mlkem` (ML-KEM-1024 / FIPS 203) wired to `synthyrion_crypto`. Encapsulate to a public
//! key and decapsulate with the secret key; crypto's constant-time compare confirms both sides derived the
//! same shared secret, and a tampered ciphertext yields a different secret (implicit rejection) — the PQ
//! key-agreement primitive under the hybrid KEX.

use synthyrion_crypto::{ct_eq, sha512::sha512};
use synthyrion_mlkem::{decaps, encaps, keygen};

/// A deterministic 32-byte KEM seed, from SHA-512 truncated — never SHA-256.
///
/// FIPS 203 seeds are 32 bytes, so the width is fixed by the standard and not a choice. The choice is
/// which hash produces them, and it was SHA-256 here — in the test file of a POST-QUANTUM crate, where
/// a reader is most likely to copy the pattern. A test is the most-copied code in a crate, and the
/// crypto floor is lowered by EXAMPLE long before it is lowered by decision.
fn seed32(label: &[u8]) -> [u8; 32] {
    let h = sha512(label);
    let mut out = [0u8; 32];
    out.copy_from_slice(&h[..32]);
    out
}

#[test]
fn encaps_decaps_agree_and_tamper_diverges() {
    let (ek, dk) = keygen(&seed32(b"d-seed"), &seed32(b"z-seed"));
    let m: [u8; 32] = seed32(b"message-seed");

    let (ss_sender, ct) = encaps(&ek, &m).expect("encapsulates");
    let ss_receiver = decaps(&dk, &ct).expect("decapsulates");
    assert!(ct_eq(&ss_sender, &ss_receiver), "both sides derive the same shared secret");

    // A tampered ciphertext must NOT reproduce the sender's secret (implicit rejection).
    let mut bad = ct.clone();
    bad[0] ^= 0xFF;
    let ss_bad = decaps(&dk, &bad).expect("decaps still returns (implicit rejection)");
    assert!(!ct_eq(&ss_sender, &ss_bad), "a tampered ciphertext gives a different secret");
}

/// T2 NEGATIVE HALF — REFUSES **and** IS SAFE, as two separate claims.
///
/// Claim 1 (refusal): implicit rejection holds over the WHOLE ciphertext — a single-bit flip at
/// EVERY byte position yields a shared secret different from the sender's, judged by
/// `synthyrion_crypto::ct_eq` (the same collaborator seam as the positive half). This is the whole-buffer
/// sweep: FO implicit rejection exists precisely because many single flips leave the decrypted
/// message intact, and only the re-encryption check stops those from leaking the accept-path
/// secret. A sampled sweep would miss exactly the positions where that check is the only defence.
/// Claim 2 (intact): the decapsulation key survives the hostile sweep — after every rejection the
/// honest ciphertext still decapsulates to the sender's secret, so rejection consumed nothing.
///
/// DENOMINATOR: ct.len() flips, asserted non-zero and equal to the candidate count.
#[test]
fn t2_negative_every_single_byte_tamper_is_implicitly_rejected_and_the_key_survives() {
    let (ek, dk) = keygen(&seed32(b"neg-d-seed"), &seed32(b"neg-z-seed"));
    let m: [u8; 32] = seed32(b"neg-message-seed");
    let (ss_sender, ct) = encaps(&ek, &m).expect("encapsulates");

    let mut candidates = 0usize;
    let mut violations: Vec<String> = Vec::new();
    for i in 0..ct.len() {
        candidates += 1;
        let mut bad = ct.clone();
        bad[i] ^= 0x01;
        match decaps(&dk, &bad) {
            Some(ss_bad) => {
                if ct_eq(&ss_sender, &ss_bad) {
                    violations.push(format!("flip at byte {i} REPRODUCED the sender's secret"));
                }
            }
            None => violations.push(format!("flip at byte {i} made decaps refuse OUTRIGHT (implicit rejection must answer)")),
        }
    }

    assert!(candidates > 0, "denominator: the ciphertext sweep must not be empty");
    assert_eq!(candidates, ct.len(), "denominator: every ciphertext byte is a candidate");
    assert!(
        violations.is_empty(),
        "REFUSES-AND-IS-SAFE violated in {} of {candidates} positions: {violations:?}",
        violations.len()
    );

    // ALIVENESS — a decaps that rejects everything (returns garbage always) passes the sweep; the
    // honest ciphertext must still agree with the sender AFTER all rejections.
    let ss_after = decaps(&dk, &ct).expect("honest decaps");
    assert!(ct_eq(&ss_sender, &ss_after), "the honest ciphertext must still agree after the sweep");
}

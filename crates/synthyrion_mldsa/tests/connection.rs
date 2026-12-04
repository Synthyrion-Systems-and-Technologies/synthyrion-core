// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_mldsa` (ML-DSA-87 / FIPS 204) wired to `synthyrion_crypto`. A key is derived from a
//! crypto-hashed seed, a message is signed, and verification accepts the genuine signature but rejects a
//! tampered message — the signing primitive the authenticated KEX and Key-Vault rely on.

use synthyrion_crypto::sha512::sha512;
use synthyrion_mldsa::{keygen_internal, sign, verify};

/// A deterministic 32-byte identity seed, from SHA-512 truncated — never SHA-256.
///
/// FIPS 204 fixes the seed at 32 bytes, so the width is the standard's and not a choice. The choice is
/// which hash produces them, and it was SHA-256 — in the test file of the POST-QUANTUM SIGNATURE crate,
/// which is exactly where a reader looks for the pattern to copy. A test is the most-copied code in a
/// crate; the crypto floor is lowered by EXAMPLE before it is lowered by decision.
fn seed32(label: &[u8]) -> [u8; 32] {
    let h = sha512(label);
    let mut out = [0u8; 32];
    out.copy_from_slice(&h[..32]);
    out
}

#[test]
fn sign_then_verify_accepts_genuine_and_rejects_tampered() {
    let seed = seed32(b"identity-seed");
    let (pk, sk) = keygen_internal(&seed);
    let msg = b"SYNT channel binding";
    let ctx = b"";
    let rnd = [0x11u8; 32];

    let sig = sign(&sk, msg, ctx, &rnd).expect("signs");
    assert!(verify(&pk, msg, ctx, &sig), "genuine signature verifies");
    assert!(!verify(&pk, b"SYNT channel BINDING", ctx, &sig), "a tampered message fails");
}

#[test]
fn a_different_key_does_not_verify() {
    let (pk1, _sk1) = keygen_internal(&seed32(b"key-one"));
    let (_pk2, sk2) = keygen_internal(&seed32(b"key-two"));
    let sig = sign(&sk2, b"msg", b"", &[0x22u8; 32]).unwrap();
    assert!(!verify(&pk1, b"msg", b"", &sig), "key 2's signature does not verify under key 1");
}

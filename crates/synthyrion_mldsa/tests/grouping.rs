// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_mldsa` as the identity signer over a channel established by `synthyrion_kex` (with
//! `synthyrion_crypto`). After the hybrid handshake, the responder signs the crypto-hash of the session secret as
//! a channel binding; the initiator verifies it against the pinned public key. This is the manual assembly
//! of what authenticated KEX does — proving ML-DSA composes with key establishment and hashing.

use synthyrion_crypto::sha512::sha512;
use synthyrion_kex::{initiator_finish, initiator_offer, responder_accept};
use synthyrion_mldsa::{keygen_internal, sign, verify};

/// A deterministic 32-byte identity seed, from SHA-512 truncated — never SHA-256. FIPS 204 fixes the
/// width; the hash that produces it is the choice, and this file made the wrong one. See
/// `connection.rs` for the full note.
fn seed32(label: &[u8]) -> [u8; 32] {
    let h = sha512(label);
    let mut out = [0u8; 32];
    out.copy_from_slice(&h[..32]);
    out
}

#[test]
fn signed_channel_binding_over_a_kex_secret_verifies() {
    // Responder's long-term identity.
    let (id_pk, id_sk) = keygen_internal(&seed32(b"responder-identity"));

    // Hybrid KEX establishes the shared secret.
    let (state, offer) = initiator_offer(&[2u8; 32], &[3u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[5u8; 32]).unwrap();
    let sess_i = initiator_finish(&state, &resp).unwrap();
    assert_eq!(sess_i, sess_r);

    // Responder binds its identity to the channel by signing the hash of the secret. SHA-512 here is
    // not a fixture choice — the binding IS the signed value, so the hash carries the collision
    // resistance the whole channel-binding property rests on.
    let binding = sha512(&sess_r);
    let sig = sign(&id_sk, &binding, b"channel", &[0x33u8; 32]).expect("signs the binding");

    // Initiator recomputes the binding from ITS secret and verifies against the pinned identity.
    let initiator_binding = sha512(&sess_i);
    assert!(verify(&id_pk, &initiator_binding, b"channel", &sig), "binding verifies -> no MITM");
}

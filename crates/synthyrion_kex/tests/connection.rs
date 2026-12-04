// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_kex` wired to `synthyrion_crypto`. Runs the **pure ML-KEM-1024** handshake and uses
//! crypto's constant-time comparison to confirm both peers derived the identical session secret — and that a
//! tampered response makes them disagree (so a MITM cannot silently sit in the middle).
//!
//! ⚠ This line said "the hybrid X25519+ML-KEM handshake" until 2026-08-21, three days after the X25519 half
//! was removed on 2026-08-18. `initiator_offer` below takes TWO seeds (`d`, `z`) — both ML-KEM's — and there
//! is no X25519 scalar anywhere in this file; the prose was the only thing still claiming otherwise.

use synthyrion_crypto::ct_eq;
use synthyrion_kex::{initiator_finish, initiator_offer, responder_accept};

#[test]
fn both_peers_agree_on_the_session_secret() {
    let (state, offer) = initiator_offer(&[2u8; 32], &[3u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[5u8; 32]).expect("responder accepts");
    let sess_i = initiator_finish(&state, &resp).expect("initiator finishes");
    assert!(ct_eq(&sess_i, &sess_r), "ML-KEM KEX agrees (constant-time check)");
}

#[test]
fn a_tampered_response_breaks_agreement() {
    let (state, offer) = initiator_offer(&[2u8; 32], &[3u8; 32]);
    let (sess_r, mut resp) = responder_accept(&offer, &[5u8; 32]).unwrap();
    // Flip a byte of the response's ML-KEM ciphertext region.
    resp.mlkem_ct[100] ^= 1;
    let sess_i = initiator_finish(&state, &resp).unwrap();
    assert!(!ct_eq(&sess_i, &sess_r), "a tampered ciphertext must not still agree");
}

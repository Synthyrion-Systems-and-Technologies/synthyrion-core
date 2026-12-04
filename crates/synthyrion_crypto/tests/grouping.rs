// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_crypto` inside the whole secure-channel subsystem with `synthyrion_kex` + `synthyrion_ratchet`.
//! A hybrid KEX establishes a session secret (kex leans on crypto's hashing + ML-KEM), that secret seeds a
//! ratchet (crypto tags), and application bytes are sealed with crypto's AEAD. This is the end-to-end path a
//! sovereign encrypted channel takes; crypto is the primitive under every step.

use synthyrion_crypto::{aead_open, aead_seal, sha256};
use synthyrion_kex::{initiator_finish, initiator_offer, responder_accept};
use synthyrion_ratchet::{Chain, Received};

#[test]
fn kex_secret_seeds_a_ratchet_and_aead_protects_the_payload() {
    // 1. Hybrid KEX: initiator and responder agree on the same secret.
    let (state, offer) = initiator_offer(&[2u8; 32], &[3u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[5u8; 32]).expect("responder accepts");
    let sess_i = initiator_finish(&state, &resp).expect("initiator finishes");
    assert_eq!(sess_i, sess_r, "the group agrees on the session secret");

    // 2. The secret seeds a ratchet (crypto tags authenticate each message).
    let root = sha256(&sess_i);
    let mut tx = Chain::new(&root);
    let mut rx = Chain::new(&root);

    // 3. Application data is AEAD-sealed under the session key; the ratchet authenticates the ciphertext.
    let nonce = [7u8; 12];
    let plaintext = b"GET / HTTP/1.0";
    let sealed = aead_seal(&sess_i, &nonce, plaintext);
    let (seq, tag) = tx.send(&sealed);

    assert_eq!(rx.recv(seq, &sealed, &tag), Ok(Received::InOrder), "ratchet accepts the sealed frame");
    let opened = aead_open(&sess_r, &nonce, &sealed).expect("AEAD opens under the shared secret");
    assert_eq!(opened, plaintext, "payload recovered through KEX+ratchet+AEAD");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_ratchet` as the transcript layer of the secure channel — seeded by an
//! `synthyrion_kex` session secret (which itself uses `synthyrion_crypto`). Establishes the shared secret via the
//! hybrid handshake, seeds both chains from it, and streams a conversation, proving both ends stay in
//! lockstep only because they derived the same secret.

use synthyrion_crypto::sha512::sha512_32;
use synthyrion_kex::{initiator_finish, initiator_offer, responder_accept};
use synthyrion_ratchet::{Chain, Received};

#[test]
fn a_kex_established_secret_keeps_both_chains_in_lockstep() {
    let (state, offer) = initiator_offer(&[8u8; 32], &[7u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[5u8; 32]).unwrap();
    let sess_i = initiator_finish(&state, &resp).unwrap();
    assert_eq!(sess_i, sess_r);

    let mut tx = Chain::new(&sha512_32(&sess_i));
    let mut rx = Chain::new(&sha512_32(&sess_r));
    for m in [b"hello".as_slice(), b"how are you", b"goodbye"] {
        let (seq, tag) = tx.send(m);
        assert_eq!(rx.recv(seq, m, &tag), Ok(Received::InOrder));
    }

    // A receiver seeded from a DIFFERENT (attacker) KEX cannot follow the chain.
    let mut wrong = Chain::new(&sha512_32(b"attacker-secret"));
    let (seq, tag) = tx.send(b"secret");
    assert!(wrong.recv(seq, b"secret", &tag).is_err(), "wrong secret cannot track the channel");
}

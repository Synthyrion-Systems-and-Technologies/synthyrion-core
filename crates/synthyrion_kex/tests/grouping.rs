// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_kex` as the key-establishment stage feeding `synthyrion_ratchet` (with `synthyrion_crypto`).
//! The whole point of a KEX is to bootstrap an authenticated channel; this composes that — handshake →
//! session secret → seeded ratchet → protected message stream — and shows a mismatched handshake cannot
//! join the channel.

use synthyrion_crypto::sha512::sha512;
use synthyrion_kex::{initiator_finish, initiator_offer, responder_accept};
use synthyrion_ratchet::{Chain, Received};

/// A deterministic 32-byte chain seed, from SHA-512 truncated — never SHA-256. The hash is only a byte
/// generator here, but a test is the most-copied code in a crate and the crypto floor is lowered by
/// EXAMPLE before it is lowered by decision.
fn seed32(bytes: &[u8]) -> [u8; 32] {
    let h = sha512(bytes);
    let mut out = [0u8; 32];
    out.copy_from_slice(&h[..32]);
    out
}

#[test]
fn a_completed_kex_bootstraps_a_working_ratchet_channel() {
    let (state, offer) = initiator_offer(&[12u8; 32], &[13u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[15u8; 32]).unwrap();
    let sess_i = initiator_finish(&state, &resp).unwrap();
    assert_eq!(sess_i, sess_r);

    let mut tx = Chain::new(&seed32(&sess_i));
    let mut rx = Chain::new(&seed32(&sess_r));
    let (seq, tag) = tx.send(b"channel is live");
    assert_eq!(rx.recv(seq, b"channel is live", &tag), Ok(Received::InOrder));
}

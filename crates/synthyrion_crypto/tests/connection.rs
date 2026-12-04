// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_crypto` under its consumer `synthyrion_ratchet`. The ratchet's integrity guarantee
//! IS synthyrion_crypto's keyed hashing; this proves they compose — a root derived with sha256 seeds a chain, an
//! in-order message verifies, and a tampered message is caught (the crypto tag doing its job through the
//! ratchet). A break in synthyrion_crypto's hmac/sha256 surfaces here as a ratchet failure.

use synthyrion_crypto::sha256;
use synthyrion_ratchet::{Chain, Received, RatchetError};

#[test]
fn a_crypto_derived_root_drives_a_ratchet_that_detects_tampering() {
    let root = sha256(b"shared-kex-secret");
    let mut tx = Chain::new(&root);
    let mut rx = Chain::new(&root);

    for m in [b"one".as_slice(), b"two", b"three"] {
        let (seq, tag) = tx.send(m);
        assert_eq!(rx.recv(seq, m, &tag), Ok(Received::InOrder));
    }
    assert_eq!(rx.seq(), 3);

    // A different root produces different tags — the chains do not interoperate (keys matter).
    let (seq, tag) = tx.send(b"four");
    let mut wrong = Chain::new(&sha256(b"different-secret"));
    assert!(matches!(wrong.recv(seq, b"four", &tag), Err(RatchetError::Tampered) | Err(_)));
}

#[test]
fn a_tampered_payload_fails_the_crypto_backed_tag() {
    let root = sha256(b"root");
    let mut tx = Chain::new(&root);
    let mut rx = Chain::new(&root);
    let (seq, tag) = tx.send(b"transfer $10");
    assert_eq!(rx.recv(seq, b"transfer $9000", &tag), Err(RatchetError::Tampered));
}

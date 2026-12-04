// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_ratchet` wired to `synthyrion_crypto`. The chain's root and per-message tags are
//! crypto material; this proves the transcript-integrity behaviour (in-order, gap/drop detection, tamper
//! rejection) over a root that crypto produced — the guarantee the secure channel depends on.

use synthyrion_crypto::sha512::sha512_32;
use synthyrion_ratchet::{Chain, Received, RatchetError};

fn pair() -> (Chain, Chain) {
    let root = sha512_32(b"channel-root");
    (Chain::new(&root), Chain::new(&root))
}

#[test]
fn detects_a_dropped_message_as_a_gap() {
    let (mut tx, mut rx) = pair();
    let (s0, t0) = tx.send(b"first");
    assert_eq!(rx.recv(s0, b"first", &t0), Ok(Received::InOrder));
    let (_s1, _t1) = tx.send(b"intercepted, never delivered");
    let (s2, t2) = tx.send(b"third");
    assert_eq!(rx.recv(s2, b"third", &t2), Ok(Received::Gap { missing: 1 }));
}

#[test]
fn rejects_a_tampered_message() {
    let (mut tx, mut rx) = pair();
    let (seq, tag) = tx.send(b"balance: 10");
    assert_eq!(rx.recv(seq, b"balance: 9000", &tag), Err(RatchetError::Tampered));
}

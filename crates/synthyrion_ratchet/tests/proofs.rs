// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party bounded/exhaustive PROOFS of `synthyrion_ratchet` via `synthyrion_verify`. This is the anti-replay
//! transcript under the box's authenticated channel, so its four behaviours must hold exactly:
//!
//!   P1 IN-ORDER CONVERSATION — a sender and receiver from the same root exchange N messages, each verifying
//!      InOrder, seq advancing in lockstep.
//!   P2 REPLAY REFUSED — once N messages are consumed, re-delivering ANY of them is refused as Replay.
//!   P3 GAP DETECTION — receiving message g while still expecting 0 verifies with Gap { missing: g } — the
//!      dropped/withheld-message detection the design exists for.
//!   P4 TAMPER / WRONG-ROOT / TOO-FAR-AHEAD — an altered body or tag, a different root, or a sequence beyond
//!      max_skip is refused; a genuine message still verifies.

use synthyrion_ratchet::{Chain, RatchetError, Received};
use synthyrion_verify::for_all_in;

const ROOT: [u8; 32] = [0x42; 32];

#[test]
fn proof_in_order_conversation_verifies() {
    let v = for_all_in(0, 50, |n| {
        let mut s = Chain::new(&ROOT);
        let mut r = Chain::new(&ROOT);
        let mut ok = true;
        for k in 0..n {
            let msg = [k as u8, (k >> 8) as u8];
            let (seq, tag) = s.send(&msg);
            ok &= seq == k;
            ok &= r.recv(seq, &msg, &tag) == Ok(Received::InOrder);
        }
        ok && s.seq() == n && r.seq() == n
    });
    assert!(v.is_proven_nonvacuous(), "in-order conversation failed at n={:?}", v.counterexample());
    assert_eq!(v.cases(), 51);
}

#[test]
fn proof_consumed_sequences_are_refused_as_replay() {
    let v = for_all_in(1, 30, |n| {
        let mut s = Chain::new(&ROOT);
        let mut r = Chain::new(&ROOT);
        let mut sent: Vec<(u64, [u8; 32], [u8; 2])> = Vec::new();
        for k in 0..n {
            let msg = [k as u8, 0xAB];
            let (seq, tag) = s.send(&msg);
            r.recv(seq, &msg, &tag).unwrap();
            sent.push((seq, tag, msg));
        }
        // Every already-consumed sequence number is now a Replay.
        sent.iter().all(|(seq, tag, msg)| r.recv(*seq, msg, tag) == Err(RatchetError::Replay))
    });
    assert!(v.is_proven_nonvacuous(), "replay not refused at n={:?}", v.counterexample());
    assert_eq!(v.cases(), 30);
}

#[test]
fn proof_gap_detection_reports_the_number_missing() {
    let v = for_all_in(1, 40, |g| {
        let mut s = Chain::new(&ROOT);
        let mut r = Chain::new(&ROOT);
        // The sender emits messages 0..=g; capture the one at seq g.
        let mut last = ([0u8; 2], 0u64, [0u8; 32]);
        for k in 0..=g {
            let msg = [k as u8, 0xCD];
            let (seq, tag) = s.send(&msg);
            if seq == g {
                last = (msg, seq, tag);
            }
        }
        let (msg, seq, tag) = last;
        // The receiver, still expecting seq 0, gets message g -> Gap { missing: g }.
        r.recv(seq, &msg, &tag) == Ok(Received::Gap { missing: g })
    });
    assert!(v.is_proven_nonvacuous(), "gap detection wrong at g={:?}", v.counterexample());
    assert_eq!(v.cases(), 40);
}

#[test]
fn proof_tamper_wrong_root_and_too_far_ahead_are_refused() {
    let mut s = Chain::new(&ROOT);
    let mut r = Chain::new(&ROOT);
    let (seq, tag) = s.send(b"hello");

    // Altered body / altered tag -> Tampered.
    assert_eq!(r.recv(seq, b"hell0", &tag), Err(RatchetError::Tampered));
    let mut bad_tag = tag;
    bad_tag[0] ^= 0xFF;
    assert_eq!(r.recv(seq, b"hello", &bad_tag), Err(RatchetError::Tampered));

    // A receiver on a DIFFERENT root cannot verify it.
    let mut wrong = Chain::new(&[0x99; 32]);
    assert_eq!(wrong.recv(seq, b"hello", &tag), Err(RatchetError::Tampered));

    // Beyond the skip window -> TooFarAhead (refused rather than searched unboundedly).
    let mut narrow = Chain::new(&ROOT).with_max_skip(5);
    assert_eq!(narrow.recv(10, b"x", &tag), Err(RatchetError::TooFarAhead));

    // None of the failed attempts advanced the real receiver: the genuine message still verifies InOrder.
    assert_eq!(r.recv(seq, b"hello", &tag), Ok(Received::InOrder));
}

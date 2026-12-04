// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_netdev::TxWatch` and `rx_overflowed` -- the decisions behind the storm-hang fix (silicon, 2026-10-15): after a broadcast storm the
//! desktop's RTL8168 stopped transmitting for good and nothing noticed.
#![forbid(unsafe_code)]
use synthyrion_netdev::{rx_overflowed, TxWatch, RTL8168_ISR_RX_OVERFLOW};

#[test]
fn a_transmitter_that_keeps_posting_is_never_stuck() {
    let mut w = TxWatch::new(3);
    for _ in 0..10_000 {
        w.note(true);
        assert!(!w.stuck());
    }
    assert_eq!(w.resets(), 0);
}

#[test]
fn a_run_of_failed_posts_is_stuck_exactly_at_the_limit_and_once() {
    let mut w = TxWatch::new(3);
    w.note(false);
    w.note(false);
    assert!(!w.stuck(), "two failures are not yet a run of three");
    w.note(false);
    assert!(w.stuck(), "the third failure in a row declares the transmitter stuck");
    assert!(!w.stuck(), "acting on it restarts the run: no tight re-trigger");
    assert_eq!(w.resets(), 1);
}

#[test]
fn one_good_post_breaks_the_run() {
    let mut w = TxWatch::new(3);
    for _ in 0..1000 {
        w.note(false);
        w.note(false);
        w.note(true);
        assert!(!w.stuck(), "failures that never reach the limit in a row must not reset the card");
    }
}

#[test]
fn a_card_that_stays_dead_is_retried_once_per_run_never_in_a_tight_loop() {
    let mut w = TxWatch::new(4);
    let mut resets = 0;
    for _ in 0..40 {
        w.note(false);
        if w.stuck() {
            resets += 1;
        }
    }
    assert_eq!(resets, 10);
}

#[test]
fn rx_overflow_bits_are_rdu_and_fifo_overflow_and_nothing_else() {
    assert!(rx_overflowed(0x0010), "RDU");
    assert!(rx_overflowed(0x0040), "FOVW");
    assert!(rx_overflowed(0x0001 | 0x0040), "ROK with FOVW");
    assert!(!rx_overflowed(0x0001), "a plain receive-OK is not an overflow");
    assert!(!rx_overflowed(0x0004 | 0x0002), "TOK/TER are not RX overflow");
    assert!(!rx_overflowed(0));
    assert_eq!(RTL8168_ISR_RX_OVERFLOW, 0x50);
}

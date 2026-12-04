// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_netdev::RxWatch` -- the RX-liveness decision behind the desktop's "deaf after a few minutes" fix.
#![forbid(unsafe_code)]
use synthyrion_netdev::RxWatch;

const STALL: u64 = 364;

#[test]
fn a_chatty_link_never_stalls() {
    let mut w = RxWatch::new(0, STALL);
    for t in (0..100_000u64).step_by(18) {
        w.lap(t, 1);
        assert!(!w.stalled(t, true, true), "stalled at tick {t} while frames kept arriving");
    }
    assert_eq!(w.stalls(), 0);
}

#[test]
fn silence_on_a_live_addressed_link_stalls_once_per_window() {
    let mut w = RxWatch::new(0, STALL);
    w.lap(10, 2);
    assert!(!w.stalled(10 + STALL - 1, true, true));
    assert!(w.stalled(10 + STALL, true, true), "the stall must be declared exactly at the window");
    // acting on it restarts the clock: no tight re-trigger
    assert!(!w.stalled(10 + STALL + 1, true, true));
    assert!(!w.stalled(10 + 2 * STALL - 1, true, true));
    assert!(w.stalled(10 + 2 * STALL, true, true), "a card that stays dead is retried once per window");
    assert_eq!(w.stalls(), 2);
}

#[test]
fn a_down_link_or_an_unaddressed_host_is_not_a_stall() {
    let mut w = RxWatch::new(0, STALL);
    assert!(!w.stalled(10_000, false, true), "link down: nothing was expected");
    // the outage must not leave the clock running: the moment the link is back the silence starts from zero
    assert!(!w.stalled(10_001, true, true));
    assert!(!w.stalled(10_000 + STALL - 1, true, true));
    assert!(w.stalled(10_000 + STALL, true, true));
    let mut w2 = RxWatch::new(0, STALL);
    assert!(!w2.stalled(99_999, true, false), "no address yet (DHCP selecting): not a stall");
}

#[test]
fn laps_count_frames_and_the_busiest_lap() {
    let mut w = RxWatch::new(0, STALL);
    w.lap(1, 0);
    w.lap(2, 3);
    w.lap(3, 4);
    w.lap(4, 1);
    assert_eq!(w.frames(), 8);
    assert_eq!(w.max_lap(), 4);
}

#[test]
fn a_zero_frame_lap_does_not_reset_the_silence_clock() {
    // The defect this type exists for: many laps (the repaint) with NOTHING delivered must add up to a stall,
    // not keep resetting it. Negative control: if `lap(_, 0)` refreshed `last_rx`, this loop could never fail.
    let mut w = RxWatch::new(0, STALL);
    let mut declared = false;
    for t in 0..(STALL + 5) {
        w.lap(t, 0);
        if w.stalled(t, true, true) {
            declared = true;
            break;
        }
    }
    assert!(declared, "laps with no frames never declared a stall -- the watch cannot fail");
}

#[test]
fn tick_counter_wraparound_is_handled() {
    let mut w = RxWatch::new(u64::MAX - 10, STALL);
    assert!(!w.stalled(u64::MAX - 1, true, true));
    assert!(w.stalled((u64::MAX - 10).wrapping_add(STALL), true, true));
}

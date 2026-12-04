// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_netdev::CarrierWatch` -- the K22 carrier-loss edge detector, driven with the exact reading
//! sequence a real drop-then-restore produces. The old desktop's own 44-minute stall (switch showed
//! the port up throughout; nothing in the driver ever looked at the PHY again after boot) is the
//! fixture every case here is named after: a driver with no watch cannot distinguish "still up" from
//! "went away and came back", and this type exists solely so the recovery action (re-init + fresh
//! DHCP, wired in `kernel_legacy::netsvc`'s `net_service_8168`/`net_service_rtl8139_run` and their
//! `serve`-command counterparts) fires exactly once per restore and never on the initial bring-up.
//
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `synthyrion_netdev`'s own
// `src/lib.rs` is an inner attribute and reaches none of it -- see `tests/proofs.rs`'s identical note.
#![forbid(unsafe_code)]
use synthyrion_netdev::{CarrierEvent, CarrierWatch};

#[test]
fn first_reading_is_a_baseline_not_a_restore() {
    // The link coming up for the FIRST time (boot bring-up) must not look like a recovery -- there was
    // no prior "down" state to have recovered from. This is the exact bug a naive `Option<bool>`
    // default of `Some(false)` would introduce: every boot would fire the reinit-and-redhcp path once,
    // pointlessly.
    let mut w = CarrierWatch::new();
    assert_eq!(w.last_known_up(), None);
    assert_eq!(w.note(true), CarrierEvent::Same);
    assert_eq!(w.last_known_up(), Some(true));

    // A watch that starts by observing a DOWN link (boot with no cable yet) is also just a baseline.
    let mut w2 = CarrierWatch::new();
    assert_eq!(w2.note(false), CarrierEvent::Same);
}

#[test]
fn steady_link_never_transitions() {
    let mut w = CarrierWatch::new();
    w.note(true);
    for _ in 0..50 {
        assert_eq!(w.note(true), CarrierEvent::Same, "a link that never moved must never be reported as a transition");
    }
}

#[test]
fn the_44_minute_stall_sequence_is_caught() {
    // UP (bound) -> DOWN (the cable move / renegotiation blip the switch never logged) -> UP again
    // (what a power cycle used to be needed for). The exact three-reading shape K22 describes.
    let mut w = CarrierWatch::new();
    assert_eq!(w.note(true), CarrierEvent::Same); // boot bring-up, DHCP bound
    assert_eq!(w.note(true), CarrierEvent::Same); // steady polling in between
    assert_eq!(w.note(false), CarrierEvent::WentDown); // the carrier loss
    assert_eq!(w.note(false), CarrierEvent::Same); // still down on the next poll -- not re-reported
    assert_eq!(w.note(true), CarrierEvent::Restored); // <- the ONE moment the fix must act on
    assert_eq!(w.note(true), CarrierEvent::Same); // and never re-fire while it stays up
}

#[test]
fn restore_fires_exactly_once_per_down_up_cycle() {
    let mut w = CarrierWatch::new();
    w.note(true);
    w.note(false);
    let mut restores = 0u32;
    for up in [true, true, true, true] {
        if w.note(up) == CarrierEvent::Restored {
            restores += 1;
        }
    }
    assert_eq!(restores, 1, "a recovery that keeps re-triggering while the link stays up would keep re-initing the NIC forever");
}

#[test]
fn a_second_drop_and_restore_is_caught_again() {
    // The fix must not be a one-shot: the box could flap more than once in its lifetime.
    let mut w = CarrierWatch::new();
    w.note(true);
    assert_eq!(w.note(false), CarrierEvent::WentDown);
    assert_eq!(w.note(true), CarrierEvent::Restored);
    assert_eq!(w.note(false), CarrierEvent::WentDown);
    assert_eq!(w.note(true), CarrierEvent::Restored);
}

#[test]
fn negative_control_a_watch_never_polled_reports_nothing() {
    // THE FAILURE MODE THIS FIX REPLACES, AS A TYPE-LEVEL FACT: a driver loop that never calls `note`
    // at all (today's code, and this build's stand-in for "link-watch disabled" -- see
    // `kernel_legacy::netsvc`'s `CARRIER_WATCH_ENABLED` build switch, which skips every `note` call when
    // set) gets no `Restored` event ever, for any input, because there is no input. A watch that is
    // never fed anything cannot recover anything -- which is exactly the 44-minute stall, and exactly
    // what the negative control in the QEMU regression test (link-watch disabled) must reproduce.
    let w = CarrierWatch::new();
    assert_eq!(w.last_known_up(), None, "an unpolled watch has observed nothing and can decide nothing");
}

#[test]
fn default_matches_new() {
    assert_eq!(CarrierWatch::default(), CarrierWatch::new());
}

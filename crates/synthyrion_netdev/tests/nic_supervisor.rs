// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_netdev::NicSupervisor` against a MODEL RTL8168 that fails the way the owner's desktop did on 2026-10-15: after a broadcast storm the single TX
//! descriptor stays owned by the card for good (every send gives up, the link stays up, the switch never relearns the MAC) until the part is reset.
#![forbid(unsafe_code)]
use synthyrion_netdev::{NicAction, NicSupervisor};

/// The model card. `wedged` = TX descriptor never released; `rx_dead` = receive engine stopped after an overflow.
struct ModelNic {
    wedged: bool,
    rx_dead: bool,
    isr: u16,
    resets: u32,
    /// receive descriptors reaped (moves while the receiver works)
    rx: u32,
}

impl ModelNic {
    fn new() -> Self {
        ModelNic { wedged: false, rx_dead: false, isr: 0, resets: 0, rx: 0 }
    }
    /// A transmit attempt: posts unless wedged.
    fn send(&mut self) -> bool {
        !self.wedged
    }
    fn storm(&mut self) {
        self.wedged = true;
        self.rx_dead = true;
        self.isr = 0x0050;
    }
    fn reset(&mut self) {
        self.wedged = false;
        self.rx_dead = false;
        self.isr = 0;
        self.resets += 1;
    }
}

/// The service loop's supervision, as `netsvc.rs` runs it each tick: count failed posts, ask the supervisor, reset when told to. Returns how many laps
/// transmitted successfully. `do_reset = false` is the PLANT: the loop that observes everything and acts on nothing -- the shape of the bug.
fn run(nic: &mut ModelNic, sup: &mut NicSupervisor, laps: u32, do_reset: bool) -> u32 {
    let mut streak = 0u32;
    let mut posted = 0u32;
    for _ in 0..laps {
        if nic.send() {
            streak = 0;
            posted += 1;
        } else {
            streak += 1;
        }
        if !nic.rx_dead {
            nic.rx += 1;
        }
        if sup.check(streak, nic.isr, nic.rx) == NicAction::Reset && do_reset {
            nic.reset();
            streak = 0;
        }
    }
    posted
}

#[test]
fn a_healthy_card_is_never_reset() {
    let mut nic = ModelNic::new();
    let mut sup = NicSupervisor::new(3);
    assert_eq!(run(&mut nic, &mut sup, 10_000, true), 10_000);
    assert_eq!(nic.resets, 0);
    assert_eq!(sup.tx_resets() + sup.rx_resets(), 0);
}

#[test]
fn a_storm_wedged_card_is_reset_and_transmits_again() {
    let mut nic = ModelNic::new();
    let mut sup = NicSupervisor::new(3);
    nic.storm();
    let posted = run(&mut nic, &mut sup, 100, true);
    assert!(nic.resets >= 1, "the wedged card must be reset");
    assert!(!nic.wedged && !nic.rx_dead);
    assert!(posted > 90, "after the reset the card transmits again: {posted} of 100 laps");
}

#[test]
fn planted_loop_that_never_resets_stays_dead_forever() {
    // THE RED the fix exists for: observe-and-do-nothing leaves the card wedged for the rest of the run (the desktop needed a power cycle).
    let mut nic = ModelNic::new();
    let mut sup = NicSupervisor::new(3);
    nic.storm();
    let posted = run(&mut nic, &mut sup, 100_000, false);
    assert_eq!(posted, 0, "without the reset action nothing ever posts again");
    assert!(nic.wedged && nic.rx_dead);
    assert_eq!(nic.resets, 0);
}

#[test]
fn an_rx_overflow_alone_resets_even_while_transmit_still_works() {
    let mut nic = ModelNic::new();
    let mut sup = NicSupervisor::new(3);
    nic.rx_dead = true;
    nic.isr = 0x0040; // FIFO overflow
    run(&mut nic, &mut sup, 5, true);
    assert_eq!(nic.resets, 1, "an overflow with NO frame reaped for RX_DEAD_TICKS ticks is a dead receiver: one reset (it clears the status)");
    assert_eq!(sup.rx_resets(), 1);
    assert_eq!(sup.tx_resets(), 0);
}

#[test]
fn one_failed_post_is_not_a_wedge() {
    let mut sup = NicSupervisor::new(3);
    assert_eq!(sup.check(1, 0, 0), NicAction::Nothing);
    assert_eq!(sup.check(2, 0x0001, 0), NicAction::Nothing);
    assert_eq!(sup.check(3, 0, 0), NicAction::Reset);
}

#[test]
fn a_tx_only_wedge_with_a_quiet_status_register_is_reset_by_the_failed_post_streak_alone() {
    // The silicon case: link up, status register quiet, the transmit descriptor simply never comes back. Only the failed-post streak can see this.
    let mut nic = ModelNic::new();
    let mut sup = NicSupervisor::new(3);
    nic.wedged = true;
    let posted = run(&mut nic, &mut sup, 100, true);
    assert_eq!(nic.resets, 1);
    assert_eq!(sup.tx_resets(), 1);
    assert_eq!(sup.rx_resets(), 0);
    assert!(posted > 90, "transmits again after the reset: {posted} of 100");
}

#[test]
fn overflow_bits_while_frames_still_arrive_are_load_not_a_dead_receiver() {
    // SILICON 2026-10-16: the first rule reset on ANY one overflow bit. On the desktop's busy LAN that was 32 resets in one boot, each discarding the DHCP
    // exchange in progress, while frames kept arriving. THE RED: under the old rule this test resets on the first tick.
    let mut sup = NicSupervisor::new(3);
    for k in 1..=1000u32 {
        assert_eq!(sup.check(0, 0x0050, k), NicAction::Nothing, "tick {k}: frames moved, so the receiver is alive");
    }
    assert_eq!(sup.rx_resets(), 0);
}

#[test]
fn the_dead_receiver_count_restarts_when_a_frame_arrives() {
    let mut sup = NicSupervisor::new(3);
    assert_eq!(sup.check(0, 0x0040, 5), NicAction::Nothing);
    assert_eq!(sup.check(0, 0x0040, 5), NicAction::Nothing);
    assert_eq!(sup.check(0, 0x0040, 6), NicAction::Nothing, "a frame arrived: the count starts over");
    assert_eq!(sup.check(0, 0x0040, 6), NicAction::Nothing);
    assert_eq!(sup.check(0, 0x0040, 6), NicAction::Nothing);
    assert_eq!(sup.check(0, 0x0040, 6), NicAction::Reset, "three ticks in a row with no frame");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELFHEAL-UNSCHEDULED-1: the GUARANTEED scrub quantum of the kernel timer tick.
//!
//! Until this file nothing in any image called [`Kernel::selfheal_step`]; only tests did, so the scrubber of the guarded tables never ran. The rule here is the owner's self-healing design made
//! literal: **every timer tick the platform delivers to the kernel is one [`Kernel::scrub_on_tick`], which is exactly one `selfheal_step(TICK_SCRUB_UNITS)`**. The minimum scrub rate is therefore
//! the tick rate, whatever the kernel is doing, and one tick's work has a ceiling (`TICK_SCRUB_UNITS` is far below `MAX_SCRUB_UNITS`).
//!
//! The tick rate is a property of the IMAGE, not of the kernel: the boot crate that owns the timer states it (a constant next to the timer it arms) and calls `scrub_on_tick` from the code that
//! owns the kernel and observes the tick (the handler only counts: the kernel is not reachable from an interrupt handler). The full-table repair window in wall-clock time is
//! `steps_per_pass / tick_hz`: at 100 Hz, 2,048 steps take 20.48 s.
//!
//! Which images tick: see each boot crate (`tick` documentation). The LEAN release loader runs the self-test scenes and then idles; it arms no timer and does NOT run the background scrubber.
use super::*;
use synthyrion_kheal::ScrubStats;

/// Units of protected state one tick verifies, spread round-robin over the eight tables (so each table gets `TICK_SCRUB_UNITS / 8` per tick). A source constant: one tick's cost has a ceiling.
pub const TICK_SCRUB_UNITS: usize = 64;

/// DQ-DRIVER-1 (coordinator 2026-11-27): the destruction units one tick drains when destruction work is pending (the queue's roots, the dying CNodes, the cut ones waiting to be re-linked). A unit is bounded (a descent of at most
/// SUBTREE_STEP_NODES steps, a CNode scan of at most 256 slots, a rebuild of at most DQ_REBUILD_HEADERS headers), so a tick's drain is this many of them at most. It makes a queue that corruption CUT, and every dying CNode,
/// finish in EVERY image that ticks even if no program ever deletes or revokes anything again (a slow leak otherwise: the same issue as REGION-DRAIN-ONDEMAND-1).
pub const TICK_DESTROY_UNITS: usize = 4;

const _: () = assert!(TICK_SCRUB_UNITS >= selfheal::CLASSES && TICK_SCRUB_UNITS <= selfheal::MAX_SCRUB_UNITS, "a tick must reach every table and stay under the step ceiling");

impl Kernel {
    /// **One timer tick's scrub quantum**: counts the tick and runs `selfheal_step(TICK_SCRUB_UNITS)`; returns what the step saw. PLANT (`plant_tick_scrub_dropped`, never shipped): the tick is
    /// counted and the step is not run (the failure the owner's finding names: a tick that never scrubs).
    pub fn scrub_on_tick(&mut self) -> ScrubStats {
        self.sh.tick_scrubs = self.sh.tick_scrubs.wrapping_add(1);
        #[cfg(not(feature = "plant_tick_scrub_dropped"))]
        {
            let st = self.selfheal_step(TICK_SCRUB_UNITS);
            // DQ-DRIVER-1: one bounded burst of destruction work when any is pending. PLANT (feature `plant_tick_destroy_dropped`, tests only, never shipped): the burst is not run, so cut roots linger.
            #[cfg(not(feature = "plant_tick_destroy_dropped"))]
            if self.pending_destruction() > 0 {
                let _ = self.drain_few(); // POLISH-1: `drain(TICK_DESTROY_UNITS)` with the rounds that budget can use (cspace.rs `drain_few`)
            }
            st
        }
        #[cfg(feature = "plant_tick_scrub_dropped")]
        {
            ScrubStats::default()
        }
    }

    /// How many ticks have been scrubbed ([`Kernel::scrub_on_tick`] calls): what an image reads back to show its tick really reaches the scrubber.
    pub fn tick_scrub_count(&self) -> u64 {
        self.sh.tick_scrubs
    }
}

/// **How many tick quanta an image that derives its tick from a free-running cycle counter owes now.** `elapsed_cycles` since the tick started, `cycles_per_sec` the counter's rate, `tick_hz` the image's
/// tick rate, `done` the quanta already ACCOUNTED (run or missed); the answer is `(run, missed)`: `run` is what is owed, at most `cap` (so a late lap catches up by a bounded amount of work, never
/// unboundedly), and `missed` is the EXCESS over the cap, which the caller counts and shows (a stalled host stalls the scrubber, and the stall is never silent). The caller adds `run + missed` to `done`.
/// Pure arithmetic, no loop; a zero rate owes nothing.
pub fn tick_quanta_due(elapsed_cycles: u64, cycles_per_sec: u64, tick_hz: u64, done: u64, cap: u64) -> (u64, u64) {
    let total = (u128::from(elapsed_cycles).wrapping_mul(u128::from(tick_hz))).checked_div(u128::from(cycles_per_sec)).unwrap_or(0);
    let total = u64::try_from(total).unwrap_or(u64::MAX);
    let owed = total.saturating_sub(done);
    let run = owed.min(cap);
    // PLANT (`plant_tick_missed_not_counted`, never shipped): the excess is dropped silently, as a cap with no counter would.
    #[cfg(feature = "plant_tick_missed_not_counted")]
    return (run, 0);
    #[cfg(not(feature = "plant_tick_missed_not_counted"))]
    (run, owed.saturating_sub(run))
}

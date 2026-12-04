// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — time (`synthyrion_time`).
//!
//! The scheduler's heartbeat. The BOM lists `synthyrion_time` as the source of the **preemption tick** — "make the
//! verified stride scheduler actually switch tasks" needs a timer interrupt to *fire* the switch. This crate is
//! the time *logic*: a monotonic tick [`MonotonicClock`], a [`TimerWheel`] of future wake-ups, and the
//! [`preempt_due`] predicate that says "this task has used its quantum — preempt it."
//!
//! Pure **safe Rust** (`#![forbid(unsafe_code)]`). The hardware read (TSC/HPET/RTC) and the APIC timer that
//! delivers the interrupt live in `synthyrion_hal`/`synthyrion_irq`; here we only reason about tick counts, so it is fully
//! testable off-hardware.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

/// Trusted wall-clock time: three independent sources, accepted only when two agree (decision #33).
pub mod wallclock;
/// SNTP client packets (RFC 5905 client mode) — for stations with no Unix clock.
pub mod sntp;
/// Forge's ML-DSA-87-signed timestamp — the third, authenticated time source.
#[cfg(feature = "forge_stamp")]
pub mod forge_stamp;

/// A monotonic instant — ticks since boot. Never goes backwards.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Instant(pub u64);

/// Monotonic clock. `synthyrion_irq` calls [`MonotonicClock::advance`] on each timer interrupt; everything else reads
/// [`MonotonicClock::now`].
#[derive(Default)]
pub struct MonotonicClock {
    ticks: u64,
}

impl MonotonicClock {
    pub const fn new() -> Self {
        MonotonicClock { ticks: 0 }
    }
    /// Advance one tick (one timer interrupt). Returns the new instant.
    pub fn tick(&mut self) -> Instant {
        self.ticks += 1;
        Instant(self.ticks)
    }
    /// Advance by `n` ticks (e.g. catching up after a missed-tick gap).
    pub fn advance(&mut self, n: u64) -> Instant {
        self.ticks += n;
        Instant(self.ticks)
    }
    pub fn now(&self) -> Instant {
        Instant(self.ticks)
    }
}

/// An armed timer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Timer {
    id: u64,
    deadline: u64,
}

/// A set of future wake-ups. `expire(now)` returns and removes everything due, so the caller can wake the
/// blocked tasks / run the callbacks those ids stand for.
#[derive(Default)]
pub struct TimerWheel {
    timers: Vec<Timer>,
    next_id: u64,
}

impl TimerWheel {
    pub const fn new() -> Self {
        TimerWheel { timers: Vec::new(), next_id: 0 }
    }

    /// Arm a timer to fire at `deadline` (an absolute tick). Returns its id (for [`TimerWheel::cancel`]).
    pub fn arm(&mut self, deadline: u64) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        self.timers.push(Timer { id, deadline });
        id
    }

    /// Cancel an armed timer. Returns true if it was still pending.
    pub fn cancel(&mut self, id: u64) -> bool {
        let before = self.timers.len();
        self.timers.retain(|t| t.id != id);
        self.timers.len() != before
    }

    /// Remove and return the ids of every timer with `deadline <= now`, in deadline order (earliest first),
    /// ties broken by arm order (id).
    pub fn expire(&mut self, now: u64) -> Vec<u64> {
        let mut due: Vec<Timer> = self.timers.iter().copied().filter(|t| t.deadline <= now).collect();
        due.sort_by(|a, b| a.deadline.cmp(&b.deadline).then(a.id.cmp(&b.id)));
        self.timers.retain(|t| t.deadline > now);
        due.into_iter().map(|t| t.id).collect()
    }

    /// The soonest pending deadline, if any (what to program the hardware timer for next).
    pub fn next_deadline(&self) -> Option<u64> {
        self.timers.iter().map(|t| t.deadline).min()
    }

    pub fn pending(&self) -> usize {
        self.timers.len()
    }
}

/// Has the running task used its quantum? `quantum_start` is the tick it was scheduled at, `now` the current
/// tick. Saturating so a clock that somehow ran backwards can never wrap into a huge "not due".
pub fn preempt_due(quantum_start: u64, now: u64, quantum: u64) -> bool {
    now.saturating_sub(quantum_start) >= quantum
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clock_is_monotonic() {
        let mut c = MonotonicClock::new();
        assert_eq!(c.now(), Instant(0));
        assert_eq!(c.tick(), Instant(1));
        assert_eq!(c.advance(5), Instant(6));
        assert!(c.now() >= Instant(6));
    }

    #[test]
    fn arm_returns_ascending_ids() {
        let mut w = TimerWheel::new();
        assert_eq!(w.arm(10), 0);
        assert_eq!(w.arm(5), 1);
        assert_eq!(w.pending(), 2);
    }

    #[test]
    fn expire_returns_due_in_deadline_order_and_removes() {
        let mut w = TimerWheel::new();
        let _t10 = w.arm(10);
        let t5 = w.arm(5);
        let t7 = w.arm(7);
        let due = w.expire(7); // 5 and 7 are due, 10 is not
        assert_eq!(due, alloc::vec![t5, t7]); // earliest-first
        assert_eq!(w.pending(), 1); // the deadline-10 timer remains
        assert_eq!(w.next_deadline(), Some(10));
    }

    #[test]
    fn expire_nothing_when_none_due() {
        let mut w = TimerWheel::new();
        w.arm(100);
        assert!(w.expire(50).is_empty());
        assert_eq!(w.pending(), 1);
    }

    #[test]
    fn cancel_removes_pending_timer() {
        let mut w = TimerWheel::new();
        let a = w.arm(10);
        assert!(w.cancel(a));
        assert!(!w.cancel(a)); // already gone
        assert_eq!(w.pending(), 0);
        assert_eq!(w.next_deadline(), None);
    }

    #[test]
    fn preemption_predicate() {
        assert!(!preempt_due(0, 5, 10)); // used 5 of a 10-tick quantum
        assert!(preempt_due(0, 10, 10)); // exactly used up
        assert!(preempt_due(0, 15, 10)); // over
        assert!(!preempt_due(100, 50, 10)); // clock ran backwards -> saturating -> not due
    }
}

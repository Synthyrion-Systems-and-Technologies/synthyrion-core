// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party bounded/exhaustive PROOFS of `synthyrion_time` (the scheduler's heartbeat) via `synthyrion_verify`.
//! Clock ticks and timer deadlines are pure integers, so the guarantees are enumerable:
//!
//!   P1 PREEMPTION PREDICATE — over every (quantum_start, now, quantum), `preempt_due` == (saturating elapsed
//!      ≥ quantum); in particular a backwards clock never spuriously preempts.
//!   P2 CLOCK MONOTONIC + EXACT — advance(n) sets now to exactly n, tick advances by exactly 1, and now never
//!      decreases.
//!   P3 TIMER-WHEEL EXPIRY PARTITION — over every set of armed deadlines and query time, expire(now) returns
//!      EXACTLY the due ids (deadline ≤ now) in (deadline, id) order, leaves exactly the rest, and
//!      pending()/next_deadline() reflect the remainder.
//!   P4 EQUAL-DEADLINE ORDER — timers sharing a deadline expire in arm (id) order.

use synthyrion_time::{preempt_due, MonotonicClock, TimerWheel};
use synthyrion_verify::for_all_in;

#[test]
fn proof_preempt_due_matches_saturating_elapsed() {
    // quantum_start, now, quantum each 0..=8 → 729 cases.
    let v = for_all_in(0, 9 * 9 * 9 - 1, |i| {
        let qs = i % 9;
        let now = (i / 9) % 9;
        let quantum = (i / 81) % 9;
        let elapsed = now.saturating_sub(qs); // a backwards clock saturates to 0, never a huge "not due"
        preempt_due(qs, now, quantum) == (elapsed >= quantum)
    });
    assert!(v.is_proven_nonvacuous(), "preempt_due wrong at encoded {:?}", v.counterexample());
    assert_eq!(v.cases(), 9 * 9 * 9);
}

#[test]
fn proof_clock_is_monotonic_and_exact() {
    // advance(n) from a fresh clock lands at exactly n; a following tick is exactly n+1; now never decreases.
    let v = for_all_in(0, 1024, |n| {
        let mut c = MonotonicClock::new();
        let a = c.advance(n);
        let advanced = a.0 == n && c.now().0 == n;
        let t = c.tick();
        advanced && t.0 == n + 1 && c.now().0 == n + 1 && c.now().0 >= a.0
    });
    assert!(v.is_proven_nonvacuous(), "clock broke at n={:?}", v.counterexample());
    assert_eq!(v.cases(), 1025);
}

#[test]
fn proof_expire_returns_exactly_the_due_timers_in_order() {
    // Arm one timer per set bit of `mask` at deadline = bit position (0..6), then expire(now) for now 0..6.
    // 64 masks × 7 query times = 448 cases.
    let v = for_all_in(0, 64 * 7 - 1, |i| {
        let mask = i % 64;
        let now = i / 64; // 0..6
        let mut w = TimerWheel::new();
        let mut armed: Vec<(u64, u64)> = Vec::new(); // (id, deadline)
        for pos in 0..6u64 {
            if (mask >> pos) & 1 == 1 {
                armed.push((w.arm(pos), pos));
            }
        }
        let expired = w.expire(now);

        // Independent reference: due = {deadline ≤ now}, sorted by (deadline, id).
        let mut due: Vec<(u64, u64)> = armed.iter().copied().filter(|&(_, d)| d <= now).collect();
        due.sort_by(|a, b| a.1.cmp(&b.1).then(a.0.cmp(&b.0)));
        let due_ids: Vec<u64> = due.iter().map(|&(id, _)| id).collect();
        let remaining = armed.len() - due_ids.len();
        let ref_next = armed.iter().filter(|&&(_, d)| d > now).map(|&(_, d)| d).min();

        expired == due_ids && w.pending() == remaining && w.next_deadline() == ref_next
    });
    assert!(v.is_proven_nonvacuous(), "expire partition wrong at encoded {:?}", v.counterexample());
    assert_eq!(v.cases(), 64 * 7);
}

#[test]
fn proof_equal_deadlines_expire_in_arm_order() {
    // k timers all armed at the same deadline must come out in arm (ascending id) order.
    let v = for_all_in(1, 6, |k| {
        let mut w = TimerWheel::new();
        let ids: Vec<u64> = (0..k).map(|_| w.arm(3)).collect();
        w.expire(3) == ids
    });
    assert!(v.is_proven_nonvacuous(), "equal-deadline order wrong at k={:?}", v.counterexample());
    assert_eq!(v.cases(), 6);
}

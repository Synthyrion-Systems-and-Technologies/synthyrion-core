// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_time` driving real-time scheduling — `synthyrion_sched_rt` (admission + policy) +
//! `synthyrion_task` (TCBs). Admit an RT task set, let the RMS policy pick the highest-priority ready task, run
//! its TCB, and use the clock + preemption predicate to rotate to the next. The heartbeat that makes a hard
//! real-time scheduler actually preempt.

use synthyrion_sched_rt::{pick, rms_schedulable, Policy, Ready, RtTask};
use synthyrion_task::{TaskState, TaskTable};
use synthyrion_time::{preempt_due, MonotonicClock};

#[test]
fn the_clock_preempts_between_rms_scheduled_tasks() {
    // Admit a schedulable RT set.
    let set = [RtTask::unbacked(1, 100, 20), RtTask::unbacked(2, 50, 10)];
    assert!(rms_schedulable(&set).is_ok(), "the set is RMS-schedulable");

    // Spawn matching TCBs (rt id -> task id).
    let mut tt = TaskTable::new();
    let map: Vec<(u32, u64)> = set.iter().map(|t| (t.id, tt.spawn_admitted(&first_party(), 0x1000, 0x9000, 0))).collect();
    for &(_, tid) in &map {
        tt.transition(tid, TaskState::Ready);
    }

    let ready = [
        Ready { id: 1, period: 100, absolute_deadline: 100, inherited_from: None },
        Ready { id: 2, period: 50, absolute_deadline: 50, inherited_from: None },
    ];
    // RMS picks the shortest period.
    let first = pick(Policy::RateMonotonic, &ready).expect("a task to run");
    assert_eq!(first, 2, "shortest period (highest rate) runs first");
    let first_tid = map.iter().find(|(rt, _)| *rt == first).unwrap().1;
    tt.transition(first_tid, TaskState::Running);

    // Run it for its quantum, then the clock forces preemption.
    let mut clock = MonotonicClock::new();
    let start = clock.now().0;
    clock.advance(10);
    assert!(preempt_due(start, clock.now().0, 10), "quantum consumed -> preempt");
    tt.transition(first_tid, TaskState::Ready);
    assert_eq!(tt.get(first_tid).unwrap().state, TaskState::Ready);
}

// ─── T3 NEGATIVE HALF — the ONE refusal in the heartbeat, and the empty wheel it was tested on ──────
//
// `TimerWheel::cancel` is the only refusing mutator in this composition, and the whole of what any
// suite says about its refusal is `src/lib.rs:152-153`:
//
//     let a = w.arm(10);
//     assert!(w.cancel(a));
//     assert!(!w.cancel(a));   // already gone
//
// The refusal is exercised on a wheel that is EMPTY by the time it happens. A cancel that missed its
// target and took somebody else's timer instead has nothing to take there, so the one test of the one
// refusal is green against a locality defect by construction — the sweep is one case wide and, worse,
// zero deep in the only observable that could move.
//
// The wheel is what programs the hardware timer, so a silently dropped timer is a deadline that never
// arrives: in this composition, an RT task that is never preempted and a set that was admitted as
// RMS-schedulable running past its period with nothing to stop it. `cancel` returns a bare `bool`, so
// the refusal is a one-bit answer about a many-timer structure; the assertions below are on the WHEEL.
//
// `preempt_due` is a free function and `MonotonicClock::now`/`next_deadline`/`pending` take `&self`,
// so none of them can carry an intactness claim that could fail (WD-24.1). The wheel is the state.

/// COMPLEMENT over 16 refused cancels — eleven ids never issued and one already-cancelled id asked
/// five more times — none of which may change the pending count, the next deadline, or WHICH timers
/// later fire and in what order, proven by draining the whole schedule tick by tick afterwards.
#[test]
fn a_cancel_that_finds_nothing_takes_nothing_from_the_schedule() {
    let mut wheel = TimerWheel::new();
    let deadlines = [50u64, 100, 150, 200, 250];
    let ids: Vec<u64> = deadlines.iter().map(|&d| wheel.arm(d)).collect();
    assert_eq!(ids, vec![0, 1, 2, 3, 4], "PREMISE: arm hands out ids in order");

    // One LEGITIMATE cancel, so the refusals below are judged against a wheel that is neither full nor
    // empty — and so the drain at the end can tell a dropped timer from a cancelled one.
    assert!(wheel.cancel(ids[2]), "PREMISE: a real cancel succeeds");
    assert_eq!(wheel.pending(), 4);
    assert_eq!(wheel.next_deadline(), Some(50));

    let unissued: Vec<u64> = (5..=15).collect(); // ids `arm` has never returned
    let repeats = 5usize; // the already-cancelled id, asked again and again
    let candidates = unissued.len() + repeats;
    assert_eq!(candidates, 11 + 5, "the candidate set is arithmetic, not a magic number");
    assert_eq!(candidates, 16);

    let pending_before = wheel.pending();
    let next_before = wheel.next_deadline();
    let mut violations: Vec<String> = Vec::new();
    for (i, id) in unissued.iter().copied().chain(core::iter::repeat_n(ids[2], repeats)).enumerate() {
        if wheel.cancel(id) {
            violations.push(format!("cancel #{i} of id {id} reported a HIT on a timer that was not there"));
        }
        if wheel.pending() != pending_before {
            violations.push(format!("cancel #{i} of id {id} changed pending: {pending_before} -> {}", wheel.pending()));
        }
        if wheel.next_deadline() != next_before {
            violations.push(format!("cancel #{i} of id {id} moved the next deadline: {next_before:?} -> {:?}", wheel.next_deadline()));
        }
    }
    assert!(violations.is_empty(), "a refused cancel disturbed the wheel: {violations:?}");

    // THE CONTENT WITNESS — count is not enough. Drain the whole schedule tick by tick and require the
    // exact surviving ids, in deadline order. A refusal that swapped two timers' deadlines, or dropped
    // one and left another, conserves `pending()` and dies here.
    let mut fired: Vec<(u64, Vec<u64>)> = Vec::new();
    for tick in [50u64, 100, 150, 200, 250, u64::MAX] {
        fired.push((tick, wheel.expire(tick)));
    }
    let expected: Vec<(u64, Vec<u64>)> = vec![
        (50, vec![0]),
        (100, vec![1]),
        (150, vec![]), // id 2 was legitimately cancelled — and only id 2
        (200, vec![3]),
        (250, vec![4]),
        (u64::MAX, vec![]),
    ];
    assert_eq!(fired, expected, "the schedule that survived 16 refused cancels is not the one that was armed");
    assert_eq!(wheel.pending(), 0, "every armed timer is accounted for");

    // CONTROL — the heartbeat still drives the scheduler it exists for: an admitted RMS set still picks
    // its highest-rate task, and the clock still says when the quantum is spent.
    let set = [RtTask::unbacked(1, 100, 20), RtTask::unbacked(2, 50, 10)];
    assert!(rms_schedulable(&set).is_ok());
    let ready = [
        Ready { id: 1, period: 100, absolute_deadline: 100, inherited_from: None },
        Ready { id: 2, period: 50, absolute_deadline: 50, inherited_from: None },
    ];
    assert_eq!(pick(Policy::RateMonotonic, &ready), Some(2));
    let mut clock = MonotonicClock::new();
    let start = clock.now().0;
    clock.advance(10);
    assert!(preempt_due(start, clock.now().0, 10), "the clock still calls the preemption");
}

use synthyrion_time::TimerWheel;


// ══ M-3: THE ADMISSION GATE, ON THE PATH THIS FIXTURE ACTUALLY TAKES ══════════════════════════════
//
// These TCBs previously came from the ungated `TaskTable::spawn`. That is the shape M-3 exists to
// remove: `spawn`'s deprecation retains it for "kernel-internal tasks whose entry point is SYNTHYRION's own
// boot-measured code", and a scheduling/sync/paging fixture's task at a made-up entry address is not
// that — it is a caller that reached for the ungated primitive because the ungated primitive was
// easier to reach. A gated sibling beside an ungated original is not a gate.
//
// The disposition is FIRST-PARTY and UNCONFINED (`runs = true`, `requires_sandbox = false`), which is
// the honest description of a test's own synthetic task, and which leaves the behaviour of this
// fixture identical: `spawn_admitted` parks only when `requires_sandbox()` is true, so every claim
// this file makes about scheduling, locking, timing or address spaces is unchanged. What changed is
// that the gate is now CONSULTED on this path instead of bypassed.
//
// No new dependency was needed: `synthyrion_task` re-exports the token beside the function that demands it.
fn first_party() -> synthyrion_task::Admitted {
    synthyrion_task::Admitted::from_grant(synthyrion_admit::fixture::first_party())
}

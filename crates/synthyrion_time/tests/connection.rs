// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_time` wired to `synthyrion_task`. The monotonic clock + preemption predicate are the
//! scheduler's heartbeat; this proves they drive real task state — a task runs, the clock advances past its
//! quantum, `preempt_due` fires, and the task is rotated Running→Ready.

use synthyrion_task::{TaskState, TaskTable};
use synthyrion_time::{preempt_due, MonotonicClock};

#[test]
fn the_clock_heartbeat_rotates_the_running_task() {
    let mut clock = MonotonicClock::new();
    let mut tt = TaskTable::new();
    let id = tt.spawn_admitted(&first_party(), 0x1000, 0x9000, 0);
    tt.transition(id, TaskState::Ready);
    tt.transition(id, TaskState::Running);

    let quantum_start = clock.now().0;
    // Tick until the quantum elapses.
    for _ in 0..10 {
        clock.tick();
    }
    let now = clock.now().0;
    assert_eq!(now, quantum_start + 10);
    assert!(preempt_due(quantum_start, now, 10), "quantum elapsed");
    assert!(tt.transition(id, TaskState::Ready), "task rotated off the CPU");
}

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

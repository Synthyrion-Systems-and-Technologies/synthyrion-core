// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party bounded/exhaustive PROOFS of `synthyrion_task` via `synthyrion_verify`. The task lifecycle is a
//! 5-state machine; an illegal transition is a kernel bug that must never silently corrupt state.
//!
//!   P1 TRANSITION TABLE — over ALL 25 (from, to) state pairs, transition succeeds IFF the edge is one of the
//!      6 legal lifecycle edges, and the state changes on success / is untouched on refusal.
//!   P2 SPAWN — spawning n tasks yields distinct ascending ids 0..n, all in state New, table length n.
//!   P3 EXIT / REAP / READY — exit is Running→Zombie with a code (refused otherwise); reap removes exactly the
//!      Zombies; ready_ids returns exactly the Ready tasks.

use synthyrion_task::{TaskState, TaskTable};
use synthyrion_verify::for_all_in;

const STATES: [TaskState; 5] =
    [TaskState::New, TaskState::Ready, TaskState::Running, TaskState::Blocked, TaskState::Zombie];

/// Independent copy of the legal lifecycle edges (the crate's `legal()` is private; this mirrors its spec).
fn legal_ref(from: TaskState, to: TaskState) -> bool {
    use TaskState::*;
    matches!(
        (from, to),
        (New, Ready) | (Ready, Running) | (Running, Ready) | (Running, Blocked) | (Running, Zombie) | (Blocked, Ready)
    )
}

/// Drive a freshly-spawned task to `target` via legal transitions; returns its id.
fn drive_to(tt: &mut TaskTable, target: TaskState) -> u64 {
    let id = tt.spawn_admitted(&first_party(), 0x1000, 0x9000, 0x10_0000); // starts New
    use TaskState::*;
    match target {
        New => {}
        Ready => {
            tt.transition(id, Ready);
        }
        Running => {
            tt.transition(id, Ready);
            tt.transition(id, Running);
        }
        Blocked => {
            tt.transition(id, Ready);
            tt.transition(id, Running);
            tt.transition(id, Blocked);
        }
        Zombie => {
            tt.transition(id, Ready);
            tt.transition(id, Running);
            tt.transition(id, Zombie);
        }
    }
    id
}

#[test]
fn proof_transition_table_permits_exactly_the_legal_edges() {
    let v = for_all_in(0, 25 - 1, |i| {
        let from = STATES[(i / 5) as usize];
        let to = STATES[(i % 5) as usize];
        let mut tt = TaskTable::new();
        let id = drive_to(&mut tt, from);
        if tt.get(id).unwrap().state != from {
            return false; // setup sanity: reached the intended state
        }
        let expected = legal_ref(from, to);
        let r = tt.transition(id, to);
        let after = tt.get(id).unwrap().state;
        r == expected && after == if expected { to } else { from }
    });
    assert!(v.is_proven_nonvacuous(), "transition table wrong at encoded {:?}", v.counterexample());
    assert_eq!(v.cases(), 25);

    // Transitioning an unknown id is always refused.
    let mut tt = TaskTable::new();
    assert!(!tt.transition(999, TaskState::Ready));
}

#[test]
fn proof_spawn_assigns_distinct_ascending_ids_all_new() {
    let v = for_all_in(1, 20, |n| {
        let mut tt = TaskTable::new();
        let ids: Vec<u64> = (0..n).map(|k| tt.spawn_admitted(&first_party(), 0x1000 + k, 0x9000, 0x10_0000)).collect();
        ids == (0..n).collect::<Vec<u64>>()
            && ids.iter().all(|&id| tt.get(id).unwrap().state == TaskState::New)
            && tt.len() == n as usize
    });
    assert!(v.is_proven_nonvacuous(), "spawn ids wrong at n={:?}", v.counterexample());
    assert_eq!(v.cases(), 20);
}

#[test]
fn proof_exit_reap_and_ready_ids() {
    let mut tt = TaskTable::new();
    let a = tt.spawn_admitted(&first_party(), 0x1000, 0x9000, 0x10_0000); // New
    let b = drive_to(&mut tt, TaskState::Ready);
    let c = drive_to(&mut tt, TaskState::Running);
    let d = drive_to(&mut tt, TaskState::Running);

    // exit terminates a Running task with its code; a non-Running task is refused.
    assert!(tt.exit(c, 0));
    assert!(tt.exit(d, 7));
    assert_eq!(tt.get(d).unwrap().exit_code, Some(7));
    assert_eq!(tt.get(c).unwrap().state, TaskState::Zombie);
    assert!(!tt.exit(a, 1), "a New task cannot exit");

    // ready_ids returns exactly the Ready tasks.
    assert_eq!(tt.ready_ids(), vec![b]);

    // reap removes exactly the two Zombies; the rest remain.
    assert_eq!(tt.reap(), 2);
    assert!(tt.get(c).is_none() && tt.get(d).is_none());
    assert!(tt.get(a).is_some() && tt.get(b).is_some());
    assert_eq!(tt.len(), 2);
    assert_eq!(tt.reap(), 0, "nothing left to reap");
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

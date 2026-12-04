// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_sched_rt` (RT admission + policy) wired to `synthyrion_task` (TCBs). Proves the
//! scheduler's decisions drive real tasks — an admissible RMS set maps to spawned TCBs, and the policy's
//! pick selects which one runs, transitioning that TCB to Running.

use synthyrion_sched_rt::{pick, rms_schedulable, Policy, PriorityInheritance, Ready, RtTask};
use synthyrion_task::{TaskState, TaskTable};

#[test]
fn the_rt_policy_selects_which_tcb_runs() {
    let set = [RtTask::unbacked(1, 100, 20), RtTask::unbacked(2, 50, 10), RtTask::unbacked(3, 200, 40)];
    assert!(rms_schedulable(&set).is_ok(), "admissible under RMS");

    // Map RT ids to TCBs.
    let mut tt = TaskTable::new();
    let map: Vec<(u32, u64)> = set.iter().map(|t| (t.id, tt.spawn_admitted(&first_party(), 0x1000, 0x9000, 0))).collect();
    for &(_, tid) in &map {
        tt.transition(tid, TaskState::Ready);
    }

    let ready = [
        Ready { id: 1, period: 100, absolute_deadline: 100, inherited_from: None },
        Ready { id: 2, period: 50, absolute_deadline: 50, inherited_from: None },
        Ready { id: 3, period: 200, absolute_deadline: 200, inherited_from: None },
    ];
    // RMS: shortest period wins -> id 2.
    let chosen = pick(Policy::RateMonotonic, &ready).expect("a runnable task");
    assert_eq!(chosen, 2);
    let tid = map.iter().find(|(rt, _)| *rt == chosen).unwrap().1;
    assert!(tt.transition(tid, TaskState::Running), "the chosen TCB runs");
    assert_eq!(tt.get(tid).unwrap().state, TaskState::Running);
}

// ---------------------------------------------------------------------------------------------
// TIER 2 — NEGATIVE HALF (WD-N5 batch 5). THE CONJUNCTS: **OBJECT** (which resource) and
// **AUTHORITY** (who actually holds it).
//
// `PriorityInheritance` is the one piece of mutable state in this crate, and it is the piece every
// schedulability proof above depends on: if a boost is wrong, the WCET bounds are void and the
// Liu-Layland arithmetic is decoration. Its whole negative coverage today is one line —
// `src/lib.rs::blocking_on_a_free_resource_is_a_noop`, `assert_eq!(pi.block_on(42, 1, 1), None)` —
// which reads the return value and stops. Nothing anywhere calls `release` with a task that does
// not hold the resource.
//
// Both of those are the classic inversion bug in reverse. A `release` that matched on the RESOURCE
// and forgot the HOLDER would let any task drop any other task's lock and its inherited boost, and
// every existing test in this crate would stay green because every existing test releases as the
// rightful holder. So: the refusal AND the whole boost/holder ledger, unchanged.
// ---------------------------------------------------------------------------------------------

/// The three lock holders and the two blocked waiters, with their base priorities.
const ACTORS: [(u32, u64); 5] = [(30, 30), (20, 20), (10, 10), (300, 1), (301, 5)];
const RESOURCES: [u32; 3] = [1, 2, 3];

/// Everything the scheduler reads out of the inheritance table: every actor's effective priority,
/// and who is recorded as holding each resource.
fn pi_view(pi: &PriorityInheritance) -> (Vec<u64>, Vec<Option<u32>>) {
    (
        ACTORS.iter().map(|&(t, base)| pi.effective_priority(t, base)).collect(),
        RESOURCES
            .iter()
            .map(|&r| {
                // Read the holder without disturbing the table under test.
                let mut probe = pi.clone();
                probe.block_on(r, 9_999, u64::MAX)
            })
            .collect(),
    )
}

/// Low holds A and is boosted by a high waiter; Mid holds B and is boosted by a mid waiter; task 10
/// holds C uncontended. Two live boosts and three live holds, so the ledger below can lose things.
fn contended_locks() -> PriorityInheritance {
    let mut pi = PriorityInheritance::new();
    pi.acquire(1, 30, 30);
    pi.acquire(2, 20, 20);
    pi.acquire(3, 10, 10);
    pi.block_on(1, 300, 1); // task 300 (most urgent) blocks on A -> 30 boosted to 1
    pi.block_on(2, 301, 5); // task 301 blocks on B -> 20 boosted to 5
    pi
}

#[test]
fn a_refused_lock_operation_must_not_move_a_single_priority() {
    // THE PREMISE, ASSERTED: there really are live boosts and live holds, so "unchanged" is a
    // measurement. Against an empty table every comparison below is trivially satisfied.
    {
        let pi = contended_locks();
        let (prios, holders) = pi_view(&pi);
        assert_eq!(prios[0], 1, "task 30 is boosted from 30 to 1 by its waiter");
        assert_eq!(prios[1], 5, "task 20 is boosted from 20 to 5");
        assert_eq!(prios[2], 10, "task 10 holds an uncontended lock and is not boosted");
        assert_eq!(holders, vec![Some(30), Some(20), Some(10)], "all three locks are held");
    }

    // THE CANDIDATE SET.
    //   OBJECT     block_on a resource NOBODY holds — 4 unheld ids.
    //   AUTHORITY  release(resource, task) by a task that is not that resource's holder — every
    //              (resource, actor) pair except the 3 rightful ones.
    let unheld: [u32; 4] = [4, 7, 99, u32::MAX];
    let holder_of = [(1u32, 30u32), (2, 20), (3, 10)];
    let mut candidates: Vec<(&str, u32, u32)> = Vec::new();
    for r in unheld {
        candidates.push(("block_on a resource nobody holds", r, 999));
    }
    for &(res, holder) in holder_of.iter() {
        for &(actor, _) in ACTORS.iter().take(3) {
            if actor != holder {
                candidates.push(("release by a task that does not hold it", res, actor));
            }
        }
    }
    assert_eq!(
        candidates.len(),
        unheld.len() + (RESOURCES.len() * 3 - RESOURCES.len()),
        "the denominator, as arithmetic"
    );
    assert_eq!(candidates.len(), 10, "the denominator, as a literal — a silent shrink fails here");

    let mut violations: Vec<String> = Vec::new();
    for (why, resource, task) in candidates.iter().copied() {
        let mut pi = contended_locks();
        let before = pi_view(&pi);
        if why == "block_on a resource nobody holds" {
            // CLAIM 1 — it was refused: no holder is reported for a resource nobody holds.
            if let Some(h) = pi.block_on(resource, task, 0) {
                violations.push(format!("block_on(resource {resource}) named a holder: {h}"));
            }
        } else {
            pi.release(resource, task); // returns nothing: only the ledger can tell
        }
        let after = pi_view(&pi);

        // CLAIM 2 — not one priority moved and not one lock changed hands.
        if after != before {
            violations.push(format!(
                "{why} (resource {resource}, task {task}) MUTATED the ledger: {before:?} -> {after:?}"
            ));
        }
    }
    assert!(
        violations.is_empty(),
        "a refused lock operation must move nothing; {} violation(s): {:#?}",
        violations.len(),
        violations
    );

    // THE CONTROL. Without it, a PriorityInheritance that ignored every call would pass all 10:
    // the RIGHTFUL holder's release must still work, and must still drop that holder to base.
    let mut pi = contended_locks();
    pi.release(1, 30);
    assert_eq!(pi.effective_priority(30, 30), 30, "the rightful release drops the boost to base");
    assert_eq!(pi.effective_priority(20, 20), 5, "and leaves the other holder's boost alone");
    let (_, holders) = pi_view(&pi);
    assert_eq!(holders, vec![None, Some(20), Some(10)], "exactly one lock was released");

    // And the RT admission decision this crate exists for is still a real decision, not a
    // constant: an over-subscribed set is refused where the set above was admitted.
    let over = [RtTask::unbacked(1, 10, 9), RtTask::unbacked(2, 10, 9)];
    assert!(rms_schedulable(&over).is_err(), "180% utilisation is not schedulable");
    assert_eq!(pick(Policy::RateMonotonic, &[]), None, "nothing ready -> nothing picked");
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

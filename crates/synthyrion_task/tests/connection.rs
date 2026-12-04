// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_task` (TCBs + lifecycle) wired to `synthyrion_time` (preemption tick). A task runs
//! until its quantum elapses; `synthyrion_time::preempt_due` is what the scheduler consults to force the
//! Running→Ready transition. Proves the lifecycle state machine is driven by the timer exactly as the
//! preemptive scheduler intends.

use synthyrion_appreg::Admitted;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::Sandboxer;
use synthyrion_task::{TaskState, TaskTable};
use synthyrion_time::preempt_due;

fn cap() -> ResourceCap {
    ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 }
}

#[test]
fn the_preemption_tick_drives_a_task_off_the_cpu() {
    let mut tt = TaskTable::new();
    let id = tt.spawn_admitted(&first_party(), 0x1000, 0x9000, 0);
    assert_eq!(tt.get(id).unwrap().state, TaskState::New);

    assert!(tt.transition(id, TaskState::Ready));
    assert!(tt.transition(id, TaskState::Running));

    // Quantum of 10 ticks beginning at t=0.
    assert!(!preempt_due(0, 5, 10), "mid-quantum: keep running");
    assert!(preempt_due(0, 10, 10), "quantum elapsed: must preempt");

    // The scheduler acts on that by returning the task to Ready.
    assert!(tt.transition(id, TaskState::Ready));
    assert_eq!(tt.get(id).unwrap().state, TaskState::Ready);

    // An illegal transition (Ready->Zombie without running) is refused by the state machine.
    assert!(!tt.transition(id, TaskState::Zombie));
}

// ---------------------------------------------------------------------------------------------
// TIER 2 — NEGATIVE HALF (WD-N5 batch 5). THE CONJUNCTS: **OBJECT** (an id naming no task) and
// **AUTHORITY** (a confined task parked awaiting a sandbox placement, G-B).
//
// `tests/proofs.rs::proof_transition_table_permits_exactly_the_legal_edges` already owns the
// 25-cell edge grid AND asserts `after == from` on every refused cell — the intactness claim, made
// properly. What NOTHING owns is `exit`, whose refusal path writes nothing today but is one line
// away from writing everything: `exit` sets `state` and `exit_code` together, and an
// implementation that recorded the code before consulting `legal()` would still return `false`
// and would still leave `state` alone. Every existing test reads only that `false`.
//
// The unknown-id refusals are in the same shape — `unknown_task_transitions_are_rejected`
// (src/lib.rs) and the one-line coda in the proof both read the return value alone, so nothing
// notices whether a task materialised, a counter moved, or the scheduler's view changed.
// ---------------------------------------------------------------------------------------------

const ALL_STATES: [TaskState; 5] = [
    TaskState::New,
    TaskState::Ready,
    TaskState::Running,
    TaskState::Blocked,
    TaskState::Zombie,
];

/// One task's observable state: (state, exit code, awaiting placement, address space, cr3).
type ObservedTask = (TaskState, Option<i32>, bool, u64, u64);

/// Everything an owner of the table can observe about it.
fn table_view(tt: &TaskTable, ids: &[u64]) -> (usize, Vec<u64>, Vec<Option<ObservedTask>>) {
    (
        tt.len(),
        tt.ready_ids(),
        ids.iter()
            .map(|&id| {
                tt.get(id)
                    .map(|t| (t.state, t.exit_code, tt.awaiting_placement(id), t.address_space, t.regs.cr3))
            })
            .collect(),
    )
}

/// A table holding one task in each of the five lifecycle states, one PARKED confined task, and a
/// zombie that already carries an exit code — so `exit_code` is populated and can be seen to move.
fn populated_table() -> (TaskTable, Vec<u64>, u64) {
    let mut tt = TaskTable::new();
    let first_party = Admitted::from_grant(synthyrion_admit::fixture::first_party());
    let mut ids = Vec::new();
    for target in ALL_STATES {
        let id = tt.spawn_admitted(&first_party, 0x1000, 0x9000, 0x20_0000);
        match target {
            TaskState::New => {}
            TaskState::Ready => {
                tt.transition(id, TaskState::Ready);
            }
            TaskState::Running => {
                tt.transition(id, TaskState::Ready);
                tt.transition(id, TaskState::Running);
            }
            TaskState::Blocked => {
                tt.transition(id, TaskState::Ready);
                tt.transition(id, TaskState::Running);
                tt.transition(id, TaskState::Blocked);
            }
            TaskState::Zombie => {
                tt.transition(id, TaskState::Ready);
                tt.transition(id, TaskState::Running);
                tt.exit(id, 42); // a REAL exit code, so "exit_code unchanged" is not None == None
            }
        }
        ids.push(id);
    }
    // The parked confined task: the G-B case, where NO edge is legal.
    let sandboxed = Admitted::from_grant(synthyrion_admit::fixture::sandboxed());
    let parked = tt.spawn_admitted(&sandboxed, 0xDEAD_0000, 0x9000, 0x30_0000);
    ids.push(parked);
    (tt, ids, parked)
}

#[test]
fn a_refused_lifecycle_call_must_not_have_written_anything() {
    // THE PREMISE, ASSERTED — the fixture is genuinely populated in every field the comparison
    // below relies on. Without the exit code, "the code did not change" is None == None forever.
    {
        let (tt, ids, parked) = populated_table();
        for (i, target) in ALL_STATES.iter().enumerate() {
            assert_eq!(tt.get(ids[i]).expect("live").state, *target, "fixture task {i}");
        }
        assert_eq!(tt.get(ids[4]).expect("the zombie").exit_code, Some(42), "an exit code is recorded");
        assert!(tt.awaiting_placement(parked), "the confined task is parked");
        assert_eq!(tt.len(), 6);
        assert!(!tt.ready_ids().is_empty(), "the scheduler's view is non-empty, so it can shrink");
    }

    // THE CANDIDATE SET.
    //   OBJECT    3 ids naming no task x {5 transition targets, exit, place}      = 21
    //   AUTHORITY the parked task x 5 transition targets (G-B: no edge is legal)  =  5
    //   OBJECT    exit from each of the 4 non-Running states                      =  4
    let unknown_ids: [u64; 3] = [999, u64::MAX, 6];
    let mut candidates: Vec<(&str, u64, Option<TaskState>)> = Vec::new();
    for id in unknown_ids {
        for to in ALL_STATES {
            candidates.push(("transition on an unknown id", id, Some(to)));
        }
        candidates.push(("exit on an unknown id", id, None));
        candidates.push(("place on an unknown id", id, None));
    }
    assert_eq!(candidates.len(), 21, "the unknown-id band");
    let parked_marker = u64::MAX - 1; // resolved to the real parked id inside the loop
    for to in ALL_STATES {
        candidates.push(("transition on a PARKED confined task", parked_marker, Some(to)));
    }
    for st in [TaskState::New, TaskState::Ready, TaskState::Blocked, TaskState::Zombie] {
        candidates.push(("exit from a state that cannot exit", u64::MAX - 2, Some(st)));
    }
    assert_eq!(
        candidates.len(),
        unknown_ids.len() * (ALL_STATES.len() + 2) + ALL_STATES.len() + 4,
        "the denominator, as arithmetic"
    );
    assert_eq!(candidates.len(), 30, "the denominator, as a literal — a silent shrink fails here");

    // A live box, so `place` is called with a genuine unforgeable token and the refusal below is
    // about the OBJECT (which task) rather than about the token being absent.
    let mut sb = Sandboxer::new(DirId(1));
    let session = sb.open_session(&[Permission::Storage], &[Permission::Storage], cap());
    let placement = session.placement().expect("a live box hosts");

    let mut violations: Vec<String> = Vec::new();
    for (why, raw_id, arg) in candidates.iter().copied() {
        let (mut tt, ids, parked) = populated_table();
        let id = match raw_id {
            x if x == parked_marker => parked,
            x if x == u64::MAX - 2 => {
                // the fixture task already sitting in the state named by `arg`
                ids[ALL_STATES.iter().position(|s| Some(*s) == arg).expect("a known state")]
            }
            other => other,
        };
        let before = table_view(&tt, &ids);
        let refused = match (why, arg) {
            ("exit on an unknown id", _) | ("exit from a state that cannot exit", _) => !tt.exit(id, 7),
            ("place on an unknown id", _) => !tt.place(id, &placement),
            (_, Some(to)) => !tt.transition(id, to),
            _ => unreachable!("every candidate carries an operation"),
        };
        let after = table_view(&tt, &ids);

        // CLAIM 1 — it was refused.
        if !refused {
            violations.push(format!("{why} (id {id}, {arg:?}) was ACCEPTED"));
        }
        // CLAIM 2 — nothing observable moved: not the count, not the scheduler's view, not any
        // task's state, exit code, parking flag or address space.
        if after != before {
            violations.push(format!("{why} (id {id}, {arg:?}) MUTATED the table: {before:?} -> {after:?}"));
        }
    }
    assert!(
        violations.is_empty(),
        "a refused lifecycle call must write nothing; {} violation(s): {:#?}",
        violations.len(),
        violations
    );

    // THE CONTROL. Without it a TaskTable that refused everything would pass all 30: the legal
    // edge still runs, the legal exit still records its code, and placement still unparks.
    let (mut tt, ids, parked) = populated_table();
    assert!(tt.transition(ids[1], TaskState::Running), "Ready -> Running is still legal");
    assert!(tt.exit(ids[2], 9), "a Running task still exits");
    assert_eq!(tt.get(ids[2]).expect("live").exit_code, Some(9), "and its code is recorded");
    assert!(tt.place(parked, &placement), "a parked task is still placeable into a live box");
    assert!(tt.transition(parked, TaskState::Ready), "and then it schedules normally");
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

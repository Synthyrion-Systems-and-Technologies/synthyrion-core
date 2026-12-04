// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_sched_rt` running the full admit→pick→run→preempt loop with `synthyrion_task` (TCBs)
//! and `synthyrion_time` (clock). Admits an EDF set, picks by earliest deadline, runs that TCB, and uses the
//! preemption tick to rotate to the next — the hard-real-time scheduling loop composed end to end.

use synthyrion_sched_rt::{edf_schedulable, pick, Policy, Ready, RtTask};
use synthyrion_task::{TaskState, TaskTable};
use synthyrion_time::{preempt_due, MonotonicClock};

#[test]
fn edf_admit_pick_run_preempt_loop() {
    let set = [RtTask::unbacked(1, 100, 30), RtTask::unbacked(2, 80, 20)];
    assert!(edf_schedulable(&set).is_ok(), "admissible under EDF");

    let mut tt = TaskTable::new();
    let map: Vec<(u32, u64)> = set.iter().map(|t| (t.id, tt.spawn_admitted(&first_party(), 0x1000, 0x9000, 0))).collect();
    for &(_, tid) in &map {
        tt.transition(tid, TaskState::Ready);
    }
    let run = |tt: &mut TaskTable, rt_id: u32| {
        let tid = map.iter().find(|(r, _)| *r == rt_id).unwrap().1;
        tt.transition(tid, TaskState::Running);
        tid
    };

    let mut clock = MonotonicClock::new();

    // Round 1: task 2 has the earliest deadline (70) vs task 1 (90).
    let ready = [
        Ready { id: 1, period: 100, absolute_deadline: 90, inherited_from: None },
        Ready { id: 2, period: 80, absolute_deadline: 70, inherited_from: None },
    ];
    let first = pick(Policy::Edf, &ready).unwrap();
    assert_eq!(first, 2, "earliest deadline runs first");
    let tid = run(&mut tt, first);

    // Run to quantum, preempt.
    let start = clock.now().0;
    clock.advance(20);
    assert!(preempt_due(start, clock.now().0, 20));
    tt.transition(tid, TaskState::Ready);

    // Round 2: with task 2 done, task 1 runs.
    let ready2 = [Ready { id: 1, period: 100, absolute_deadline: 90, inherited_from: None }];
    let second = pick(Policy::Edf, &ready2).unwrap();
    assert_eq!(second, 1);
    let tid2 = run(&mut tt, second);
    assert_eq!(tt.get(tid2).unwrap().state, TaskState::Running);
}

// ══════════════════════════════════════════════════════════════════════════════════════════════════
// TIER 3 — THE NEGATIVE HALF (PART XXX, batch 4). THE CONJUNCTS: **OBJECT** (which resource) and
// **AUTHORITY** (who actually holds it) — the same two the tier-2 half names, aimed at the part of
// the ledger that half cannot see. No crypto conjunct exists in this crate (WD-18.2).
//
// WHAT THE PRE-EXISTING FIXTURE COULD NOT CONSTRUCT — and it is an EXTENT, not an absence.
// `tests/connection.rs:83` (`a_refused_lock_operation_must_not_move_a_single_priority`) is a real,
// well-built negative: 10 candidates, premise asserted, control asserted. Its oracle is `pi_view`
// at `tests/connection.rs:56`, which reads
//
//     ACTORS   = [(30,30), (20,20), (10,10), (300,1), (301,5)]      -- five task ids
//     RESOURCES = [1, 2, 3]                                          -- three resource ids
//
// and its refusals are `block_on` against `unheld = [4, 7, 99, u32::MAX]` by task `999`. **The
// resources it attacks are not in the set it inspects, and the task it attacks with is not in the
// set it inspects.** So the one thing a refused `block_on` could plausibly leave behind — an entry
// naming the resource nobody holds, or the waiter who was turned away — is precisely what the view
// does not look at. MEASURED, not assumed: a `block_on` that records the REFUSED WAITER as the
// holder of the resource it could not find was planted first and returned the same `None`; all 21
// tests of this crate stayed green, connection and proofs included, and so did all 29 suites of the
// six dependent crates (`synthyrion_exact`, `synthyrion_sync`, `synthyrion_time`, `synthyrion_wcet`, `governor`,
// `governor_solver`). A ghost holder is unbounded priority inversion wearing the fix's uniform: the
// next task to block on that resource boosts a task that is not running and never was, and every
// WCET bound above it becomes decoration — which is the exact failure `PriorityInheritance` exists
// to prevent, and the one Mars Pathfinder is remembered for.
//
// WHY TIER 3. A priority ledger is not the thing that matters; WHICH TASK RUNS is. So this composes
// the full loop the positive half runs — `synthyrion_task` TCBs, `synthyrion_time`'s clock and preemption tick,
// and `pick` — and the claim is DIFFERENTIAL (WD-18.1): the whole recorded run of a scheduler that
// was subjected to every refusal must be identical, step for step, to the run of a twin that was
// never asked to refuse anything. Identical means the same task picked, the same TCB state
// transitions, and the same effective priority for every actor over EVERY resource the refusals
// named — the extent `pi_view` stops short of.
// ══════════════════════════════════════════════════════════════════════════════════════════════════

use synthyrion_sched_rt::PriorityInheritance;

/// Every task id that appears anywhere in this test — the three real lock holders, the two waiters,
/// AND the intruder ids the refusals are made with. The tier-2 view omits the last group, which is
/// why a refusal that records the turned-away waiter is invisible to it.
const ALL_TASKS: [(u32, u64); 8] =
    [(30, 30), (20, 20), (10, 10), (300, 1), (301, 5), (999, 7), (998, 2), (997, 40)];

/// Every resource id that appears anywhere in this test — the three that are really held AND the
/// four the refusals name. Reading only the first three is the extent gap this test closes.
const ALL_RESOURCES: [u32; 7] = [1, 2, 3, 4, 7, 99, u32::MAX];

/// The lock ledger as the scheduler would consult it: every task's effective priority, and — over
/// EVERY resource, not just the held ones — who is recorded as its holder. The holder is read on a
/// clone so the table under test is never disturbed by being observed.
fn ledger(pi: &PriorityInheritance) -> (Vec<u64>, Vec<Option<u32>>) {
    (
        ALL_TASKS.iter().map(|&(t, base)| pi.effective_priority(t, base)).collect(),
        ALL_RESOURCES
            .iter()
            .map(|&r| {
                let mut probe = pi.clone();
                probe.block_on(r, 9_997, u64::MAX)
            })
            .collect(),
    )
}

/// Low holds resource 1 and is boosted by the most urgent waiter; Mid holds 2 and is boosted by a
/// mid waiter; task 10 holds 3 uncontended. Three live holds and two live boosts, so the ledger
/// below has something to lose.
fn contended() -> PriorityInheritance {
    let mut pi = PriorityInheritance::new();
    pi.acquire(1, 30, 30);
    pi.acquire(2, 20, 20);
    pi.acquire(3, 10, 10);
    pi.block_on(1, 300, 1);
    pi.block_on(2, 301, 5);
    pi
}

/// One recorded step of the composed loop: the clock, who `pick` chose, that task's TCB state, and
/// the whole lock ledger at that instant.
type Beat = (u64, Option<u32>, Option<TaskState>, (Vec<u64>, Vec<Option<u32>>));

/// Run the admit -> pick -> run -> preempt loop for four quanta, optionally injecting one refused
/// lock operation before each pick, and record every beat. The two runs differ ONLY in `refusals`.
// M-3, 2026-08-17 — THIS RETENTION WAS RETIRED, AND THE REASON IT GAVE IS WHY.
//
// It previously read: *"the gated `spawn_admitted` would mean an `synthyrion_appreg::Admitted` and a new
// dependency for a scheduling fixture"*. Half of that was a real cost and half was a claim that did
// not survive inspection:
//
//   * THE DEPENDENCY COST WAS REAL — and has been removed rather than argued around. `synthyrion_task` now
//     re-exports `Admitted` beside the function that demands it, so naming the token costs nothing.
//     A gate that is harder to reach than the primitive it supersedes loses on ergonomics, and this
//     call site is the evidence that it was losing.
//   * THE OTHER HALF DID NOT HOLD. It claimed these are "kernel-internal RT tasks whose entry point
//     is SYNTHYRION's own boot-measured code". They are not: the entry is the literal `0x1000`, chosen by
//     this fixture. Nothing measured it. That retention case exists for the idle task and per-CPU
//     workers, and stretching it to cover a test fixture is how a gate becomes opt-in again.
//
// The differential claim below is untouched: an unconfined admission never parks, so `clean` and
// `dirty` are produced exactly as before — the gate is now consulted on both.
fn composed_run(refusals: &[(&str, u32, u32)]) -> Vec<Beat> {
    let set = [RtTask::unbacked(1, 100, 30), RtTask::unbacked(2, 80, 20), RtTask::unbacked(3, 200, 10)];
    assert!(edf_schedulable(&set).is_ok(), "the fixture's own task set must be admissible");

    let mut tt = TaskTable::new();
    let map: Vec<(u32, u64)> =
        set.iter().map(|t| (t.id, tt.spawn_admitted(&first_party(), 0x1000, 0x9000, 0))).collect();
    for &(_, tid) in &map {
        tt.transition(tid, TaskState::Ready);
    }
    let mut clock = MonotonicClock::new();
    let mut pi = contended();
    let mut beats = Vec::new();

    for round in 0..4u64 {
        // The refusal for this round, if any — delivered into the live ledger the scheduler reads.
        if let Some(&(kind, resource, task)) = refusals.get(round as usize % refusals.len().max(1)) {
            if kind == "block_on a resource nobody holds" {
                pi.block_on(resource, task, 0);
            } else {
                pi.release(resource, task);
            }
        }

        // The ready set, with each task's inherited priority folded in exactly as the scheduler
        // would: a boosted holder's deadline is pulled in by the difference its boost bought it.
        let ready: Vec<Ready> = set
            .iter()
            .map(|t| {
                let base = t.wcet;
                let eff = pi.effective_priority(t.id * 10, base);
                Ready {
                    id: t.id,
                    period: t.period,
                    absolute_deadline: t.period + eff.saturating_sub(base) + round,
                    inherited_from: if eff < base { Some(t.id * 10) } else { None },
                }
            })
            .collect();
        let chosen = pick(Policy::Edf, &ready);
        let state = chosen.and_then(|id| {
            let tid = map.iter().find(|(r, _)| *r == id)?.1;
            tt.transition(tid, TaskState::Running);
            let st = tt.get(tid).map(|t| t.state);
            tt.transition(tid, TaskState::Ready);
            st
        });
        let start = clock.now().0;
        clock.advance(20);
        assert!(preempt_due(start, clock.now().0, 20), "the quantum really does expire");
        beats.push((clock.now().0, chosen, state, ledger(&pi)));
    }
    beats
}

#[test]
fn a_refused_lock_operation_must_not_change_which_task_runs() {
    // ── THE PREMISE, ASSERTED. Boosts and holds must be LIVE at the moment the claim fires, over
    // the full extent, or "unchanged" compares nothing with nothing.
    {
        let pi = contended();
        let (prios, holders) = ledger(&pi);
        assert_eq!(prios[0], 1, "task 30 is boosted from 30 to 1 by its waiter");
        assert_eq!(prios[1], 5, "task 20 is boosted from 20 to 5");
        assert_eq!(prios[2], 10, "task 10 holds an uncontended lock and is not boosted");
        assert_eq!(
            holders,
            vec![Some(30), Some(20), Some(10), None, None, None, None],
            "three resources are held and FOUR MORE ARE NOT — the extent tier 2 stops short of"
        );
        assert_eq!(ALL_RESOURCES.len(), 7, "seven resources are inspected, not three");
        assert_eq!(ALL_TASKS.len(), 8, "eight task ids are inspected, not five");
        assert_eq!(composed_run(&[]).len(), 4, "the loop really runs four beats");
        assert!(
            composed_run(&[]).iter().any(|b| b.2 == Some(TaskState::Running)),
            "and a TCB really does reach Running — otherwise the state column is vacuous"
        );
    }

    // ── THE CANDIDATE SET.
    //   OBJECT     `block_on` a resource NOBODY holds — four unheld ids, each with an intruder
    //              waiter whose id the tier-2 view does not inspect either.
    //   AUTHORITY  `release(resource, task)` by a task that is not that resource's holder — every
    //              (held resource, actor) pair except the three rightful ones.
    let unheld: [u32; 4] = [4, 7, 99, u32::MAX];
    let intruders: [u32; 3] = [999, 998, 997];
    let holder_of: [(u32, u32); 3] = [(1, 30), (2, 20), (3, 10)];
    let actors: [u32; 3] = [30, 20, 10];
    let mut candidates: Vec<(&str, u32, u32)> = Vec::new();
    for r in unheld {
        for w in intruders {
            candidates.push(("block_on a resource nobody holds", r, w));
        }
    }
    for &(res, holder) in holder_of.iter() {
        for actor in actors {
            if actor != holder {
                candidates.push(("release by a task that does not hold it", res, actor));
            }
        }
    }
    assert_eq!(
        candidates.len(),
        unheld.len() * intruders.len() + holder_of.len() * (actors.len() - 1),
        "the denominator, as arithmetic"
    );
    assert_eq!(candidates.len(), 18, "the denominator, as a literal — a silent shrink fails here");

    // The reference: the identical composed run, never asked to refuse anything.
    let clean = composed_run(&[]);

    let mut violations: Vec<String> = Vec::new();
    for (kind, resource, task) in candidates.iter().copied() {
        // CLAIM 1 — it was refused. `block_on` must name no holder for a resource nobody holds;
        // `release` returns nothing, so only the ledger can speak for it.
        if kind == "block_on a resource nobody holds" {
            let mut pi = contended();
            if let Some(h) = pi.block_on(resource, task, 0) {
                violations.push(format!("block_on(resource {resource}) named a holder: {h}"));
            }
        }

        // CLAIM 2 — the refusal changed NOTHING about the run: not the task picked, not a TCB
        // state, not one effective priority, and not one resource's holder — over the full extent.
        let dirty = composed_run(&[(kind, resource, task)]);
        if dirty != clean {
            violations.push(format!(
                "{kind} (resource {resource}, task {task}) CHANGED THE COMPOSED RUN"
            ));
        }
        // CLAIM 2b — and specifically, the turned-away caller did not become a holder of anything.
        let mut pi = contended();
        if kind == "block_on a resource nobody holds" {
            pi.block_on(resource, task, 0);
        } else {
            pi.release(resource, task);
        }
        let (_, holders) = ledger(&pi);
        if holders.iter().any(|h| *h == Some(task) && !actors.contains(&task)) {
            violations.push(format!(
                "{kind} (resource {resource}): the refused caller {task} became a resource HOLDER"
            ));
        }
    }
    assert!(
        violations.is_empty(),
        "a refused lock operation must not change which task runs; {} violation(s): {:#?}",
        violations.len(),
        violations
    );

    // ── THE CONTROL. Without it, a scheduler that picked nothing and a ledger that ignored every
    // call would satisfy every claim above. The same composed path, differing only in the
    // conjuncts: the RIGHTFUL holder's release really does drop its boost and release exactly one
    // lock; a real waiter really does boost a real holder; and the admission decision this whole
    // subsystem rests on is still a decision rather than a constant.
    let mut pi = contended();
    pi.release(1, 30);
    assert_eq!(pi.effective_priority(30, 30), 30, "the rightful release drops the boost to base");
    assert_eq!(pi.effective_priority(20, 20), 5, "and leaves the other holder's boost alone");
    let (_, holders) = ledger(&pi);
    assert_eq!(
        holders,
        vec![None, Some(20), Some(10), None, None, None, None],
        "exactly one lock changed hands"
    );
    let mut fresh = PriorityInheritance::new();
    fresh.acquire(4, 997, 40);
    assert_eq!(fresh.block_on(4, 300, 1), Some(997), "a real waiter finds the real holder");
    assert_eq!(fresh.effective_priority(997, 40), 1, "and boosts it — the refusal is scoped, not blanket");
    assert!(
        edf_schedulable(&[RtTask::unbacked(1, 10, 9), RtTask::unbacked(2, 10, 9)]).is_err(),
        "180% utilisation is still refused — admission is a decision, not a constant"
    );
    assert_eq!(pick(Policy::Edf, &[]), None, "nothing ready -> nothing picked");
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

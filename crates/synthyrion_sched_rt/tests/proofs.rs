// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party bounded/exhaustive PROOFS of `synthyrion_sched_rt` via `synthyrion_verify`. Real-time admission
//! and scheduling are the timing guarantees the whole OS rests on; the decisions are exact integer math:
//!
//!   P1 EDF EXACT CONDITION — over a task-pair grid, edf_schedulable is Ok IFF the set is valid AND total
//!      utilisation ≤ 100% (EDF's optimality condition).
//!   P2 LIU-LAYLAND BOUND — over n, the RMS bound stays within [693, 1000] permille and is non-increasing.
//!   P3 RMS ⊆ EDF — rms_schedulable is Ok iff valid AND util ≤ the bound; and anything RMS admits, EDF admits.
//!   P4 PICK — EDF picks the earliest absolute deadline, RMS the shortest period, ties broken on id — verified
//!      against the independent minimum property.

use synthyrion_sched_rt::{
    admit_for_execution, edf_schedulable, liu_layland_bound_permille, pick, rms_schedulable,
    total_utilisation_permille, Policy, Ready, RtTask,
};
use synthyrion_verify::for_all_in;

// A task-pair grid: periods {2,3,4,5}, wcets {1,2,3} for two tasks -> 4*4*3*3 = 144 cases.
const PERIODS: [u64; 4] = [2, 3, 4, 5];
const WCETS: [u64; 3] = [1, 2, 3];

fn pair(i: u64) -> ([RtTask; 2], bool, u64) {
    let p1 = PERIODS[(i % 4) as usize];
    let p2 = PERIODS[(i / 4 % 4) as usize];
    let w1 = WCETS[(i / 16 % 3) as usize];
    let w2 = WCETS[(i / 48 % 3) as usize];
    let tasks = [RtTask::unbacked(1, p1, w1), RtTask::unbacked(2, p2, w2)];
    // Default deadline == period, so a task is valid iff its wcet fits its period.
    let valid = w1 <= p1 && w2 <= p2;
    let util = w1 * 1000 / p1 + w2 * 1000 / p2; // per-task permille then summed, matching the impl
    (tasks, valid, util)
}

#[test]
fn proof_edf_admits_iff_valid_and_utilisation_within_100_percent() {
    let v = for_all_in(0, 144 - 1, |i| {
        let (tasks, valid, util) = pair(i);
        // Cross-check our reference utilisation against the crate's own computation for valid sets.
        if valid && total_utilisation_permille(&tasks) != util {
            return false;
        }
        let ok = edf_schedulable(&tasks).is_ok();
        if valid {
            ok == (util <= 1000)
        } else {
            !ok // an invalid task set is always refused
        }
    });
    assert!(v.is_proven_nonvacuous(), "EDF condition wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 144);
}

#[test]
fn proof_liu_layland_bound_is_bounded_and_monotone() {
    let v = for_all_in(0, 20, |n| {
        let b = liu_layland_bound_permille(n as usize);
        let next = liu_layland_bound_permille(n as usize + 1);
        (693..=1000).contains(&b) && b >= next // within range and non-increasing
    });
    assert!(v.is_proven_nonvacuous(), "Liu-Layland bound wrong at n={:?}", v.counterexample());
    assert_eq!(v.cases(), 21);
}

#[test]
fn proof_rms_is_a_sound_subset_of_edf() {
    let v = for_all_in(0, 144 - 1, |i| {
        let (tasks, valid, util) = pair(i);
        let rms_ok = rms_schedulable(&tasks).is_ok();
        let edf_ok = edf_schedulable(&tasks).is_ok();
        // RMS admits iff valid AND util within the 2-task Liu-Layland bound...
        let bound = liu_layland_bound_permille(2);
        let rms_expected = valid && util <= bound;
        // ...and anything RMS admits, EDF admits (RMS is a sound but pessimistic subset).
        rms_ok == rms_expected && (!rms_ok || edf_ok)
    });
    assert!(v.is_proven_nonvacuous(), "RMS/EDF relation wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 144);
}

fn ready3(d: [u64; 3], p: [u64; 3]) -> [Ready; 3] {
    [
        Ready { id: 1, period: p[0], absolute_deadline: d[0], inherited_from: None },
        Ready { id: 2, period: p[1], absolute_deadline: d[1], inherited_from: None },
        Ready { id: 3, period: p[2], absolute_deadline: d[2], inherited_from: None },
    ]
}

#[test]
fn proof_pick_selects_the_true_minimum() {
    // Vary the three absolute deadlines (for EDF) and periods (for RMS) over {10,20,30} — 3^3 = 27 each,
    // combined via two independent digit reads. Verify the picked task is genuinely the minimum by its key.
    let vals = [10u64, 20, 30];
    let v = for_all_in(0, 27 * 27 - 1, |i| {
        let di = i % 27;
        let pi = i / 27;
        let d = [vals[(di % 3) as usize], vals[(di / 3 % 3) as usize], vals[(di / 9 % 3) as usize]];
        let p = [vals[(pi % 3) as usize], vals[(pi / 3 % 3) as usize], vals[(pi / 9 % 3) as usize]];
        let ready = ready3(d, p);

        // EDF: the chosen id must have the minimum (absolute_deadline, id) over all ready tasks.
        let edf = pick(Policy::Edf, &ready).unwrap();
        let ce = ready.iter().find(|r| r.id == edf).unwrap();
        let edf_min = ready.iter().all(|r| (ce.absolute_deadline, ce.id) <= (r.absolute_deadline, r.id));

        // RMS: the chosen id must have the minimum (period, id).
        let rms = pick(Policy::RateMonotonic, &ready).unwrap();
        let cr = ready.iter().find(|r| r.id == rms).unwrap();
        let rms_min = ready.iter().all(|r| (cr.period, cr.id) <= (r.period, r.id));

        edf_min && rms_min
    });
    assert!(v.is_proven_nonvacuous(), "pick did not select the minimum at {:?}", v.counterexample());
    assert_eq!(v.cases(), 27 * 27);

    // An empty ready set picks nothing.
    assert_eq!(pick(Policy::Edf, &[]), None);
}

// ── P5 ───────────────────────────────────────────────────────────────────────────────────────────

/// **A WCET WITH NO BASIS NEVER REACHES A RUNNING SYSTEM**, over the same 144-case grid.
///
/// The distinction being proved is between two functions that look almost identical and are not.
/// `rms_schedulable` and `edf_schedulable` answer a question *about numbers* — given these WCETs,
/// does the set fit — and that question is worth asking about hypothetical numbers, which is why
/// every proof above feeds them exactly that. `admit_for_execution` answers *may this run*, and the
/// honest answer is no whenever a WCET bounds nothing.
///
/// Two things are asserted, and the second is the one that could have been vacuous. First, that an
/// unbacked set is refused for every case in the grid, including the ones that are comfortably
/// schedulable — a refusal that only fired on sets already failing the policy test would be
/// indistinguishable from no check at all. Second, that a *backed* set is admitted exactly when the
/// underlying policy admits it, so the new gate adds a condition and does not quietly become one.
#[test]
fn proof_an_unbacked_wcet_is_refused_for_execution_but_not_for_algebra() {
    use synthyrion_sched_rt::{admit_for_execution, Unschedulable, WcetBasis};

    use core::cell::Cell;
    let refused_though_schedulable = Cell::new(0usize);
    let v = for_all_in(0, 144 - 1, |i| {
        let (hypothetical, _, _) = pair(i);
        // The same numbers, now claiming to bound a real function.
        let backed: [RtTask; 2] = [
            RtTask::bounding(1, hypothetical[0].period, hypothetical[0].wcet, "check_completion", "mir-statement"),
            RtTask::bounding(2, hypothetical[1].period, hypothetical[1].wcet, "check_completion", "mir-statement"),
        ];
        for policy in [Policy::RateMonotonic, Policy::Edf] {
            let algebra = match policy {
                Policy::RateMonotonic => rms_schedulable(&hypothetical),
                Policy::Edf => edf_schedulable(&hypothetical),
            };
            // 1. Unbacked is ALWAYS refused, and always for the basis rather than for the sizing.
            if admit_for_execution(&hypothetical, policy)
                != Err(Unschedulable::UnbackedWcet { id: 1 })
            {
                return false;
            }
            if algebra.is_ok() {
                refused_though_schedulable.set(refused_though_schedulable.get() + 1);
            }
            // 2. Backed is admitted exactly when the policy admits it — no more, no less.
            if admit_for_execution(&backed, policy) != algebra {
                return false;
            }
        }
        true
    });
    assert!(v.is_proven_nonvacuous(), "basis gate wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 144);
    // The refusal must have fired on sets that WOULD have been admitted, or it proves nothing about
    // the gate and everything about the policy test underneath it.
    assert!(
        refused_though_schedulable.get() > 0,
        "every unbacked set was already unschedulable — the basis gate was never the reason"
    );

    // And the basis is inspectable, so a report can say WHICH function a number claims to bound
    // rather than only that it claims to bound one.
    // 14 is `check_completion`'s analysed bound in mir-statements, not a round number near it — the
    // same rule `kernel::config` states. It was 9 until `synthyrion_vmir` stopped severing CFGs at their
    // first `assert` (9aa95975); the function itself has never been edited.
    let t = RtTask::bounding(1, 100, 14, "check_completion", "mir-statement");
    assert_eq!(t.basis.function(), Some("check_completion"));
    assert_eq!(t.basis.unit(), Some("mir-statement"));
    assert!(t.basis.is_backed());
    let u = RtTask::unbacked(1, 100, 9);
    assert_eq!(u.basis, WcetBasis::Unbacked);
    assert_eq!(u.basis.function(), None);
    assert!(!u.basis.is_backed());
}

/// The basis is checked BEFORE the policy, and the ordering is the diagnostic — the same argument
/// `validate`'s two passes make. A set that is both unbacked and oversubscribed must report the
/// unbacked WCET: resizing a workload cannot fix a number with no provenance, and reporting
/// `OverUtilised` would send the reader to do exactly that.
#[test]
fn proof_the_basis_is_reported_ahead_of_the_sizing() {
    use synthyrion_sched_rt::Unschedulable;
    let both_wrong = [RtTask::unbacked(1, 100, 90), RtTask::unbacked(2, 100, 90)];
    assert_eq!(edf_schedulable(&both_wrong), Err(Unschedulable::OverUtilised { permille: 1800 }));
    assert_eq!(
        admit_for_execution(&both_wrong, Policy::Edf),
        Err(Unschedulable::UnbackedWcet { id: 1 }),
        "the missing provenance outranks the sizing"
    );
    // A malformed AND unbacked task still reports the basis first, for the same reason.
    let malformed = [RtTask::unbacked(7, 0, 1)];
    assert_eq!(
        admit_for_execution(&malformed, Policy::Edf),
        Err(Unschedulable::UnbackedWcet { id: 7 })
    );
}

// ── P12 — the constructors on the admission path carry a BACKED bound ────────────────────────────

/// The four `RtTask` constructors are the only code that runs between "a task exists" and "the
/// scheduler has been handed it", and until now not one of them could carry a verified WCET.
///
/// Not because they are unbounded — every one of them is a single straight-line basic block — but
/// because `admits_named` matched rustc's MIR name verbatim, and rustc names a method
/// `<impl at <drive>:\...\synthyrion_sched_rt\src\lib.rs:123:1: 123:12>::bounding`: an absolute path plus a line
/// and column that move whenever anyone edits above them. No declaration can be written against
/// that. The consequence was that the tree's only backable functions were the two bounded FREE
/// functions in this crate, and all 7 "backed" declarations were seven uses of those two.
///
/// The bounds below are **hand-derived from the MIR dump**, not copied out of the analyser, because
/// the analyser is the thing being checked. Under its stated cost model — one unit per statement,
/// plus one for the block's terminator — each of these is one block with two statements and a
/// `return`:
///
/// ```text
/// bb0: { _6 = WcetBasis::Analysed {...};  _0 = RtTask {...};  return; }   2 + 1 = 3
/// bb0: { (_1.3: u64) = copy _2;           _0 = copy _1;       return; }   2 + 1 = 3
/// bb0: { (_1.4: bool) = const true;       _0 = copy _1;       return; }   2 + 1 = 3
/// bb0: { _4 = WcetBasis::Unbacked;        _0 = RtTask {...};  return; }   2 + 1 = 3
/// ```
///
/// The `wcet` gate resolves each declaration against the real analysis and refuses if it does not
/// hold, so these four are evidence in both directions: they fail if the analyser drifts, and they
/// fail if someone adds a branch to a constructor that is meant to be straight-line.
#[test]
fn proof_the_admission_path_constructors_are_bounded_and_declared() {
    let declared = [
        RtTask::bounding(1, 100, 3, "bounding", "mir-statement"),
        RtTask::bounding(2, 100, 3, "with_deadline", "mir-statement"),
        RtTask::bounding(3, 100, 3, "critical", "mir-statement"),
        RtTask::bounding(4, 100, 3, "unbacked", "mir-statement"),
    ];
    // Each declaration is backed — it names a function and a unit rather than asserting nothing.
    for t in &declared {
        assert!(t.basis.is_backed(), "a constructor bound must not be an unbacked assertion");
        assert_eq!(t.basis.unit(), Some("mir-statement"));
        assert_eq!(t.wcet, 3, "hand-derived from the MIR: two statements plus a terminator");
    }
    assert_eq!(
        declared.iter().filter_map(|t| t.basis.function()).collect::<Vec<_>>(),
        ["bounding", "with_deadline", "critical", "unbacked"],
        "each names the function it bounds, so the gate can resolve it against real MIR"
    );
    // And the set they form is admissible, so the declarations sit on a path that actually runs.
    assert!(admit_for_execution(&declared, Policy::Edf).is_ok());
    assert!(admit_for_execution(&declared, Policy::RateMonotonic).is_ok());
}

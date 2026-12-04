// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SMP in the model, unit 2 (scheduling): the per-core scheduling layer (`Dispatch` / `Yield` / `Block` / `Wake` over the real stride dispatcher, `set_blocked` as the claim of a task that runs
//! on a core) under the big lock, every interleaving, the REAL `Kernel` replayed for every state -- run from this crate so an edit to the dispatcher stales the row. The plants are convicted too.
#![forbid(unsafe_code)]

mod kmath_admit;
use synthyrion_appreg::KernelAdmit;
use kmath_admit::first_party;

use synthyrion_kmath::smpsched::{prove_smp_sched, prove_smp_sched_domain, Discipline, SchedOutcome};

/// The capability-minting key of the kernels the proof builds: a test's literal, passed in (the proof crate holds none).
const SECRET: [u8; 64] = *b"synt.kmath.smp.sched.secret.0001synt.kmath.smp.sched.secret.0001";
use microkernel::Kernel;

fn spawn(k: &mut Kernel, weight: u64) -> u64 {
    k.spawn_weighted_admitted(first_party(), weight)
}

fn violation(d: Discipline, mutual_exclusion: bool) -> (&'static str, String, Vec<String>) {
    match prove_smp_sched(SECRET, spawn, d, mutual_exclusion) {
        SchedOutcome::Violation { invariant, detail, trace, .. } => (invariant, detail, trace),
        SchedOutcome::Holds { cases, states, .. } => panic!("PLANT {d:?} was NOT convicted over {cases} cases / {states} states: the check cannot fail"),
    }
}

/// **Row (SMP scheduling)** -- with the lock discipline S1..S5 hold in every micro-step of every interleaving of the stated domain (2 cores, scripts of 1..=2 operations over the 6-operation
/// menu; 3 cores, 1 operation each; three tasks of weights 1, 2, 4), with the REAL dispatcher; and they hold WITHOUT the mutual-exclusion check too.
#[test]
fn the_big_lock_gives_every_core_its_own_task_and_loses_no_dispatch() {
    for mutual_exclusion in [true, false] {
        match prove_smp_sched(SECRET, spawn, Discipline::Correct, mutual_exclusion) {
            SchedOutcome::Holds { cases, states, replays } => {
                eprintln!("SMP scheduling: {cases} script combinations, {states} states, {replays} distinct operation lists replayed on the real kernel");
                assert_eq!(cases, 42 * 42 + 6 * 6 * 6, "the stated domain");
                assert!(states > 10_000 && replays > 500, "states {states}, replays {replays}");
            }
            SchedOutcome::Violation { invariant, detail, trace, .. } => panic!("{invariant}: {detail}\n{}", trace.join("\n")),
        }
    }
}

#[test]
fn without_the_lock_a_dispatch_is_lost() {
    let (inv, detail, trace) = violation(Discipline::NoLock, true);
    eprintln!("NoLock: {inv}: {detail}\n  {}", trace.join("\n  "));
    assert!(inv.starts_with("S0"), "{inv}");
    // the conviction does not rest on the check that mirrors the plant
    let (inv, detail, trace) = violation(Discipline::NoLock, false);
    eprintln!("NoLock, data invariants only: {inv}: {detail}\n  {}", trace.join("\n  "));
    assert!(inv.starts_with("S3") || inv.starts_with("S1") || inv.starts_with("S4") || inv.starts_with("S5"), "{inv}");
}

#[test]
fn releasing_before_the_commit_loses_a_dispatch() {
    assert!(violation(Discipline::EarlyRelease, true).0.starts_with("S0"));
    let (inv, _, _) = violation(Discipline::EarlyRelease, false);
    assert!(inv.starts_with("S3") || inv.starts_with("S1") || inv.starts_with("S4") || inv.starts_with("S5"), "{inv}");
}

#[test]
fn an_acquire_that_ignores_the_lock_is_convicted() {
    assert!(violation(Discipline::DoubleAcquire, true).0.starts_with("S0"));
    let (inv, _, _) = violation(Discipline::DoubleAcquire, false);
    assert!(inv.starts_with("S3") || inv.starts_with("S1") || inv.starts_with("S4") || inv.starts_with("S5"), "{inv}");
}

/// The wider domain: 3 cores with scripts of TWO operations each (74,088 combinations plus the 1,764 two-core ones). Far slower than the rest (it ran past ten minutes when first tried),
/// so it is `#[ignore]`d and run on its own; it is CLAIMED only in a commit that records that this run finished.
#[test]
#[ignore = "long: 3 cores x 2 operations (run with --ignored; claim only if it finishes)"]
fn three_cores_with_two_operations_each_keep_every_invariant() {
    match prove_smp_sched_domain(SECRET, spawn, Discipline::Correct, true, 2) {
        SchedOutcome::Holds { cases, states, replays } => eprintln!("SMP scheduling WIDE: {cases} script combinations, {states} states, {replays} distinct operation lists replayed on the real kernel"),
        SchedOutcome::Violation { invariant, detail, trace, .. } => panic!("{invariant}: {detail}
{}", trace.join("
")),
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Row (SMP in the model): the big-lock kernel on several cores. The correct discipline holds every invariant in every interleaving of the stated domain; each planted discipline
//! is convicted, and the lock-breaking ones are ALSO convicted by the data invariants alone (the mutual-exclusion check switched off).
use super::*;

const ALL: Checks = Checks { mutual_exclusion: true };
const DATA_ONLY: Checks = Checks { mutual_exclusion: false };

fn violation(d: Discipline, ck: Checks) -> (&'static str, String, Vec<String>) {
    match prove_smp(d, ck) {
        SmpOutcome::Violation { invariant, detail, trace, .. } => (invariant, detail, trace),
        SmpOutcome::Holds { cases, states, .. } => panic!("PLANT {d:?} was NOT convicted over {cases} cases / {states} states: the model cannot fail on this property"),
    }
}

/// With the lock discipline every interleaving of 2 cores (scripts of 1..=2 operations) and 3 cores (1 operation each) keeps I1..I4; and the data invariants hold WITHOUT the
/// mutual-exclusion check too (the lock is what makes them true, not the check).
#[test]
fn the_big_lock_keeps_every_invariant_in_every_interleaving() {
    for ck in [ALL, DATA_ONLY] {
        match prove_smp(Discipline::Correct, ck) {
            SmpOutcome::Holds { cases, states, terminals } => {
                eprintln!("SMP model: {cases} script combinations, {states} states, {} distinct serial orders", terminals.len());
                assert_eq!(cases, 155 * 155 + 125, "the stated domain: 155x155 two-core combinations (scripts of 1..=3 operations over 5) and 5x5x5 three-core ones");
                assert!(states > 200_000 && terminals.len() > 5_000, "states {states}, terminals {}", terminals.len());
            }
            SmpOutcome::Violation { invariant, detail, trace, .. } => panic!("{invariant}: {detail}\n{}", trace.join("\n")),
        }
    }
}

#[test]
fn without_the_lock_two_cores_are_inside_the_kernel_at_once() {
    let (inv, detail, trace) = violation(Discipline::NoLock, ALL);
    eprintln!("NoLock: {inv}: {detail}\n  {}", trace.join("\n  "));
    assert!(inv.starts_with("I1"), "{inv}");
}

/// The conviction does not rest on the check that mirrors the plant: with I1 off, the lost update itself (I2) or the vanished message (I3) is found.
#[test]
fn without_the_lock_an_update_is_lost_or_a_message_vanishes() {
    let (inv, detail, trace) = violation(Discipline::NoLock, DATA_ONLY);
    eprintln!("NoLock, data invariants only: {inv}: {detail}\n  {}", trace.join("\n  "));
    assert!(inv.starts_with("I2") || inv.starts_with("I3"), "{inv}");
    assert!(trace.len() >= 4, "a lost update needs two overlapping entries: {trace:?}");
}

#[test]
fn releasing_the_lock_before_the_commit_is_convicted() {
    assert!(violation(Discipline::EarlyRelease, ALL).0.starts_with("I1"));
    let (inv, detail, trace) = violation(Discipline::EarlyRelease, DATA_ONLY);
    eprintln!("EarlyRelease, data invariants only: {inv}: {detail}\n  {}", trace.join("\n  "));
    assert!(inv.starts_with("I2") || inv.starts_with("I3"), "{inv}");
}

#[test]
fn an_acquire_that_does_not_check_the_lock_is_convicted() {
    assert!(violation(Discipline::DoubleAcquire, ALL).0.starts_with("I1"));
    let (inv, _, _) = violation(Discipline::DoubleAcquire, DATA_ONLY);
    assert!(inv.starts_with("I2") || inv.starts_with("I3"), "{inv}");
}

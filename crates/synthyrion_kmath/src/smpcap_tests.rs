// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Row (capability operations under the big lock): the correct discipline holds K1..K5 in every interleaving of the stated domain and every serial order replays on the REAL
//! kernel; every planted fault is convicted -- the lock-breaking ones also with the mirror check (K1) switched off, the capability one (rights amplification) with a correct lock.
use super::*;

const ALL: Checks = Checks { mutual_exclusion: true };
const DATA_ONLY: Checks = Checks { mutual_exclusion: false };
const SECRET: [u8; 64] = *b"synt.kmath.smpcap.replay.secret1synt.kmath.smpcap.replay.secret1";

fn violation(d: Discipline, ck: Checks, plant: CapPlant) -> (&'static str, String, Vec<String>) {
    match prove_smp_caps(d, ck, plant) {
        CapOutcome::Violation { invariant, detail, trace, .. } => (invariant, detail, trace),
        CapOutcome::Holds { cases, states, .. } => panic!("PLANT {d:?}/{plant:?} was NOT convicted over {cases} cases / {states} states: the model cannot fail on this property"),
    }
}

/// The correct lock holds every invariant, with and without the mutual-exclusion check, and every serial order the model produced is what the real kernel does.
#[test]
fn the_big_lock_keeps_every_capability_invariant_and_the_real_kernel_agrees() {
    for ck in [ALL, DATA_ONLY] {
        match prove_smp_caps(Discipline::Correct, ck, CapPlant::None) {
            CapOutcome::Holds { cases, states, terminals } => {
                eprintln!("SMP capability model: {cases} script combinations, {states} states, {} distinct serial orders", terminals.len());
                assert_eq!(cases, 155 * 155 + 8 * 8 * 8, "the stated domain: 155x155 two-core combinations and 8x8x8 three-core ones");
                assert!(terminals.len() > 1_000, "{} serial orders", terminals.len());
                if ck.mutual_exclusion {
                    for t in &terminals {
                        if let Err(e) = replay_on_kernel(SECRET, &t.ops, &t.results) {
                            panic!("serial order {:?}: {e}", t.ops);
                        }
                    }
                    eprintln!("replayed {} serial orders on the real kernel: results, slots and cspace_invariants all match", terminals.len());
                }
            }
            CapOutcome::Violation { invariant, detail, trace, .. } => panic!("{invariant}: {detail}\n{}", trace.join("\n")),
        }
    }
}

#[test]
fn without_the_lock_two_cores_are_inside_the_kernel_at_once() {
    let (inv, _, _) = violation(Discipline::NoLock, ALL, CapPlant::None);
    assert!(inv.starts_with("K1"), "{inv}");
}

/// With K1 off the lost update itself is found: two cores read the same snapshot and the second commit overwrites the first.
#[test]
fn without_the_lock_a_capability_update_is_lost() {
    let (inv, detail, trace) = violation(Discipline::NoLock, DATA_ONLY, CapPlant::None);
    eprintln!("NoLock, data invariants only: {inv}: {detail}\n  {}", trace.join("\n  "));
    assert!(inv.starts_with("K5") || inv.starts_with("K3") || inv.starts_with("K4") || inv.starts_with("K2"), "{inv}");
    assert!(trace.len() >= 4, "a lost update needs two overlapping entries: {trace:?}");
}

#[test]
fn releasing_the_lock_early_or_acquiring_blindly_is_convicted() {
    for d in [Discipline::EarlyRelease, Discipline::DoubleAcquire] {
        assert!(violation(d, ALL, CapPlant::None).0.starts_with("K1"));
        let (inv, _, _) = violation(d, DATA_ONLY, CapPlant::None);
        assert!(inv.starts_with('K') && !inv.starts_with("K1"), "{d:?} with K1 off: {inv}");
    }
}

/// A capability bug under a CORRECT lock: a derived capability with every right. K3 (no amplification) names it, on the state alone, before any replay.
#[test]
fn a_copy_that_amplifies_rights_is_convicted_with_a_correct_lock() {
    for ck in [ALL, DATA_ONLY] {
        let (inv, detail, _) = violation(Discipline::Correct, ck, CapPlant::Amplify);
        eprintln!("Amplify: {inv}: {detail}");
        assert!(inv.starts_with("K3"), "{inv}");
    }
}

/// The kernel replay can fail: a swapped commit order changes an answer in some order of the set.
#[test]
fn a_swapped_commit_order_is_caught_by_the_kernel_replay() {
    let CapOutcome::Holds { terminals, .. } = prove_smp_caps(Discipline::Correct, ALL, CapPlant::None) else { panic!("model failed") };
    let (mut checked, mut caught) = (0usize, 0usize);
    for t in terminals.iter().filter(|t| t.ops.len() >= 2).take(5_000) {
        let mut ops = t.ops.clone();
        ops.swap(0, 1);
        checked += 1;
        if replay_on_kernel(SECRET, &ops, &t.results).is_err() {
            caught += 1;
        }
    }
    assert!(checked > 500 && caught > 0, "checked {checked}, caught {caught}");
    eprintln!("a swapped commit order was caught by the kernel replay in {caught} of {checked} orders");
}

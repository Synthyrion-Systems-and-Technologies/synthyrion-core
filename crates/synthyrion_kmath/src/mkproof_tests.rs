// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Row (multikernel protocol, implemented and refined): the implementation refines the model on every edge of the stated domain; each planted implementation fault is convicted by the refinement check, and by the
//! invariants alone (refinement switched off) where the fault breaks an invariant.
use super::*;

const ALL: Checks = Checks { refinement: true, invariants: true };
const REFINE_ONLY: Checks = Checks { refinement: true, invariants: false };
const INV_ONLY: Checks = Checks { refinement: false, invariants: true };

fn fails(bug: ImplBug, ck: Checks) -> (String, String, Vec<Action>) {
    match prove_mk_refinement(bug, ck) {
        MkProof::Fails { what, action, trace } => (what, action, trace),
        MkProof::Refines { states, edges } => panic!("PLANT {bug:?} was NOT convicted over {states} states / {edges} edges: the check cannot fail on this property"),
    }
}

#[test]
fn the_implementation_refines_the_protocol_model_on_every_edge() {
    for ck in [ALL, REFINE_ONLY, INV_ONLY] {
        match prove_mk_refinement(ImplBug::None, ck) {
            MkProof::Refines { states, edges } => {
                eprintln!("multikernel refinement ({ck:?}): {states} states, {edges} edges");
                assert!(states > 1_000, "{states} states");
                if ck.refinement {
                    assert!(edges > states, "{edges} edges over {states} states");
                }
            }
            MkProof::Fails { what, action, trace } => panic!("{what} at {action} via {trace:?}"),
        }
    }
}

#[test]
fn a_commit_without_the_compare_and_set_is_convicted_by_both_checks() {
    for ck in [REFINE_ONLY, INV_ONLY] {
        let (what, _, trace) = fails(ImplBug::NoCas, ck);
        eprintln!("NoCas ({ck:?}): {what} via {trace:?}");
    }
}

#[test]
fn a_ring_that_overwrites_is_convicted_by_both_checks() {
    for ck in [REFINE_ONLY, INV_ONLY] {
        let (what, _, trace) = fails(ImplBug::Overwrite, ck);
        eprintln!("Overwrite ({ck:?}): {what} via {trace:?}");
    }
}

#[test]
fn a_reclaim_of_a_live_owner_is_convicted_by_both_checks() {
    for ck in [REFINE_ONLY, INV_ONLY] {
        let (what, _, trace) = fails(ImplBug::ReclaimLive, ck);
        eprintln!("ReclaimLive ({ck:?}): {what} via {trace:?}");
        if !ck.refinement {
            assert!(!trace.is_empty(), "the invariant alone must name a trace");
        }
    }
}

/// A join that installs a COMMIT whatever its epoch behaves differently from the model on a stale COMMIT; the refinement check finds it.
#[test]
fn a_join_that_ignores_the_epoch_is_convicted_by_the_refinement_check() {
    let (what, action, trace) = fails(ImplBug::JoinStale, REFINE_ONLY);
    eprintln!("JoinStale: {what} at {action} via {trace:?}");
}

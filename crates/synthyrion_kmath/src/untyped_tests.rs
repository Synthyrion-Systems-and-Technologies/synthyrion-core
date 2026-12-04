// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SUPERSEDED (2026-10-20, lane SEL4-EQUIV, B0-2): this module is no longer compiled into the library. Its tests MOVED, unchanged in what they check, to
//! `synthyrion_kmath/tests/slot_models.rs` (the_kernels_retype_and_budgeted_revoke_refine_the_untyped_tree_model and the_untyped_sweep_refutes_a_model_that_does_not_charge_a_split).
//! Why: the sweep entry points now take the model-check kernel's capability secret as a parameter, and the literal secret must live in a test file, not on
//! a shipping path (`kernel` `capsecret_provenance`). The old text is kept below, never deleted.

//! The untyped-memory refinement (lane SEL4-EQUIV): the real kernel refines the tree model, and the sweep can fail.
use super::*;

/// The real `retype` / `revoke_untyped_step` refine the tree model over every sequence of the stated domain.
#[test]
fn the_kernels_retype_and_budgeted_revoke_refine_the_untyped_tree_model() {
    match prove_untyped_refinement() {
        UntypedProof::Refines { states, steps, depth } => {
            eprintln!("UNTYPED: {states} abstract states, {steps} steps, depth {depth}");
            assert!(depth == UT_DEPTH && states > 100 && steps > states, "states {states}, steps {steps}");
        }
        other => panic!("the kernel does a step its untyped model does not allow: {other:#?}"),
    }
}

/// A wrong model (a split is never charged) is refuted, so a green sweep above means the kernel and the model agree on the charge.
#[test]
fn the_sweep_refutes_a_model_that_does_not_charge_a_split() {
    match untyped_refinement_against_a_wrong_model() {
        UntypedProof::NonRefining { op, .. } => eprintln!("refuted at {op:?}"),
        other => panic!("the sweep failed to notice a wrong model: {other:#?}"),
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SUPERSEDED (2026-10-20, lane SEL4-EQUIV, B0-2): this module is no longer compiled into the library. Its tests MOVED, unchanged in what they check, to
//! `synthyrion_kmath/tests/slot_models.rs` (the_kernels_cnode_operations_refine_the_derivation_forest_model and the_cspace_sweep_refutes_a_model_that_drops_the_subtree_on_delete).
//! Why: the sweep entry points now take the model-check kernel's capability secret as a parameter, and the literal secret must live in a test file, not on
//! a shipping path (`kernel` `capsecret_provenance`). The old text is kept below, never deleted.

//! The capability-slot refinement (lane SEL4-EQUIV): the real kernel refines the forest model, and the sweep can fail.
use super::*;

/// The real copy / mint / move / mutate / delete / budgeted revoke refine the derivation-forest model over every sequence of the stated domain.
#[test]
fn the_kernels_cnode_operations_refine_the_derivation_forest_model() {
    match prove_cspace_refinement() {
        CspaceProof::Refines { states, steps, depth } => {
            eprintln!("CSPACE: {states} abstract states, {steps} steps, depth {depth}");
            assert!(depth == CS_DEPTH && states > 100 && steps > states, "states {states}, steps {steps}");
        }
        other => panic!("the kernel does a step its derivation-tree model does not allow: {other:#?}"),
    }
}

/// A wrong model (delete drops the subtree) is refuted, so a green sweep above means the kernel re-parents as the model says.
#[test]
fn the_sweep_refutes_a_model_that_drops_the_subtree_on_delete() {
    match cspace_refinement_against_a_wrong_model() {
        CspaceProof::NonRefining { op, .. } => eprintln!("refuted at {op:?}"),
        other => panic!("the sweep failed to notice a wrong model: {other:#?}"),
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The untyped-memory and capability-slot refinements (lane SEL4-EQUIV): the REAL kernel refines each independent model, and each sweep can fail.
//! Integration tests, so the literal capability secret lives in a test file and not on a shipping path (`kernel` `capsecret_provenance`).
#![forbid(unsafe_code)]

use synthyrion_kmath::cspace::{cspace_refinement_against_a_wrong_model, prove_cptr_resolution, prove_cspace_refinement, CspaceProof, ResolveProof, CS_DEPTH};
use synthyrion_kmath::untyped::{prove_untyped_refinement, untyped_interleaved_revokes_finish, untyped_refinement_against_a_wrong_model, UntypedProof, UT_DEPTH};

const UNTYPED_SECRET: [u8; 64] = *b"synt.microkernel.untyped.model.1synt.microkernel.untyped.model.1";
const CSPACE_SECRET: [u8; 64] = *b"synt.microkernel.cspace.model.01synt.microkernel.cspace.model.01";

/// **REVOKE-CURSOR-INTERLEAVE-1 (liveness):** two regions revoked alternately with a budget of 1 both finish within a stated number of rounds, the kernel and the model agreeing at every step and the kernel's tree
/// well formed after every call. Planted fault `plant_rev_cursor_single_slot` (the old single kernel-wide cursor) leaves both stuck: RED.
#[test]
fn two_regions_revoked_alternately_both_finish_in_the_model_and_the_kernel() {
    match untyped_interleaved_revokes_finish(UNTYPED_SECRET) {
        Ok(rounds) => eprintln!("INTERLEAVED REVOKES: both regions empty after {rounds} rounds"),
        Err(why) => panic!("{why}"),
    }
}

/// The real `retype` / `revoke_untyped_step` refine the untyped tree model over every sequence of the stated domain.
/// Planted faults: the watermark never rises, the revoke ignores its budget -> this goes RED.
#[test]
fn the_kernels_retype_and_budgeted_revoke_refine_the_untyped_tree_model() {
    match prove_untyped_refinement(UNTYPED_SECRET) {
        UntypedProof::Refines { states, steps, depth } => {
            eprintln!("UNTYPED: {states} abstract states, {steps} steps, depth {depth}");
            assert!(depth == UT_DEPTH && states > 100 && steps > states, "states {states}, steps {steps}");
        }
        other => panic!("the kernel does a step its untyped model does not allow: {other:#?}"),
    }
}

/// A wrong model (a split is never charged) is refuted, so a green sweep above means the kernel and the model agree on the charge.
#[test]
fn the_untyped_sweep_refutes_a_model_that_does_not_charge_a_split() {
    match untyped_refinement_against_a_wrong_model(UNTYPED_SECRET) {
        UntypedProof::NonRefining { op, .. } => eprintln!("refuted at {op:?}"),
        other => panic!("the sweep failed to notice a wrong model: {other:#?}"),
    }
}

/// The real copy / mint / move / mutate / delete / budgeted revoke refine the derivation-forest model over every sequence of the stated domain.
/// Planted faults: the copy ignores its mask, a re-badge is allowed, delete orphans children, revoke ignores its budget -> this goes RED.
#[test]
fn the_kernels_cnode_operations_refine_the_derivation_forest_model() {
    match prove_cspace_refinement(CSPACE_SECRET) {
        CspaceProof::Refines { states, steps, depth } => {
            eprintln!("CSPACE: {states} abstract states, {steps} steps, depth {depth}");
            assert!(depth == CS_DEPTH && states > 100 && steps > states, "states {states}, steps {steps}");
        }
        other => panic!("the kernel does a step its derivation-tree model does not allow: {other:#?}"),
    }
}

/// A wrong model (delete drops the subtree) is refuted, so a green sweep above means the kernel re-parents as the model says.
#[test]
fn the_cspace_sweep_refutes_a_model_that_drops_the_subtree_on_delete() {
    match cspace_refinement_against_a_wrong_model(CSPACE_SECRET) {
        CspaceProof::NonRefining { op, .. } => eprintln!("refuted at {op:?}"),
        other => panic!("the sweep failed to notice a wrong model: {other:#?}"),
    }
}

/// The real `resolve_cptr` returns what the bit-list model returns for EVERY configuration of the stated two-level domain and EVERY pointer of every depth
/// 1..=8: the same slot of the same CNode, or the same lookup fault.
/// Planted faults: the guard check dropped, an off-by-one in the index, a descent into a slot that is not a CNode capability, the depth check dropped -> RED.
#[test]
fn the_kernels_pointer_resolution_equals_the_bit_list_model_over_every_pointer() {
    match prove_cptr_resolution(CSPACE_SECRET) {
        ResolveProof::Refines { configs, pointers } => {
            eprintln!("RESOLVE: {configs} configurations, {pointers} pointer resolutions");
            assert!(configs > 500 && pointers > 100_000, "configs {configs}, pointers {pointers}");
        }
        other => panic!("the kernel resolves a pointer differently from the model: {other:#?}"),
    }
}

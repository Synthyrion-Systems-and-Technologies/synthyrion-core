// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Unit tests of the refinement machinery that need no kernel: the forward-simulation search and the shared model.
//! The sweeps over the REAL kernel (which need genuine admission grants, a dev-only fixture) run from
//! `microkernel/tests/kernel_math_sep.rs`, beside the code they prove.
use super::*;

/// The forward-simulation search accepts exactly the model's own steps: an attach WITH the authorization is
/// matched, the same attach without it is not, a refusal (no change) is matched by zero steps, and the
/// history variable may never shrink.
#[test]
fn simulation_accepts_exactly_the_models_steps() {
    let (a, b) = (0x1_0000u64, 0x1_1000u64);
    let mut s = State::empty();
    s.holders.insert(7, [a].into_iter().collect());
    s.origin.insert(7, a); // KERNEL-MATH-3: the frame is a's (the model's consent fact)
    let mut s2 = s.clone();
    s2.holders.insert(7, [a, b].into_iter().collect());
    assert!(simulate(&s, &s2).is_err(), "an unauthorized second holder must have no model step");
    s.published.insert((a, b));
    s2.published.insert((a, b));
    assert_eq!(simulate(&s, &s2).expect("authorized"), vec![Transition::Attach { owner: a, peer: b, frame: 7 }]);
    assert_eq!(simulate(&s, &s).expect("stutter"), vec![], "a refusal is matched by no step at all");
    let mut lost = s.clone();
    lost.published.clear();
    assert!(simulate(&s, &lost).is_err(), "the history variable may never shrink");
}

/// A kernel-root holder joining a box's frame has no model step even WITH a recorded pair: the model's
/// attach is box-to-box only, which is what convicted defects KM5-D1/D2.
#[test]
fn a_kernel_root_joining_a_box_frame_has_no_model_step() {
    let (k, a) = (KERNEL_ASPACE_ROOT, 0x1_0000u64);
    let mut s = State::empty();
    s.holders.insert(3, [a].into_iter().collect());
    s.published.insert((a, k));
    let mut s2 = s.clone();
    s2.holders.insert(3, [a, k].into_iter().collect());
    assert!(simulate(&s, &s2).is_err());
}

/// V-543's proof runs here over the same model source and is proven.
#[test]
fn the_shared_model_is_the_one_v543_proves() {
    assert!(abstract_model_proven().expect("proven") > 0);
}

/// KERNEL-MATH-3: a re-share -- the owner's named peer, holding the owner's frame alone, joined by a third
/// root -- has no model step, even with the peer's own authorization for that root recorded.
#[test]
fn a_reshare_by_the_owners_peer_has_no_model_step() {
    let (a, b, c) = (0x1_0000u64, 0x2_0000u64, 0x3_0000u64);
    let mut s = State::empty();
    s.holders.insert(5, [b].into_iter().collect());
    s.origin.insert(5, a);
    s.published.insert((a, b));
    s.published.insert((b, c));
    let mut s2 = s.clone();
    s2.holders.insert(5, [b, c].into_iter().collect());
    assert!(simulate(&s, &s2).is_err(), "B may not hand A's frame to C");
}

/// KMATH-SEP-RED-1 + F28d unit A: the arena half of the coupling accounts for the share table, the mapper's record frames AND the legacy trees' table-window frames, exactly. Every direction is pinned, so the
/// invariant did not get weaker when it learned a new term: an unexplained extra frame (a leak) and a missing frame (held while free) are both still refused, and each model that omits a term (the record term:
/// main before KMATH-SEP-RED-1; the window term: the state unit A was in, 21 allocated = 1 held + 10 share table + 1 record + 9 window) is still refused by name.
#[test]
fn the_arena_coupling_names_every_kind_of_frame_and_refuses_both_drifts() {
    // exact: 1 held + 10 share table + 1 record frame + 9 window frames (a tree's root pair, three table pairs and the spare pair, less the record frame it contains) = 21 allocated
    assert!(arena_coupling(1, 10, 1, 9, 21).is_ok());
    // none mapped: no tree, no record frame, no window
    assert!(arena_coupling(0, 10, 0, 0, 10).is_ok());
    // a LEAK: one allocated frame no term explains
    let leak = arena_coupling(1, 10, 1, 9, 22).unwrap_err();
    assert!(leak.starts_with("COUPLING: 22 frame(s) allocated"), "{leak}");
    // held while free: fewer allocated than the holders alone need
    assert!(arena_coupling(1, 10, 1, 9, 20).is_err());
    // the pre-KMATH-SEP-RED-1 model (no record term) against the real arena is refused
    let old = arena_coupling(1, 10, 0, 9, 21).unwrap_err();
    assert!(old.contains("0 by the mapper's record frames"), "{old}");
    // the pre-unit-A model (no window term) against the real arena is refused, which is exactly the red this closes
    let older = arena_coupling(1, 10, 1, 0, 21).unwrap_err();
    assert!(older.contains("0 by the legacy trees' table windows"), "{older}");
}

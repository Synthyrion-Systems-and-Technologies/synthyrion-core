// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 class B U-B2 (CAPACITY-FROM-BOUNDS-1): the object-tree walks that kept their pending nodes on a `Vec` are stackless (`objtab.rs`: `count_live_descendants`, `remove_subtree`). These tests run the
//! REPLACED code (kept here as the reference, with its `Vec`) and the new walks on identically built trees and require the same answer: the same live count, the same objects left.
//! Planted faults (features, never shipped): `plant_subtree_remove_without_unlink` (the removal skips the unlink: the parent keeps naming a gone header) and `plant_count_stops_at_leaf` (the count ends at the first leaf); each turns a test RED:
//! `cargo test -p microkernel --lib subtree_tests --features plant_subtree_remove_without_unlink`.
use crate::{Kernel, RetypeKind};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;

const SECRET: [u8; 64] = *b"synt.microkernel.subtree.tests.01synt.microkernel.subtree.tests.";

/// A root untyped with two nested untyped children, three grandchildren under the first, four frames under the first grandchild, and three plain frames directly under the root.
fn tree() -> (Kernel, u64) {
    let mut k = Kernel::with_secret(SECRET);
    let root = k.create_root_untyped(400).expect("region");
    let u = k.retype(&root, RetypeKind::Untyped { frames: 100 }, 2).expect("two untypeds");
    let g = k.retype(&u[0], RetypeKind::Untyped { frames: 20 }, 3).expect("three grandchildren");
    k.retype(&g[0], RetypeKind::Frame, 4).expect("four frames");
    k.retype(&g[1], RetypeKind::Frame, 2).expect("two frames");
    k.retype(&u[1], RetypeKind::Frame, 5).expect("five frames");
    k.retype(&root, RetypeKind::Frame, 3).expect("three frames");
    let root_id = k.o.objs.ids(&k.spaces).into_iter().find(|id| k.o.objs.get(&k.spaces, id).is_some_and(|o| o.parent.is_none() && o.is_untyped)).expect("the root untyped");
    (k, root_id)
}

fn ids_of(k: &Kernel) -> BTreeSet<u64> {
    k.o.objs.ids(&k.spaces).into_iter().collect()
}

/// THE REPLACED CODE (with its Vec of pending nodes): the live count under `id`.
fn count_ref(k: &Kernel, id: u64) -> usize {
    let mut n = 0usize;
    let mut stack: Vec<u64> = k.o.objs.children(&k.spaces, &id);
    while let Some(c) = stack.pop() {
        if let Some(o) = k.o.objs.get(&k.spaces, &c) {
            if !o.dead {
                n = n.saturating_add(1);
            }
            stack.extend(k.o.objs.children(&k.spaces, &c));
        }
    }
    n
}

/// THE REPLACED CODE: remove everything under `root` (and `root` when `include_root`).
fn remove_ref(k: &mut Kernel, root: u64, include_root: bool) {
    let mut stack: Vec<u64> = if include_root { alloc::vec![root] } else { k.o.objs.children(&k.spaces, &root) };
    while let Some(x) = stack.pop() {
        let kids = k.o.objs.children(&k.spaces, &x);
        stack.extend(kids);
        k.o.objs.remove(&mut k.spaces, &x);
    }
}

#[test]
fn the_stackless_count_matches_the_vec_walk_on_the_whole_tree_and_on_every_subtree() {
    let (k, root) = tree();
    assert!(count_ref(&k, root) >= 19, "the fixture is a real tree: {} descendants", count_ref(&k, root));
    for id in ids_of(&k) {
        assert_eq!(k.o.objs.count_live_descendants(&k.spaces, id), count_ref(&k, id), "live descendants of {id:#x}");
    }
}

#[test]
fn the_stackless_removal_leaves_exactly_what_the_vec_walk_leaves() {
    for include_root in [false, true] {
        let (mut a, ra) = tree();
        let (mut b, rb) = tree();
        assert_eq!(ra, rb, "the two kernels are built identically");
        remove_ref(&mut a, ra, include_root);
        b.o.objs.remove_subtree_step(&mut b.spaces, rb, include_root, crate::objects::objtab::SUBTREE_MAX);
        assert_eq!(ids_of(&a), ids_of(&b), "objects left after removing under the root (include_root = {include_root})");
    }
}

#[test]
fn removing_a_nested_subtree_removes_it_all_and_touches_nothing_else() {
    let (mut a, _) = tree();
    let (mut b, _) = tree();
    // the first nested untyped (it has grandchildren and frames under it)
    let inner = |k: &Kernel| {
        let mut with_kids: Vec<u64> = ids_of(k).into_iter().filter(|id| k.o.objs.get(&k.spaces, id).is_some_and(|o| o.parent.is_some() && o.is_untyped) && k.o.objs.has_children(&k.spaces, id)).collect();
        with_kids.sort_unstable();
        with_kids[0]
    };
    let (ia, ib) = (inner(&a), inner(&b));
    assert_eq!(ia, ib);
    remove_ref(&mut a, ia, true);
    b.o.objs.remove_subtree_step(&mut b.spaces, ib, true, crate::objects::objtab::SUBTREE_MAX);
    assert_eq!(ids_of(&a), ids_of(&b));
}

/// **A step does at most its budget and the steps together do the one-shot's work (DISPOSE-SHAPE-1).** Removing under the root with a budget of 4 nodes: every call removes at most 4 objects, makes progress
/// until it answers `true`, and the objects left at the end are exactly those the one-shot reference leaves. PLANT `plant_subtree_step_ignores_budget`: the first call removes the whole subtree, RED.
#[test]
fn a_removal_step_does_at_most_its_budget_and_resuming_finishes_the_one_shot_tree() {
    const BUDGET: usize = 4;
    let (mut a, ra) = tree();
    let (mut b, rb) = tree();
    remove_ref(&mut a, ra, false);
    let mut calls = 0usize;
    loop {
        let before = ids_of(&b).len();
        let (done, removed) = b.o.objs.remove_subtree_step(&mut b.spaces, rb, false, BUDGET);
        assert!(removed <= BUDGET, "the step reports {removed} removals against a budget of {BUDGET}");
        let after = ids_of(&b).len();
        assert!(before - after <= BUDGET, "a step removed {} objects, its budget is {BUDGET}", before - after);
        calls += 1;
        if done {
            break;
        }
        assert!(after < before, "an unfinished step made no progress");
        assert!(calls < 100, "the steps never finished");
    }
    assert!(calls > 1, "the fixture is larger than one step, so the walk really was resumed ({calls} call)");
    assert_eq!(ids_of(&a), ids_of(&b), "the resumed steps left exactly what the one-shot reference leaves");
    assert!(!b.o.objs.has_children(&b.spaces, &rb), "the root has no child left");
}

/// The bounded count: complete answers equal the reference; a count cut short says so and never reports a short COMPLETE count.
#[test]
fn the_bounded_count_is_exact_when_complete_and_says_incomplete_when_cut_short() {
    let (k, root) = tree();
    let full = count_ref(&k, root);
    assert_eq!(k.o.objs.count_live_descendants_bounded(&k.spaces, root, 10_000), (full, true));
    let (n, complete) = k.o.objs.count_live_descendants_bounded(&k.spaces, root, 5);
    assert!(!complete && n <= 5, "cut after 5 visits: {n} counted, complete = {complete}");
}

/// **REVOKE-REMAINING-1 (coordinator ruling).** `remaining` is exact up to `SUBTREE_STEP_NODES` objects and a lower bound (at least 1) above that; nonzero means call again, and the revoke finishes with `Done` (the
/// zero). A 600-object subtree: the first step (budget 1) cannot count it all and still reports at least 1; once at most 512 remain the number is EXACT; the last call answers `Done`.
#[test]
fn revoke_remaining_is_a_lower_bound_above_512_exact_below_and_the_revoke_finishes_with_done() {
    use crate::{RevokeStep, RetypeKind};
    let mut k = Kernel::with_secret(SECRET);
    let root = k.create_root_untyped(1200).expect("region");
    let mut made = 0usize;
    while made < 600 {
        let n = (600 - made).min(crate::MAX_RETYPE);
        k.retype(&root, RetypeKind::Frame, n).expect("frames");
        made += n;
    }
    let root_id = k.o.objs.ids(&k.spaces).into_iter().find(|id| k.o.objs.get(&k.spaces, id).is_some_and(|o| o.parent.is_none() && o.is_untyped)).expect("the root untyped");
    assert!(count_ref(&k, root_id) >= 600, "the fixture really has 600 objects: {}", count_ref(&k, root_id));
    let mut saw_lower_bound = false;
    let mut saw_exact = false;
    for _ in 0..2000 {
        match k.revoke_untyped_step(&root, 1).expect("a revoke step") {
            RevokeStep::Done { .. } => {
                assert!(saw_lower_bound && saw_exact, "the revoke passed through both the lower-bound and the exact range (lower bound seen: {saw_lower_bound}, exact seen: {saw_exact})");
                assert_eq!(count_ref(&k, root_id), 0, "Done: nothing is left");
                return;
            }
            RevokeStep::More { remaining, .. } => {
                assert!(remaining >= 1, "nonzero means call again");
                let real = count_ref(&k, root_id);
                if real > 512 {
                    assert!(remaining <= real, "a lower bound never exceeds the truth ({remaining} > {real})");
                    saw_lower_bound = true;
                } else {
                    assert_eq!(remaining, real, "at most 512 left: the count is exact");
                    saw_exact = true;
                }
            }
        }
    }
    panic!("the revoke did not finish");
}

/// `levels` untypeds nested one inside the other (each retyped out of the last), a chain as deep as `levels`. Returns the kernel and the root object's id.
fn chain(levels: usize) -> (Kernel, u64) {
    let mut k = Kernel::with_secret(SECRET);
    let total = levels * 6 + 40;
    let root = k.create_root_untyped(total).expect("a region for the chain");
    let mut ut = root;
    let mut f = total - 8;
    for _ in 0..levels {
        let c = k.retype(&ut, RetypeKind::Untyped { frames: f }, 1).expect("a nested untyped");
        ut = c[0];
        f -= 6;
    }
    let rid = k.o.objs.ids(&k.spaces).into_iter().find(|id| k.o.objs.get(&k.spaces, id).is_some_and(|o| o.parent.is_none() && o.is_untyped)).expect("the root untyped");
    (k, rid)
}

/// **DISPOSE-SHAPE-1: the DESCENT is a per-call bound too.** A chain 2,000 levels deep is torn down in calls that each take at most the budget in STEPS (descents and removals both count), the cursor carries the walk
/// from call to call, and the root alone is left. PLANT `plant_subtree_step_ignores_budget` makes the first call walk it all: RED.
#[test]
fn a_2000_level_chain_is_torn_down_with_every_call_within_the_step_budget() {
    const B: usize = 64;
    let (mut k, rid) = chain(2000);
    assert_eq!(ids_of(&k).len(), 2001, "the fixture is a real 2,000-level chain");
    let mut calls = 0usize;
    loop {
        let (done, removed, steps) = k.o.objs.remove_subtree_step_counted(&mut k.spaces, rid, false, B);
        assert!(steps <= B, "a call took {steps} steps against a budget of {B}");
        assert!(removed <= B);
        calls += 1;
        if done {
            break;
        }
        assert!(calls < 1000, "the calls never finished");
    }
    assert!(calls >= 4000 / B, "2,000 descents plus 2,000 removals cannot fit in fewer calls than that: {calls}");
    assert_eq!(ids_of(&k), BTreeSet::from([rid]), "only the root is left");
}

/// The cursor is validated: the deepest node is destroyed BETWEEN two calls (the cursor very likely names it) and the walk still finishes, within budget, with the same result.
#[test]
fn a_destroy_between_calls_does_not_break_the_resumed_walk() {
    const B: usize = 32;
    let (mut k, rid) = chain(300);
    for _ in 0..3 {
        let (done, _, steps) = k.o.objs.remove_subtree_step_counted(&mut k.spaces, rid, false, B);
        assert!(!done && steps <= B);
    }
    // the deepest node leaves by another path (unlinked, then removed)
    let mut x = rid;
    while let Some(c) = k.o.objs.last_child(&k.spaces, &x) {
        x = c;
    }
    if x != rid {
        k.o.objs.unlink_child(&mut k.spaces, x);
        k.o.objs.remove(&mut k.spaces, &x);
    }
    let mut calls = 0usize;
    loop {
        let (done, _, steps) = k.o.objs.remove_subtree_step_counted(&mut k.spaces, rid, false, B);
        assert!(steps <= B);
        calls += 1;
        if done {
            break;
        }
        assert!(calls < 1000, "the walk never finished after the interleaved destroy");
    }
    assert_eq!(ids_of(&k), BTreeSet::from([rid]));
}

/// PLANT `plant_walk_cursor_unvalidated`: a cursor a walk over ONE root leaves must never be applied to ANOTHER root. A walk over the first child's subtree is cut short, then a walk over the second child's
/// subtree runs: the first subtree must still hold exactly what it held (the planted unvalidated cursor resumes inside the first subtree and removes from it: RED).
#[test]
fn a_cursor_left_by_one_walk_is_never_applied_to_another_root() {
    let (mut k, root) = tree();
    let kids = k.o.objs.children(&k.spaces, &root);
    let (a, b) = (kids[0], kids[1]);
    let under = |k: &Kernel, r: u64| -> BTreeSet<u64> {
        let mut v = BTreeSet::new();
        let mut stack = k.o.objs.children(&k.spaces, &r);
        while let Some(x) = stack.pop() {
            v.insert(x);
            stack.extend(k.o.objs.children(&k.spaces, &x));
        }
        v
    };
    let (done, _, _) = k.o.objs.remove_subtree_step_counted(&mut k.spaces, a, false, 3);
    assert!(!done, "the first walk is cut short and leaves its cursor");
    let a_before = under(&k, a);
    assert!(!a_before.is_empty());
    let (done_b, _, _) = k.o.objs.remove_subtree_step_counted(&mut k.spaces, b, false, 10_000);
    assert!(done_b);
    assert!(under(&k, b).is_empty(), "the second subtree was emptied");
    assert_eq!(under(&k, a), a_before, "the first subtree is exactly what it was: no cursor crossed over");
}

/// **The REALISTIC stale cursor: destroy, then REUSE of the header slot.** A walk is cut short and its cursor names a node; that node is destroyed and a NEW object is retyped under the same parent into the freed
/// header slot; the cursor must no longer validate (the new object has another id: ids carry the object's sequence), so a resume restarts from the root and never continues into the wrong object. PLANT
/// `plant_walk_cursor_unvalidated` trusts the stored node: this test turns RED (the cursor still names the old id).
#[test]
fn a_cursor_whose_node_was_destroyed_and_its_slot_reused_restarts_from_the_root() {
    use crate::objstore::{hdr_id_frame, hdr_id_slot};
    let (mut k, rid) = chain(40);
    let (done, _, _) = k.o.objs.remove_subtree_step_counted(&mut k.spaces, rid, false, 25);
    assert!(!done, "the walk is cut short");
    let (x, par) = k.o.objs.rm_cursor_for_test(&k.spaces, rid).expect("a cursor is held after a cut walk");
    assert_ne!(x, rid);
    // the cursor node leaves by another path (unlinked, its subtree and itself removed) ...
    let charged = k.o.objs.get(&k.spaces, &x).map_or(0, |o| o.frames + o.pad);
    k.o.objs.unlink_child(&mut k.spaces, x);
    k.o.objs.remove_subtree_step(&mut k.spaces, x, true, crate::objects::objtab::SUBTREE_MAX);
    // (as `pop_dead_tail_one` does: the watermark falls by the frames the destroyed child was charged, so the region still tiles and a retype is accepted)
    if let Some(mut po) = k.o.objs.get_mut(&mut k.spaces, &par) {
        po.mark = po.mark.saturating_sub(charged);
    }
    // (the destroy above was done by `remove_subtree`, which finishing clears the walk cursor: the cursor of the CUT walk is put back, as it would be had another path destroyed the node)
    k.o.objs.rm_cursor_set_for_test(&mut k.spaces, rid, x, par);
    // ... and a new object is retyped under the same parent
    assert!(k.o.objs.rm_cursor_for_test(&k.spaces, rid).is_none() || cfg!(feature = "plant_walk_cursor_unvalidated"), "the destroyed node's cursor must already fail validation");
    let made = k.retype_in(par, RetypeKind::Frame, 1).expect("a frame under the same parent");
    let new_id = made[0].cid;
    assert_ne!(new_id, x, "the new object is a different object");
    assert_eq!((hdr_id_frame(new_id), hdr_id_slot(new_id)), (hdr_id_frame(x), hdr_id_slot(x)), "the new object took the destroyed one's header slot: the realistic reuse");
    assert_eq!(k.o.objs.rm_cursor_for_test(&k.spaces, rid), None, "the stale cursor must not validate: a resume restarts from the root");
    // and the restarted walk finishes with the root alone left, within budget
    let mut calls = 0usize;
    loop {
        let (done, _, steps) = k.o.objs.remove_subtree_step_counted(&mut k.spaces, rid, false, 25);
        assert!(steps <= 25);
        calls += 1;
        if done {
            break;
        }
        assert!(calls < 1000);
    }
    assert_eq!(ids_of(&k), BTreeSet::from([rid]));
}

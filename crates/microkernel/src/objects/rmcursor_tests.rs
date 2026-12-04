// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **WALK-RM-INTERLEAVE-1: every budgeted subtree removal makes progress whatever the interleaving.**
//!
//! `ObjMap::remove_subtree_step` descends to a leaf (each step charged against the call's node budget) and removes up to its budget; where the budget runs out inside the DESCENT its cursor is kept. That cursor was
//! ONE guarded slot for the whole kernel (`walk_rm`), so two removals of chains deeper than the budget, called alternately, each overwrote the other's cursor and re-paid the same descent prefix forever (a livelock:
//! two 1,200-deep chains, 512 nodes per step, 200 rounds, neither finishes). The cursor now lives in the REMOVED ROOT'S OWN header, in a 14th data word (`Obj::rm_cursor`, header word 13: the slot is still
//! 256 bytes, the check words moved up two words), per root and separate from the revoke descent's `rev_cursor`, so no removal depends on another and a live descent and a tombstone removal of ONE region can both be
//! in flight. A resume PROVES the cursor (its node's frame range lies inside the root's range and it names a header), never trusts the id: a forged cursor naming a live object elsewhere restarts the walk and is counted.
//! Planted fault `plant_walk_cursor_unvalidated` (the stored node is trusted) turns the forged-cursor test RED.
use super::*;
use alloc::vec::Vec;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.removal.cursor1synt.microkernel.removal.cursor1")
}

/// A root region holding a chain of `depth` nested untyped regions with one frame at the bottom. Returns the root's id and the id of the bottom frame.
fn chain(k: &mut Kernel, depth: usize) -> (u64, u64) {
    let root = k.create_root_untyped(4 * depth + 40).expect("a region");
    let mut cur = root.clone();
    for i in 0..depth {
        cur = k.retype(&cur, RetypeKind::Untyped { frames: 4 * (depth - i) + 30 }, 1).expect("a nested region").remove(0);
    }
    let frame = k.retype(&cur, RetypeKind::Frame, 1).expect("the bottom frame").remove(0);
    (root.object(), frame.object())
}

/// One removal step of the subtree of `root` (the root stays), at the real step budget.
fn rm_step(k: &mut Kernel, root: u64) -> bool {
    k.o.objs.remove_subtree_step(&mut k.spaces, root, false, super::objtab::SUBTREE_STEP_NODES).0
}

fn is_empty(k: &Kernel, root: u64) -> bool {
    k.o.objs.get(&k.spaces, &root).is_some() && !k.o.objs.has_children(&k.spaces, &root)
}

/// The calls one root needs ALONE.
fn calls_alone(depth: usize) -> usize {
    let mut k = kernel();
    let (root, _) = chain(&mut k, depth);
    let mut calls = 0;
    while !rm_step(&mut k, root) {
        calls += 1;
        assert!(calls < 1000, "a lone removal never finished");
    }
    calls + 1
}

/// Remove `n` roots round-robin until every one is done; the rounds each needed.
fn round_robin(depth: usize, n: usize) -> Vec<usize> {
    let mut k = kernel();
    let roots: Vec<u64> = (0..n).map(|_| chain(&mut k, depth).0).collect();
    let mut done = alloc::vec![0usize; n];
    let mut round = 0usize;
    while done.iter().any(|d| *d == 0) {
        round += 1;
        assert!(round < 1000, "the interleaved removals never finished");
        for i in 0..n {
            if done[i] == 0 && rm_step(&mut k, roots[i]) {
                done[i] = round;
            }
        }
    }
    for r in &roots {
        assert!(is_empty(&k, *r), "a finished removal left a child under its root");
    }
    done
}

/// Two roots with chains 1,200 deep (more than the 512-node step) removed alternately: both finish, each in what it needs alone plus two rounds.
/// PLANT `plant_rm_cursor_single_slot` (today's one kernel-wide slot): neither finishes, RED.
#[test]
fn two_chains_deeper_than_one_step_removed_alternately_both_finish() {
    let alone = calls_alone(1200);
    for (i, d) in round_robin(1200, 2).iter().enumerate() {
        assert!(*d <= alone + 2, "root {i} needed {d} rounds interleaved, {alone} alone");
    }
}

#[test]
fn three_roots_removed_round_robin_each_finishes_in_its_own_time() {
    let alone = calls_alone(1200);
    for (i, d) in round_robin(1200, 3).iter().enumerate() {
        assert!(*d <= alone + 2, "root {i} needed {d} rounds, {alone} alone");
    }
}

/// A removal that stops calling holds nothing the others wait for.
#[test]
fn a_removal_that_stops_calling_blocks_nobody() {
    let mut k = kernel();
    let (a, _) = chain(&mut k, 1200);
    let (b, _) = chain(&mut k, 1200);
    let (c, _) = chain(&mut k, 1200);
    assert!(!rm_step(&mut k, a), "A is cut part-way and abandoned");
    let alone = calls_alone(1200);
    for r in [b, c] {
        let mut calls = 0;
        while !rm_step(&mut k, r) {
            calls += 1;
            assert!(calls <= alone + 2, "a root behind an abandoned removal needed more than it needs alone");
        }
    }
}

/// **A FORGED cursor naming a live object OUTSIDE the subtree is never followed**: the walk restarts from the root, removes nothing outside, counts the rejection and finishes. PLANT
/// `plant_walk_cursor_unvalidated`: the outsider is followed (and removed).
#[test]
fn a_forged_cursor_naming_a_live_object_outside_the_subtree_is_ignored_and_counted() {
    let mut k = kernel();
    let (a, _) = chain(&mut k, 700);
    let (b, b_frame) = chain(&mut k, 700);
    let outsider = k.o.objs.children(&k.spaces, &b)[0];
    k.o.objs.rm_cursor_set_for_test(&mut k.spaces, a, outsider, b);
    let rejected0 = k.o.objs.rm_rejected();
    let mut calls = 0;
    while !rm_step(&mut k, a) {
        calls += 1;
        assert!(calls < 100);
    }
    assert!(k.o.objs.rm_rejected() > rejected0, "the forged cursor was counted as rejected");
    assert!(k.o.objs.get(&k.spaces, &b_frame).is_some() && k.o.objs.get(&k.spaces, &outsider).is_some(), "nothing of B was removed");
    let mut calls = 0;
    while !rm_step(&mut k, b) {
        calls += 1;
        assert!(calls < 100);
    }
    assert!(is_empty(&k, a) && is_empty(&k, b));
}

/// **Both cursors in flight on ONE region**: the live descent's cursor (`rev_cursor`, the `val` word) and the tombstone removal's (`rm_cursor`, data word 13) are separate words of the region's header; setting,
/// changing or clearing either leaves the other exactly as it was, and each is proven on its own resume.
#[test]
fn a_region_can_hold_a_descent_cursor_and_a_removal_cursor_at_once() {
    let mut k = kernel();
    let (r, _) = chain(&mut k, 8);
    let kids = k.o.objs.children(&k.spaces, &r);
    let (x, y) = (kids[0], k.o.objs.children(&k.spaces, &kids[0])[0]);
    k.o.objs.rev_keep(&mut k.spaces, r, Some(x));
    k.o.objs.rm_cursor_set_for_test(&mut k.spaces, r, y, x);
    let got = k.o.objs.get(&k.spaces, &r).map(|o| (o.rev_cursor(), o.rm_cursor()));
    assert_eq!(got, Some((x, y)), "both cursors are held at once");
    // changing one leaves the other
    k.o.objs.rev_keep(&mut k.spaces, r, Some(y));
    assert_eq!(k.o.objs.get(&k.spaces, &r).map(|o| (o.rev_cursor(), o.rm_cursor())), Some((y, y)));
    k.o.objs.rev_keep(&mut k.spaces, r, None);
    assert_eq!(k.o.objs.get(&k.spaces, &r).map(|o| (o.rev_cursor(), o.rm_cursor())), Some((0, y)), "clearing the descent cursor keeps the removal cursor");
    k.o.objs.rm_cursor_set_for_test(&mut k.spaces, r, x, 0);
    k.o.objs.rev_keep(&mut k.spaces, r, Some(x));
    assert_eq!(k.o.objs.get(&k.spaces, &r).map(|o| (o.rev_cursor(), o.rm_cursor())), Some((x, x)));
    // each is proven by its own resume: both name a node inside the region
    assert_eq!(k.o.objs.rev_resume(&k.spaces, r), Some(x));
    assert_eq!(k.o.objs.rm_cursor_for_test(&k.spaces, r).map(|c| c.0), Some(x));
    // and the header still verifies (14 data words, check words moved): a scrub pass finds nothing wrong
    assert_eq!(k.o.objs.heal(&mut k.spaces, &r), Some(crate::objhdr::Healed::Clean));
}

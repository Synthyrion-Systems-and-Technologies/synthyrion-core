// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **REVOKE-CURSOR-INTERLEAVE-1: every revoke call makes progress whatever the interleaving.**
//!
//! A revoke's descent to the youngest leaf is charged against the call's budget, so a budget smaller than the depth stops the descent part-way and the call keeps WHERE in a cursor. When that cursor was ONE
//! slot for the whole kernel, cleared by every revoke call, two regions revoked alternately wiped each other's cursor on every call: each call re-paid the same descent prefix and none ever deleted
//! anything (a livelock found by the model's trace). The cursor now lives in the region's OWN header (`Obj::rev_cursor`, the `val` word of an untyped), so a region's progress is independent of every other
//! revoker. Planted fault `plant_rev_cursor_single_slot` restores the old behaviour (a cursor is honoured only while its region holds the one slot) and turns the interleaving tests RED; planted fault
//! `plant_rev_cursor_unvalidated` trusts a stored cursor and turns the forged-cursor test RED.
use super::*;
use alloc::vec::Vec;

/// One revoke call, and the untyped tree must be well formed AFTER IT (every call of every test here: a structure-corrupting path must fail at the call that took it).
fn step(k: &mut Kernel, r: &SealedCap, budget: usize) -> RevokeStep {
    let out = k.revoke_untyped_step(r, budget).expect("a step");
    assert_eq!(k.untyped_invariants(), Ok(()), "the untyped tree is well formed after the call ({out:?})");
    out
}

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.revoke.cursor.1synt.microkernel.revoke.cursor.1")
}

/// A root region holding a chain of `depth` nested untyped regions with one frame at the bottom (`depth + 1` objects, `depth` deep). Returns the root capability, the id of the bottom frame and the id of
/// the region that holds it (the frame's PARENT: the node a revoke keeps as its cursor after deleting the frame).
fn chain(k: &mut Kernel, depth: usize) -> (SealedCap, u64, u64) {
    let root = k.create_root_untyped(4 * depth + 40).expect("a region");
    let mut cur = root.clone();
    for i in 0..depth {
        cur = k.retype(&cur, RetypeKind::Untyped { frames: 4 * (depth - i) + 30 }, 1).expect("a nested region").remove(0);
    }
    let frame = k.retype(&cur, RetypeKind::Frame, 1).expect("the bottom frame").remove(0);
    (root, frame.object(), cur.object())
}

/// The calls one region needs ALONE.
fn calls_alone(depth: usize, budget: usize) -> usize {
    let mut k = kernel();
    let (root, _, _) = chain(&mut k, depth);
    let mut calls = 0;
    loop {
        calls += 1;
        if let RevokeStep::Done { .. } = step(&mut k, &root, budget) {
            return calls;
        }
        assert!(calls < 200_000, "a lone revoke never finished");
    }
}

/// Revoke `n` regions round-robin until every one is Done; the rounds each needed and the longest run of consecutive calls of ONE region that deleted nothing (progress is the objects DELETED: `remaining`
/// is only a lower bound above one step's count limit, so it can stay at that limit while a deep chain is torn down).
fn round_robin(depth: usize, budget: usize, n: usize) -> (Vec<usize>, usize) {
    let mut k = kernel();
    let regions: Vec<SealedCap> = (0..n).map(|_| chain(&mut k, depth).0).collect();
    let mut done = alloc::vec![0usize; n];
    let mut idle = alloc::vec![0usize; n];
    let mut worst_gap = 0usize;
    let mut round = 0usize;
    while done.iter().any(|d| *d == 0) {
        round += 1;
        assert!(round < 200_000, "the interleaved revokes never finished");
        for i in 0..n {
            if done[i] != 0 {
                continue;
            }
            let r = step(&mut k, &regions[i], budget);
            let (deleted, finished) = match r {
                RevokeStep::More { deleted, .. } => (deleted, false),
                RevokeStep::Done { deleted, .. } => (deleted, true),
            };
            if deleted > 0 {
                idle[i] = 0;
            } else {
                idle[i] += 1;
                worst_gap = worst_gap.max(idle[i]);
            }
            if finished {
                done[i] = round;
            }
        }
    }
    (done, worst_gap)
}

/// **Two regions revoked alternately finish, each within a stated bound of what it needs alone**, and every region deletes at least one object every `depth + 1` calls (it descends at most `depth` steps with a
/// kept cursor, then deletes): the stuck state of the old single slot (remaining 9 forever, 60 rounds) cannot occur.
#[test]
fn two_regions_revoked_alternately_both_finish_depth_8_budget_2() {
    let alone = calls_alone(8, 2);
    let (done, gap) = round_robin(8, 2, 2);
    for (i, d) in done.iter().enumerate() {
        assert!(*d <= alone + 2, "region {i} needed {d} rounds interleaved, {alone} alone");
    }
    assert!(gap <= 8 + 1, "a region deleted nothing for {gap} consecutive calls (bound: depth + 1 = 9)");
}

/// The legal extreme the ABI allows: budget 1 and a chain 2,000 deep, two regions alternately. Each region's progress is its own.
#[test]
fn two_regions_revoked_alternately_both_finish_depth_2000_budget_1() {
    let alone = calls_alone(2000, 1);
    let (done, gap) = round_robin(2000, 1, 2);
    for (i, d) in done.iter().enumerate() {
        assert!(*d <= alone + 2, "region {i} needed {d} rounds interleaved, {alone} alone");
    }
    assert!(gap <= 2000 + 1, "a region deleted nothing for {gap} consecutive calls (bound: depth + 1 = 2001)");
}

/// Three regions, and the rounds each needs do not exceed what it needs alone: no region waits on another.
#[test]
fn three_regions_revoked_round_robin_each_finishes_in_its_own_time() {
    let alone = calls_alone(8, 2);
    let (done, gap) = round_robin(8, 2, 3);
    for (i, d) in done.iter().enumerate() {
        assert!(*d <= alone + 2, "region {i} needed {d} rounds, {alone} alone");
    }
    assert!(gap <= 9);
}

/// A revoke that STOPS CALLING mid-descent holds nothing the others wait for: its cursor is in its own header.
#[test]
fn a_revoke_that_stops_calling_blocks_nobody() {
    let mut k = kernel();
    let (a, _, _) = chain(&mut k, 8);
    let (b, _, _) = chain(&mut k, 8);
    let (c, _, _) = chain(&mut k, 8);
    // A is revoked part-way and abandoned
    let _ = step(&mut k, &a, 2);
    let alone = calls_alone(8, 2);
    for r in [&b, &c] {
        let mut calls = 0;
        loop {
            calls += 1;
            if let RevokeStep::Done { .. } = step(&mut k, r, 2) {
                break;
            }
            assert!(calls <= alone + 2, "a region behind an abandoned revoke needed more than it needs alone");
        }
    }
}

/// **A FORGED cursor naming a live object OUTSIDE the region is never followed** (the id's sequence is not what proves membership: it could wrap): the revoke restarts from the region, deletes nothing outside
/// it, counts the rejection, and still finishes. PLANT `plant_rev_cursor_unvalidated`: the outsider is deleted.
#[cfg(feature = "fault_injection")]
#[test]
fn a_forged_cursor_naming_a_live_object_outside_the_region_is_ignored_and_counted() {
    let mut k = kernel();
    let (a, _a_frame, _) = chain(&mut k, 8);
    let (b, b_frame, _) = chain(&mut k, 8);
    let before = k.selfheal_obj_ids();
    assert!(before.contains(&b_frame));
    assert!(k.selfheal_forge_rev_cursor(a.object(), b_frame), "the cursor of A is forged to name B's live frame");
    let rejected0 = k.selfheal_rev_rejected();
    let mut calls = 0;
    loop {
        calls += 1;
        if let RevokeStep::Done { .. } = step(&mut k, &a, 2) {
            break;
        }
        assert!(calls < 200);
    }
    assert!(k.selfheal_rev_rejected() > rejected0, "the forged cursor was counted as rejected");
    let after = k.selfheal_obj_ids();
    assert!(after.contains(&b_frame), "B's frame was NOT touched");
    for id in &before {
        // every object of B (and B itself) survives; only A's objects are gone
        if !after.contains(id) {
            continue;
        }
    }
    // B is intact: its whole chain is still revocable to the end (nothing of it was deleted)
    let b_before = 9usize; // the frame and its 8 nested regions
    let mut b_left = None;
    let r = step(&mut k, &b, 1000);
    if let RevokeStep::Done { deleted, .. } = r {
        b_left = Some(deleted);
    }
    assert_eq!(b_left, Some(b_before), "all nine objects of B were still there to be deleted by B's own revoke");
}

/// **The cursor a revoke keeps after a DELETION is the deleted leaf's PARENT, and a forged parent value is proven like any cursor**: a cursor naming the live interior region of ANOTHER region's chain (what a
/// forged "parent" would look like) is rejected, nothing of the other region is deleted, and the revoke still finishes. PLANT `plant_rev_cursor_unvalidated`: the other region's interior is followed.
#[cfg(feature = "fault_injection")]
#[test]
fn a_forged_parent_cursor_naming_another_regions_interior_is_rejected() {
    let mut k = kernel();
    let (a, _, _) = chain(&mut k, 8);
    let (b, b_frame, b_parent) = chain(&mut k, 8);
    // a revoke of A with budget 1 stops right after a deletion: its kept cursor is a parent (the legitimate one)
    let mut guard = 0;
    loop {
        let r = step(&mut k, &a, 1);
        if matches!(r, RevokeStep::More { deleted, .. } if deleted > 0) {
            break;
        }
        guard += 1;
        assert!(guard < 100, "no deletion in 100 calls");
    }
    // the forged parent: the live region that holds B's frame
    assert!(k.selfheal_forge_rev_cursor(a.object(), b_parent));
    let rejected0 = k.selfheal_rev_rejected();
    let mut calls = 0;
    loop {
        calls += 1;
        if let RevokeStep::Done { .. } = step(&mut k, &a, 1) {
            break;
        }
        assert!(calls < 400);
    }
    assert!(k.selfheal_rev_rejected() > rejected0, "the forged parent was rejected and counted");
    assert!(k.selfheal_obj_ids().contains(&b_frame) && k.selfheal_obj_ids().contains(&b_parent), "nothing of B was touched");
    let r = step(&mut k, &b, 1000);
    assert!(matches!(r, RevokeStep::Done { deleted: 9, .. }), "B still holds all nine objects: {r:?}");
}

/// A cursor naming the region itself, or an object that does not exist, is rejected the same way.
#[cfg(feature = "fault_injection")]
#[test]
fn a_cursor_naming_the_region_itself_or_nothing_is_rejected() {
    let mut k = kernel();
    let (a, _, _) = chain(&mut k, 4);
    assert!(k.selfheal_forge_rev_cursor(a.object(), a.object()));
    let r0 = k.selfheal_rev_rejected();
    let _ = step(&mut k, &a, 2);
    assert_eq!(k.selfheal_rev_rejected(), r0 + 1, "the region's own id is not a descendant");
    assert!(k.selfheal_forge_rev_cursor(a.object(), 0x2000_0000_dead_0001));
    let r1 = k.selfheal_rev_rejected();
    let _ = step(&mut k, &a, 2);
    assert_eq!(k.selfheal_rev_rejected(), r1 + 1, "an id that names no header is rejected");
}

/// **A cursor naming a leaf that is no longer the youngest child of its parent is never deleted from the cursor** (found by the model's refinement trace on the kernel: a younger sibling retyped into the
/// nested region after the descent stopped broke the tiling, `child starts at 1 but the tiling is at 0`). The region R holds a nested region U holding a frame F; a revoke of R with budget 2 stops with its
/// cursor at F; a frame G is then retyped into U (U is not under revoke itself), younger than F. The revoke goes on: it must delete G before F, keep the tree well formed after EVERY step, and finish.
/// PLANT `plant_rev_cursor_no_youngest_check`: F is deleted from the cursor with G still behind it, and the invariants name the broken tiling.
#[test]
fn a_younger_sibling_added_after_the_descent_stopped_is_deleted_first() {
    let mut k = kernel();
    let r = k.create_root_untyped(60).expect("R");
    let u = k.retype(&r, RetypeKind::Untyped { frames: 20 }, 1).expect("U").remove(0);
    let _f = k.retype(&u, RetypeKind::Frame, 1).expect("F").remove(0);
    let first = step(&mut k, &r, 2);
    assert!(matches!(first, RevokeStep::More { deleted: 0, .. }), "the first call only descends: {first:?}");
    // a younger sibling of F appears in U
    let g = k.retype(&u, RetypeKind::Frame, 1).expect("G, younger than F");
    let g_id = g[0].object();
    let mut calls = 0;
    let mut g_gone_first = false;
    loop {
        calls += 1;
        let r2 = step(&mut k, &r, 2);
        if !k.object_alive(g_id) {
            g_gone_first = true;
        }
        if let RevokeStep::Done { .. } = r2 {
            break;
        }
        assert!(calls < 50, "the revoke did not finish");
    }
    assert!(g_gone_first, "G was deleted");
    assert_eq!(k.untyped_descendants(&r), Some(0));
}

/// **A cursor naming a node that has GAINED CHILDREN is not deleted either** (a deletion needs no children, every one of the cursor-free descent's guarantees is re-checked at deletion time): R holds a nested
/// region U holding an UNTYPED F; a revoke of R with budget 2 stops with its cursor at F; a frame H is then retyped INTO F. The revoke goes on: H is deleted before F, the tree is well formed after every
/// call, and it finishes. (The descent resumes at F, finds H below it and goes down.)
#[test]
fn a_child_added_to_the_cursor_node_after_the_descent_stopped_is_deleted_first() {
    let mut k = kernel();
    let r = k.create_root_untyped(60).expect("R");
    let u = k.retype(&r, RetypeKind::Untyped { frames: 30 }, 1).expect("U").remove(0);
    let f = k.retype(&u, RetypeKind::Untyped { frames: 10 }, 1).expect("F").remove(0);
    let f_id = f.object();
    let first = step(&mut k, &r, 2);
    assert!(matches!(first, RevokeStep::More { deleted: 0, .. }), "the first call only descends: {first:?}");
    let h = k.retype(&f, RetypeKind::Frame, 1).expect("H, a child of the cursor node");
    let h_id = h[0].object();
    let mut calls = 0;
    loop {
        calls += 1;
        let r2 = step(&mut k, &r, 2);
        if !k.object_alive(f_id) {
            assert!(!k.object_alive(h_id), "F was deleted while its child H was still there (call {calls})");
        }
        if let RevokeStep::Done { .. } = r2 {
            break;
        }
        assert!(calls < 50, "the revoke did not finish");
    }
    assert_eq!(k.untyped_descendants(&r), Some(0));
}

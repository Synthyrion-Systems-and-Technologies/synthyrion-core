// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DESTROY-HEAP-1 kind B (cnode unit, F28D): the two edge behaviours of the counted revoke loops.**
//!   * An iteration cap BELOW the work (`revoke_ids_in` with a small `iters`) answers `More`, never a `Done` with descendants still in place, and later calls complete the revoke with the same final state as an
//!     uncapped one (the shipped cap, `REVOKE_ITERS_MAX`, is larger than every record and queued destruction of the kernel, so only a test can reach it).
//!   * A CORRUPTED ring that loops (a record that is its own child) answers `More` in bounded time; the unbounded `while let` of before spun forever. PLANT `plant_revoke_descent_unbounded` restores that loop: the
//!     test must then HANG, so it is run under a timeout and counts as RED.
use super::*;
use crate::RetypeKind;
use synthyrion_caps::{ObjKind, Rights};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.cnodeedge.test1synt.microkernel.cnodeedge.test1")
}

/// A kernel with an 8-slot CNode whose slot 0 holds an endpoint capability, and a 7-capability derivation tree under it: slots 1..=3 copied from 0, slots 4..=7 from 1, 1, 2, 4.
fn world() -> (Kernel, SealedCap, u64) {
    let mut k = kernel();
    // SPAWN-DEPRECATED-TESTS-1: the authorised spawn (an unconfined task), not the deprecated `spawn`
    let spawn_auth = k.sealed_spawn_cap(Rights::WRITE);
    let srv = k.spawn_authorized(&spawn_auth, false, 1).expect("a task");
    let ut = k.create_root_untyped(8).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("an 8-slot CNode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, Rights::READ.union(Rights::WRITE).union(Rights::GRANT), 0).expect("the initial capability");
    for s in 1..=3 {
        k.cnode_copy((&cn, s), (&cn, 0), Rights::ALL).unwrap();
    }
    for (d, s) in [(4, 1), (5, 1), (6, 2), (7, 4)] {
        k.cnode_copy((&cn, d), (&cn, s), Rights::ALL).unwrap();
    }
    let cn_id = k.cn(&cn, Rights::WRITE).expect("the CNode id");
    (k, cn, cn_id)
}

#[test]
fn an_iteration_cap_below_the_work_answers_more_and_later_calls_complete_the_revoke() {
    // the uncapped (shipped) revoke: one call, everything gone
    let (mut k, cn, cn_id) = world();
    assert_eq!(k.revoke_ids(cn_id, 0, usize::MAX), Ok(RevokeStep::Done { deleted: 7, work: 7 }), "an oversize budget with the shipped cap finishes the revoke in one call");
    assert!((1..8).all(|s| k.cnode_lookup(&cn, s).unwrap().is_none()));
    k.cspace_invariants().unwrap();
    // the same tree with an iteration cap of 2: More (never Done while work is left), and later calls complete it
    let (mut k, cn, cn_id) = world();
    let mut calls = 0;
    let mut deleted_total = 0usize;
    loop {
        calls += 1;
        assert!(calls < 20, "the capped revoke makes progress on every call");
        match k.revoke_ids_in(cn_id, 0, usize::MAX, 2).unwrap() {
            RevokeStep::More { deleted, remaining, .. } => {
                assert!(deleted <= 2, "a cap of 2 iterations deletes at most 2: {deleted}");
                assert!(remaining >= 1, "More always reports work left");
                deleted_total += deleted;
                k.cspace_invariants().unwrap();
            }
            RevokeStep::Done { deleted, .. } => {
                deleted_total += deleted;
                break;
            }
        }
    }
    assert!(calls > 1, "a cap below the work needs more than one call");
    assert_eq!(deleted_total, 7, "every descendant is deleted exactly once across the calls");
    assert!(k.cnode_lookup(&cn, 0).unwrap().is_some(), "the root stays");
    assert!((1..8).all(|s| k.cnode_lookup(&cn, s).unwrap().is_none()));
}

#[test]
fn a_looping_ring_answers_more_in_bounded_time_and_never_done() {
    let (mut k, _cn, cn_id) = world();
    let root = k.slot(cn_id, 0).unwrap().expect("the root record");
    let child = k.slot(cn_id, 1).unwrap().expect("a child record");
    // corrupt the tree so that the descent never reaches a childless record: the child is its own first child, its own youngest, its own sibling
    let l = k.tree_ro().links(child).expect("the child's links");
    assert_eq!(l.parent, root);
    assert!(k.tree().set_links(child, Links { parent: root, first: child, next: child, prev: child }));
    // a revoke step on the corrupted tree must END (bounded descent) and say there is more: never Done
    let r = k.revoke_ids(cn_id, 0, 3).unwrap();
    assert!(matches!(r, RevokeStep::More { .. }), "a looping ring answers More, got {r:?}");
    // and the descendant count of the corrupted tree is cut and reported INCOMPLETE
    let (_n, complete) = k.descendants_count(root);
    assert!(!complete, "a count over a looping ring is incomplete");
}

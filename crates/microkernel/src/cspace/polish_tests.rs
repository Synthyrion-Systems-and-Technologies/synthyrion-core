// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **POLISH-1 (POLISH-AFTER-PHASE1-1): the undo of a failed receive deletes its copies WITHOUT the destroy drain** (lane POLISH-1, 2026-12-03).
//! `uninstall_xfer` used to call `delete_ids`, whose `drain(CASCADE_PER_CALL)` the WCET bound charged 16 destroy units for, three times over (gate_receive 1.655e19, the heavy maximum of the ring). It now calls
//! `delete_ids_queued`: the same checks and the same delete, and a cascade it starts is QUEUED (the tick drains it), never run in the call. The world: a frame capability that is the SOLE capability to its frame, the
//! worst case for the undo (a copy of a held capability is never sole; if one were, the cascade is queued and the next drain runs it).
//!   1. `uninstall_xfer` empties the slot, answers `true`, and leaves the frame's destruction QUEUED (`pending_destruction() == 1`);
//!   2. the next drain finishes it (`pending_destruction() == 0`): the queue is resumable, nothing is lost;
//!   3. `delete_ids` (the entry of cs_delete / cnode_delete) still drains in its own call: `pending_destruction() == 0` straight after, so SEL4-CASCADE-KEEP-1 is untouched.
//! Plant `plant_uninstall_drains` (the undo runs the full `delete_ids`): test 1 goes RED (nothing left queued).
use super::InstallJournal;
use crate::{BootDevice, Kernel, RetypeKind, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};
use synthyrion_caps::Rights;

const D: u8 = 6;

/// A kernel whose root task holds ONE frame capability, in slot `at`: `(kernel, task, cnode object, slot index)`.
#[allow(deprecated)]
fn world() -> (Kernel, u64, usize) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.polish1.tests.1synt.microkernel.polish1.tests.1");
    let rt = k.boot_root_task(&[512usize], &[BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }], D).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let (t, at) = (rt.info.root_task, rt.info.first_free);
    assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Frame, 1, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    let (cn, idx) = k.cs_resolve(t, at as u64, D).expect("the new slot");
    assert!(k.cs_lookup(t, at as u64, D).expect("lookup").is_some(), "the frame capability is there (the test is not vacuous)");
    assert_eq!(k.pending_destruction(), 0);
    (k, cn, idx)
}

#[test]
fn the_undo_of_a_receive_leaves_a_cascade_queued_and_the_next_drain_finishes_it() {
    let (mut k, cn, idx) = world();
    let j = InstallJournal { cn, first: idx, mask: 1 };
    assert!(k.uninstall_xfer(&j), "the copy is gone");
    assert!(k.slot(cn, idx).expect("slot").is_none(), "the slot is empty");
    assert_eq!(k.pending_destruction(), 1, "the frame's destruction is QUEUED, not run, by the undo");
    let _ = k.drain(crate::CASCADE_PER_CALL);
    assert_eq!(k.pending_destruction(), 0, "the next drain finishes it: nothing is lost");
}

#[test]
fn delete_ids_still_drains_its_own_cascade() {
    let (mut k, cn, idx) = world();
    assert_eq!(k.delete_ids(cn, idx), Ok(()));
    assert_eq!(k.pending_destruction(), 0, "cs_delete / cnode_delete finish a cascade that fits their budget in the call (SEL4-CASCADE-KEEP-1)");
}

// ─────────────── drain_few: `drain(TICK_DESTROY_UNITS)` with the rounds that budget can use ───────────────

/// A kernel with `n` frame objects, each queued for destruction directly (their capabilities stay: only the number of destroys one call runs is under test).
fn queued_world(n: usize) -> Kernel {
    let mut k = Kernel::with_secret(*b"synt.microkernel.polish1.tests.2synt.microkernel.polish1.tests.2");
    let rt = k.boot_root_task(&[512usize], &[BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }], D).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let (t, at) = (rt.info.root_task, rt.info.first_free);
    assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Frame, n, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    let objs: Vec<u64> = (0..n).map(|i| k.cs_lookup(t, (at + i) as u64, D).unwrap().expect("a frame capability").object).collect();
    for o in &objs {
        k.queue_expand(*o);
    }
    assert_eq!(k.pending_destruction(), n, "n roots are queued (the test is not vacuous)");
    k
}

#[test]
fn drain_few_is_drain_of_the_tick_budget_on_every_queue_size() {
    for n in 1..=9usize {
        let (mut a, mut b) = (queued_world(n), queued_world(n));
        let da = a.drain(crate::selfheal_tick::TICK_DESTROY_UNITS);
        let db = b.drain_few();
        assert_eq!(da, db, "n = {n}: the same units done");
        assert_eq!(a.pending_destruction(), b.pending_destruction(), "n = {n}: the same work left queued");
        assert_eq!(a.destruction_work_done(), b.destruction_work_done(), "n = {n}: the same work counted");
    }
}

#[test]
fn drain_few_runs_several_destroys_in_one_call_and_leaves_the_rest_for_the_next() {
    let mut k = queued_world(7);
    let first = k.pending_destruction();
    assert_eq!(first, 7);
    let _ = k.drain_few();
    let left = k.pending_destruction();
    assert!(left < first && left > 0, "one call made progress and did not finish a queue longer than its budget (left {left})");
    // more than one destroy ran in the call: a one-round drain (the plant) leaves strictly more behind
    assert!(first - left >= 2, "the call ran at least two destroy rounds (first {first}, left {left})");
    for _ in 0..4 {
        let _ = k.drain_few();
    }
    assert_eq!(k.pending_destruction(), 0, "repeated calls finish the queue: nothing is lost");
}

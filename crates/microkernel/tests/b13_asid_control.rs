// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F21 U1 (lane KERNEL-VSPACE): the ASID CONTROL, disjoint PCID ranges, and what a dying pool owes. Host tests of the model kernel (NOT a hardware run).
//! Each test names the cargo feature (a PLANT, never shipped) that turns it RED: `cargo test -p microkernel --test b13_asid_control --features <plant>`.
//!
//! The defect these tests were written against (measured on Forge main 15faf3363, then fixed): pools made by a bare `retype` each counted PCIDs from 1, so the first space of pool A and
//! the first space of pool B both held PCID 1 and shared TLB entries.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use synthyrion_capauth::SealedCap;
use synthyrion_vmm::asid::SwitchKind;
use microkernel::{Kernel, ObjError, RetypeKind, RevokeStep};

fn kernel() -> Kernel {
    Kernel::with_secret_model_boot_reserve(*b"synt.microkernel.b13.asidctl.t01synt.microkernel.b13.asidctl.t01", microkernel::DEFAULT_MODEL_ARENA_FRAMES, ASID_TEST_BOOT_TASKS)
}

fn revoke_all(k: &mut Kernel, ut: &SealedCap) {
    for _ in 0..64 {
        if let Ok(RevokeStep::Done { .. }) = k.revoke_untyped_step(ut, 8) {
            return;
        }
    }
    panic!("revoke did not finish");
}

/// HEAPROW-INBOX unit 6: the parked tasks the tests make before any hand-off (one per space): more than the 16-task default.
const ASID_TEST_BOOT_TASKS: usize = microkernel::MAX_ASID_SPACES + 4;

/// A live address space rooted at `box_root` (one task placed in it, one frame mapped).
fn make_space(k: &mut Kernel, root_ut: &SealedCap, box_root: u64) -> u64 {
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    let f = k.retype(root_ut, RetypeKind::Frame, 1).expect("a frame");
    assert_eq!(k.map_frame(t, &f[0], 0x4000_0000, false, false, None), Ok(()));
    box_root
}

/// **The control is ONE object, and only a WRITE capability on it mints pools.** A second control is `Invalid`; a frame, a READ-only control, another kernel's control and a bare `retype` of
/// a pool are all refused; a refused mint leaves the PCID budget untouched. Planted faults: `plant_asid_control_twice` (a second control is made), `plant_asid_control_unchecked` (any
/// WRITE capability, here a frame, mints) -> RED.
#[test]
fn only_the_one_control_with_write_mints_pools() {
    let mut k = kernel();
    let root = k.create_root_untyped(1024).expect("region");
    assert_eq!(k.retype(&root, RetypeKind::AsidPool { pcids: 4 }, 1).err(), Some(ObjError::Invalid), "a bare retype cannot make a pool: it would pick no PCID range");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("the ASID control")[0];
    assert_eq!(k.retype(&root, RetypeKind::AsidControl, 1).err(), Some(ObjError::Invalid), "there is exactly one control");
    assert_eq!(k.retype(&root, RetypeKind::AsidControl, 2).err(), Some(ObjError::Invalid), "and not two from one call");

    let frame = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(k.asid_pool_make(&frame, &root, 4), Err(ObjError::Invalid), "a frame is not the control");
    assert_eq!(k.asid_pool_make(&ctl.attenuate(Rights::READ), &root, 4), Err(ObjError::Denied), "no WRITE on the control");
    let mut other = Kernel::with_secret(*b"synt.microkernel.b13.other.kern2synt.microkernel.b13.other.kern2");
    let oroot = other.create_root_untyped(16).expect("region");
    let octl = other.retype(&oroot, RetypeKind::AsidControl, 1).expect("control")[0];
    assert_eq!(k.asid_pool_make(&octl, &root, 4), Err(ObjError::Denied), "another kernel's control");
    let weak_ut = root.attenuate(Rights::READ);
    assert_eq!(k.asid_pool_make(&ctl, &weak_ut, 4), Err(ObjError::Denied), "no WRITE on the untyped");
    assert_eq!(k.asid_pool_make(&ctl, &root, 0), Err(ObjError::Invalid));
    assert_eq!(k.asid_pool_make(&ctl, &root, 4096), Err(ObjError::Invalid));

    // every refusal above left the whole budget: one pool of ALL 4,095 PCIDs still fits
    let _all = k.asid_pool_make(&ctl, &root, 4095).expect("the whole PCID space is still free");
    assert_eq!(k.asid_pool_make(&ctl, &root, 1), Err(ObjError::Exhausted), "no PCID left");
}

/// **Two pools never share a PCID; a dead pool's range comes back.** Pools of 4, 4 and 3 PCIDs: the spaces' hardware PCIDs lie in disjoint ranges (`1..=4`, `5..=8`, `9..=11`), the
/// 12th PCID is the pool boundary, freeing the middle pool lets a 4-PCID pool take exactly its range again, and a pool that does not fit anywhere is `Exhausted`. A failed
/// mint (the untyped is full) does not leak its range. Planted fault `plant_asid_ranges_overlap` (every pool starts at PCID 1) -> RED.
#[test]
fn pools_own_disjoint_pcid_ranges_and_a_dead_pools_range_returns() {
    let mut k = kernel();
    let root = k.create_root_untyped(1024).expect("region");
    let pool_ut = k.create_root_untyped_for(4, 4).expect("a small region for pools (control 0, pools 1 frame each)");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("control")[0];
    let p1 = k.asid_pool_make(&ctl, &root, 4).expect("p1");
    let mid_ut = k.create_root_untyped_for(2, 2).expect("region for the middle pool");
    let p2 = k.asid_pool_make(&ctl, &mid_ut, 4).expect("p2");
    let p3 = k.asid_pool_make(&ctl, &pool_ut, 3).expect("p3");
    let (a, b, c) = (make_space(&mut k, &root, 0xA000_0000), make_space(&mut k, &root, 0xB000_0000), make_space(&mut k, &root, 0xC000_0000));
    assert_eq!(k.asid_assign(&p1, a), Ok(()));
    assert_eq!(k.asid_assign(&p2, b), Ok(()));
    assert_eq!(k.asid_assign(&p3, c), Ok(()));
    for s in [a, b, c] {
        assert_eq!(k.asid_switch(s).map(|_| ()), Ok(()));
    }
    let (pa, pb, pc) = (k.asid_of_space(a).unwrap().asid, k.asid_of_space(b).unwrap().asid, k.asid_of_space(c).unwrap().asid);
    assert!((1..=4).contains(&pa) && (5..=8).contains(&pb) && (9..=11).contains(&pc), "ranges 1..=4, 5..=8, 9..=11: got {pa}, {pb}, {pc}");
    assert_ne!(pa, pb);
    assert_ne!(pb, pc);
    assert_ne!(pa, pc);

    // a mint that fails because the untyped is full leaks nothing: fill the 1-frame region left in `mid_ut`... then see the range still free
    let tiny = k.create_root_untyped_for(1, 1).expect("one frame");
    let _one = k.asid_pool_make(&ctl, &tiny, 1).expect("takes the only frame, PCID 12");
    assert_eq!(k.asid_pool_make(&ctl, &tiny, 2), Err(ObjError::Exhausted), "the untyped is full");
    // the failed mint took no range: the next free PCID after 12 is still 13, so a 4083-PCID pool (13..=4095) fits
    let rest = k.create_root_untyped_for(1, 1).expect("one frame");
    assert!(k.asid_pool_make(&ctl, &rest, 4083).is_ok(), "13..=4095 is free: the failed mint leaked no PCIDs");

    // free the middle pool: its range (5..=8) is exactly what a new 4-PCID pool gets
    revoke_all(&mut k, &mid_ut);
    let again_ut = k.create_root_untyped_for(1, 1).expect("one frame");
    let p2b = k.asid_pool_make(&ctl, &again_ut, 4).expect("the freed range");
    let b2 = make_space(&mut k, &root, 0xD000_0000);
    assert_eq!(k.asid_assign(&p2b, b2), Ok(()));
    assert_eq!(k.asid_switch(b2).map(|_| ()), Ok(()));
    assert!((5..=8).contains(&k.asid_of_space(b2).unwrap().asid), "the new pool took the freed range 5..=8");
    let full_ut = k.create_root_untyped_for(1, 1).expect("one frame");
    assert_eq!(k.asid_pool_make(&ctl, &full_ut, 1), Err(ObjError::Exhausted), "every PCID of 1..=4095 is owned");
    let _ = p2;
}

/// **A dying pool OWES a full TLB flush, and the next switch pays it.** Space `b` of a surviving pool holds a live PCID and would switch with no flush; a pool dies (its untyped is revoked);
/// the kernel says a flush is owed and the NEXT switch of ANY space (here `b`, which would have been `NoFlush`) answers `FlushAll`; once paid, `b` is `NoFlush` again and nothing is owed.
/// The dead pool's space has no switch decision any more (`Invalid`: the arch runs it as PCID 0 with a flush). Planted faults: `plant_asid_pool_delete_noflush` (nothing is owed),
/// `plant_asid_pool_delete_keeps` (the dead pool's space keeps its assignment) -> RED.
#[test]
fn a_dying_pool_owes_a_full_flush_and_the_next_switch_pays_it() {
    let mut k = kernel();
    let root = k.create_root_untyped(1024).expect("region");
    let dying_ut = k.create_root_untyped_for(2, 2).expect("the dying pool's region");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("control")[0];
    let live_pool = k.asid_pool_make(&ctl, &root, 4).expect("surviving pool");
    let dying = k.asid_pool_make(&ctl, &dying_ut, 4).expect("dying pool");
    let (a, b) = (make_space(&mut k, &root, 0xA000_0000), make_space(&mut k, &root, 0xB000_0000));
    assert_eq!(k.asid_assign(&dying, a), Ok(()));
    assert_eq!(k.asid_assign(&live_pool, b), Ok(()));
    assert_eq!(k.asid_switch(a), Ok(SwitchKind::FlushAsid));
    assert_eq!(k.asid_switch(b), Ok(SwitchKind::FlushAsid));
    assert_eq!(k.asid_switch(b), Ok(SwitchKind::NoFlush), "b holds a live PCID: no flush");
    assert!(!k.asid_flush_owed());

    revoke_all(&mut k, &dying_ut);
    assert!(k.asid_flush_owed(), "a pool died: a full TLB flush is owed");
    assert_eq!(k.asid_switch(a), Err(ObjError::Invalid), "the dead pool's space has no PCID: PCID 0 with a flush");
    assert_eq!(k.asid_of_space(a), None);
    assert_eq!(k.asid_switch(b), Ok(SwitchKind::FlushAll), "the flush is paid at the next switch, even by a space that would not need one");
    assert!(!k.asid_flush_owed(), "paid once");
    assert_eq!(k.asid_switch(b), Ok(SwitchKind::NoFlush), "and b keeps its PCID afterwards");
}

/// **A disposed address space leaves its pool; a NEW space on the same root number does not inherit its PCID.** Planted fault `plant_asid_dispose_keeps` (the assignment outlives the
/// space) -> RED: the new space is told it already belongs to a pool and, worse, would run under the old space's PCID.
#[test]
fn a_disposed_space_leaves_its_pool_and_a_reused_root_starts_clean() {
    let mut k = kernel();
    let root = k.create_root_untyped(1024).expect("region");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &root, 4).expect("pool");
    let a = make_space(&mut k, &root, 0xA000_0000);
    assert_eq!(k.asid_assign(&pool, a), Ok(()));
    assert_eq!(k.asid_switch(a), Ok(SwitchKind::FlushAsid));
    let old = k.asid_of_space(a).expect("a PCID").asid;
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    assert_eq!(k.dispose_authorized(&sb, a), Ok(true));
    assert_eq!(k.asid_of_space(a), None, "a disposed space holds no PCID");
    let a2 = make_space(&mut k, &root, 0xA000_0000);
    assert_eq!(a2, a, "the same root number, a new address space");
    assert_eq!(k.asid_assign(&pool, a2), Ok(()), "it is a new space: it joins a pool afresh");
    assert_eq!(k.asid_of_space(a2), None, "and holds no PCID until it first runs");
    assert!(k.asid_flush_owed(), "the disposal owes a full flush");
    assert_eq!(k.asid_switch(a2), Ok(SwitchKind::FlushAll), "its first switch pays the flush the disposal owed (a fresh PCID alone would be FlushAsid)");
    assert_ne!(k.asid_of_space(a2).unwrap().asid, old, "the dead space's PCID was not handed on");
}

/// **The assignment table is bounded and says so.** `MAX_ASID_SPACES` (1,024) spaces can be assigned; the next is `Exhausted`, and the one after a disposal succeeds.
/// Planted fault `plant_asid_spaces_unbounded` (no limit) -> RED.
#[test]
fn the_assignment_table_is_bounded_and_a_disposal_frees_a_row() {
    let mut k = kernel();
    let root = k.create_root_untyped(8192).expect("region");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &root, 8).expect("pool");
    let n = microkernel::MAX_ASID_SPACES as u64;
    for i in 0..n {
        let s = make_space(&mut k, &root, 0x1_0000_0000 + (i << 20));
        assert_eq!(k.asid_assign(&pool, s), Ok(()), "assignment {i}");
    }
    let extra = make_space(&mut k, &root, 0x1_0000_0000 + (n << 20));
    assert_eq!(k.asid_assign(&pool, extra), Err(ObjError::Exhausted), "the table is full");
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    assert_eq!(k.dispose_authorized(&sb, 0x1_0000_0000), Ok(true));
    assert_eq!(k.asid_assign(&pool, extra), Ok(()), "a disposal freed a row");
}

/// **The ASID objects' ids are disjoint from every other kernel object's** (the class `object_ranges.rs` guards: two kinds sharing an id means `revoke_object_caps` of one withdraws the other's
/// capabilities). The control, the pools and plain frames come from one counter in the `FRAME_OBJ_BASE` window, so their ids are distinct; revoking a pool's capabilities leaves the control, a frame,
/// and another pool alone. (The PCID ranges of section 6 are hardware identifiers, not object ids: their disjointness is `pools_own_disjoint_pcid_ranges_...`.)
/// Planted fault `plant_asid_pool_shares_id` (a pool takes the id of the object made just before it) -> RED.
#[test]
fn asid_objects_do_not_share_object_ids_with_frames_the_control_or_each_other() {
    let mut k = kernel();
    let root = k.create_root_untyped(1024).expect("region");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("control")[0];
    let p1 = k.asid_pool_make(&ctl, &root, 4).expect("p1");
    let p2 = k.asid_pool_make(&ctl, &root, 4).expect("p2");
    let f = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    let ids = [ctl.object(), p1.object(), p2.object(), f.object()];
    for i in 0..ids.len() {
        for j in i + 1..ids.len() {
            assert_ne!(ids[i], ids[j], "objects {i} and {j} share an object id");
        }
    }
    let a = make_space(&mut k, &root, 0xA000_0000);
    assert_eq!(k.asid_assign(&p2, a), Ok(()));
    k.revoke_object_caps(p1.object());
    let b = make_space(&mut k, &root, 0xB000_0000);
    assert_eq!(k.asid_assign(&p2, b), Ok(()), "revoking pool 1 revoked pool 2");
    assert!(k.asid_pool_make(&ctl, &root, 4).is_ok(), "revoking pool 1 revoked the control");
    assert_eq!(k.frame_size(&f), Some(synthyrion_vmm::bigpage::PageSize::K4), "revoking pool 1 revoked a frame");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! PROOF-CSPACE follow-up (A): what authority does a holder of a REDUCED-rights untyped capability get by retyping through it?
//!
//! The kernel's rule (objects.rs `retype_in_for`, cspace.rs `cs_retype_core`): retype needs a Memory capability with WRITE naming a live untyped; the new capability gets a FIXED set of
//! rights chosen by the KIND of object (a frame READ|WRITE|MAP, a notification and a CNode READ|WRITE, an untyped READ|WRITE|MAP|GRANT, ...), never a function of the rights of the
//! untyped capability. The boot interface (SYNTHYRION_KERNEL_INTERFACE_TCB_BOOT.md slot 5..) gives the root task untyped capabilities with READ|WRITE|MAP|GRANT.
//!
//! RETYPE-RIGHTS-CEILING-1 (owner 2026-11-10): the new capability's rights are the kind's rights INTERSECTED with the untyped capability's rights.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{Kernel, RetypeKind, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};

const D: u8 = 6; // the root CNode: 64 slots, no guard
const REDUCED: u64 = 40; // a WRITE-only copy of the second boot untyped
const NEW_FRAME: usize = 41;
const NEW_UNTYPED: usize = 42;
const NEW_NTFN: usize = 43;
const NEW_CNODE: usize = 44;

fn world() -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.retype.rights.1synt.microkernel.retype.rights.1");
    let rt = k.boot_root_task(&[16, 8], &[], D).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let root = rt.info.root_task;
    // the reduced capability: a copy of the second boot untyped (no children yet) with ONLY the WRITE right
    k.cs_copy(root, (REDUCED, D), ((SLOT_FIRST_UNTYPED + 1) as u64, D), Rights::WRITE).expect("copy with a WRITE-only mask");
    (k, root)
}

fn rights_at(k: &Kernel, root: u64, slot: usize) -> Rights {
    k.cs_lookup(root, slot as u64, D).expect("lookup").expect("a capability").rights
}

fn retype_all(k: &mut Kernel, root: u64) {
    let dest = (SLOT_ROOT_CNODE as u64, D);
    k.cs_retype(root, (REDUCED, D), RetypeKind::Frame, 1, dest, NEW_FRAME).expect("frame through the WRITE-only untyped");
    k.cs_retype(root, (REDUCED, D), RetypeKind::Untyped { frames: 2 }, 1, dest, NEW_UNTYPED).expect("untyped through the WRITE-only untyped");
    k.cs_retype(root, (REDUCED, D), RetypeKind::Notification, 1, dest, NEW_NTFN).expect("notification through the WRITE-only untyped");
    k.cs_retype(root, (REDUCED, D), RetypeKind::CNode { bits: 1 }, 1, dest, NEW_CNODE).expect("cnode through the WRITE-only untyped");
}

#[test]
fn a_write_only_untyped_is_really_write_only_and_retypes() {
    let (mut k, root) = world();
    assert_eq!(rights_at(&k, root, REDUCED as usize), Rights::WRITE, "the reduced capability holds exactly WRITE");
    retype_all(&mut k, root);
}

/// With the ceiling: the new capabilities carry the rights of their KIND INTERSECTED with the WRITE-only untyped's rights, i.e. WRITE and nothing else.  (The kind rights alone are pinned
/// by the full-rights control below.)
#[test]
fn objects_retyped_through_a_write_only_untyped_get_only_write() {
    let (mut k, root) = world();
    retype_all(&mut k, root);
    for slot in [NEW_FRAME, NEW_UNTYPED, NEW_NTFN, NEW_CNODE] {
        assert_eq!(rights_at(&k, root, slot), Rights::WRITE, "slot {slot}: kind rights INTERSECTED with the WRITE-only untyped");
    }
}

/// Control: through a FULL-rights untyped (the boot untyped), the kind's fixed rights come out whole, so the ceiling costs a full-rights holder nothing.
#[test]
fn objects_retyped_through_a_full_rights_untyped_get_the_kind_rights() {
    let (mut k, root) = world();
    let dest = (SLOT_ROOT_CNODE as u64, D);
    let full = (SLOT_FIRST_UNTYPED as u64, D);
    k.cs_retype(root, full, RetypeKind::Frame, 1, dest, NEW_FRAME).expect("frame");
    k.cs_retype(root, full, RetypeKind::Untyped { frames: 2 }, 1, dest, NEW_UNTYPED).expect("untyped");
    k.cs_retype(root, full, RetypeKind::Notification, 1, dest, NEW_NTFN).expect("notification");
    k.cs_retype(root, full, RetypeKind::CNode { bits: 1 }, 1, dest, NEW_CNODE).expect("cnode");
    let rw = Rights::READ.union(Rights::WRITE);
    assert_eq!(rights_at(&k, root, NEW_FRAME), rw.union(Rights::MAP), "a frame: READ+WRITE+MAP");
    assert_eq!(rights_at(&k, root, NEW_UNTYPED), rw.union(Rights::MAP).union(Rights::GRANT), "a child untyped: READ+WRITE+MAP+GRANT");
    assert_eq!(rights_at(&k, root, NEW_NTFN), rw, "a notification: READ+WRITE");
    assert_eq!(rights_at(&k, root, NEW_CNODE), rw, "a CNode: READ+WRITE");
}

/// A READ+WRITE untyped (no MAP, no GRANT) yields a frame without MAP: the ceiling is the intersection, not "WRITE or nothing".
#[test]
fn a_read_write_untyped_yields_no_map_and_no_grant() {
    let (mut k, root) = world();
    let rw = Rights::READ.union(Rights::WRITE);
    k.cs_copy(root, (45, D), ((SLOT_FIRST_UNTYPED + 1) as u64, D), rw).expect("copy READ+WRITE");
    let dest = (SLOT_ROOT_CNODE as u64, D);
    k.cs_retype(root, (45, D), RetypeKind::Frame, 1, dest, NEW_FRAME).expect("frame");
    k.cs_retype(root, (45, D), RetypeKind::Untyped { frames: 2 }, 1, dest, NEW_UNTYPED).expect("untyped");
    assert_eq!(rights_at(&k, root, NEW_FRAME), rw, "a frame without MAP");
    assert_eq!(rights_at(&k, root, NEW_UNTYPED), rw, "a child untyped without MAP and GRANT");
}

/// RETYPE-RIGHTS-CEILING-1 (owner 2026-11-10): no new capability has a right the untyped capability lacks.  It was RED before the fix (READ, MAP and GRANT appeared from a WRITE-only
/// untyped; raw log docs/proofs/RETYPE_RIGHTS_CEILING_RED_BEFORE_2026-11-10.txt).  PLANT `plant_retype_no_ceiling` turns it RED again.
#[test]
fn objects_retyped_through_a_reduced_untyped_never_exceed_the_untyped_capability() {
    let (mut k, root) = world();
    retype_all(&mut k, root);
    for slot in [NEW_FRAME, NEW_UNTYPED, NEW_NTFN, NEW_CNODE] {
        let r = rights_at(&k, root, slot);
        assert_eq!(r.intersection(Rights::WRITE), r, "slot {slot}: rights {r:?} exceed the WRITE-only untyped");
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **R13 (DEFER-HEAL-1): a delete that fails on the DESTROY path (`delete_node_dying`) does not heal inline; it CONTAINS the slot at once and the background capability scrub repairs or reports the rest** (lane F29-CAP, 2026-11-29).
//! A frame object has three capabilities (a ring of three); the sidecar cell of the third member fails its check words, so the delete of the middle member is REFUSED by the pre-flight (`a_bad_cell_refuses_the_delete_and_changes_nothing`). The destroy of that capability
//! (`delete_node_dying`) used to heal the cell and retry (up to four extra deletes); it now contains the slot: the capability is withdrawn, the call returns, and the scrub steps after it leave the audit clean.
//! Plant `plant_defer_heal_skips_containment` (neither heal nor containment): the capability survives the destroy, so the test goes RED.
use crate::{BootDevice, Kernel, RetypeKind, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};
use synthyrion_caps::Rights;

const D: u8 = 6;

#[allow(deprecated)]
fn world() -> (Kernel, u64, usize) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.deferheal.test1synt.microkernel.deferheal.test1");
    let rt = k.boot_root_task(&[512usize], &[BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }], D).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    (k, rt.info.root_task, rt.info.first_free)
}

fn root(i: usize) -> (u64, u8) {
    (i as u64, D)
}

#[cfg(feature = "fault_injection")]
#[test]
fn a_capability_whose_delete_fails_while_its_object_is_destroyed_is_contained_not_healed_inline() {
    let (mut k, t, at) = world();
    assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Frame, 1, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    assert_eq!(k.cs_copy(t, root(at + 1), root(at), Rights::ALL), Ok(()));
    assert_eq!(k.cs_copy(t, root(at + 2), root(at), Rights::ALL), Ok(()));
    let o = k.selfheal_born_objects().into_iter().find(|o| k.selfheal_born_members(*o).len() == 3).expect("a ring of three");
    let m = k.selfheal_born_members(o);
    assert!(k.selfheal_inject_born_cell(m[2], 0, 3), "the cell of the third member is flipped");
    // control: the ordinary delete is refused (the test is not vacuous: the dying delete below has a failing first attempt to deal with)
    assert!(k.cs_delete(t, root(at + 1)).is_err(), "the pre-flight refuses the delete of the middle member");
    assert!(k.cs_lookup(t, (at + 1) as u64, D).unwrap().is_some(), "the capability is still there");
    // the destroy path: the first delete fails again and the slot is contained
    k.delete_node_dying(m[1]);
    // AT ONCE, before any scrub step: the containment job holds the capability (`contain_holds`), so every operation that names it is refused `Busy`
    assert_eq!(k.cs_copy(t, root(at + 5), root(at + 1), Rights::ALL), Err(crate::CsError::Busy), "the capability is refused at once, before the cleanup");
    // the cleanup: the scrub steps finish the job and the slot is empty
    for _ in 0..16 {
        k.selfheal_step(8192);
    }
    assert!(k.cs_lookup(t, (at + 1) as u64, D).unwrap().is_none(), "the capability is withdrawn by the containment job");
    k.cspace_invariants().expect("the scrub leaves the audit clean");
}

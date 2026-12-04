// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE REGION BOOKKEEPING IS A RING OF CAPABILITY SLOTS, NOT A HEAP MAP** (HEAP-C unit 2b, `cspace/bornring.rs`). "Which capabilities keep object `o` alive" was a heap `BTreeMap<object, Vec<id>>`
//! with two copies of each list (`BornMap`); it is now a circular doubly linked ring through a 16-byte sidecar cell in each capability's own slot, plus one word in the object's header. What this file
//! shows, on a kernel booted over the modelled arena:
//!   * copy, move and delete of a capability that is NOT the last allocate NOTHING (the counting allocator sees zero allocations): no map node, no `Vec`;
//!   * the last-capability rule counts the RING: with two capabilities to an object that has live children, deleting one is allowed and deleting the other (now the only one) is refused;
//!   * a copy, a move and a delete leave the ring and the capability records in agreement (`cspace_invariants` audits every ring against the records);
//!   * the sidecar cell of a capability that went is free again (nothing is left in a ring that no record explains).
//! Planted faults (cargo features of microkernel, never shipped): `plant_born_alloc` (the ring insert allocates) -> `copy_move_and_delete_allocate_nothing` RED; `plant_born_sole_wrong` (a ring of two counts
//! as one capability) -> `the_last_capability_rule_counts_the_ring` RED; `plant_born_remove_keeps_cell` / `plant_born_move_keeps_old` (a removal or a move leaves its old cell in the ring) ->
//! `a_copy_a_move_and_a_delete_leave_the_ring_and_the_records_in_agreement` RED.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_caps::Rights;
use microkernel::{BootDevice, CsError, Kernel, RetypeKind, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const D: u8 = 6;

/// A booted kernel, the root task, and the first free slot.
fn world() -> (Kernel, u64, usize) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.born.ring.v0001synt.microkernel.born.ring.v0001");
    let rt = k.boot_root_task(&[512usize], &[BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }], D).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    (k, rt.info.root_task, rt.info.first_free)
}

fn root(i: usize) -> (u64, u8) {
    (i as u64, D)
}

/// **Copy, move and delete (not the last capability) allocate nothing.**
/// Planted fault `plant_born_alloc` -> RED.
#[test]
fn copy_move_and_delete_allocate_nothing() {
    let (mut k, t, at) = world();
    assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Frame, 1, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    // warm-up: the first operations may touch lazily built state of the test kernel
    assert_eq!(k.cs_copy(t, root(at + 1), root(at), Rights::ALL), Ok(()));
    assert_eq!(k.cs_delete(t, root(at + 1)), Ok(()));
    let (r, c) = synthyrion_testalloc::measure(|| k.cs_copy(t, root(at + 2), root(at), Rights::ALL));
    assert_eq!(r, Ok(()));
    assert_eq!(c.allocs, 0, "a copy allocated {} times", c.allocs);
    let (r, c) = synthyrion_testalloc::measure(|| k.cs_move(t, root(at + 3), root(at + 2)));
    assert_eq!(r, Ok(()));
    assert_eq!(c.allocs, 0, "a move allocated {} times", c.allocs);
    let (r, c) = synthyrion_testalloc::measure(|| k.cs_delete(t, root(at + 3)));
    assert_eq!(r, Ok(()));
    assert_eq!(c.allocs, 0, "a delete of a capability that is not the last allocated {} times", c.allocs);
    k.cspace_invariants().expect("the audit holds");
}

/// **The last-capability rule counts the ring.** An untyped capability whose object has a live child, copied once: deleting the copy is allowed (two capabilities keep the object alive); deleting
/// the original, now the only one, is REFUSED (it would destroy a region that still has live objects in one call).
/// Planted fault `plant_born_sole_wrong` -> RED.
#[test]
fn the_last_capability_rule_counts_the_ring() {
    let (mut k, t, at) = world();
    assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Untyped { frames: 16 }, 1, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    assert_eq!(k.cs_copy(t, root(at + 2), root(at), Rights::ALL), Ok(()), "a second capability to the region (a capability with children is not copied)");
    assert_eq!(k.cs_retype(t, root(at), RetypeKind::Frame, 1, (SLOT_ROOT_CNODE as u64, D), at + 1), Ok(()), "a live child of the new region");
    assert_eq!(k.cs_delete(t, root(at + 2)), Ok(()), "two capabilities keep the region alive: deleting one is allowed");
    assert_eq!(k.cs_delete(t, root(at)), Err(CsError::Invalid), "the only one left, with a live child: refused");
    k.cspace_invariants().expect("the audit holds");
}

/// **A copy, a move and a delete leave the ring and the capability records in agreement**, and a deleted capability leaves no cell in a ring (the audit checks every cell of every CNode against the
/// records). Planted faults `plant_born_remove_keeps_cell`, `plant_born_move_keeps_old` -> RED.
#[test]
fn a_copy_a_move_and_a_delete_leave_the_ring_and_the_records_in_agreement() {
    let (mut k, t, at) = world();
    assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Frame, 2, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    for i in 0..4 {
        assert_eq!(k.cs_copy(t, root(at + 2 + i), root(at), Rights::ALL), Ok(()));
        k.cspace_invariants().unwrap_or_else(|e| panic!("after copy {i}: {e}"));
    }
    assert_eq!(k.cs_move(t, root(at + 8), root(at + 3)), Ok(()));
    k.cspace_invariants().unwrap_or_else(|e| panic!("after the move: {e}"));
    assert_eq!(k.cs_move(t, root(at + 9), root(at + 2)), Ok(()), "the first member of the ring moves");
    k.cspace_invariants().unwrap_or_else(|e| panic!("after the move of the first member: {e}"));
    for s in [at + 4, at + 8, at + 9] {
        assert_eq!(k.cs_delete(t, root(s)), Ok(()), "slot {s}");
        k.cspace_invariants().unwrap_or_else(|e| panic!("after deleting slot {s}: {e}"));
    }
    #[cfg(feature = "fault_injection")]
    {
        let objs = k.selfheal_born_objects();
        let lens: Vec<usize> = objs.iter().map(|o| k.selfheal_born_members(*o).len()).collect();
        assert!(lens.contains(&1) && lens.contains(&2), "the first frame keeps the original and one copy alive, the second its only capability: {lens:?}");
    }
}

/// **A cell that fails its check words (a seal failure) REFUSES the delete and changes nothing**: the neighbour of the capability's slot in the ring does not read, so the delete is refused
/// whole (the capability stays, its record intact); after the scrubber has rebuilt the ring the delete is made and the audit holds.
/// Planted fault `plant_born_ring_unchecked` (the pre-flight is skipped: the record goes, the ring edit then cannot be made) -> RED.
#[cfg(feature = "fault_injection")]
#[test]
fn a_bad_cell_refuses_the_delete_and_changes_nothing() {
    let (mut k, t, at) = world();
    assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Frame, 1, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    assert_eq!(k.cs_copy(t, root(at + 1), root(at), Rights::ALL), Ok(()));
    assert_eq!(k.cs_copy(t, root(at + 2), root(at), Rights::ALL), Ok(()));
    let o = k.selfheal_born_objects().into_iter().find(|o| k.selfheal_born_members(*o).len() == 3).expect("a ring of three");
    let m = k.selfheal_born_members(o);
    assert!(k.selfheal_inject_born_cell(m[2], 0, 3), "the cell of the third member is flipped");
    assert_eq!(k.cs_delete(t, root(at + 1)), Err(CsError::Invalid), "the middle member's neighbour does not read: refused");
    assert!(k.cs_lookup(t, (at + 1) as u64, D).unwrap().is_some(), "the capability is still there");
    for _ in 0..3 {
        k.selfheal_step(8192);
    }
    assert_eq!(k.cs_delete(t, root(at + 1)), Ok(()), "after the ring was rebuilt");
    k.cspace_invariants().expect("the audit holds");
}

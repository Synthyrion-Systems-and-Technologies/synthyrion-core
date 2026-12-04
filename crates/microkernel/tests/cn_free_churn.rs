// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **CNFREE-1: CNode create-and-destroy churn grows NO kernel heap.** The CNode table index allocator kept the indices of destroyed CNodes in a growing `Vec<u16>`: kernel heap state (F6/F7) and an
//! allocating `push` no WCET row can cost. It is now an intrusive free list over a link table allocated ONCE at construction (`cspace/cnfree.rs`). This test is the gate:
//!   * a kernel is warmed with ONE create-and-destroy round (so every container that is legitimately allocated on first use is already allocated);
//!   * then 48 CNodes are made and ALL destroyed together (so 48 indices come back at once: the old `Vec` had to grow to hold them) and one more CNode is made (which takes the indices back);
//!   * the heap bytes that round leaves live must be ZERO.
//! The CONTROL is the unit test of `cnfree.rs` (the list is a LIFO exactly like the `Vec`, differential over 20,000 operations). Planted: `plant_cn_free_vec_push` (every index given back is also
//! pushed on a growing `Vec`) must turn this RED on heap growth.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use microkernel::{Kernel, PhysMem, RetypeKind, RevokeStep, FRAME_ARENA_BASE};
use std::cell::RefCell;
use std::rc::Rc;

const ARENA_FRAMES: usize = 4096;
const REGION: usize = 512;

/// A preallocated RAM window over the whole arena: the kernel's object memory lives HERE, not in the kernel heap (allocated before any measurement).
#[derive(Clone)]
struct Ram(Rc<RefCell<Vec<u64>>>);

impl Ram {
    fn new() -> Self {
        Ram(Rc::new(RefCell::new(vec![0u64; ARENA_FRAMES * 512])))
    }
    fn index(pa: u64) -> Option<usize> {
        let off = pa.checked_sub(FRAME_ARENA_BASE)?;
        (off % 8 == 0 && off < ARENA_FRAMES as u64 * 4096).then_some((off / 8) as usize)
    }
}

impl PhysMem for Ram {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        Self::index(pa).map(|i| self.0.borrow()[i])
    }
    fn read(&self, _pa: u64, _out: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if data.len() == 8 && pa % 8 == 0 {
            let Some(i) = Self::index(pa) else { return false };
            self.0.borrow_mut()[i] = u64::from_le_bytes(data.try_into().unwrap_or([0; 8]));
            return true;
        }
        false
    }
}

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

fn windowed_kernel() -> Kernel {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.cnfree.churn.01synt.microkernel.cnfree.churn.01", ARENA_FRAMES);
    assert!(k.attach_object_memory(Box::new(Ram::new())).is_ok(), "the window attaches before any object exists");
    k
}

/// `n` CNodes, all destroyed together (their region revoked), then one more CNode (which takes the indices back). Returns how many were made and whether the one made afterwards succeeded.
fn round(k: &mut Kernel, ut: &synthyrion_capauth::SealedCap, n: usize) -> (usize, bool) {
    let mut made = 0usize;
    for _ in 0..n {
        if k.retype(ut, RetypeKind::CNode { bits: 1 }, 1).is_ok() {
            made += 1;
        }
    }
    for _ in 0..10_000 {
        match k.revoke_untyped_step(ut, 64) {
            Ok(RevokeStep::Done { .. }) => break,
            Ok(RevokeStep::More { .. }) => {}
            Err(e) => panic!("the revoke of the region failed: {e:?}"),
        }
    }
    for _ in 0..64 {
        if let Ok(RevokeStep::Done { deleted: 0, .. }) = k.destroy_step(256) {
            break;
        }
    }
    let again = k.retype(ut, RetypeKind::CNode { bits: 1 }, 1).is_ok();
    (made, again)
}

#[test]
fn creating_and_destroying_many_cnodes_together_keeps_no_heap() {
    let mut k = windowed_kernel();
    let ut = k.create_root_untyped(REGION).expect("a region");
    // warm: ONE create-and-destroy round, so what is allocated on first use is already allocated
    let _ = round(&mut k, &ut, 1);
    let ((made, again), c) = synthyrion_testalloc::measure(|| round(&mut k, &ut, 48));
    println!("CNFREE churn: {made} CNodes made and destroyed together, live heap left by the round: {} B, a CNode made afterwards: {again}", live(&c));
    assert!(made >= 40, "the churn made only {made} CNodes: it does not exercise the free list");
    assert_eq!(live(&c), 0, "CNode create/destroy churn left {} live heap bytes: a CNode index list allocates (CNFREE-1)", live(&c));
    assert!(again, "a CNode can be made again after the churn");
}

/// A CNode can be made again right after its region was revoked and the CNode destroyed (no heap measured here): the index of the destroyed CNode comes back ONCE. Found by the old-tree run of the
/// churn test (2026-11-25): on the growing `Vec` the same index could be pushed twice (the teardown end and the object table's notice), so a second CNode could be handed an index that was still in use.
#[test]
fn a_cnode_can_be_made_again_after_its_region_was_revoked() {
    let mut k = windowed_kernel();
    let ut = k.create_root_untyped(REGION).expect("a region");
    for round_no in 0..3 {
        let (made, again) = round(&mut k, &ut, 4);
        assert_eq!(made, 4, "round {round_no}: four CNodes");
        assert!(again, "round {round_no}: a CNode can be made after the region was revoked");
    }
}

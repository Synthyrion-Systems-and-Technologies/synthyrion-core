// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **COPY, MINT AND MOVE OF A CAPABILITY ALLOCATE NOTHING** (lane F29-CNODE, 2026-11-21; ruling F29-PENDING-PLAN-1 "rewrite in source where a row would be fake"). `derive_ids` (the body of
//! copy and mint) refuses to copy an UNTYPED region that still has live objects (seL4 `ensureNoChildren`); it used to ask `has_live_children`, which built the region's whole children `Vec`
//! first (a heap allocation per child plus the Vec): a kernel call touched the kernel heap just to answer yes or no. It is now a counted walk that keeps nothing.
//! This test counts the kernel's heap allocations with the workspace's counting allocator while a copy of an untyped capability that HAS children (refused) and one that has none (allowed) run,
//! and requires ZERO for both, and that the answers are unchanged.
//! Planted fault `plant_f29_derive_allocates` (the allocating children list is built again first) -> RED by name.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_caps::Rights;
use microkernel::{BootDevice, CsError, Kernel, RetypeKind, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const D: u8 = 6;

/// A booted kernel whose root holds an untyped capability with `kids` Frame capabilities derived from it; the id of the root task and the first free slot after the kids.
fn world(kids: usize) -> (Kernel, u64, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.derive.noalloc1synt.microkernel.derive.noalloc1");
    let rt = k.boot_root_task(&[512usize], &[BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }], D).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let t = rt.info.root_task;
    let at = rt.info.first_free;
    if kids > 0 {
        assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Frame, kids, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    }
    (k, t, (at + kids) as u64)
}

/// **A copy of an untyped capability allocates nothing**: refused (`Invalid`) while the region has a live object, allowed when it has none.
#[test]
fn a_copy_of_an_untyped_capability_allocates_nothing_with_or_without_live_children() {
    // with 5 live children: the copy is refused, and the refusal costs no heap
    let (mut k, t, free) = world(5);
    let _warm = synthyrion_testalloc::measure(|| k.cs_copy(t, (free, D), (SLOT_FIRST_UNTYPED as u64, D), Rights::ALL));
    let (r, c) = synthyrion_testalloc::measure(|| k.cs_copy(t, (free, D), (SLOT_FIRST_UNTYPED as u64, D), Rights::ALL));
    assert_eq!(r, Err(CsError::Invalid), "a region with live objects is not copied (ensureNoChildren)");
    assert_eq!((c.allocs, c.bytes_allocated), (0, 0), "the refusal must not build the children list");
    // with none: the copy is made, and it costs no heap either
    let (mut k0, t0, free0) = world(0);
    let (r0, c0) = synthyrion_testalloc::measure(|| k0.cs_copy(t0, (free0, D), (SLOT_FIRST_UNTYPED as u64, D), Rights::ALL));
    assert_eq!(r0, Ok(()), "a region with no objects is copyable");
    assert_eq!((c0.allocs, c0.bytes_allocated), (0, 0), "the copy of an untyped capability must not touch the kernel heap");
}

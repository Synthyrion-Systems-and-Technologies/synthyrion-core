// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A REGION'S "IMPORTED" MARK LIVES IN ITS OWN RECORD (F6F7-RESIDUAL-OWNERS-1, F28d).**
//!
//! `Spaces.imported` was a kernel `BTreeSet<(root, virt)>`: a heap table holding one entry of mapping state per share-attached region (KM6-D1: a region gained through the share door has no
//! re-share right). The mark is now bit 5 of the region's own record word in the mapper's charged record frame: born with the region, dead with it, no separate set to keep in step.
//!
//! 1. attaching shares, being refused a re-share and letting go leave the kernel heap EXACTLY as it was (RED on the old tree: the set's node stays held while the region lives);
//! 2. the mark is the region's: an unmapped imported region's address, mapped again with the caller's own memory, may be published (the mark died with the record);
//! 3. the right is still refused while the region lives (the KM6-D1 behaviour, unchanged).
//!
//! Planted faults: `plant_imported_heap_set` (a heap entry per attach) turns part 1 RED; `plant_imported_mark_dropped` (the record is born unmarked) turns part 3 RED.
mod kmath_admit;

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_appreg::KernelAdmit;
use synthyrion_caps::Rights;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::KernelPlace;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use kmath_admit::sandboxed;
use microkernel::{Kernel, MAP_MODE_ANON, MAP_MODE_SHARE_ATTACH, MAP_MODE_SHARE_PUBLISH};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const PAGE: u64 = 4096;

struct Fx {
    k: Kernel,
    boxes: Vec<SessionBox>,
}

fn fx() -> Fx {
    let k = Kernel::with_secret(*b"synt.microkernel.c6.findings.v01synt.microkernel.c6.findings.v01");
    let mut sb = Sandboxer::new(DirId(1));
    let res = ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 };
    let boxes = (0..3).map(|_| sb.open_session(&[Permission::Storage], &[Permission::Storage], res)).collect();
    Fx { k, boxes }
}

fn place(f: &mut Fx, b: usize) -> u64 {
    let id = f.k.spawn_admitted(sandboxed(), 1);
    assert!(f.k.place(id, &f.boxes[b].placement().expect("live box")));
    id
}

fn call(k: &mut Kernel, id: u64, args: [u64; 4]) -> SysResult {
    let cap = k.sealed_task_cap(id, Rights::MAP);
    k.syscall_sealed(id, SealedRequest { call: Syscall::MapMemory, cap, args })
}

fn unmap(k: &mut Kernel, id: u64, virt: u64) -> SysResult {
    let cap = k.sealed_task_cap(id, Rights::MAP);
    k.syscall_sealed(id, SealedRequest { call: Syscall::Unmap, cap, args: [virt, 0, 0, 0] })
}

fn share(k: &mut Kernel, owner: u64, virt: u64, peer: u64) -> u64 {
    match call(k, owner, [virt, PAGE, MAP_MODE_SHARE_PUBLISH, peer]) {
        SysResult::Ok(id) => id,
        other => panic!("publish: {other:?}"),
    }
}

/// One owner -> peer hand-over at `virt`: the owner maps a page and publishes it, the peer attaches it at `at`.
fn hand_over(f: &mut Fx, owner: u64, peer: u64, virt: u64, at: u64) {
    assert_eq!(call(&mut f.k, owner, [virt, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(virt));
    let sid = share(&mut f.k, owner, virt, peer);
    assert_eq!(call(&mut f.k, peer, [at, PAGE, MAP_MODE_SHARE_ATTACH, sid]), SysResult::Ok(at));
}

#[test]
fn attaching_and_refusing_a_reshare_leave_the_kernel_heap_exactly_as_it_was() {
    let mut f = fx();
    let (a, b, c) = (place(&mut f, 0), place(&mut f, 1), place(&mut f, 2));
    // WARM everything the path touches, and KEEP the first imported region attached: the table page of each tree's range (one new table costs 8,192 B of the HOST table-frame emulation,
    // row `tablemem.rs|KTableMem|frames` MIRROR, measured: a map into a new 2 MiB range holds 8,192 B, the next page of the same range 0 B), the peer's tree, the first node of any container.
    hand_over(&mut f, a, b, 0x4000, 0x800000);
    assert_eq!(call(&mut f.k, b, [0x800000, PAGE, MAP_MODE_SHARE_PUBLISH, c]), SysResult::Denied);
    // one set node holds 11 entries: the measured block adds TWENTY imported regions to the one kept, so the old set had to take a second node
    let ((), counts) = synthyrion_testalloc::measure(|| {
        for i in 1..=20u64 {
            hand_over(&mut f, a, b, 0x100000 + i * PAGE, 0x800000 + i * PAGE);
            assert_eq!(call(&mut f.k, b, [0x800000 + i * PAGE, PAGE, MAP_MODE_SHARE_PUBLISH, c]), SysResult::Denied);
        }
    });
    let live = counts.bytes_allocated as i64 - counts.bytes_deallocated as i64;
    // the control: the same counter DOES see an allocation, so a zero below is a measurement and not a counter that was never fed
    let (_, control) = synthyrion_testalloc::measure(|| std::mem::forget(std::hint::black_box(Box::new([7u64; 16]))));
    assert!(control.bytes_allocated >= 128, "the counting allocator is installed and sees a 128-byte allocation");
    println!("twenty share hand-overs + refused re-shares: {} B allocated, {} B released, {live} B held", counts.bytes_allocated, counts.bytes_deallocated);
    assert_eq!(live, 0, "an imported region left {live} bytes on the kernel heap: its mark is not in its record");
    assert_eq!(f.k.object_memory_faults(), 0);
}

#[test]
fn the_mark_dies_with_the_region_and_is_refused_while_it_lives() {
    let mut f = fx();
    let (a, b, c) = (place(&mut f, 0), place(&mut f, 1), place(&mut f, 2));
    hand_over(&mut f, a, b, 0x4000, 0x8000);
    assert_eq!(call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_SHARE_PUBLISH, c]), SysResult::Denied, "an attached page carries no re-share right");
    assert_eq!(f.k.share_count(), 0, "refused AND no share lodged");
    // the region goes (and with it its record and its mark); B's OWN memory at the same address is B's to share
    assert_eq!(unmap(&mut f.k, b, 0x8000), SysResult::Ok(PAGE));
    assert_eq!(call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x8000));
    let own = share(&mut f.k, b, 0x8000, c);
    assert_eq!(call(&mut f.k, c, [0xC000, PAGE, MAP_MODE_SHARE_ATTACH, own]), SysResult::Ok(0xC000));
    // and C, who holds B's page through the door, may not pass it on either
    assert_eq!(call(&mut f.k, c, [0xC000, PAGE, MAP_MODE_SHARE_PUBLISH, a]), SysResult::Denied);
    assert_eq!(f.k.object_memory_faults(), 0);
}

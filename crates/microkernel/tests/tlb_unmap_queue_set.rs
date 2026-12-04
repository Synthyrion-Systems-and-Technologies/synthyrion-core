// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! **THE SET OF TLB INVALIDATIONS AN `Unmap` SYSTEM CALL QUEUES, PAGE FOR PAGE** (F28d, ASID control state in its frames). The queue is words in the control's frames now, reached through the object-memory window; the
//! `Unmap` arm therefore queues AFTER its walk of the page tree (the tree's borrow held the window) instead of inside it. This test pins WHAT is queued, so the move cannot have changed it: for a region of eight pages
//! mapped by `MapMemory` and removed by one `Unmap`, the drained queue is EXACTLY the eight `(hardware PCID, virtual address)` pairs of the present pages, in ascending address order, for a pooled space (its PCID) and for a
//! space with no PCID (PCID 0), with no flush-all and nothing left in the queue. It is written from the outside (the public drain and the public PCID query) and passes unchanged on the code BEFORE the move (main) and after it.
//!
//! Planted faults: `plant_tlb_syscall_unmap_drops_one` (the first page's invalidation is never queued) and `plant_tlb_syscall_unmap_unrecorded` (none is) -> RED by name.
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_caps::{Cap, ObjKind, Rights};
use microkernel::{Kernel, RetypeKind, TlbInval};

const PAGE: u64 = 4096;
const VA: u64 = 0x6000_0000;
const PAGES: u64 = 8;

fn task_in(k: &mut Kernel, ut: &synthyrion_capauth::SealedCap, box_root: u64) -> u64 {
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    // the address space exists once something is mapped: one anchor page away from the region
    let anchor = k.retype(ut, RetypeKind::Frame, 1).expect("anchor frame")[0];
    assert_eq!(k.map_frame(t, &anchor, 0x7FFF_0000, true, false, None), Ok(()));
    t
}

fn syscall(k: &mut Kernel, t: u64, call: Syscall, args: [u64; 4]) -> SysResult {
    k.syscall(t, Request { call, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args })
}

fn drain(k: &mut Kernel) -> (Vec<TlbInval>, bool) {
    let mut buf = [TlbInval::default(); 32];
    let d = k.take_tlb_invalidations(&mut buf);
    (buf[..d.n].to_vec(), d.flush_all)
}

/// **The drained set is the present pages, exactly.**
#[test]
fn an_unmap_queues_exactly_the_invalidation_of_each_present_page_in_address_order() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.tlb.queue.set.1synt.microkernel.tlb.queue.set.1");
    let ut = k.create_root_untyped(4096).expect("region");
    let ctl = k.retype(&ut, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &ut, 2).expect("pool");
    let a = task_in(&mut k, &ut, 0xA000_0000);
    let c = task_in(&mut k, &ut, 0xC000_0000);
    assert_eq!(k.asid_assign(&pool, 0xA000_0000), Ok(()));
    // the pooled space runs once, so it holds a PCID
    assert!(k.asid_switch(0xA000_0000).is_ok(), "the pooled space switches in and gets its PCID");
    for (task, root, pooled) in [(a, 0xA000_0000u64, true), (c, 0xC000_0000u64, false)] {
        assert_eq!(syscall(&mut k, task, Syscall::MapMemory, [VA, PAGES * PAGE, 0, 0]), SysResult::Ok(VA), "the region maps");
        let want_pcid = k.asid_unmap_invalidation(root).expect("the space has a PCID to invalidate (0 for a space with no pool)");
        assert_eq!(want_pcid == 0, !pooled, "a pooled space holds a non-zero PCID, a space with no pool runs as PCID 0");
        let _ = drain(&mut k); // whatever the mapping queued is not the question
        assert_eq!(syscall(&mut k, task, Syscall::Unmap, [VA, 0, 0, 0]), SysResult::Ok(PAGES * PAGE), "the whole region is unmapped by one call");
        let (got, flush_all) = drain(&mut k);
        let want: Vec<TlbInval> = (0..PAGES).map(|i| TlbInval { pcid: want_pcid, vaddr: VA + i * PAGE }).collect();
        assert!(!flush_all, "task {task}: nothing overflowed");
        assert_eq!(got, want, "task {task}: the queue is exactly the eight pages' invalidations, in address order, under the space's PCID");
        let (again, _) = drain(&mut k);
        assert!(again.is_empty(), "task {task}: the drain emptied the queue");
    }
}

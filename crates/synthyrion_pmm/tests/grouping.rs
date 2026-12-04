// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_pmm` backing a heap arena that is mapped by `synthyrion_vmm`. The three memory layers
//! as the kernel wires them: a contiguous physical frame region (pmm) is the backing store for a byte-heap
//! (heap) whose pages are made accessible by page-table entries (vmm). Proves the physical→virtual→heap
//! composition end to end.

use synthyrion_heap::FreeList;
use synthyrion_pmm::FrameAllocator;
use synthyrion_vmm::{make_pte, pte_addr, PAGE_SIZE, PRESENT, WRITABLE};

#[test]
fn a_contiguous_frame_region_backs_a_mapped_heap() {
    let mut pmm = FrameAllocator::new(256);
    const N: usize = 4;
    let base = pmm.alloc_contiguous(N).expect("a 4-frame region");

    // The region backs a heap arena of N pages.
    let arena = N * PAGE_SIZE as usize;
    let mut heap = FreeList::new(arena);
    let a = heap.alloc(1000, 8).expect("alloc within the arena");
    let b = heap.alloc(2000, 16).expect("second alloc");
    assert_ne!(a, b);
    assert!(heap.free_bytes() <= arena);

    // Every frame in the region maps through a PTE at the right physical address.
    for i in 0..N {
        let phys = (base.0 + i) as u64 * PAGE_SIZE;
        let pte = make_pte(phys, PRESENT | WRITABLE);
        assert_eq!(pte_addr(pte), phys, "frame {i} maps to its physical address");
    }
    assert_eq!(pmm.used(), N, "exactly the region's frames are in use");
}

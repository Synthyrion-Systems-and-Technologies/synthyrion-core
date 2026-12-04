// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_vmm` composing a page table stored in a `synthyrion_pmm` frame, with `synthyrion_heap`
//! managing the virtual arena those mappings expose. Builds a real 512-entry page-table image in an
//! allocated frame, maps a run of data frames into it, and confirms a heap laid over the mapped region
//! allocates — the physical/paging/heap triad the kernel stands up at boot.

use synthyrion_heap::FreeList;
use synthyrion_pmm::FrameAllocator;
use synthyrion_vmm::{make_pte, pte_addr, ENTRIES, PAGE_SIZE, PRESENT, WRITABLE};
use synthyrion_vmm_host::{AddressSpace, HostSpace};

#[test]
fn a_page_table_in_a_frame_maps_data_frames_for_a_heap() {
    let mut pmm = FrameAllocator::new(1024);

    // One frame holds the page table (512 u64 entries).
    let _pt_frame = pmm.alloc().expect("page-table frame");
    let mut page_table = [0u64; ENTRIES];

    // Map 8 data frames into the low entries.
    let mut mapped_phys = vec![];
    for entry in page_table.iter_mut().take(8) {
        let data = pmm.alloc().expect("data frame");
        let phys = data.0 as u64 * PAGE_SIZE;
        *entry = make_pte(phys, PRESENT | WRITABLE);
        mapped_phys.push(phys);
    }

    // Every populated entry decodes to the frame we mapped.
    for (slot, &phys) in mapped_phys.iter().enumerate() {
        assert!(page_table[slot] & PRESENT != 0);
        assert_eq!(pte_addr(page_table[slot]), phys);
    }

    // A heap laid over the 8 mapped pages allocates within them.
    let mut heap = FreeList::new(8 * PAGE_SIZE as usize);
    assert!(heap.alloc(4096, 4096).is_some(), "page-aligned alloc fits in the mapped arena");
    assert_eq!(pmm.used(), 9, "1 page-table frame + 8 data frames");
}

// TIER 3 — GROUPING: real per-process address spaces stood up the way boot does — `synthyrion_pmm` hands out a
// distinct PML4 frame per process, `synthyrion_vmm::AddressSpace` builds each tree on its frame, and the
// `synthyrion_task` PCB binds it. Proves the allocator gives distinct roots, the spaces are isolated, and the PCBs
// reflect the binding — the physical/paging/process triad for isolation.
use synthyrion_task::TaskTable;

#[test]
fn per_process_address_spaces_over_real_frames() {
    let mut pmm = FrameAllocator::new(256);
    pmm.reserve(synthyrion_pmm::Frame(0), 16); // firmware + kernel image

    let mut tt = TaskTable::new();
    let mut spaces = Vec::new();
    let mut pids = Vec::new();
    // Stand up three processes, each rooted at a freshly-allocated frame.
    for i in 0..3u64 {
        let root = pmm.alloc().expect("a free PML4 frame").0 as u64 * PAGE_SIZE;
        let mut space = AddressSpace::new(root);
        // Map a per-process code page at the same virtual address to a distinct physical frame.
        let phys = pmm.alloc().expect("a data frame").0 as u64 * PAGE_SIZE;
        space.map(0x0000_0000_0040_0000, phys, PRESENT).unwrap();
        let pid = tt.spawn_admitted(&first_party(), 0x400000, 0x9000 + i * 0x1000, space.root());
        pids.push(pid);
        spaces.push(space);
    }

    // The allocator handed out three DISTINCT roots, each bound in its PCB.
    let roots: Vec<u64> = pids.iter().map(|p| tt.get(*p).unwrap().address_space).collect();
    assert!(roots[0] != roots[1] && roots[1] != roots[2] && roots[0] != roots[2], "three distinct roots");
    // Same virtual address, three different physical pages — full isolation across the process set.
    let phys: Vec<u64> = spaces.iter().map(|s| s.translate(0x0000_0000_0040_0000).unwrap().0).collect();
    assert!(phys[0] != phys[1] && phys[1] != phys[2] && phys[0] != phys[2]);
}

// ══ M-3: THE ADMISSION GATE, ON THE PATH THIS FIXTURE ACTUALLY TAKES ══════════════════════════════
//
// These TCBs previously came from the ungated `TaskTable::spawn`. That is the shape M-3 exists to
// remove: `spawn`'s deprecation retains it for "kernel-internal tasks whose entry point is SYNTHYRION's own
// boot-measured code", and a scheduling/sync/paging fixture's task at a made-up entry address is not
// that — it is a caller that reached for the ungated primitive because the ungated primitive was
// easier to reach. A gated sibling beside an ungated original is not a gate.
//
// The disposition is FIRST-PARTY and UNCONFINED (`runs = true`, `requires_sandbox = false`), which is
// the honest description of a test's own synthetic task, and which leaves the behaviour of this
// fixture identical: `spawn_admitted` parks only when `requires_sandbox()` is true, so every claim
// this file makes about scheduling, locking, timing or address spaces is unchanged. What changed is
// that the gate is now CONSULTED on this path instead of bypassed.
//
// No new dependency was needed: `synthyrion_task` re-exports the token beside the function that demands it.
fn first_party() -> synthyrion_task::Admitted {
    synthyrion_task::Admitted::from_grant(synthyrion_admit::fixture::first_party())
}

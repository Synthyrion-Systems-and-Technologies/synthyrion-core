// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_heap` (byte allocator) wired to `synthyrion_pmm` (frames). The heap's arena size is
//! dictated by the physical frames backing it; this proves the handoff — size a heap to an allocated frame
//! region, allocate/free within it, and confirm coalescing returns the arena to a single free block.

use synthyrion_heap::FreeList;
use synthyrion_pmm::FrameAllocator;
use synthyrion_vmm::PAGE_SIZE;

#[test]
fn a_heap_sized_to_a_frame_region_allocs_and_coalesces() {
    let mut pmm = FrameAllocator::new(64);
    const N: usize = 8;
    let _region = pmm.alloc_contiguous(N).expect("frame region");
    let arena = N * PAGE_SIZE as usize;

    let mut heap = FreeList::new(arena);
    let a = heap.alloc(500, 8).unwrap();
    let b = heap.alloc(500, 8).unwrap();
    let c = heap.alloc(500, 8).unwrap();
    assert!(a != b && b != c);

    // Free all three; the free-list coalesces back toward one block spanning the arena.
    heap.free(a, 500);
    heap.free(b, 500);
    heap.free(c, 500);
    assert_eq!(heap.free_bytes(), arena, "all bytes returned");
    assert_eq!(heap.largest_free(), arena, "adjacent frees coalesced into one block");
}

// ─── R5 NEGATIVE HALF — what this seam must REFUSE, by closed enumeration ────────────────────────────
//
// The positive test above proves the happy path. It cannot prove an allocator refuses: one that hands
// out overlapping blocks, or "refuses" an oversized request while quietly corrupting its free list,
// passes it. Below, the disjointness ledger and the refusal residue are kept by THIS TEST from the
// values the allocator returned — the far side of the seam is the frame arena `synthyrion_pmm` sized.
//
// REFUSAL SHAPE, noted for the record: both allocators refuse as a bare `None` — neither names the size
// it refused nor the reason. Weaker than a typed error; recorded rather than silently accepted.

/// A REFUSED alloc must leave the heap byte-identical in every observable: free_bytes, largest_free and
/// block_count are snapshotted before, the refusal demanded, and the snapshot re-asserted — for a closed
/// LADDER of oversized requests, not one sample.
#[test]
fn a_refused_alloc_leaves_the_heap_untouched() {
    let mut pmm = FrameAllocator::new(64);
    const N: usize = 4;
    let _region = pmm.alloc_contiguous(N).expect("frame region");
    let arena = N * PAGE_SIZE as usize;
    let mut heap = FreeList::new(arena);
    let a = heap.alloc(100, 8).unwrap(); // some real occupancy first

    let before = (heap.free_bytes(), heap.largest_free(), heap.block_count());
    let mut mutated: Vec<(usize, (usize, usize, usize))> = Vec::new();
    let mut granted: Vec<usize> = Vec::new();
    for size in [arena, arena + 1, arena * 2, usize::MAX / 2, usize::MAX] {
        match heap.alloc(size, 8) {
            Some(_) => granted.push(size),
            None => {
                let after = (heap.free_bytes(), heap.largest_free(), heap.block_count());
                if after != before {
                    mutated.push((size, after));
                }
            }
        }
    }
    assert!(granted.is_empty(), "the heap GRANTED requests larger than its arena: {granted:?}");
    assert!(
        mutated.is_empty(),
        "a refusal mutated the free list — (refused_size, (free, largest, blocks)) vs {before:?}: {mutated:?}"
    );
    heap.free(a, 100);
    assert_eq!(heap.free_bytes(), arena, "the arena did not survive the refusals intact");
}

/// COMPLEMENT over every pair of live allocations: no two granted blocks overlap and none leaves the
/// frame-backed arena — the ledger of (offset, size) is this test's own, built only from returned values.
#[test]
fn granted_blocks_are_pairwise_disjoint_and_inside_the_arena() {
    let mut pmm = FrameAllocator::new(64);
    const N: usize = 2;
    let _region = pmm.alloc_contiguous(N).expect("frame region");
    let arena = N * PAGE_SIZE as usize;
    let mut heap = FreeList::new(arena);

    let sizes = [500usize, 64, 1024, 12, 4096, 256, 3000, 8, 700];
    let mut ledger: Vec<(usize, usize)> = Vec::new();
    for &s in &sizes {
        if let Some(off) = heap.alloc(s, 8) {
            ledger.push((off, s));
        }
    }
    assert!(!ledger.is_empty(), "nothing allocated — the sweeps below would be silence");

    let mut escaped: Vec<(usize, usize)> = Vec::new();
    for &(off, s) in &ledger {
        if off + s > arena {
            escaped.push((off, s));
        }
    }
    let mut overlaps: Vec<((usize, usize), (usize, usize))> = Vec::new();
    for i in 0..ledger.len() {
        for j in i + 1..ledger.len() {
            let (ao, asz) = ledger[i];
            let (bo, bsz) = ledger[j];
            if ao < bo + bsz && bo < ao + asz {
                overlaps.push((ledger[i], ledger[j]));
            }
        }
    }
    assert!(escaped.is_empty(), "blocks granted OUTSIDE the frame-backed arena: {escaped:?}");
    assert!(overlaps.is_empty(), "overlapping blocks granted — aliased memory: {overlaps:?}");
}

/// The frame allocator's own refusals: an impossible contiguous run refuses WITHOUT consuming frames,
/// a double-free is refused by returning false WITHOUT inflating the free count, and exhaustion refuses
/// rather than inventing a frame — each refusal's residue asserted, not assumed.
#[test]
fn pmm_refusals_never_move_the_frame_ledger() {
    let mut pmm = FrameAllocator::new(64);

    // Oversized contiguous requests: refused, and used() must not move.
    let used0 = pmm.used();
    for count in [65usize, 100, usize::MAX] {
        assert!(pmm.alloc_contiguous(count).is_none(), "a {count}-frame run cannot exist in 64 frames");
        assert_eq!(pmm.used(), used0, "the refused {count}-frame request consumed frames");
    }
    // count == 0 is refused too (a zero-length DMA region is a caller bug, not an allocation).
    assert!(pmm.alloc_contiguous(0).is_none());

    // Double-free: the second free is refused and the ledger does not double-credit.
    let f = pmm.alloc().expect("one frame");
    assert!(pmm.free(f), "the first free is genuine");
    let free_after = pmm.free_count();
    assert!(!pmm.free(f), "the double-free must be refused");
    assert_eq!(pmm.free_count(), free_after, "the refused double-free inflated the free count");
    // Out-of-range: same shape.
    assert!(!pmm.free(synthyrion_pmm::Frame(64)), "frame 64 does not exist in a 64-frame arena");
    assert_eq!(pmm.free_count(), free_after);

    // Exhaustion: after taking every frame, the allocator refuses rather than inventing frame 64.
    let mut taken = 0usize;
    while pmm.alloc().is_some() {
        taken += 1;
        assert!(taken <= 64, "the allocator granted more frames than exist");
    }
    assert_eq!(pmm.free_count(), 0);
    assert!(pmm.alloc().is_none(), "an exhausted allocator must refuse");
}

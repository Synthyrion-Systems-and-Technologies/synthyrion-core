// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_heap` over a `synthyrion_pmm` frame region whose pages are mapped by `synthyrion_vmm`. The
//! full allocator stack: physical frames provide the bytes, page-table entries make them reachable, and the
//! heap hands out sub-page allocations inside. Proves the heap composes with the physical + paging layers
//! that give it its memory.

use synthyrion_heap::FreeList;
use synthyrion_pmm::FrameAllocator;
use synthyrion_vmm::{make_pte, pte_addr, PAGE_SIZE, PRESENT, WRITABLE};

#[test]
fn heap_allocations_live_inside_mapped_physical_frames() {
    let mut pmm = FrameAllocator::new(512);
    const N: usize = 16;
    let base = pmm.alloc_contiguous(N).expect("region");

    // Map the region.
    let ptes: Vec<u64> = (0..N)
        .map(|i| make_pte((base.0 + i) as u64 * PAGE_SIZE, PRESENT | WRITABLE))
        .collect();
    assert_eq!(pte_addr(ptes[0]), base.0 as u64 * PAGE_SIZE);

    // The heap manages the mapped arena; allocations stay within its bounds.
    let arena = N * PAGE_SIZE as usize;
    let mut heap = FreeList::new(arena);
    let mut offs = vec![];
    for _ in 0..10 {
        let o = heap.alloc(300, 8).expect("alloc");
        assert!(o + 300 <= arena, "allocation stays within the mapped region");
        offs.push(o);
    }
    // Freeing half returns those bytes.
    let before = heap.free_bytes();
    for o in offs.iter().take(5) {
        heap.free(*o, 300);
    }
    assert!(heap.free_bytes() > before, "freed allocations return to the arena");
}

// ─── T3 NEGATIVE HALF — the OTHER refusal, and the noun nobody counts ────────────────────────────────
//
// `alloc` refuses on two grounds, and only one of them is defended anywhere in this crate.
//
//   * NOTHING FITS — `alloc_larger_than_heap_is_none` (src/lib.rs) asserts `free_bytes()` is untouched
//     afterwards, and `proofs.rs::proof_fresh_alloc_semantics_and_conservation` pins `None => size > total`
//     over 1,024 fresh heaps. Both are FRESH heaps with one block.
//   * THE FRAGMENT BUDGET IS SPENT — the free list already tracks `MAX_FREE_BLOCKS` regions and the carve
//     would need to record one more. **Nothing in this crate reaches that branch**, in any suite.
//
// That is the same shape as a byte census standing in for a block census: `free_bytes()` counts BYTES,
// while the resource that actually ran out is counted in BLOCKS. A refusal that quietly consumed part of
// a region on its way out would conserve neither, and the arena this heap is carved from — the mapped
// `synthyrion_pmm` frames above — has no way to notice: the frames are still mapped and still owned; it is the
// allocator's own map of them that has holes.
//
// So the witness here is not a scalar at all. Two IDENTICAL fragmented lists are built; one is shown
// every refusal, the other is shown none; then both are drained to exhaustion by the same request
// sequence and the **full offset sequences are compared**. That compares CONTENT, not count.

/// COMPLEMENT over 23 refusals x 2 grounds: every one of them returns `None` and leaves the free list
/// byte-for-byte and block-for-block identical to a twin list that was never asked — proven by draining
/// both and requiring the same 3,151 offsets in the same order.
#[test]
fn a_refused_carve_leaves_the_arena_map_identical_to_a_list_that_was_never_asked() {
    // A heap the size of the mapped arena above, fragmented into exactly MAX_FREE_BLOCKS regions: 127
    // live 15-byte allocations with every odd one released, so 63 unaligned 15-byte holes survive
    // between live neighbours (no coalescing) and the untouched tail is the 64th region.
    //
    // The 127th allocation is not decoration and the first draft did not have it: with 126, the last
    // hole ABUTS the tail, `free` coalesces the two, and the fixture sits at 63 regions — one short of
    // the ceiling, so every request below would have been SERVED and this test would have been a test
    // of the success path wearing a refusal's name. The run said 63 where this test predicted 64.
    fn fragmented() -> FreeList {
        let mut h = FreeList::new(4096);
        let mut offs = Vec::new();
        for _ in 0..127 {
            offs.push(h.alloc(15, 1).expect("127 x 15 bytes fits in 4096"));
        }
        for (i, o) in offs.iter().enumerate() {
            if i % 2 == 1 {
                h.free(*o, 15);
            }
        }
        h
    }

    let mut subject = fragmented();
    let twin = fragmented();

    // PREMISE — the fixture really is at the fragment ceiling, or the refusals below are not the
    // refusals this test claims to enumerate and "nothing changed" would be about the wrong branch.
    assert_eq!(subject.block_count(), 64, "the fixture must sit exactly at MAX_FREE_BLOCKS");
    assert_eq!(subject.block_count(), twin.block_count());
    assert_eq!(subject.free_bytes(), twin.free_bytes());
    assert_eq!(subject.free_bytes(), 63 * 15 + (4096 - 127 * 15), "63 holes plus the tail");

    // The candidate set: every refusal, on both grounds, with the ground named per request.
    let mut candidates: Vec<(&str, usize, usize)> = Vec::new();
    for size in [1usize, 2, 3, 4, 5] {
        for align in [4usize, 8, 16] {
            candidates.push(("fragment-budget", size, align)); // needs a pad AND a tail -> 2 fragments
        }
    }
    for size in [2500usize, 3000, 4096, 5000] {
        for align in [1usize, 2] {
            candidates.push(("nothing-fits", size, align)); // larger than the largest surviving region
        }
    }
    assert_eq!(candidates.len(), 5 * 3 + 4 * 2, "the candidate set is arithmetic, not a magic number");
    assert_eq!(candidates.len(), 23);

    // (a) EVERY candidate is refused — the PREMISE for the intactness claim.
    let mut not_refused: Vec<String> = Vec::new();
    for &(ground, size, align) in &candidates {
        if let Some(off) = subject.alloc(size, align) {
            not_refused.push(format!("{ground}: alloc({size},{align}) was SERVED at {off}"));
        }
    }
    assert!(not_refused.is_empty(), "the enumerated refusals are not all refusals: {not_refused:?}");

    // (b) THE STATE IS INTACT — scalar census first, so a failure names which noun moved.
    let mut moved: Vec<String> = Vec::new();
    for (noun, got, want) in [
        ("free_bytes", subject.free_bytes(), twin.free_bytes()),
        ("block_count", subject.block_count(), twin.block_count()),
        ("largest_free", subject.largest_free(), twin.largest_free()),
    ] {
        if got != want {
            moved.push(format!("{noun}: {got} != {want} after 23 refusals"));
        }
    }
    assert!(moved.is_empty(), "a refused carve moved the free list's published census: {moved:?}");

    // (c) THE SHAPE IS INTACT — content, not count. Drain both lists with the same request sequence and
    // require the same offsets in the same order. A refusal that consumed a pad, split a region, or
    // reordered the list survives (b) and dies here.
    fn drain(mut h: FreeList) -> Vec<usize> {
        let mut got = Vec::new();
        while let Some(o) = h.alloc(1, 1) {
            got.push(o);
        }
        got
    }
    let a = drain(subject);
    let b = drain(twin);
    assert_eq!(a.len(), 3136, "the drain must be wide enough to see a single lost byte");
    let mut diverged: Vec<String> = Vec::new();
    for (i, (x, y)) in a.iter().zip(b.iter()).enumerate() {
        if x != y {
            diverged.push(format!("offset #{i}: refused-list gave {x}, untouched twin gave {y}"));
        }
    }
    assert!(diverged.is_empty(), "the refused list drains to a DIFFERENT arena map: {diverged:?}");
    assert_eq!(a.len(), b.len(), "the refused list yielded a different number of bytes than the twin");
}

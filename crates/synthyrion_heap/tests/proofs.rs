// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party bounded/exhaustive PROOFS of the `synthyrion_heap` free-list allocator via `synthyrion_verify`.
//! The allocator is pure integer offset math, so its core guarantees are enumerable over small heaps:
//!
//!   P1 FRESH-ALLOC + CONSERVATION — over every (total, size, align), a fresh heap allocates IFF the request
//!      fits, at an aligned in-bounds offset, and exactly `size` bytes leave the free pool.
//!   P2 ALIGNMENT ENFORCED — after a prior carve, a request is placed at a genuinely aligned offset.
//!   P3 ROUND-TRIP RESTORE — allocate a heap full, free every block, and the space coalesces back to a single
//!      full free block (conservation + coalescing).
//!   P4 NO-OVERLAP + CONSERVATION — over every pair of allocation requests, the two regions are aligned,
//!      in-bounds, and DISJOINT, and free bytes drop by exactly the two sizes.

use synthyrion_heap::FreeList;
use synthyrion_verify::{for_all_in, for_all_pairs};

#[test]
fn proof_fresh_alloc_semantics_and_conservation() {
    // total 1..=16, size 1..=16, align in {1,2,4,8} → 1024 cases.
    let aligns = [1usize, 2, 4, 8];
    let v = for_all_in(0, 16 * 16 * 4 - 1, |i| {
        let total = (i % 16) as usize + 1;
        let size = ((i / 16) % 16) as usize + 1;
        let align = aligns[((i / (16 * 16)) % 4) as usize];
        let mut h = FreeList::new(total);
        match h.alloc(size, align) {
            Some(off) => {
                size <= total
                    && off == 0 // a fresh single block starts at 0, which is aligned to any power of two
                    && off % align == 0
                    && off + size <= total
                    && h.free_bytes() == total - size // exactly `size` left the free pool
            }
            None => size > total, // the only reason a fresh heap refuses is that the request cannot fit
        }
    });
    assert!(v.is_proven_nonvacuous(), "fresh-alloc semantics wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 16 * 16 * 4);
}

#[test]
fn proof_alignment_is_enforced_after_a_prior_carve() {
    // Carve 1 byte at offset 0 (free region becomes [1, 64)), then every (size, align) must land aligned.
    let aligns = [2usize, 4, 8];
    let total = 64usize;
    let v = for_all_in(0, 16 * 3 - 1, |i| {
        let size = (i % 16) as usize + 1;
        let align = aligns[((i / 16) % 3) as usize];
        let mut h = FreeList::new(total);
        let first = h.alloc(1, 1); // offset 0
        match (first, h.alloc(size, align)) {
            (Some(0), Some(off)) => off % align == 0 && off >= 1 && off + size <= total,
            _ => false, // 64 bytes is ample; both allocations must succeed
        }
    });
    assert!(v.is_proven_nonvacuous(), "alignment not enforced at {:?}", v.counterexample());
    assert_eq!(v.cases(), 16 * 3);
}

#[test]
fn proof_alloc_full_then_free_all_coalesces_to_one_block() {
    // Fill the heap with 1-byte allocations, then free them all (forward or reverse) — the free list must
    // collapse back to exactly one block spanning the whole heap.
    let totals = [4usize, 8, 16];
    let v = for_all_in(0, 3 * 2 - 1, |i| {
        let total = totals[(i % 3) as usize];
        let reverse = (i / 3) % 2 == 1;
        let mut h = FreeList::new(total);
        let mut offs: Vec<usize> = Vec::new();
        while let Some(o) = h.alloc(1, 1) {
            offs.push(o);
        }
        if h.free_bytes() != 0 {
            return false; // the heap must be completely full now
        }
        if reverse {
            offs.reverse();
        }
        for o in &offs {
            h.free(*o, 1);
        }
        h.free_bytes() == total && h.block_count() == 1 // fully restored + coalesced
    });
    assert!(v.is_proven_nonvacuous(), "round-trip restore failed at {:?}", v.counterexample());
    assert_eq!(v.cases(), 6);
}

#[test]
fn proof_two_allocations_never_overlap() {
    // Over every pair of (size, align) requests from a fresh heap, the two live regions must be aligned,
    // in-bounds, and DISJOINT — and free bytes must drop by exactly the two sizes.
    let params: [(usize, usize); 6] = [(1, 1), (2, 1), (3, 2), (4, 4), (5, 1), (8, 8)];
    let total = 64usize;
    let v = for_all_pairs(&params, &params, |&(s1, a1), &(s2, a2)| {
        let mut h = FreeList::new(total);
        match (h.alloc(s1, a1), h.alloc(s2, a2)) {
            (Some(o1), Some(o2)) => {
                o1 % a1 == 0
                    && o2 % a2 == 0
                    && o1 + s1 <= total
                    && o2 + s2 <= total
                    && (o1 + s1 <= o2 || o2 + s2 <= o1) // disjoint
                    && h.free_bytes() == total - s1 - s2 // only the carved sizes leave; align gaps stay free
            }
            _ => false, // 64 bytes is ample for any two of these; both must succeed
        }
    });
    assert!(v.is_proven_nonvacuous(), "two allocations overlapped or miscounted: {:?}", v.counterexample());
    assert_eq!(v.cases(), (params.len() * params.len()) as u64);
}

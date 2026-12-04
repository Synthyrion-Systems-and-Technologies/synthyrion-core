// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_pmm` (frame allocator) wired to `synthyrion_vmm` (paging). The physical frame the
//! allocator hands out becomes the physical address inside a page-table entry; this proves the handoff —
//! allocate a frame, build a PTE for it, and recover exactly that frame's address back out of the PTE.

use synthyrion_pmm::FrameAllocator;
use synthyrion_vmm::{make_pte, pte_addr, PAGE_SIZE, PRESENT, WRITABLE};

#[test]
fn an_allocated_frame_maps_through_a_page_table_entry() {
    let mut pmm = FrameAllocator::new(64);
    let f = pmm.alloc().expect("a free frame");
    let phys = f.0 as u64 * PAGE_SIZE;

    let pte = make_pte(phys, PRESENT | WRITABLE);
    assert_eq!(pte_addr(pte), phys, "the PTE points exactly at the allocated frame");
    assert!(pte & PRESENT != 0 && pte & WRITABLE != 0, "flags set");

    // Freeing returns the frame to the pool.
    let used_before = pmm.used();
    assert!(pmm.free(f));
    assert_eq!(pmm.used(), used_before - 1);
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// TIER 2 — NEGATIVE HALF (WD-N5 batch 7). THE REFUSED FREE, AND THE NOUN THE EXISTING WITNESS MISSES
// ─────────────────────────────────────────────────────────────────────────────────────────────────
//
// SCOPE conjunct violated: **OBJECT** — *which frame* the caller is entitled to hand back.
// `free` refuses a frame the allocator did not issue: out of range, or already free. Nothing about
// authority or rights; purely "this is not your page".
//
// # WHY THIS HALF WAS MISSING, THOUGH THE CRATE ALREADY HAS A REJECTED-FREE PROOF
//
// `tests/proofs.rs:340` (`proof_p5_a_rejected_free_changes_nothing`) sweeps both rejection routes
// over 201 pool sizes — and its whole observable is `fa.used() == before_used && fa.free_count() ==
// before_free` (`proofs.rs:367`). `free_count()` is `total - used`, so those two readings are **the
// same counter twice**. The file's own header at `proofs.rs:43-44` states the intended claim as
// "leave the counters **and the allocatable set** untouched" — the allocatable set is named in the
// prose and never touched by the code.
//
// And the shadow-checked sweep cannot cover the gap either: `replay` (`proofs.rs:154-164`) is
// commented "or attempt an invalid free" but only ever frees a frame it is holding, so **no refused
// free ever enters the sequence P1 and P2 check against the oracle.**
//
// So the noun asserted here is deliberately NOT a counter: it is **the allocatable set** — the
// multiset of frames a full drain hands out, checked against the set still outstanding. That is the
// object `alloc`'s contract is about, and the one an aliasing bug lives in. The crate's own doc says
// it: "An allocator handing out an address that aliases live memory is the worst failure this crate
// has" (`src/lib.rs:36-37`).
//
// # PROVEN ABLE TO FAIL (probe, 2026-08-06)
//
// Planted in `src/lib.rs::free`: on the in-range already-free refusal, clear the neighbouring
// frame's bit **without touching `used`**. The returned value is `false` in every one of the 103
// cases, exactly as before; `used()` and `free_count()` are bit-identical; only the bitmap differs.
//   lib unit 8/8 GREEN · grouping 1/1 GREEN · proofs 9/9 GREEN · verification 2/2 GREEN
//   connection RED — "a refused free handed frame 10 back while it was still outstanding".

use synthyrion_pmm::Frame;
use std::collections::BTreeSet;

#[test]
fn a_refused_free_leaves_the_allocatable_set_untouched() {
    // 100 is not a multiple of 64, so the final bitmap word carries padding bits that correspond to
    // no frame — the region an allocator can hand out by mistake.
    const POOL: usize = 100;
    let mut pmm = FrameAllocator::new(POOL);

    // ── FIXTURE ────────────────────────────────────────────────────────────────────────────────
    // Take 40 frames, then hand back the first 10. Held = 10..40; free = 0..10 ∪ 40..100.
    let taken: Vec<Frame> = (0..40).map(|_| pmm.alloc().expect("a fresh pool allocates")).collect();
    for f in taken.iter().take(10) {
        assert!(pmm.free(*f), "PREMISE: a legitimate free succeeds");
    }
    let held: BTreeSet<usize> = taken.iter().skip(10).map(|f| f.0).collect();

    // PREMISE — the fixture really is under pressure, or "nothing was disturbed" is trivial.
    assert_eq!(held.len(), 30, "PREMISE: 30 frames are outstanding");
    assert_eq!(pmm.used(), 30);
    assert_eq!(pmm.free_count(), 70);

    // ── THE REFUSAL CANDIDATE SET — asserted twice, as arithmetic and as a literal ──────────────
    //   F1 already-free frames that WERE issued and have been returned  (double-free)   10
    //   F2 in-range frames that were never issued at all                                60
    //   F3 out of range but inside the final bitmap word's padding                      28
    //   F4 far out of range, to the representable extremes                               5
    let f1: Vec<usize> = (0..10).collect();
    let f2: Vec<usize> = (40..POOL).collect();
    let f3: Vec<usize> = (POOL..128).collect();
    let f4: Vec<usize> = vec![128, 1000, Frame::MAX_REPRESENTABLE, usize::MAX / 2, usize::MAX];
    assert_eq!(f1.len() + f2.len() + f3.len() + f4.len(), 10 + 60 + 28 + 5);
    assert_eq!(f1.len() + f2.len() + f3.len() + f4.len(), 103, "103 refusal candidates");

    let before_used = pmm.used();
    let before_free = pmm.free_count();
    let mut refusals = 0usize;
    // Collect-violations-then-assert-empty: the same closed universal exclusion a `.all(..)` would
    // express, written so the accumulator NAMES the frames that misbehaved instead of failing as a
    // bare `false`.
    let mut violations: Vec<String> = Vec::new();
    for f in f1.iter().chain(&f2).chain(&f3).chain(&f4) {
        if pmm.free(Frame(*f)) {
            violations.push(format!("frame {f} is not this caller's to return, and was ACCEPTED"));
        }
        refusals += 1;
        // The counters are the WEAK claim, kept because P5 makes it and it must not regress.
        if pmm.used() != before_used || pmm.free_count() != before_free {
            violations.push(format!("counter drift after refusing frame {f}"));
        }
    }
    assert_eq!(refusals, 103, "every candidate was offered");
    assert!(
        violations.is_empty(),
        "a refused free must change nothing; {} violation(s): {:#?}",
        violations.len(),
        violations
    );

    // ── THE CLAIM: the ALLOCATABLE SET is exactly what it was ──────────────────────────────────
    // Drain the pool. What comes out must be disjoint from what is still held, and together they
    // must be exactly the pool — every frame present once, none twice, none invented.
    let mut drained: Vec<usize> = Vec::new();
    while let Some(f) = pmm.alloc() {
        assert!(f.0 < POOL, "a frame past the end of the pool was handed out: {}", f.0);
        drained.push(f.0);
    }
    let drained_set: BTreeSet<usize> = drained.iter().copied().collect();
    assert_eq!(drained.len(), drained_set.len(), "the same frame was handed out twice");
    assert!(
        drained_set.is_disjoint(&held),
        "a refused free handed back a frame that is still outstanding: {:?}",
        drained_set.intersection(&held).collect::<Vec<_>>()
    );
    assert_eq!(
        drained.len(),
        before_free,
        "the drain yielded {} frames where the allocator claimed {before_free} free",
        drained.len()
    );
    let whole: BTreeSet<usize> = drained_set.union(&held).copied().collect();
    assert_eq!(whole, (0..POOL).collect::<BTreeSet<_>>(), "the pool is neither short nor invented");

    // ── CONTROL — the rightful return still works, or "it refused" is satisfied by refusing all ─
    let mut ctl = FrameAllocator::new(POOL);
    let a = ctl.alloc().expect("control allocates");
    assert!(ctl.free(a), "CONTROL: the frame's actual holder may return it");
    assert_eq!(ctl.alloc(), Some(a), "CONTROL: and it is handed out again, exactly once");
    assert_eq!(ctl.used(), 1);
}

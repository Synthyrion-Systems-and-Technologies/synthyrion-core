// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// **`forbid`, added 2026-08-21 (lane DW), AND IT COST SIX `unsafe` BLOCKS TO EARN.**
//
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `synthyrion_hal/src/lib.rs`
// is an INNER attribute and reaches none of this file. Until today it held six `unsafe` blocks, and
// not one of them needed to exist — every single one called `GlobalAlloc::alloc` or
// `MmioRegion::new` and then threw the capability away on the next line, keeping only an integer.
// `alloc` is `unsafe fn` because the TRAIT says so; `MmioRegion::new` is `unsafe` because it confers
// the right to VOLATILE-ACCESS a range. This file dereferenced nothing and accessed nothing. It was
// buying access rights to compare addresses.
//
// `BumpAllocator::reserve`/`base_addr` and `MmioWindow` (all safe, and none of them added an
// `unsafe` site anywhere) replaced them, and `forbid` — unlike `deny` — cannot be lifted by an inner
// `#[allow(unsafe_code)]`, so the six cannot come back quietly.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_hal`'s SAFE surface via concrete cases.
//! Most of the HAL is privileged `unsafe` hardware access validated in QEMU/on real hardware; these two
//! pieces are pure, safe logic and are proven here directly.
//!   P1 the BumpAllocator hands out correctly-aligned, non-overlapping regions, tracks bytes used, and
//!      refuses when the arena is exhausted.
//!   P2 DescriptorTablePointer encodes the x86 (base, limit=byte_len-1) pair for lgdt/lidt.

use synthyrion_hal::BumpAllocator;
use core::alloc::Layout;

#[test]
fn proof_bump_allocator_alignment_and_exhaustion() {
    let ba = BumpAllocator::<1024>::new();
    assert_eq!(ba.used(), 0, "a fresh arena has handed out nothing");

    // Every assertion below is about an ADDRESS, which is why `reserve` (safe, returns an offset)
    // serves this proof exactly as well as `alloc` (unsafe, returns a pointer) did — and why the
    // three `unsafe` blocks that used to be here were buying a dereference right nothing used.
    let base = ba.base_addr();

    // A first allocation: served, aligned to the request, and it advances `used`.
    let l = Layout::from_size_align(64, 16).unwrap();
    let p = base + ba.reserve(l).expect("an in-arena allocation succeeds");
    assert_eq!(p % 16, 0, "the address honors the requested alignment");
    assert!(ba.used() >= 64);

    // A second allocation does not overlap the first (its aligned start is at or past the first's end).
    let q = base
        + ba.reserve(Layout::from_size_align(32, 8).unwrap()).expect("the arena still has room");
    assert!(q >= p + 64, "the second region starts at or after the first ends");

    // Requesting more than the arena holds is REFUSED (never a wild address).
    let toobig = ba.reserve(Layout::from_size_align(4096, 1).unwrap());
    assert!(toobig.is_none(), "an out-of-arena allocation is refused, not served");
}

#[test]
fn proof_descriptor_table_pointer_encoding() {
    use synthyrion_hal::DescriptorTablePointer;
    // DescriptorTablePointer is #[repr(packed)] (it IS the lgdt/lidt memory operand), so copy the Copy
    // fields into locals before asserting — a reference into a packed struct is not allowed.
    let dtp = DescriptorTablePointer::new(0x1_0000, 56);
    let (limit, base) = (dtp.limit, dtp.base);
    assert_eq!(limit, 55, "limit is byte_len - 1 per the x86 encoding");
    assert_eq!(base, 0x1_0000);

    // A single-byte table -> limit 0 (the minimum valid table).
    let min_limit = DescriptorTablePointer::new(0, 1).limit;
    assert_eq!(min_limit, 0);
    // byte_len 0 wraps to 0xFFFF — a full 64 KiB table, the maximum the field can express.
    let max_limit = DescriptorTablePointer::new(0, 0).limit;
    assert_eq!(max_limit, 0xFFFF);
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// P3 / P4 — ENGINE-DRIVEN (`synthyrion_verify`). P1 and P2 above are single concrete cases: P1 makes three
// allocations and P2 checks three encodings. Neither enumerates anything, which is why this crate
// held T1-T3 and not T4 — and the gap was not cosmetic. P3 below found a live divide-by-zero on a
// public, device-facing API.
// ─────────────────────────────────────────────────────────────────────────────────────────────────

/// Window size for the P3 sweep. Small, because the sweep runs every offset past its end.
const WIN: usize = 64;

/// The window geometry this proof interrogates.
///
/// # It used to leak a page and buy an access right to ask a question about four integers
///
/// This function was a `Box::leak` of a `[u8; WIN]` plus `unsafe { MmioRegion::new(base, WIN) }`
/// under a five-line `// SAFETY:` contract — and the sweep below never performs an access. It only
/// ever calls `admits`, whose entire purpose (stated in its own doc) is to let a caller ask about an
/// access WITHOUT performing it. `MmioWindow` is that question with none of the rights attached: two
/// integers and a predicate, and `MmioRegion::at` delegates to it rather than holding a second copy
/// of the rules, so this is sweeping the same decision the volatile accessors consult. That
/// delegation is not assumed here — `hal_proofs.rs::proof_the_geometry_predicate_is_the_access_predicate`
/// drives both types over the same offsets and widths and fails the day they disagree.
///
/// The replacement is also STRONGER than what it replaces: the base is 4 KiB-aligned by LITERAL
/// rather than by whatever address `Box` happened to return, so the alignment arm of the contract is
/// a fact about the value instead of a fact about this process.
fn bar_window() -> (synthyrion_hal::MmioWindow, usize) {
    const BASE: usize = 0x1000_0000;
    (synthyrion_hal::MmioWindow::new(BASE, WIN), BASE)
}

/// P3 — ENGINE. **`admits` is total over every width a caller can pass, not only the four the
/// accessors use.**
///
/// `admits` is public, and its doc says it exists so a caller can ask about an access WITHOUT
/// performing it — specifically a caller that must tell "the register reads 0" from "the access was
/// refused". The widths reaching it are computed from device-reported capability fields, which is the
/// whole reason the window is bounds-checked in the first place.
///
/// It answered `width == 0` with an integer divide-by-zero: `synthyrion_hal/src/lib.rs:2930`, "attempt to
/// calculate the remainder with a divisor of zero". Not a debug-only overflow check — a remainder by
/// zero panics in release too, and on bare metal under `panic = "abort"` that is a dead machine, the
/// exact outcome `MmioRegion`'s own doc promises it avoids. Width 0 is reached by NO existing sweep:
/// `hal_proofs.rs` enumerates widths [1, 2, 4, 8], and P1/P2 in this file never call `admits`.
///
/// Disclosed domain: **73 offsets x 17 widths = 1,241 decisions**, asserted at this site.
#[test]
fn proof_the_mmio_window_answers_every_width_instead_of_dividing_by_it() {
    let (r, base) = bar_window();

    // The contract, restated from `MmioRegion`'s doc rather than from `at`'s body: an access is
    // admitted iff it has a non-zero width, lies wholly inside the window, and its ADDRESS is
    // naturally aligned for that width. A zero-width access is not an access.
    let contract = |off: usize, width: usize| -> bool {
        width != 0 && off.checked_add(width).is_some_and(|e| e <= WIN) && (base + off).is_multiple_of(width)
    };

    let offsets: Vec<usize> = (0..=WIN + 8).collect();
    let widths: Vec<usize> = (0..=16).collect();
    assert_eq!(offsets.len(), 73, "DISCLOSED offset count: 0 through WIN + 8");
    assert_eq!(widths.len(), 17, "DISCLOSED width count: 0 through 16 — zero INCLUDED");

    let verdict = synthyrion_verify::for_all_pairs(&offsets, &widths, |&off, &width| {
        r.admits(off, width) == contract(off, width)
    });
    assert!(
        verdict.is_proven_nonvacuous(),
        "the window's admission decision disagreed with its contract at (off, width) = {:?}",
        verdict.counterexample()
    );
    assert_eq!(verdict.cases(), 73 * 17, "every (offset, width) pair reached the predicate");
    assert_eq!(verdict.cases(), 1_241);

    // NON-VACUITY OF BOTH ANSWERS. A blanket-admit and a blanket-refuse would each satisfy an
    // agreement check over a domain that only ever expects one answer, so both must occur.
    assert!(offsets.iter().any(|&o| r.admits(o, 4)), "the sweep contains real admissions");
    assert!(offsets.iter().any(|&o| !r.admits(o, 4)), "the sweep contains real refusals");
    // And the specific answer this proof exists for, stated so it cannot be lost in an aggregate.
    assert!(!r.admits(0, 0), "a zero-width access is refused, not divided by");

    // An empty window refuses everything, at every width including zero — the placeholder state a
    // driver holds before discovery, which is exactly when a bogus width is most likely.
    let e = synthyrion_hal::MmioWindow::empty();
    let v = synthyrion_verify::for_all_pairs(&offsets, &widths, |&off, &width| !e.admits(off, width));
    assert!(v.is_proven_nonvacuous(), "an empty window admitted {:?}", v.counterexample());
    assert_eq!(v.cases(), 1_241);
}

/// One cell of the P4 grid. Returns the FIRST claim it breaks, or `None`.
///
/// `size == 0` is excluded from the domain by the caller rather than skipped here, and the reason
/// has survived the migration off `alloc`: `GlobalAlloc::alloc`'s documented precondition is a
/// NON-ZERO-size layout, so a zero-size cell would prove nothing about the path that ships.
/// `reserve` itself is total and would answer it, which is a property of the safe surface and not a
/// licence to widen the domain of a proof about the unsafe one.
fn allocation_holds(size: usize, align: usize) -> Option<&'static str> {
    const ARENA: usize = 1024;
    let Ok(layout) = Layout::from_size_align(size, align) else {
        // Not a defect: `Layout` rejects a size that cannot be rounded up to the alignment without
        // overflowing `isize`. Reported as a legitimate arm of the domain rather than skipped.
        return None;
    };
    let ba = BumpAllocator::<ARENA>::new();
    if ba.used() != 0 {
        return Some("a fresh arena reports bytes already handed out");
    }
    let base = ba.base_addr();
    let Some(off) = ba.reserve(layout) else {
        // A REFUSAL MUST SPEND NOTHING. "Refuses" and "is safe" are two claims: an allocator that
        // answers no and has already advanced its cursor has answered correctly and destroyed the
        // arena, and every caller after it sees an arena that is mysteriously smaller.
        if ba.used() != 0 {
            return Some("a refused allocation consumed arena bytes anyway");
        }
        // ...AND THE ARENA MUST STILL WORK. Containment without liveness is satisfied by an
        // allocator that refuses everything forever.
        let small = Layout::from_size_align(8, 8).expect("8/8 is a valid layout");
        let Some(q) = ba.reserve(small) else {
            return Some("the arena was dead after a refusal, not merely out of room for that request");
        };
        if !(base + q).is_multiple_of(8) {
            return Some("the post-refusal allocation came back misaligned");
        }
        return None;
    };

    // An ACCEPTED allocation: aligned as requested, and the cursor advanced by at least the size.
    if !(base + off).is_multiple_of(align) {
        return Some("the returned address does not honour the requested alignment");
    }
    if ba.used() < size || ba.used() > ARENA {
        return Some("the cursor did not advance by the request, or left the arena");
    }
    None
}

/// P4 — ENGINE. **A refused allocation spends nothing and leaves the arena working.**
///
/// P1 above makes one over-large request and checks it is refused. That reads the RETURN VALUE and
/// stops — it never asks what the refusal cost. The same blind spot deafened a NIC in this tree:
/// a path that answers correctly and quietly consumes the resource is indistinguishable from a
/// correct one until the resource runs out. Every refusal cell here also allocates afterwards.
///
/// Disclosed domain: **10 sizes x 13 alignments = 130 cells**, asserted at this site.
#[test]
fn proof_a_refused_allocation_spends_nothing_and_leaves_the_arena_working() {
    // Sizes straddling the 1 KiB arena: inside, exactly on it, just past it, and the two that make
    // `Layout` itself refuse. Zero is absent because `alloc`'s precondition forbids it.
    const SIZES: [usize; 10] =
        [1, 7, 8, 64, 1023, 1024, 1025, 4096, usize::MAX / 2, usize::MAX];
    // Every power-of-two alignment a Layout in this kernel can carry, u8 through a 4 KiB page.
    const ALIGNS: [usize; 13] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096];

    let mut grid: Vec<(usize, usize)> = Vec::new();
    for size in SIZES {
        for align in ALIGNS {
            grid.push((size, align));
        }
    }
    assert_eq!(grid.len(), 130, "DISCLOSED grid size: 10 sizes x 13 alignments");

    let verdict = synthyrion_verify::for_all(grid, |&(size, align)| allocation_holds(size, align).is_none());

    if let Some(&(size, align)) = verdict.counterexample() {
        panic!(
            "REFUTED at size={size} align={align}: {}",
            allocation_holds(size, align).unwrap_or("(cell now clean - nondeterminism)")
        );
    }
    assert!(verdict.is_proven_nonvacuous(), "a vacuous grid proves nothing");
    assert_eq!(verdict.cases(), 130, "every cell of the disclosed grid reached the predicate");

    // NON-VACUITY OF THE REFUSAL ARM SPECIFICALLY. A grid in which nothing is ever refused proves
    // nothing about refusal, and that is exactly how the NIC defect survived — every fixture stayed
    // inside the cells where the resource never ran out. Counted independently of the sweep above.
    let refusals = SIZES
        .iter()
        .flat_map(|&s| ALIGNS.iter().map(move |&a| (s, a)))
        .filter(|&(s, a)| Layout::from_size_align(s, a).is_ok() && s > 1024)
        .count();
    assert!(refusals >= 13, "the grid must contain real refusals, not only fits; got {refusals}");
}

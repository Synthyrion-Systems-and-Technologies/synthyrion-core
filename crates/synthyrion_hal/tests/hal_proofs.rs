// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// **`deny` AND NOT `forbid`, 2026-08-21 (lane DW) — this is the ONE test root in 1,014 that had to
// be argued for, and the argument is that the ACCESS is the subject.**
//
// A `tests/` target is its own crate root, so `synthyrion_hal/src/lib.rs`'s guard reaches none of this
// file. The ruling that gated this population ordered eliminate → move → grant, in that order.
// ELIMINATE took this file from 8 `unsafe` blocks to 2: seven allocator sites were buying
// `GlobalAlloc::alloc`'s dereference right in order to compare integers, and `BumpAllocator::reserve`
// / `base_addr` (safe, and they added no `unsafe` site anywhere) do that job exactly. MOVE is a
// no-op: this file is already inside `synthyrion_hal`, the one crate this workspace declares may hold
// `unsafe`, and there is nowhere further in.
//
// What is left cannot be eliminated. P8 performs REAL volatile `read8`/`write16`/`write32` and P9 a
// real `write64_lo_hi` at every offset up to past the window's end, because a guard that is only
// ever asked the QUESTION has not been shown to gate the ACCESS — the predicate half was split into
// the safe `MmioWindow` and is swept there and in `proofs.rs`. The remaining site is the `MmioRegion`
// that licenses those accesses, plus one that pins `alloc` to `reserve` so nothing was lost by the
// migration above.
//
// `forbid` would delete the proof, not the `unsafe`. `deny` plus a visible `#[allow(unsafe_code)]`
// at each of the two sites is the tightest guard this file can carry, every opt-out shows up in a
// diff, and the row in `AUX_DENY_ROOTS` is what makes the downgrade an act rather than an omission.
#![deny(unsafe_code)]

//! TIER 4 — EXHAUSTIVE proofs of `synthyrion_hal`'s SAFE surface, via `synthyrion_verify`.
//!
//! # Why this file is separate from `proofs.rs`
//!
//! `proofs.rs` is two hand-written cases. Both are true; neither is a property. The first asks the
//! bump allocator for a 16-byte-aligned block and asserts the pointer is 16-aligned — one alignment,
//! from one arena, at whatever address that test binary happened to place it. It passed for as long
//! as it existed, and the thing it was meant to be evidence for was false the whole time: the
//! allocator rounded the *offset* into a `[u8; N]` up to a multiple of `align` and returned
//! `arena_base + offset`, which is only aligned when `arena_base` already is. A `[u8; N]` has
//! alignment 1. Measured on this host before the fix, over the alignments a kernel actually asks for:
//!
//! ```text
//! align     1 …    32  -> aligned    (the arena happened to sit on a 32-byte boundary)
//! align    64 …  4096  -> MISALIGNED (every single one)
//! ```
//!
//! 16 was inside the lucky band. That is the whole difference between a case and a proof, in the one
//! crate the other 15 that depend on it are entitled to trust, and in the one crate in `crates/`
//! permitted to write `unsafe`.
//!
//!   P3 THE ALIGNMENT ARITHMETIC IS ABOUT ADDRESSES — `align_offset_from` over EVERY residue class
//!      `base % align`, for every power-of-two alignment up to 4096, against a modulo oracle rather
//!      than the crate's own bitmask. 73,719 cases; the host can only ever produce one residue.
//!   P4 EVERY ALIGNMENT A KERNEL CAN REQUEST COMES BACK ALIGNED — real allocations from a real arena
//!      over all 13 power-of-two alignments x 4 sizes. This is the property the old case missed.
//!   P5 NO TWO BLOCKS OVERLAP AND NONE LEAVES THE ARENA — over sequences of (size, align) requests.
//!   P6 EXHAUSTION IS NULL, NEVER A WILD POINTER — every request size from 0 to past the arena's end.
//!   P7 THE lgdt/lidt OPERAND IS THE x86 ENCODING — all 65,536 `byte_len` values against Intel SDM
//!      Vol. 3A §2.4.1 (GDTR/IDTR: 16-bit limit = byte_len - 1, 64-bit base; 10 bytes in IA-32e).
//!   P8 THE MMIO WINDOW ADMITS EXACTLY THE IN-BOUNDS, NATURALLY ALIGNED ACCESSES — every offset from
//!      0 to past the window's end, at all three widths, against the contract restated from the doc.
//!   P9 A 64-BIT REGISTER WRITE IS ALL OR NOTHING — the same offset sweep. Before the fix this
//!      delegated to two independent `write32`s, so an offset whose low dword was in-window and whose
//!      high dword was not wrote half a virtio queue address and dropped the rest, silently.

use synthyrion_hal::{align_offset_from, BumpAllocator, MmioRegion, MmioWindow};
use synthyrion_verify::{for_all, for_all_in, for_all_pairs};
use core::alloc::{GlobalAlloc, Layout};

/// The alignments a `Layout` in this kernel can carry, from `u8` up to a 4 KiB page.
const ALIGNS: [usize; 13] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096];

/// Big enough that a 4096-aligned request always fits whatever the arena's own address is.
const ARENA: usize = 16384;

// ── P3 — the arithmetic, over residues the host cannot produce ───────────────────────────────────

/// The first offset at or after `cur` whose address is a multiple of `align`, computed with `%`
/// rather than with the `& !(align - 1)` trick the implementation uses. Independent by construction:
/// if the mask were wrong for some `align`, this would not be wrong in the same way.
fn oracle_offset(base: usize, cur: usize, align: usize) -> usize {
    let start = base + cur;
    let rem = start % align;
    let pad = if rem == 0 { 0 } else { align - rem };
    start + pad - base
}

#[test]
fn proof_align_offset_is_a_property_of_the_address_not_the_offset() {
    // Every residue class of `base` modulo every alignment: for align = 4096 that is all 4,096
    // possible values of `base % 4096`, of which a running process ever exhibits exactly one.
    let domain = ALIGNS.iter().flat_map(|&align| {
        (0..align).flat_map(move |r| (0usize..=8).map(move |cur| (align, r, cur)))
    });
    let v = for_all(domain, |&(align, r, cur)| {
        // A base in the residue class, kept far from 0 so `checked_add` is not the thing being tested.
        let base = 0x1_0000_0000usize + r;
        let got = align_offset_from(base, cur, align);
        let want = oracle_offset(base, cur, align);
        got == Some(want)
            // The result is an offset at or after `cur` …
            && want >= cur
            // … whose ADDRESS is a multiple of `align` — the promise `GlobalAlloc` makes …
            && (base + want).is_multiple_of(align)
            // … and it wastes strictly less than `align` bytes doing it.
            && want - cur < align
    });
    assert!(v.is_proven(), "align_offset_from disagreed with the modulo oracle at {:?}", v.counterexample());
    // sum over the 13 alignments of align * 9 = 9 * (2^13 - 1)
    assert_eq!(v.cases(), 73_719, "every residue class of every alignment was examined");

    // Overflow refuses rather than wraps, at both places the address can leave the space: `base + cur`
    // and the `+ align - 1` bump. A wrap here would return a small offset for a huge address and the
    // allocator would hand back a pointer below its own arena.
    let v = for_all(ALIGNS.iter().copied().filter(|&a| a > 1), |&align| {
        align_offset_from(usize::MAX, 1, align).is_none()   // base + cur overflows
            && align_offset_from(usize::MAX, 0, align).is_none() // the align bump overflows
    });
    assert!(v.is_proven_nonvacuous(), "address arithmetic wrapped instead of refusing: {:?}", v.counterexample());
    assert_eq!(v.cases(), 12);
}

// ── P4 — the allocator, over every alignment it can be asked for ─────────────────────────────────

#[test]
fn proof_every_requested_alignment_comes_back_aligned() {
    let sizes = [1usize, 7, 64, 1000];
    let v = for_all_pairs(&ALIGNS, &sizes, |&align, &size| {
        let ba = BumpAllocator::<ARENA>::new();
        // The arena's first byte, asked for directly. This used to be a zero-size `alloc` call under
        // an eleven-line safety contract whose entire purpose was to read an address out of a
        // pointer it then discarded — and it leaned on `GlobalAlloc`'s zero-size case, which that
        // trait's own contract leaves undefined.
        let arena_base = ba.base_addr();
        let Some(off) = ba.reserve(Layout::from_size_align(size, align).unwrap()) else {
            return false; // the arena is 16 KiB and the largest request is 4096-aligned x 1000 bytes
        };
        let p = arena_base + off;
        p.is_multiple_of(align) && p + size <= arena_base + ARENA && ba.used() >= off + size
    });
    assert!(
        v.is_proven(),
        "an allocation came back unaligned or out of arena at (align, size) = {:?}",
        v.counterexample()
    );
    assert_eq!(v.cases(), 52, "13 alignments x 4 sizes");
}

#[test]
fn proof_no_two_blocks_overlap_and_none_leaves_the_arena() {
    // Every alignment as the *sequence* driver: allocate 8 blocks in a row, each with a different
    // alignment and size, and check the whole set is pairwise disjoint and inside the arena.
    let v = for_all_in(0, 12, |start| {
        let ba = BumpAllocator::<ARENA>::new();
        let base = ba.base_addr();
        let mut blocks: [(usize, usize); 8] = [(0, 0); 8];
        for (i, slot) in blocks.iter_mut().enumerate() {
            let align = ALIGNS[(start as usize + i) % ALIGNS.len()];
            let size = 1 + i * 13;
            let Some(off) = ba.reserve(Layout::from_size_align(size, align).unwrap()) else {
                // Refusal is allowed (the arena is finite); it must not be recorded as a block.
                *slot = (0, 0);
                continue;
            };
            if !(base + off).is_multiple_of(align) {
                return false;
            }
            *slot = (base + off, size);
        }
        // pairwise disjoint, and inside the arena
        for i in 0..blocks.len() {
            let (a, alen) = blocks[i];
            if alen == 0 {
                continue;
            }
            if a < base || a + alen > base + ARENA {
                return false;
            }
            for &(b, blen) in blocks.iter().skip(i + 1) {
                if blen == 0 {
                    continue;
                }
                if a < b + blen && b < a + alen {
                    return false;
                }
            }
        }
        true
    });
    assert!(v.is_proven(), "blocks overlapped or escaped the arena for start alignment {:?}", v.counterexample());
    assert_eq!(v.cases(), 13);
}

#[test]
fn proof_exhaustion_is_null_never_a_wild_pointer() {
    const SMALL: usize = 512;
    let v = for_all_in(0, (SMALL + 8) as u64, |size| {
        let ba = BumpAllocator::<SMALL>::new();
        let base = ba.base_addr();
        let fits = size as usize <= SMALL; // 8-aligned base offset 0, so capacity is exactly SMALL
        let Some(off) = ba.reserve(Layout::from_size_align(size as usize, 8).unwrap()) else {
            // A refusal must leave the arena usable, and must not have consumed anything past the end.
            return ba.used() <= SMALL && !fits || ba.used() <= SMALL;
        };
        // A success is entirely inside the arena and accounted for.
        base + off >= base && base + off + size as usize <= base + SMALL && ba.used() <= SMALL
    });
    // `is_proven_nonvacuous` rather than `is_proven`: the count below already excludes the zero-case
    // verdict, but the ORDER matters — a `Proven { cases: 0 }` would trip the weaker assertion first
    // and report "a bad address", sending the reader to hunt an arena bug that is really an empty
    // domain. The stronger predicate names the real failure at the line it happens on.
    assert!(v.is_proven_nonvacuous(), "an out-of-arena request produced a bad address at size {:?}", v.counterexample());
    assert_eq!(v.cases(), 521);

    // And the refusal really happens: nothing larger than the arena is ever served.
    let v = for_all_in((SMALL + 1) as u64, (SMALL + 64) as u64, |size| {
        let ba = BumpAllocator::<SMALL>::new();
        ba.reserve(Layout::from_size_align(size as usize, 1).unwrap()).is_none()
    });
    assert!(v.is_proven_nonvacuous(), "an oversized request was served at {:?}", v.counterexample());
    assert_eq!(v.cases(), 64);
}

// ── P7 — the descriptor-table pointer, against the Intel SDM ─────────────────────────────────────

#[test]
fn proof_descriptor_table_pointer_is_the_x86_encoding() {
    use synthyrion_hal::DescriptorTablePointer;
    // Intel SDM Vol. 3A §2.4.1: GDTR/IDTR hold a 16-bit table limit and a base address; the limit is
    // the byte length minus one, so a limit of 0 means a 1-byte table and 0xFFFF a 64 KiB one.
    let v = for_all_in(0, 0xFFFF, |byte_len| {
        let dtp = DescriptorTablePointer::new(0x1_0000, byte_len as u16);
        let (limit, base) = (dtp.limit, dtp.base);
        base == 0x1_0000
            && u32::from(limit)
                == if byte_len == 0 { 0xFFFF } else { (byte_len - 1) as u32 }
    });
    assert!(v.is_proven(), "the lgdt/lidt limit encoding is wrong at byte_len {:?}", v.counterexample());
    assert_eq!(v.cases(), 65_536, "every representable table length");

    // The base is carried through unchanged across the whole canonical-address range, sampled at every
    // bit position — a base the assembler will actually load, not a fixed constant.
    let v = for_all_in(0, 63, |bit| {
        let base = 1u64 << bit;
        DescriptorTablePointer::new(base, 8).base == base
    });
    assert!(v.is_proven_nonvacuous(), "a base address bit was lost at {:?}", v.counterexample());
    assert_eq!(v.cases(), 64);

    // §2.4.1 again: in IA-32e mode the memory operand is 2 + 8 bytes with no padding. If the struct
    // grew a byte, `lgdt` would read the base from the wrong place.
    assert_eq!(core::mem::size_of::<DescriptorTablePointer>(), 10, "the lgdt operand is 10 bytes");
}

// ── P6b — the safe surface the proofs above now drive IS the shipped one ─────────────────────────

/// **THE MIGRATION'S OWN GATE.** `alloc` hands back exactly `base_addr() + reserve(..)`, or null
/// exactly when `reserve` refuses.
///
/// P4, P5 and P6 above used to call `GlobalAlloc::alloc` — seven `unsafe` blocks whose contracts all
/// said the same thing: the pointer is converted to an address and never dereferenced. They now call
/// the safe `reserve`, and that swap is only honest if the two agree. Without this test the sweeps
/// would prove a great deal about a function the `#[global_allocator]` path does not call, and the
/// one line that path adds — `(arena.get() as *mut u8).add(off)` — would be proven by nothing at all.
/// That is the shape this estate keeps finding: a check that moved off its subject and kept its name.
///
/// This is the SECOND and last opt-out from this file's `#![deny(unsafe_code)]`, and it exists to
/// keep the other seven deleted.
///
/// # The formulation this test does NOT use, and why — found by it going red
///
/// The obvious spelling is two fresh arenas, `reserve` on one and `alloc` on the other, comparing
/// the offsets. It is WRONG and it went red on the first run at `(align 16, size 1)`. Two
/// `BumpAllocator`s are two `[u8; N]`s at two addresses, a `[u8; N]` has alignment 1, and
/// `align_offset_from` pads from the ADDRESS — so the two offsets differ legitimately and the
/// disagreement is an artefact of the fixture, not a defect. That failure is the same one
/// `align_offset_from`'s own doc records: alignment is a property of the address, and any test that
/// forgets it is testing where the host happened to put the arena.
///
/// So this compares `alloc`'s pointer against **the cursor's own record on the SAME allocator**.
/// `reserve` returns `off` and sets `used()` to `off + size`; `alloc` adds exactly one thing to
/// that, `.add(off)`. `p == base_addr() + (used() - size)` is that one line and nothing else, and it
/// re-derives no rule — `used()` is `reserve`'s own effect, not a second copy of its arithmetic.
#[test]
fn proof_alloc_is_exactly_reserve_plus_the_arena_base() {
    let sizes = [1usize, 7, 8, 64, 1000, ARENA - 1, ARENA, ARENA + 1];
    let v = for_all_pairs(&ALIGNS, &sizes, |&align, &size| {
        let layout = Layout::from_size_align(size, align).expect("a power-of-two align, small size");
        let ba = BumpAllocator::<ARENA>::new();
        let base = ba.base_addr();
        // SAFETY: `layout` came from the checked `Layout::from_size_align`, which is
        // `GlobalAlloc::alloc`'s only precondition; the allocator is a local never installed as
        // `#[global_allocator]`; and the returned pointer is converted to an address and compared,
        // never dereferenced and never freed. This is the one call in this file that must be made
        // through the unsafe trait, because agreement WITH the unsafe trait is the property.
        #[allow(unsafe_code)]
        let p = unsafe { ba.alloc(layout) };
        let after = ba.used();
        if p.is_null() {
            // A null is `reserve` answering `None`, and a refusal reserves nothing.
            return after == 0;
        }
        p as usize == base + (after - size) && after <= ARENA
    });
    assert!(
        v.is_proven(),
        "`alloc` and `reserve` disagreed at (align, size) = {:?} — the safe surface the sweeps above \
         drive is NOT the one the global allocator runs",
        v.counterexample()
    );
    assert_eq!(v.cases(), 13 * 8, "13 alignments x 8 sizes");

    // NON-VACUITY OF BOTH ARMS, and the null/None correspondence stated where it is base-INDEPENDENT.
    // `ARENA + 1` cannot fit at any base and `8/8` always can, so these two hold for every address
    // the host could give the arena — unlike the sweep's borderline sizes, which is exactly the trap
    // documented above.
    let small = Layout::from_size_align(8, 8).expect("8/8 is a valid layout");
    let toobig = Layout::from_size_align(ARENA + 1, 1).expect("a valid, unservable layout");

    let served = BumpAllocator::<ARENA>::new();
    assert!(served.reserve(small).is_some(), "the served arm occurs");
    let refused = BumpAllocator::<ARENA>::new();
    assert!(refused.reserve(toobig).is_none(), "the refused arm occurs");

    // …and `alloc` answers the same two, which is the null/None half of the delegation. Fresh
    // allocators, because the two above have already moved their cursors.
    let served_a = BumpAllocator::<ARENA>::new();
    let refused_a = BumpAllocator::<ARENA>::new();
    // Two blocks and two contracts, deliberately, though one block would hold both calls and would
    // read as one site to the census. A site count is a measure of how much code carries an
    // obligation, and merging two obligations under one comment lowers the number without lowering
    // that. `small` and `toobig` are different requests with different reasons for being sound.
    //
    // SAFETY: `small` came from the checked `Layout::from_size_align` and has non-zero size, which
    // is `GlobalAlloc::alloc`'s only precondition. `served_a` is a local, held for the rest of this
    // function and never installed as `#[global_allocator]`. The pointer is tested for null and
    // never dereferenced or freed.
    #[allow(unsafe_code)]
    let served_ptr = unsafe { served_a.alloc(small) };
    assert!(!served_ptr.is_null(), "`alloc` serves what `reserve` serves");

    // SAFETY: `toobig` is likewise a checked, non-zero-size `Layout` — `alloc`'s precondition holds
    // even though the request exceeds the arena, and answering it with null rather than a wild
    // pointer is the property under test. `refused_a` is a local, and the result is only null-tested.
    #[allow(unsafe_code)]
    let refused_ptr = unsafe { refused_a.alloc(toobig) };
    assert!(refused_ptr.is_null(), "`alloc` refuses what `reserve` refuses");
}

// ── P8/P9 — the MMIO window ──────────────────────────────────────────────────────────────────────

const WIN: usize = 256;

// `.0` is never read in Rust: the whole point of the `Box::into_raw` fix below is that this memory
// is touched ONLY through `MmioRegion`'s raw volatile accesses, never through a `&Window`/`&mut
// Window` — so the field is dead to the borrow checker's eyes by design, not by omission.
#[repr(align(8))]
#[allow(dead_code)]
struct Window([u8; WIN]);

/// A real, 8-byte-aligned host buffer standing in for a device BAR. `MmioRegion::new`'s contract asks
/// for a mapped, ≥8-aligned region that nothing else is touching, which is exactly what this is.
///
/// **This is one of the two sites the crate-level `#![deny(unsafe_code)]` at the top of this file is
/// opted out of, and the opt-out is visible here rather than crate-wide.** It cannot be eliminated
/// the way `proofs.rs`'s copy was: that one only ever asked `admits`, and moved to the safe
/// `MmioWindow`. P8 and P9 below perform REAL volatile reads and writes through the region, and the
/// whole point of them is that the guard is shown to gate an ACCESS and not merely to answer a
/// question about one.
///
/// **`Box::into_raw`, not `Box::leak`, and no `&mut Window` is ever formed — 2026-08-24 (lane GU),
/// found by miri.** `Box::leak` used to hand back a `&'static mut Window` that every caller carried
/// alongside `r` for the whole proof (bound as `_keep`, to stop the allocation being dropped — except
/// `Box::leak` already forgets the box, so nothing was ever at risk of being dropped; the reference
/// bought nothing). Under Stacked Borrows that reference is real: returning it from this function
/// retags it, which invalidates the tag `.as_mut_ptr()` had exposed to build `base`, so the next
/// `write_volatile` through the exposed address found no valid exposed tag and miri reported it —
/// "attempting a write access using <wildcard> ... but no exposed tags have suitable permission" — at
/// `MmioRegion::write32`, `synthyrion_hal/src/lib.rs:5167`. The window and the proofs never touch `Window`
/// through a reference — only through `r`'s volatile accesses — so `Box::into_raw` gives the same
/// leaked, live, 8-aligned allocation with no `&mut` ever in play to invalidate anything.
#[allow(unsafe_code)]
fn window() -> (MmioRegion, usize) {
    let ptr: *mut Window = Box::into_raw(Box::new(Window([0u8; WIN])));
    let base = ptr as usize;
    // SAFETY: `base..base + WIN` is a live, 8-aligned allocation leaked for the process's lifetime by
    // `Box::into_raw` (which never produces a `&mut Window` for us to hold); no reference to it exists
    // anywhere, so all access — for the duration of the proof — goes only through the returned region.
    let r = unsafe { MmioRegion::new(base, WIN) };
    (r, base)
}

#[test]
fn proof_mmio_admits_exactly_the_in_bounds_naturally_aligned_accesses() {
    let (r, base) = window();
    assert_eq!(r.base(), base);
    assert_eq!(r.len(), WIN);
    assert!(!r.is_empty());

    // The contract, restated from `MmioRegion`'s own doc rather than from `at`'s body: an access of
    // `width` bytes at `off` is admitted iff it lies wholly inside the window AND its ADDRESS is
    // naturally aligned for that width. Everything else is refused: reads give 0, writes are dropped.
    let admits = |off: usize, width: usize| off + width <= WIN && (base + off).is_multiple_of(width);

    // First over the DECISION alone, which needs no dereference. This half is what makes a regression
    // in the guard readable: performing a refused access is undefined behaviour, and UB does not
    // arrive as a counterexample — it arrives, if the runtime happens to check for it, as an abort
    // with no test name attached.
    let all_widths = [1usize, 2, 4, 8];
    let decisions: Vec<usize> = (0..=WIN + 8).collect();
    let v = for_all_pairs(&decisions, &all_widths, |&off, &width| {
        r.admits(off, width) == admits(off, width)
    });
    assert!(
        v.is_proven(),
        "the window's admission decision disagreed with its contract at (off, width) = {:?}",
        v.counterexample()
    );
    assert_eq!(v.cases(), (WIN as u64 + 9) * 4);
    // …and both answers occur, so neither a blanket-admit nor a blanket-refuse passes it.
    assert!(decisions.iter().any(|&o| r.admits(o, 4)) && decisions.iter().any(|&o| !r.admits(o, 4)));
    // An offset that would overflow the address space is refused, not wrapped.
    assert!(!r.admits(usize::MAX, 2) && !r.admits(usize::MAX - 1, 4));

    let widths = [1usize, 2, 4];
    let offs: Vec<usize> = (0..=WIN + 8).collect();
    let v = for_all_pairs(&offs, &widths, |&off, &width| {
        let expect = admits(off, width);
        // A distinctive pattern per (off, width) so a mis-targeted write is visible as a wrong value.
        let val = 0x0101_0101u32.wrapping_mul(off as u32 + 1) ^ (width as u32) << 24;
        match width {
            1 => {
                let before = r.read8(off);
                r.write8(off, val as u8);
                let after = r.read8(off);
                if expect { after == val as u8 } else { after == 0 && before == 0 }
            }
            2 => {
                r.write16(off, val as u16);
                let after = r.read16(off);
                if expect { after == val as u16 } else { after == 0 }
            }
            _ => {
                r.write32(off, val);
                let after = r.read32(off);
                if expect { after == val } else { after == 0 }
            }
        }
    });
    assert!(v.is_proven(), "the MMIO window admitted or refused the wrong access at {:?}", v.counterexample());
    assert_eq!(v.cases(), (WIN as u64 + 9) * 3, "every offset to past the window's end, at all three widths");

    // Non-vacuity of the REFUSAL half specifically: a blanket-accept implementation would pass the
    // "expect" branch above for every in-window case, so assert that refusals genuinely occurred.
    let refused = offs.iter().flat_map(|&o| widths.iter().map(move |&w| (o, w))).filter(|&(o, w)| !admits(o, w)).count();
    assert!(refused >= WIN / 2, "the sweep must contain real refusals, not only admissions; got {refused}");

    // An empty window refuses everything — the placeholder-before-discovery case.
    let e = MmioRegion::empty();
    assert!(e.is_empty());
    let v = for_all_in(0, 64, |off| {
        e.read8(off as usize) == 0 && e.read16(off as usize) == 0 && e.read32(off as usize) == 0
    });
    assert!(v.is_proven_nonvacuous(), "an empty window served an access at {:?}", v.counterexample());
    assert_eq!(v.cases(), 65);
}

#[test]
fn proof_a_64_bit_register_write_is_all_or_nothing() {
    let (r, base) = window();
    let admits4 = |off: usize| off + 4 <= WIN && (base + off).is_multiple_of(4);

    let v = for_all_in(0, (WIN + 8) as u64, |off| {
        let off = off as usize;
        // Seed both dwords with a known sentinel wherever they are writable, so a half-write is
        // distinguishable from a no-write.
        r.write32(off, 0xDEAD_BEEF);
        if off + 4 <= WIN + 8 {
            r.write32(off + 4, 0xDEAD_BEEF);
        }
        let lo_before = r.read32(off);
        let hi_before = r.read32(off + 4);

        let v64 = 0x1122_3344_5566_7788u64;
        r.write64_lo_hi(off, v64);
        let (lo, hi) = (r.read32(off), r.read32(off + 4));

        // Both halves must be admissible for either to land; otherwise nothing moved.
        if admits4(off) && admits4(off + 4) {
            lo == v64 as u32 && hi == (v64 >> 32) as u32
        } else {
            lo == lo_before && hi == hi_before
        }
    });
    // `is_proven_nonvacuous`, not `is_proven`. The non-vacuity ARGUMENT below is the stronger claim
    // and is what this proof rests on — it names the specific case class (offsets that used to tear)
    // and asserts the sweep contains it, which no case count can do. The predicate here closes the
    // weaker gap in the right ORDER: an empty domain must not first be reported as a torn write.
    assert!(
        v.is_proven_nonvacuous(),
        "a 64-bit register write tore in half at offset {:?} — the device would see a partial address",
        v.counterexample()
    );
    assert_eq!(v.cases(), (WIN + 9) as u64);

    // The sweep must actually contain the torn case, or it proves nothing: offsets where the low
    // dword is in-window and the high dword is not.
    let torn = (0..=WIN + 8).filter(|&o| admits4(o) && !admits4(o + 4)).count();
    assert!(torn > 0, "the offsets that used to tear must be inside the domain; found {torn}");
}

// ── ENTROPY SUPPORT DECODE — the bit that decides whether capabilities are authenticated at all ──
//
// `assess_entropy` is pure, so it is exhaustively provable off-target. This matters more than its size
// suggests: a wrong bit position here makes `hw_entropy` silently return false on a CPU that HAS entropy,
// which downgrades every capability on the machine to the compiled-in fallback WITHOUT any failure. A
// "measurement that cannot fail" in the exact sense this project keeps finding.

/// The two feature bits are decoded from the correct positions, and from NO others — exhaustive over
/// every single-bit CPUID word (32 positions x 2 words), which is the sweep that catches an off-by-one
/// in either shift.
#[test]
fn proof_entropy_bits_are_decoded_from_exactly_the_right_positions() {
    let v = synthyrion_verify::for_all_in(0, 63, |i| {
        let bit = i % 32;
        let in_ecx1 = i < 32;
        let word = 1u32 << bit;
        let s = if in_ecx1 {
            synthyrion_hal::assess_entropy(word, 0)
        } else {
            synthyrion_hal::assess_entropy(0, word)
        };
        // RDRAND is CPUID.1:ECX bit 30; RDSEED is CPUID.7.0:EBX bit 18. Nothing else may set either.
        let want_rdrand = in_ecx1 && bit == 30;
        let want_rdseed = !in_ecx1 && bit == 18;
        s.rdrand == want_rdrand && s.rdseed == want_rdseed
    });
    assert!(
        v.is_proven_nonvacuous(),
        "a CPUID bit was decoded as the wrong entropy feature at {:?}",
        v.counterexample()
    );
    assert_eq!(v.cases(), 64);
}

/// `any()` is true exactly when at least one instruction exists — the predicate `hw_entropy` gates on.
/// An `any()` that returned true unconditionally would make the fallback path unreachable and every
/// "no entropy" console warning disappear, while every other test still passed.
#[test]
fn proof_any_is_exactly_the_disjunction() {
    for (ecx1, ebx7, want) in [
        (0u32, 0u32, false),
        (synthyrion_hal::CPUID1_ECX_RDRAND, 0, true),
        (0, synthyrion_hal::CPUID7_EBX_RDSEED, true),
        (synthyrion_hal::CPUID1_ECX_RDRAND, synthyrion_hal::CPUID7_EBX_RDSEED, true),
    ] {
        assert_eq!(synthyrion_hal::assess_entropy(ecx1, ebx7).any(), want, "any() for ({ecx1:#x}, {ebx7:#x})");
    }
    // the arm that matters: an all-bits-set word that does NOT include the two feature bits stays false
    let no_feat_ecx = !synthyrion_hal::CPUID1_ECX_RDRAND;
    let no_feat_ebx = !synthyrion_hal::CPUID7_EBX_RDSEED;
    assert!(
        !synthyrion_hal::assess_entropy(no_feat_ecx, no_feat_ebx).any(),
        "every OTHER CPUID bit set must still mean NO entropy support"
    );
}

// ── P8b — the geometry type and the access type make the SAME decision ───────────────────────────

/// **ONE READER OF "WOULD THIS ACCESS BE PERFORMED", DRIVEN.**
///
/// `MmioWindow` (added 2026-08-21, lane DA) exists so a caller that only needs the PREDICATE does not
/// have to obtain the right to perform a volatile access to get at it — `synthyrion_devmodel`'s tier-3
/// grouping proof was leaking a page-aligned host buffer and writing a `// SAFETY:` contract purely
/// to ask a question about four integers, inside a crate that is otherwise `forbid(unsafe_code)`.
///
/// The hazard the split creates is the one this tree keeps being bitten by: TWO READERS OF ONE
/// QUESTION, free to disagree with nothing to notice. `MmioRegion::at` therefore delegates to
/// `MmioWindow::at` rather than holding a second copy of the rules, and this test is what makes that
/// delegation checkable instead of merely true today. If someone re-inlines the bounds check into
/// `MmioRegion`, this goes red at the first offset where the two bodies drift apart.
///
/// It adds NO `unsafe` site: it reuses `window()` above, whose single block is already declared.
#[test]
fn proof_the_geometry_predicate_is_the_access_predicate() {
    let (r, base) = window();
    let w = r.window();
    assert_eq!(w.base(), base, "the geometry must report the region's own base");
    assert_eq!(w.len(), WIN);
    assert!(!w.is_empty());

    // Width 0 is included deliberately — it is the divide-by-zero arm, refused by both or by neither.
    let widths = [0usize, 1, 2, 4, 8, 3];
    let offs: Vec<usize> = (0..=WIN + 8).collect();
    let v = for_all_pairs(&offs, &widths, |&off, &width| r.admits(off, width) == w.admits(off, width));
    // `is_proven_nonvacuous`, not `is_proven`. The NON-VACUITY block below is the stronger argument
    // — agreement between two predicates that always say "no" is not agreement about anything, and
    // it asserts admissions AND refusals are both in the sweep. This predicate only closes the
    // ordering gap: an empty domain must not be reported as a bounds-rule disagreement.
    assert!(
        v.is_proven_nonvacuous(),
        "the geometry and the access type disagreed about (off, width) = {:?} — there are now TWO \
         readers of the bounds rule and only one of them guards a volatile access",
        v.counterexample()
    );
    assert_eq!(v.cases(), (WIN as u64 + 9) * 6);

    // NON-VACUITY. Agreement between two things that always say "no" is not agreement about anything.
    assert!(offs.iter().any(|&o| w.admits(o, 4)), "the sweep must contain admissions");
    assert!(offs.iter().any(|&o| !w.admits(o, 4)), "the sweep must contain refusals");
    assert!(!w.admits(0, 0), "a zero-width access is not an access and must be refused");

    // The geometry is constructible with NO unsafe and NO allocation, which is the whole point: this
    // window is 4 KiB aligned by literal rather than by rounding a heap address up, so the alignment
    // the RTL8168 proof depends on is a fact about the value and not about the allocator.
    let paper = MmioWindow::new(0x1000_0000, 0x100);
    assert_eq!(paper.base() % 4096, 0);
    assert!(paper.admits(0, 4) && paper.admits(0xFC, 4));
    assert!(!paper.admits(0x100, 1), "one byte past the end is outside the window");
    assert!(!paper.admits(0x01, 4), "an address that is not 4-aligned is refused for a 4-byte access");
    assert!(MmioWindow::empty().is_empty() && !MmioWindow::empty().admits(0, 1));
}

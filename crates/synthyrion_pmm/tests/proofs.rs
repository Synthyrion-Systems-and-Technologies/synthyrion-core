// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — PROOFS of the physical frame allocator, against an independent shadow model of the pool.
//!
//! # The property that matters, and the one the old proof could not see
//!
//! Ten crates sit on this allocator, and everything physical in the OS is built from what it hands out.
//! There is exactly one catastrophic failure: **the same frame handed to two owners while both believe
//! they hold it exclusively**. That is not a leak or a panic — it is two address spaces sharing a page
//! neither knows is shared, and it is discovered days later as corruption with no path back to the cause.
//!
//! The proof that stood here before counted. It checked that after `k` allocations `used() == k` and
//! `free_count() == 64 - k`, and that the pool restored. Every one of those assertions is true of an
//! allocator that returns `Frame(0)` sixty-four times in a row. **A counting invariant cannot see a
//! double-hand-out**, because the count is right either way. P1 is the property that was missing.
//!
//! # The oracle
//!
//! [`Shadow`] is a `BTreeSet<usize>` of the frames the specification says are taken, maintained by the
//! test from the *operations issued*, never from the allocator's answers. It is a set — no bitmap, no
//! words, no bit arithmetic — so it shares nothing with the implementation but the specification. Every
//! property below compares the allocator against it, and where the allocator returns a frame, the shadow
//! is asked whether that frame was free *before* being told that it is now taken.
//!
//! # What these proofs do NOT establish
//!
//!   * **Nothing about the memory itself.** This crate hands out frame *numbers*. Whether the physical
//!     RAM behind one is present, writable, or already mapped by firmware is `synthyrion_vmm`'s and the memory
//!     map's business. A perfectly correct allocation of a frame that does not exist is still a fault.
//!   * **Nothing about concurrency.** `&mut self` on every mutator means the compiler enforces exclusive
//!     access, but these proofs are single-threaded sequences and say nothing about an SMP bring-up that
//!     puts the allocator behind a lock.
//!   * **Nothing about fragmentation as a policy.** P7 proves `alloc_contiguous` returns a genuinely free
//!     contiguous run when one exists in the scanned order; it does not prove the allocator finds the
//!     *best* run, and first-fit will fragment.
//!
//!   P1 **NO FRAME IS EVER HANDED OUT TWICE** — over generated operation sequences, every frame returned
//!      was free in the shadow at that moment. The property a counting invariant cannot express.
//!   P2 THE COUNTERS TRACK THE SHADOW EXACTLY — `used`/`free_count`/`total` against set cardinality, after
//!      every single operation rather than at the end.
//!   P3 NO FRAME OUTSIDE THE POOL IS EVER RETURNED — over every total from 1 to 200, so the pools whose
//!      size is not a multiple of 64 (where the final word carries padding bits) are all covered.
//!   P4 EXHAUSTION IS EXACT — a pool of `n` yields exactly `n` frames and then `None`, for every `n`
//!      including zero.
//!   P5 A REJECTED FREE CHANGES NOTHING — double-free and out-of-range return `false` and leave the
//!      counters and the allocatable set untouched. A `used -= 1` on a rejected path underflows.
//!   P6 RESERVED FRAMES ARE NEVER HANDED OUT — and `reserve` returns exactly the newly-reserved count, so
//!      re-reserving an overlapping region cannot inflate `used` past `total`.
//!   P7 A CONTIGUOUS RUN IS GENUINELY CONTIGUOUS AND GENUINELY FREE — checked against the shadow on
//!      deliberately fragmented pools.
//!   P8 **HOSTILE ARITHMETIC IS SURVIVED** — the firmware-supplied `(start, count)` that overflowed, and
//!      the frame number whose address wrapped into live memory. **Both refuted the implementation.**
//!   P9 ADDRESS CONVERSION ROUND-TRIPS OVER ITS VALID DOMAIN, PLUS A NON-VACUITY CENSUS.

use std::collections::BTreeSet;

use synthyrion_pmm::{Frame, FrameAllocator, FRAME_SIZE};
use synthyrion_verify::for_all_in;

/// **The oracle.** The set of frames the specification says are taken.
///
/// Deliberately a `BTreeSet<usize>` and not a bitmap: the implementation is 64 frames per word with bit
/// arithmetic, and a shadow written the same way would reproduce a shift or mask bug identically on both
/// sides and report agreement. A set has no words and no bits.
#[derive(Default)]
struct Shadow {
    taken: BTreeSet<usize>,
    total: usize,
}

impl Shadow {
    fn new(total: usize) -> Self {
        Shadow { taken: BTreeSet::new(), total }
    }
    fn is_free(&self, f: usize) -> bool {
        f < self.total && !self.taken.contains(&f)
    }
    /// Record a hand-out. Returns false if the frame was NOT free — which is the P1 violation.
    fn take(&mut self, f: usize) -> bool {
        if !self.is_free(f) {
            return false;
        }
        self.taken.insert(f);
        true
    }
    fn release(&mut self, f: usize) -> bool {
        self.taken.remove(&f)
    }
    fn used(&self) -> usize {
        self.taken.len()
    }
    /// The lowest run of `count` consecutive free frames, scanning upward — the specification of
    /// `alloc_contiguous`'s first-fit contract, computed without touching the allocator.
    fn first_free_run(&self, count: usize) -> Option<usize> {
        if count == 0 || count > self.total {
            return None;
        }
        let mut run = 0usize;
        for f in 0..self.total {
            if self.taken.contains(&f) {
                run = 0;
            } else {
                run += 1;
                if run == count {
                    return Some(f + 1 - count);
                }
            }
        }
        None
    }
}

/// A splitmix-style mix, so op sequences explore genuinely different pool shapes rather than 400 near
/// copies — a linear step would allocate and free in nearly the same pattern every seed and the
/// fragmentation P7 needs would never arise.
fn mix(state: &mut u64) -> u64 {
    *state ^= *state >> 30;
    *state = state.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    *state ^= *state >> 27;
    *state = state.wrapping_mul(0x94D0_49BB_1331_11EB);
    *state ^= *state >> 31;
    *state
}

/// Pool size used by the sequence sweeps. 100 is not a multiple of 64, so every sequence exercises the
/// final word's padding bits — the region an allocator can hand out by mistake and a 64-frame pool never
/// touches.
const POOL: usize = 100;
/// Operation sequences swept.
const SEQS: u64 = 400;
/// Operations per sequence.
const OPS: usize = 60;

/// Run one generated operation sequence against both the allocator and the shadow, returning `false` the
/// moment they disagree. Every property that quantifies over sequences funnels through this so the
/// disagreement is caught at the operation that caused it, not at the end.
fn replay(seed: u64, check: &mut dyn FnMut(&FrameAllocator, &Shadow) -> bool) -> bool {
    let mut fa = FrameAllocator::new(POOL);
    let mut sh = Shadow::new(POOL);
    let mut live: Vec<usize> = Vec::new();
    let mut s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x00A1_10C8);

    for _ in 0..OPS {
        match mix(&mut s) % 4 {
            0 => {
                // Single allocation.
                if let Some(f) = fa.alloc() {
                    if !sh.take(f.0) {
                        return false; // P1: handed out a frame that was not free
                    }
                    live.push(f.0);
                } else if sh.used() != POOL {
                    return false; // refused while the shadow says frames remain
                }
            }
            1 => {
                // Free something we hold, or attempt an invalid free.
                if live.is_empty() {
                    continue;
                }
                let idx = (mix(&mut s) as usize) % live.len();
                let f = live.swap_remove(idx);
                if !fa.free(Frame(f)) || !sh.release(f) {
                    return false;
                }
            }
            2 => {
                // Reserve a region, possibly overlapping already-used frames.
                let start = (mix(&mut s) as usize) % POOL;
                let count = (mix(&mut s) as usize) % 12;
                let expected: Vec<usize> =
                    (start..(start + count).min(POOL)).filter(|f| sh.is_free(*f)).collect();
                let n = fa.reserve(Frame(start), count);
                if n != expected.len() {
                    return false; // the newly-reserved count must be exact
                }
                for f in expected {
                    if !sh.take(f) {
                        return false;
                    }
                }
            }
            _ => {
                // Contiguous allocation for a DMA buffer.
                let count = (mix(&mut s) as usize) % 6;
                let expect = sh.first_free_run(count);
                match (fa.alloc_contiguous(count), expect) {
                    (Some(f), Some(want)) => {
                        if f.0 != want {
                            return false; // not the first-fit run the specification names
                        }
                        for x in f.0..f.0 + count {
                            if !sh.take(x) {
                                return false; // P1 again, for the contiguous path
                            }
                            live.push(x);
                        }
                    }
                    (None, None) => {}
                    _ => return false, // one found a run and the other did not
                }
            }
        }
        if !check(&fa, &sh) {
            return false;
        }
    }
    true
}

#[test]
fn proof_p1_no_frame_is_ever_handed_out_twice() {
    // **The property the previous proof could not express.** A counting invariant — `used() == k` after k
    // allocations — is satisfied exactly as well by an allocator that returns `Frame(0)` every time. What
    // makes a frame allocator correct is not the arithmetic; it is that two callers never hold the same
    // page. Every frame the allocator returns is checked against the shadow *before* being recorded, so a
    // repeat is caught at the moment of the second hand-out.
    //
    // 400 sequences of 60 mixed operations over a 100-frame pool: allocations, frees, overlapping
    // reserves and contiguous runs, interleaved from the seed.
    let v = for_all_in(0, SEQS - 1, |seed| replay(seed, &mut |_, _| true));
    assert!(v.is_proven_nonvacuous(), "P1 FAILED — a frame was handed out while already owned: {v:?}");
    assert_eq!(v.cases(), SEQS);

    // Non-vacuity: the sequences must actually exhaust and recycle frames, or "never twice" is trivially
    // satisfied by a pool that was never under pressure. Recycling is where the bug would live — a `free`
    // that clears the wrong bit hands the frame out again while the original owner still has it.
    let mut recycled = 0u32;
    for seed in 0..SEQS {
        let mut fa = FrameAllocator::new(8);
        let mut seen = BTreeSet::new();
        let mut s = seed | 1;
        for _ in 0..40 {
            if mix(&mut s).is_multiple_of(2) {
                if let Some(f) = fa.alloc() {
                    if !seen.insert(f.0) {
                        recycled += 1;
                    }
                }
            } else {
                let _ = fa.free(Frame((mix(&mut s) % 8) as usize));
            }
        }
    }
    assert!(recycled > 1_000, "only {recycled} frames were recycled — the reuse path is barely exercised");
}

#[test]
fn proof_p2_the_counters_track_the_shadow_after_every_single_operation() {
    // `used()` and `free_count()` are what a caller consults before deciding whether an allocation is
    // worth attempting, and what an out-of-memory policy acts on. Checked after **every** operation
    // rather than at the end of the sequence, because a counter that drifts up on one path and down on
    // another can be exactly right at the end of a balanced run and wrong throughout it.
    let v = for_all_in(0, SEQS - 1, |seed| {
        replay(seed, &mut |fa, sh| {
            fa.used() == sh.used() && fa.free_count() == POOL - sh.used() && fa.total() == POOL
        })
    });
    assert!(v.is_proven_nonvacuous(), "P2 failed — a counter drifted from the shadow: {v:?}");

    // And the identity that makes the pair meaningful at all.
    let w = for_all_in(0, 200, |n| {
        let mut fa = FrameAllocator::new(n as usize);
        let mut ok = fa.used() + fa.free_count() == n as usize;
        for _ in 0..(n / 2) {
            fa.alloc();
            ok &= fa.used() + fa.free_count() == n as usize;
        }
        ok
    });
    assert!(w.is_proven_nonvacuous(), "P2 failed — used + free != total: {w:?}");
}

#[test]
fn proof_p3_no_frame_outside_the_pool_is_ever_returned() {
    // The bitmap is 64 frames to a word, so a pool whose size is not a multiple of 64 has spare bits in
    // its final word that correspond to no frame. Those are pre-marked used; if that marking were missed,
    // or the mask computed one bit off, the allocator would hand out a frame number past the end of RAM —
    // and every counter would still balance, because the frame is real as far as the bitmap is concerned.
    //
    // Swept over EVERY total from 1 to 200, so all 64 residues are covered rather than the convenient ones.
    let v = for_all_in(1, 200, |n| {
        let n = n as usize;
        let mut fa = FrameAllocator::new(n);
        let mut got = Vec::new();
        while let Some(f) = fa.alloc() {
            if f.0 >= n {
                return false; // a frame past the end of the pool
            }
            got.push(f.0);
            if got.len() > n {
                return false; // more frames than exist
            }
        }
        // Exactly the whole pool, each frame once.
        got.len() == n && got.iter().copied().collect::<BTreeSet<_>>().len() == n
    });
    assert!(v.is_proven_nonvacuous(), "P3 failed — a frame outside the pool was handed out: {v:?}");
    assert_eq!(v.cases(), 200, "every pool size from 1 to 200");

    // The same for the contiguous path, which scans differently and could walk past `total` on its own.
    let w = for_all_in(1, 200, |n| {
        let n = n as usize;
        let mut fa = FrameAllocator::new(n);
        match fa.alloc_contiguous(n) {
            Some(f) => f.0 == 0 && fa.used() == n && fa.alloc().is_none(),
            None => false, // a whole-pool run must exist in an empty pool
        }
    });
    assert!(w.is_proven_nonvacuous(), "P3 failed — a whole-pool contiguous run misbehaved: {w:?}");
}

#[test]
fn proof_p4_exhaustion_is_exact_for_every_pool_size_including_zero() {
    // A pool of n yields exactly n frames and then refuses. One too few strands a page of RAM forever;
    // one too many is P1. Zero is included because `new(0)` produces an empty bitmap, and a loop written
    // over `words - 1` underflows on it.
    let v = for_all_in(0, 200, |n| {
        let n = n as usize;
        let mut fa = FrameAllocator::new(n);
        let mut count = 0usize;
        while fa.alloc().is_some() {
            count += 1;
            if count > n {
                return false;
            }
        }
        count == n && fa.used() == n && fa.free_count() == 0 && fa.alloc().is_none()
    });
    assert!(v.is_proven_nonvacuous(), "P4 failed — exhaustion is not exact: {v:?}");
    assert_eq!(v.cases(), 201, "pool sizes 0..=200");

    // The empty pool, pinned separately because it is the one a reader will want to see stated.
    let mut empty = FrameAllocator::new(0);
    assert_eq!(empty.total(), 0);
    assert_eq!(empty.free_count(), 0);
    assert!(empty.alloc().is_none(), "an empty pool hands out nothing");
    assert!(empty.alloc_contiguous(1).is_none());
    assert!(!empty.free(Frame(0)), "and refuses a free it never issued");
}

#[test]
fn proof_p5_a_rejected_free_changes_nothing() {
    // `free` decrements `used`. If a rejected path ever reached the decrement, `used` would underflow —
    // on a `usize`, to a number near 2^64 — and `free_count()`, computed as `total - used`, would
    // underflow in turn. The allocator would then report astronomical free memory while holding none.
    // Both rejection routes are swept: the frame is out of range, and the frame is already free.
    let v = for_all_in(0, 200, |n| {
        let n = n as usize;
        let mut fa = FrameAllocator::new(n.max(1));
        let before_used = fa.used();
        let before_free = fa.free_count();
        // Out of range, including well beyond and at the usize extreme.
        let out_of_range = [n.max(1), n.max(1) + 1, usize::MAX / 2, usize::MAX];
        for f in out_of_range {
            if fa.free(Frame(f)) {
                return false; // must be refused
            }
        }
        // Already free.
        if fa.free(Frame(0)) {
            return false;
        }
        // Allocate, free, then double-free.
        let a = fa.alloc().expect("a non-empty pool allocates");
        if !fa.free(a) || fa.free(a) {
            return false; // the first free succeeds, the second does not
        }
        fa.used() == before_used && fa.free_count() == before_free
    });
    assert!(v.is_proven_nonvacuous(), "P5 failed — a rejected free disturbed the pool: {v:?}");

    // And the counters never underflow across a long run of mostly-invalid frees.
    let mut fa = FrameAllocator::new(32);
    for i in 0..10_000usize {
        let _ = fa.free(Frame(i % 64)); // half are out of range, most are already free
        assert!(fa.used() <= 32, "used overflowed to {}", fa.used());
        assert!(fa.free_count() <= 32, "free_count underflowed to {}", fa.free_count());
    }
}

#[test]
fn proof_p6_reserved_frames_are_never_handed_out() {
    // Reserving is how firmware regions, MMIO windows and the kernel image itself are kept out of the
    // pool. A reserved frame that is later allocated is handed to a driver as ordinary RAM while the
    // firmware is still using it — corruption with no owner and no trace.
    //
    // The return value matters too: it counts frames *newly* reserved, so overlapping reserves must not
    // double-count. A double-count inflates `used` and would eventually push `free_count()` — computed as
    // `total - used` — below zero, which on a usize is a very large number.
    let v = for_all_in(1, 200, |n| {
        let n = n as usize;
        let mut fa = FrameAllocator::new(n);
        let start = n / 3;
        let count = (n / 3).max(1);
        let first = fa.reserve(Frame(start), count);
        let expected_first = (start..(start + count).min(n)).count();
        if first != expected_first || fa.used() != expected_first {
            return false;
        }
        // Re-reserving the same region reserves nothing new.
        if fa.reserve(Frame(start), count) != 0 || fa.used() != expected_first {
            return false;
        }
        // Drain the pool; no reserved frame may come back.
        let reserved: BTreeSet<usize> = (start..(start + count).min(n)).collect();
        while let Some(f) = fa.alloc() {
            if reserved.contains(&f.0) {
                return false;
            }
        }
        // A contiguous request must also refuse to cross the reserved region.
        if let Some(f) = fa.alloc_contiguous(1) {
            if reserved.contains(&f.0) {
                return false;
            }
        }
        fa.used() == n && fa.free_count() == 0
    });
    assert!(v.is_proven_nonvacuous(), "P6 failed — a reserved frame was handed out: {v:?}");

    // Non-vacuity: the reserved regions must be non-empty and must not be the whole pool, or "never
    // handed out" is a claim about nothing or about everything.
    let mut fa = FrameAllocator::new(100);
    assert_eq!(fa.reserve(Frame(30), 20), 20, "twenty frames newly reserved");
    assert_eq!(fa.reserve(Frame(25), 20), 5, "only the five not already reserved");
    assert_eq!(fa.used(), 25);
}

#[test]
fn proof_p7_a_contiguous_run_is_genuinely_contiguous_and_genuinely_free() {
    // DMA buffers must be physically contiguous, and the hardware will not check. A run that is one frame
    // short, or that includes a frame someone else holds, is a device writing into another owner's page —
    // which is P1 with a bus master doing the writing.
    //
    // Checked against the shadow's own first-fit computation, on pools fragmented by generated
    // allocate-and-free patterns, so the scan meets real holes rather than an empty pool.
    let v = for_all_in(0, SEQS - 1, |seed| {
        let mut fa = FrameAllocator::new(POOL);
        let mut sh = Shadow::new(POOL);
        let mut s = seed.wrapping_mul(0x2545_F491_4F6C_DD1D).wrapping_add(3);
        // Fragment the pool: allocate a lot, then free a scattered subset.
        let mut held = Vec::new();
        for _ in 0..POOL / 2 {
            if let Some(f) = fa.alloc() {
                sh.take(f.0);
                held.push(f.0);
            }
        }
        for f in held {
            if mix(&mut s).is_multiple_of(3) {
                fa.free(Frame(f));
                sh.release(f);
            }
        }
        // Now request runs of several sizes and check each against the shadow.
        (1..=6usize).all(|count| {
            let want = sh.first_free_run(count);
            match (fa.alloc_contiguous(count), want) {
                (Some(f), Some(expect)) => {
                    if f.0 != expect {
                        return false;
                    }
                    // Every frame of the run was free, and they are consecutive.
                    let ok = (0..count).all(|i| sh.take(f.0 + i));
                    ok && f.0 + count <= POOL
                }
                (None, None) => true,
                _ => false,
            }
        })
    });
    assert!(v.is_proven_nonvacuous(), "P7 failed — a contiguous run was short, or not free: {v:?}");

    // The degenerate requests, pinned: zero frames is not a run, and a run larger than the pool cannot
    // exist however empty the pool is.
    let mut fa = FrameAllocator::new(64);
    assert!(fa.alloc_contiguous(0).is_none(), "a zero-length run is refused, not granted vacuously");
    assert!(fa.alloc_contiguous(65).is_none(), "a run larger than the pool is refused");
    assert_eq!(fa.used(), 0, "and neither refusal disturbed the pool");
}

#[test]
fn proof_p8_hostile_arithmetic_is_survived() {
    // **BOTH HALVES OF THIS REFUTED THE IMPLEMENTATION.**
    //
    // First: `reserve` computed `start.0 + count` with a plain add. The (start, count) pairs it is given
    // come from the UEFI memory map — firmware data the kernel does not author and cannot vet before
    // parsing it. `reserve(Frame(usize::MAX), 1)` panicked with "attempt to add with overflow", during
    // boot, before any machinery that could report why. Now saturating, then clipped to `total`.
    //
    // Second, and worse: `Frame::addr` computed `self.0 as u64 * FRAME_SIZE` with a plain multiply.
    // `Frame(usize::MAX).addr()` panicked in debug — and in release it **wrapped**, returning a small,
    // plausible, in-use physical address. An allocator reporting an address that aliases live memory is
    // the worst thing this crate can do, and it would have been reported as an ordinary success: no error,
    // no counter out of place, nothing for a caller to check. Now saturating, so an out-of-range frame
    // yields an address that faults instead of aliasing.
    //
    // These are checked by CONSTRUCTION at the exact values that failed. A sweep over plausible frame
    // numbers reaches neither, and would have reported the crate as sound.
    let mut fa = FrameAllocator::new(64);
    assert_eq!(fa.reserve(Frame(usize::MAX), 1), 0, "a region past the end of RAM reserves nothing");
    assert_eq!(fa.reserve(Frame(usize::MAX), usize::MAX), 0, "and neither does a maximal one");
    assert_eq!(fa.reserve(Frame(60), usize::MAX), 4, "a region running off the end is clipped to the pool");
    assert_eq!(fa.used(), 4, "exactly the four in-range frames, and no phantom accounting");

    // On a 64-bit usize `usize::MAX * 4096` does not fit a u64, so the address saturates. On a 32-bit usize (the AArch32 port, measured under qemu-user) the same frame number
    // IS representable: 0xFFFF_FFFF * 4096 = 0xFFFF_FFFF_000 fits in 40 bits, so the exact product is the right answer and nothing wraps or saturates.
    let max_frame_addr = if usize::BITS >= 64 { u64::MAX } else { usize::MAX as u64 * FRAME_SIZE };
    assert_eq!(Frame(usize::MAX).addr(), max_frame_addr, "an unrepresentable frame saturates, it does not wrap (a representable one is exact)");
    assert_eq!(Frame(Frame::MAX_REPRESENTABLE).addr(), Frame::MAX_REPRESENTABLE as u64 * FRAME_SIZE);
    assert_ne!(Frame(usize::MAX).addr(), 0, "the wrapped value was 0 — the aliasing case");

    if usize::BITS >= 64 {
        // The whole boundary swept, so the saturation point is pinned rather than approximated.
        let v = for_all_in(0, 200, |i| {
            let f = Frame(Frame::MAX_REPRESENTABLE.saturating_sub(100).saturating_add(i as usize));
            let a = f.addr();
            if f.0 <= Frame::MAX_REPRESENTABLE {
                a == f.0 as u64 * FRAME_SIZE
            } else {
                a == u64::MAX
            }
        });
        assert!(v.is_proven_nonvacuous(), "P8 failed — the address saturation boundary is wrong: {v:?}");

        // Non-vacuity: the sweep must straddle the boundary, or it proves only one of the two branches.
        let below = (0..201u64).filter(|i| Frame::MAX_REPRESENTABLE.saturating_sub(100).saturating_add(*i as usize) <= Frame::MAX_REPRESENTABLE).count();
        assert!(below > 20 && below < 180, "the sweep must cross the saturation point, not sit on one side");

    } else {
        // A 32-bit usize: every frame number is representable (<= 0xFFFF_FFFF * 4096 < 2^44), so there is NO saturation point to straddle; the proof is that the address is
        // exact at the very top of the range, which is the one place a wrap could hide.
        let v = for_all_in(0, 200, |i| {
            let f = Frame(usize::MAX - 100 + i as usize % 101);
            f.addr() == f.0 as u64 * FRAME_SIZE && f.addr() != 0
        });
        assert!(v.is_proven_nonvacuous(), "P8 failed on a 32-bit usize: the address is not exact at the top of the range: {v:?}");
    }

    // And a hostile reserve over every pool size leaves the pool self-consistent rather than merely alive.
    let w = for_all_in(1, 200, |n| {
        let mut fa = FrameAllocator::new(n as usize);
        fa.reserve(Frame(usize::MAX - 3), 100);
        fa.reserve(Frame(0), usize::MAX);
        fa.used() == n as usize && fa.free_count() == 0 && fa.alloc().is_none()
    });
    assert!(w.is_proven_nonvacuous(), "P8 failed — a hostile reserve left the pool inconsistent: {w:?}");
}

#[test]
fn proof_p9_address_conversion_round_trips_and_the_pool_is_genuinely_exercised() {
    // `Frame::containing` and `Frame::addr` are inverses on frame boundaries, and `containing` must floor
    // rather than round for every offset inside a frame — a `containing` that rounded up would place a
    // buffer's first byte in the previous frame and the mapping would be off by a page.
    let v = for_all_in(0, 5_000, |f| {
        let frame = Frame(f as usize);
        let base = frame.addr();
        base == f * FRAME_SIZE
            && Frame::containing(base) == frame
            // Every offset within the frame maps back to the same frame.
            && Frame::containing(base) == Frame::containing(base + FRAME_SIZE - 1)
            && Frame::containing(base + FRAME_SIZE - 1) == frame
            // And the next byte is the next frame, so the boundary is where it should be.
            && Frame::containing(base + FRAME_SIZE) == Frame(frame.0 + 1)
    });
    assert!(v.is_proven_nonvacuous(), "P9 failed — address conversion is not a floor inverse: {v:?}");

    // Frames are ordered by number, which the contiguous scan and the `min`/`max` in `reserve` rely on.
    let w = for_all_in(0, 1_000, |f| Frame(f as usize) < Frame(f as usize + 1));
    assert!(w.is_proven_nonvacuous(), "P9 failed — Frame ordering is not by frame number: {w:?}");

    // **The census.** Every property above compares against the shadow, and an allocator that returned
    // `None` to everything would agree with a shadow that stayed empty. So the sequences are counted:
    // successful hand-outs, refusals, frees, and reserves must all occur in quantity.
    let mut allocs = 0u32;
    let mut frees = 0u32;
    let mut contig = 0u32;
    for seed in 0..SEQS {
        let mut fa = FrameAllocator::new(POOL);
        let mut s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x00A1_10C8);
        let mut live: Vec<usize> = Vec::new();
        for _ in 0..OPS {
            match mix(&mut s) % 4 {
                0 => {
                    // Refusals are counted separately below, on a pool small enough to actually fill.
                    if let Some(f) = fa.alloc() {
                        allocs += 1;
                        live.push(f.0);
                    }
                }
                1 => {
                    if let Some(f) = live.pop() {
                        if fa.free(Frame(f)) {
                            frees += 1;
                        }
                    }
                }
                2 => {
                    fa.reserve(Frame((mix(&mut s) as usize) % POOL), (mix(&mut s) as usize) % 12);
                }
                _ => {
                    if fa.alloc_contiguous((mix(&mut s) as usize) % 6).is_some() {
                        contig += 1;
                    }
                }
            }
        }
    }
    assert!(allocs > 2_000, "only {allocs} allocations across the sweep — P1 and P2 are near-vacuous");
    assert!(frees > 1_000, "only {frees} frees — the recycling path is barely exercised");
    assert!(contig > 500, "only {contig} contiguous runs granted — P7 is barely exercised");

    // The first draft of this census asserted the 100-frame sweep also produced exhaustion refusals in
    // quantity. It produced eight — the sequences free often enough that a 100-frame pool almost never
    // fills. That is a real weakness in the sweep rather than a bad threshold: the exhaustion branch is
    // where `alloc` must return `None` instead of a padding frame, and P1/P3/P4 lean on it. So the
    // pressure is created deliberately, on a pool small enough that 60 operations genuinely fill it,
    // rather than the assertion being relaxed until the existing sweep passed.
    let mut pressured_refusals = 0u32;
    let mut pressured_allocs = 0u32;
    for seed in 0..SEQS {
        let mut fa = FrameAllocator::new(6); // smaller than the operation count, so it must fill
        let mut s = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut live: Vec<usize> = Vec::new();
        for _ in 0..OPS {
            // Deliberately skewed three-to-one toward allocating, so the pool spends most of its time full.
            if !mix(&mut s).is_multiple_of(4) {
                match fa.alloc() {
                    Some(f) => {
                        pressured_allocs += 1;
                        live.push(f.0);
                        assert!(f.0 < 6, "a frame outside a full pool was handed out: {}", f.0);
                    }
                    None => {
                        pressured_refusals += 1;
                        assert_eq!(fa.free_count(), 0, "refused while reporting free frames");
                    }
                }
            } else if let Some(f) = live.pop() {
                fa.free(Frame(f));
            }
        }
    }
    assert!(
        pressured_refusals > 2_000,
        "only {pressured_refusals} exhaustion refusals even under pressure — the None path is untested"
    );
    assert!(pressured_allocs > 2_000, "only {pressured_allocs} allocations under pressure");
}

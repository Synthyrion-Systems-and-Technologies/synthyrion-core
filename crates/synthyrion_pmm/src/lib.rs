// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — physical frame allocator (`synthyrion_pmm`).
//!
//! The **first real memory-management mechanism** (SYNTHYRION_KERNEL_BOM.md §2 / build-order step 2). The UEFI
//! memory map hands us the usable physical RAM; this crate hands out and reclaims 4 KiB physical **frames** —
//! the quanta every higher layer is built on (page tables in `synthyrion_vmm`, the kernel heap `synthyrion_heap`, DMA
//! buffers, per-process address spaces in `synthyrion_task`).
//!
//! Bitmap-backed: one bit per frame (1 = allocated, 0 = free), 64 frames per word. Supports single-frame
//! alloc/free, **contiguous runs** (DMA buffers must be physically contiguous), and **reserving** firmware /
//! MMIO / kernel-image regions so they are never handed out. Pure **safe Rust** — `#![forbid(unsafe_code)]`;
//! the `unsafe` hardware poke that actually *maps* these frames lives later in `synthyrion_vmm`/`synthyrion_hal`, never here.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

/// Physical frame size — 4 KiB, the x86_64 base page.
pub const FRAME_SIZE: u64 = 4096;

/// A physical frame, identified by its frame number (physical address / [`FRAME_SIZE`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Frame(pub usize);

impl Frame {
    /// The largest frame number whose base address fits in a `u64`. Frame numbers above this are not
    /// representable as physical addresses at all — no machine has that much RAM, but `Frame` has a public
    /// field, so the value is reachable and has to mean something definite.
    pub const MAX_REPRESENTABLE: usize = (u64::MAX / FRAME_SIZE) as usize;

    /// Physical base address of this frame.
    ///
    /// Saturates above [`Frame::MAX_REPRESENTABLE`] rather than wrapping. The multiply used to be plain
    /// `self.0 as u64 * FRAME_SIZE`, which panics in a debug build and — far worse — **wraps** in release:
    /// `Frame(usize::MAX).addr()` came back as a small, plausible, in-use physical address. An allocator
    /// handing out an address that aliases live memory is the worst failure this crate has, and it would
    /// have been reported as an ordinary success. Saturating yields an address that is obviously wrong and
    /// faults on use instead of quietly aliasing something real.
    pub const fn addr(self) -> u64 {
        (self.0 as u64).saturating_mul(FRAME_SIZE)
    }
    /// The frame containing a physical address. Total over the whole `u64` range.
    pub const fn containing(addr: u64) -> Frame {
        Frame((addr / FRAME_SIZE) as usize)
    }
}

/// Bitmap physical frame allocator.
pub struct FrameAllocator {
    bitmap: Vec<u64>, // 64 frames per word; bit set = allocated
    total: usize,
    used: usize,
}

impl FrameAllocator {
    /// A new allocator managing `total` frames, all initially free.
    pub fn new(total: usize) -> Self {
        let words = total.div_ceil(64);
        let mut bitmap = alloc::vec![0u64; words];
        // Mark padding bits beyond `total` in the final word as USED so they can never be handed out.
        //
        // Spelled so the first-party model checker proves it panic-free (KERNEL-MATH-4, 2026-10-10), with
        // the SAME value: for `valid` in 1..=63, `u64::MAX << valid` == `!((1 << valid) - 1)` (both are
        // ones in bits valid..63), and `last_mut()` is the word `words - 1` (here `total >= 1`, so
        // `words >= 1` and the vector is not empty). The old form needed `(1 << valid) >= 1` (a shift by
        // a runtime amount) and `words >= 1` (the result of `div_ceil`), neither of which the checker
        // can carry; the shift's own check, `valid < 64`, it now proves from `valid = total % 64`.
        if !total.is_multiple_of(64) {
            let valid = total % 64;
            let mask = u64::MAX << valid;
            if let Some(last) = bitmap.last_mut() {
                *last |= mask;
            }
        }
        FrameAllocator { bitmap, total, used: 0 }
    }

    // KERNEL-MATH-5 (2026-10-14): `get`/`get_mut` instead of `bitmap[frame / 64]`. Every caller passes `frame < total` and the bitmap holds
    // `total.div_ceil(64)` words, so the word always exists and the behaviour is unchanged; a frame past the bitmap (a broken invariant)
    // reads as not-allocated and writes nothing, instead of panicking the allocator.
    fn get(&self, frame: usize) -> bool {
        match self.bitmap.get(frame / 64) {
            Some(w) => w & (1u64 << (frame % 64)) != 0,
            None => false,
        }
    }
    fn set(&mut self, frame: usize) {
        if let Some(w) = self.bitmap.get_mut(frame / 64) {
            *w |= 1u64 << (frame % 64);
        }
    }
    fn clear(&mut self, frame: usize) {
        if let Some(w) = self.bitmap.get_mut(frame / 64) {
            *w &= !(1u64 << (frame % 64));
        }
    }

    /// Allocate one free frame, or `None` if exhausted.
    pub fn alloc(&mut self) -> Option<Frame> {
        for (wi, word) in self.bitmap.iter_mut().enumerate() {
            if *word != u64::MAX {
                // KERNEL-MATH-4 (2026-10-13): spelled with no panic site, SAME values on every reachable state.
                // `*word != u64::MAX` so `trailing_ones() < 64` and `wrapping_shl(bit)` IS `1 << bit`; `used`
                // counts set bits so `used < total <= usize::MAX` and `saturating_add(1)` IS `+ 1`; `wi` indexes
                // a vector of `total.div_ceil(64)` words so `wi * 64 + bit < total` cannot saturate. The
                // checker cannot carry any of these three struct/library facts (it models none of `used`,
                // `bitmap.len()` or `trailing_ones`'s range), and a saturated value would be an address that
                // faults on use rather than a wrapped one that aliases (see `Frame::addr`).
                let bit = word.trailing_ones(); // index of the first 0 bit
                *word |= 1u64.wrapping_shl(bit);
                self.used = self.used.saturating_add(1);
                return Some(Frame(wi.saturating_mul(64).saturating_add(bit as usize)));
            }
        }
        None
    }

    /// Free a previously-allocated frame. Returns `false` (no-op) on a double-free or out-of-range frame.
    pub fn free(&mut self, frame: Frame) -> bool {
        let f = frame.0;
        if f >= self.total || !self.get(f) {
            return false;
        }
        self.clear(f);
        // `get(f)` was true, so a set bit was counted in `used` (>= 1): `saturating_sub(1)` IS `- 1`.
        self.used = self.used.saturating_sub(1);
        true
    }

    /// Reserve a run of frames (mark used) — firmware / MMIO / kernel-image regions. Returns how many were
    /// newly reserved (already-used frames in the run are counted zero, not double-counted).
    pub fn reserve(&mut self, start: Frame, count: usize) -> usize {
        // `saturating_add`, not `+`. The (start, count) pairs handed to this function come from the UEFI
        // memory map — firmware data the kernel does not author and cannot vet before parsing it. A single
        // malformed entry with a huge base or length overflowed the plain add and panicked the allocator
        // during boot, before any of the machinery that could report why. Clipping to `total` is the
        // correct reading of "reserve this region" for a region that runs off the end of RAM.
        let end = start.0.saturating_add(count).min(self.total);
        let mut n = 0usize;
        for f in start.0..end {
            if !self.get(f) {
                self.set(f);
                // `f < total` and each newly-set frame is counted once: neither counter can reach `usize::MAX`
                // before the loop ends, so `saturating_add(1)` IS `+ 1` (KERNEL-MATH-4).
                self.used = self.used.saturating_add(1);
                n = n.saturating_add(1);
            }
        }
        n
    }

    /// Allocate `count` **contiguous** free frames (for DMA). Returns the first frame, or `None`.
    pub fn alloc_contiguous(&mut self, count: usize) -> Option<Frame> {
        if count == 0 || count > self.total {
            return None;
        }
        let (mut run, mut start) = (0usize, 0usize);
        for f in 0..self.total {
            if self.get(f) {
                run = 0;
                start = f.saturating_add(1);
            } else {
                run = run.saturating_add(1);
                if run == count {
                    // `run == count` free frames end at `f < total`, so `start + count == f + 1 <= total` and the
                    // saturating forms are the plain ones (KERNEL-MATH-4).
                    for x in start..start.saturating_add(count) {
                        self.set(x);
                    }
                    self.used = self.used.saturating_add(count);
                    return Some(Frame(start));
                }
            }
        }
        None
    }

    /// Total frames under management.
    pub fn total(&self) -> usize {
        self.total
    }
    /// Frames currently allocated (or reserved).
    pub fn used(&self) -> usize {
        self.used
    }
    /// Frames currently free.
    pub fn free_count(&self) -> usize {
        // `used <= total` always holds (every path that increments `used` claims a frame below `total`), so
        // `saturating_sub` is the same value as `-` -- written so no underflow check exists: the first-party
        // model checker proves this panic-free, and could not see the struct invariant that made `-` safe
        // (KERNEL-MATH-3, 2026-10-09).
        self.total.saturating_sub(self.used)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    #[test]
    fn alloc_gives_distinct_ascending_frames() {
        let mut fa = FrameAllocator::new(128);
        let a = fa.alloc().unwrap();
        let b = fa.alloc().unwrap();
        assert_eq!(a, Frame(0));
        assert_eq!(b, Frame(1));
        assert_ne!(a, b);
        assert_eq!(fa.used(), 2);
        assert_eq!(fa.free_count(), 126);
    }

    #[test]
    fn free_makes_lowest_reusable() {
        let mut fa = FrameAllocator::new(64);
        let a = fa.alloc().unwrap();
        let _b = fa.alloc().unwrap();
        assert!(fa.free(a));
        assert_eq!(fa.alloc().unwrap(), a); // lowest free frame reused
    }

    #[test]
    fn double_free_and_out_of_range_rejected() {
        let mut fa = FrameAllocator::new(64);
        let a = fa.alloc().unwrap();
        assert!(fa.free(a));
        assert!(!fa.free(a)); // already free
        assert!(!fa.free(Frame(9999))); // out of range
        assert_eq!(fa.used(), 0);
    }

    #[test]
    fn exhaustion_returns_none() {
        let mut fa = FrameAllocator::new(10);
        for _ in 0..10 {
            assert!(fa.alloc().is_some());
        }
        assert!(fa.alloc().is_none());
        assert_eq!(fa.free_count(), 0);
    }

    #[test]
    fn padding_frames_never_handed_out() {
        // 10 frames in one 64-bit word: bits 10..64 are padding and must never allocate.
        let mut fa = FrameAllocator::new(10);
        let mut got = Vec::new();
        while let Some(f) = fa.alloc() {
            got.push(f.0);
        }
        assert_eq!(got, (0..10).collect::<Vec<_>>());
    }

    #[test]
    fn reserve_then_alloc_skips_reserved() {
        let mut fa = FrameAllocator::new(64);
        assert_eq!(fa.reserve(Frame(0), 4), 4);
        assert_eq!(fa.reserve(Frame(2), 4), 2); // frames 2,3 already reserved -> only 4,5 new
        assert_eq!(fa.used(), 6);
        assert_eq!(fa.alloc().unwrap(), Frame(6));
    }

    #[test]
    fn contiguous_alloc_skips_a_hole() {
        let mut fa = FrameAllocator::new(64);
        fa.reserve(Frame(2), 1); // hole at frame 2
        let run = fa.alloc_contiguous(3).unwrap();
        assert_eq!(run, Frame(3)); // 0,1 too short before the hole; 3,4,5 is the first run of 3
        assert!(fa.get(3) && fa.get(4) && fa.get(5));
    }

    #[test]
    fn frame_addr_math() {
        assert_eq!(Frame(0).addr(), 0);
        assert_eq!(Frame(1).addr(), FRAME_SIZE);
        assert_eq!(Frame::containing(FRAME_SIZE + 1), Frame(1));
    }
}

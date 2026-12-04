// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — kernel heap allocator **logic** (`synthyrion_heap`).
//!
//! A first-fit free-list allocator expressed entirely over integer **offsets** into a heap region.
//! It never touches a raw pointer: `alloc`/`free` shuffle `{offset, len}` records in a fixed-capacity
//! array, splitting a free block on allocation and coalescing adjacent free blocks on release. That
//! makes the whole mechanism **pure safe Rust** — `#![forbid(unsafe_code)]`.
//!
//! The dangerous half — turning an offset into a real `*mut u8` and implementing `GlobalAlloc` so the
//! `alloc` crate can hang off this — lives in the audited `synthyrion_hal` crate, never here. This crate is
//! the tested brain; `synthyrion_hal` is the tiny unsafe hands.
//!
//! Fixed capacity ([`MAX_FREE_BLOCKS`] tracked free regions), **no `alloc`**, no external deps: it can
//! run before there is a heap, which is precisely when a heap allocator's bookkeeping must exist.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

/// Maximum number of distinct free regions the list can track. Fragmentation beyond this makes further
/// allocation fail (returns `None`) rather than lose track of memory.
pub const MAX_FREE_BLOCKS: usize = 64;

/// **A BUMP ARENA'S EXHAUSTION POLICY**, lifted here out of `boot_uefi/src/session.rs` so it can be
/// tested at all. Same crate rather than a new one: this is heap bookkeeping expressed over
/// integers with no pointer in sight, which is exactly what this crate is for, and the owner has
/// ruled against a tree that grows a crate per idea. See `arena.rs` for the defect it was written
/// against and for why the printing deliberately stayed behind in the boot image.
pub mod arena;

/// **THE KERNEL HEAP CORE** (lane KERNEL9, 2026-09-13): a freeing allocator — size-class pages plus page
/// runs — with bounded byte metadata, double/invalid-free refusal by name, and every failure a value.
/// `boot_legacy/kernel_legacy`'s `#[global_allocator]` is its pointer half. Same crate rather than a new one,
/// for the reason `arena` gives: heap bookkeeping over integers is what this crate is for. [`FreeList`]
/// is unchanged; see `kheap`'s docs for why it could not serve as a kernel heap.
pub mod kheap;

/// One contiguous free region of the heap: `[offset, offset + len)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreeBlock {
    /// Byte offset of the region's start within the heap.
    pub offset: usize,
    /// Length of the region in bytes.
    pub len: usize,
}

/// Round `x` up to the next multiple of `a` (a power of two, `>= 1`). `None` when `a` is not one, or the result does not
/// fit a `usize` -- the old `(x + a - 1) & !(a - 1)` panicked on `a == 0` and on overflow (HEAP-1: measured, now a value).
const fn round_up(x: usize, a: usize) -> Option<usize> {
    if a == 0 || !a.is_power_of_two() {
        return None;
    }
    let mask = a - 1;
    match x.checked_add(mask) {
        Some(v) => Some(v & !mask),
        None => None,
    }
}

/// The outcome of [`carve`].
#[derive(Clone, Copy)]
struct Carve {
    aligned: usize,
    end: usize,
    head_gap: usize,
    tail_len: usize,
}

/// Where a request lands inside the free block `block`, with EVERY step checked: the aligned start, the end, and the two leftover
/// lengths. `None` = it does not fit (or the block is corrupt). The leftovers are `checked_sub`s, so "the fit check came first" is not
/// something a reader has to trust: a leftover that would be negative is a refusal here, structurally.
const fn carve(block: FreeBlock, size: usize, align: usize) -> Option<Carve> {
    let Some(aligned) = round_up(block.offset, align) else { return None };
    let Some(block_end) = block.offset.checked_add(block.len) else { return None };
    let Some(end) = aligned.checked_add(size) else { return None };
    let Some(head_gap) = aligned.checked_sub(block.offset) else { return None };
    let Some(tail_len) = block_end.checked_sub(end) else { return None };
    Some(Carve { aligned, end, head_gap, tail_len })
}

/// A fixed-capacity, offset-order free list implementing first-fit allocation with split + coalesce.
pub struct FreeList {
    blocks: [FreeBlock; MAX_FREE_BLOCKS],
    count: usize,
}

impl FreeList {
    /// A new free list over a heap of `total` bytes: one free block `{offset: 0, len: total}`.
    pub fn new(total: usize) -> Self {
        let mut blocks = [FreeBlock { offset: 0, len: 0 }; MAX_FREE_BLOCKS];
        let mut count = 0;
        if total > 0 {
            blocks[0] = FreeBlock { offset: 0, len: total };
            count = 1;
        }
        FreeList { blocks, count }
    }

    /// Block `i`, or an empty block for an index past the table (never reached while `count <= MAX_FREE_BLOCKS`).
    fn blk(&self, i: usize) -> FreeBlock {
        match self.blocks.get(i) {
            Some(b) => *b,
            None => FreeBlock { offset: 0, len: 0 },
        }
    }

    /// Store `b` at slot `i`; `false` (nothing stored) for an index past the table.
    fn put(&mut self, i: usize, b: FreeBlock) -> bool {
        match self.blocks.get_mut(i) {
            Some(s) => {
                *s = b;
                true
            }
            None => false,
        }
    }

    /// Remove the block at index `i`, shifting the tail down to keep the list dense and sorted. An empty list removes nothing.
    fn remove_at(&mut self, i: usize) {
        let Some(last) = self.count.checked_sub(1) else { return };
        let mut j = i;
        while j < last {
            let Some(j1) = j.checked_add(1) else { break };
            let next = self.blk(j1);
            self.put(j, next);
            j = j1;
        }
        self.count = last;
    }

    /// Insert `block` keeping the list sorted by offset. Returns `false` if the list is full.
    fn insert_sorted(&mut self, block: FreeBlock) -> bool {
        if self.count >= MAX_FREE_BLOCKS {
            return false;
        }
        let Some(new_count) = self.count.checked_add(1) else { return false };
        let mut i = 0usize;
        while i < self.count && self.blk(i).offset < block.offset {
            i = i.saturating_add(1); // loop index below `count <= MAX_FREE_BLOCKS`
        }
        let mut j = self.count;
        while j > i {
            let Some(jm) = j.checked_sub(1) else { break };
            let prev = self.blk(jm);
            self.put(j, prev);
            j = jm;
        }
        self.put(i, block);
        self.count = new_count;
        true
    }

    /// First-fit allocate `size` bytes aligned to `align` (a power of two `>= 1`).
    ///
    /// Scans free blocks in offset order. For each block, aligns the start up to `align`; if the aligned
    /// region fits, it is carved out: the alignment gap before it and the tail after it stay free, and
    /// the aligned start offset is returned. Returns `None` if nothing fits or the free list is full
    /// (cannot record another leftover fragment), or `align` is not a power of two.
    pub fn alloc(&mut self, size: usize, align: usize) -> Option<usize> {
        let mut i = 0usize;
        while i < self.count {
            let block = self.blk(i);
            if let Some(c) = carve(block, size, align) {
                let head = FreeBlock { offset: block.offset, len: c.head_gap };
                let tail = FreeBlock { offset: c.end, len: c.tail_len };

                // Capacity check: removing this block frees one slot, then we re-insert 0/1/2 fragments.
                let fragments = (c.head_gap > 0) as usize + (c.tail_len > 0) as usize;
                if fragments > 1 {
                    match self.count.checked_add(fragments - 1) {
                        Some(n) if n <= MAX_FREE_BLOCKS => {}
                        _ => return None,
                    }
                }

                self.remove_at(i);
                if c.head_gap > 0 {
                    self.insert_sorted(head);
                }
                if c.tail_len > 0 {
                    self.insert_sorted(tail);
                }
                return Some(c.aligned);
            }
            i = i.saturating_add(1); // loop index below `count <= MAX_FREE_BLOCKS`
        }
        None
    }

    /// Return a region `[offset, offset + len)` to the free list, coalescing with any immediately
    /// adjacent neighbors so contiguous free space collapses into a single block.
    pub fn free(&mut self, offset: usize, len: usize) {
        if len == 0 {
            return;
        }
        // Insert sorted; if the list is somehow full this drops the record (last-resort, avoids panic).
        if !self.insert_sorted(FreeBlock { offset, len }) {
            return;
        }
        // Find where it landed, then coalesce with the previous and next neighbors.
        let mut i = 0usize;
        while i < self.count && self.blk(i).offset != offset {
            i = i.saturating_add(1); // loop index below `count <= MAX_FREE_BLOCKS`
        }
        // Merge forward: current + next.
        if let Some(i1) = i.checked_add(1) {
            if i1 < self.count {
                let cur = self.blk(i);
                let next = self.blk(i1);
                if let (Some(end), Some(total)) = (cur.offset.checked_add(cur.len), cur.len.checked_add(next.len)) {
                    if end == next.offset {
                        self.put(i, FreeBlock { offset: cur.offset, len: total });
                        self.remove_at(i1);
                    }
                }
            }
        }
        // Merge backward: prev + current.
        if let Some(im) = i.checked_sub(1) {
            let prev = self.blk(im);
            let cur = self.blk(i);
            if let (Some(end), Some(total)) = (prev.offset.checked_add(prev.len), prev.len.checked_add(cur.len)) {
                if end == cur.offset {
                    self.put(im, FreeBlock { offset: prev.offset, len: total });
                    self.remove_at(i);
                }
            }
        }
    }

    /// Total free bytes across all tracked free regions. A STATISTIC: it saturates (a sum past `usize::MAX` cannot be told from
    /// `usize::MAX`), and nothing in the allocator decides from it.
    pub fn free_bytes(&self) -> usize {
        let mut sum = 0usize;
        let mut i = 0usize;
        while i < self.count {
            sum = sum.saturating_add(self.blk(i).len);
            i = i.saturating_add(1); // loop index below `count <= MAX_FREE_BLOCKS`
        }
        sum
    }

    /// Size of the largest single contiguous free region (0 if none).
    pub fn largest_free(&self) -> usize {
        let mut max = 0usize;
        let mut i = 0usize;
        while i < self.count {
            max = max.max(self.blk(i).len);
            i = i.saturating_add(1); // loop index below `count <= MAX_FREE_BLOCKS`
        }
        max
    }

    /// Number of free regions currently tracked.
    pub fn block_count(&self) -> usize {
        self.count
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_reports_full_capacity_free() {
        let fl = FreeList::new(4096);
        assert_eq!(fl.free_bytes(), 4096);
        assert_eq!(fl.block_count(), 1);
        assert_eq!(fl.largest_free(), 4096);
    }

    #[test]
    fn first_alloc_returns_zero_and_shrinks_free() {
        let mut fl = FreeList::new(4096);
        let off = fl.alloc(100, 1).unwrap();
        assert_eq!(off, 0);
        assert_eq!(fl.free_bytes(), 3996);
    }

    #[test]
    fn second_alloc_is_contiguous() {
        let mut fl = FreeList::new(4096);
        assert_eq!(fl.alloc(100, 1).unwrap(), 0);
        assert_eq!(fl.alloc(100, 1).unwrap(), 100);
        assert_eq!(fl.free_bytes(), 3896);
    }

    #[test]
    fn alignment_padding_stays_free() {
        let mut fl = FreeList::new(4096);
        // Consume 10 bytes at offset 0 -> free region now starts at 10.
        assert_eq!(fl.alloc(10, 1).unwrap(), 0);
        assert_eq!(fl.free_bytes(), 4086);
        // Request 10 bytes 16-aligned: aligned start is 16, the gap [10,16) stays free.
        let off = fl.alloc(10, 16).unwrap();
        assert_eq!(off, 16);
        assert_eq!(off % 16, 0);
        // Only the 10 requested bytes are consumed; the 6-byte pad remains free.
        assert_eq!(fl.free_bytes(), 4076);
        // And the 6-byte gap [10,16) is genuinely tracked as free.
        assert!((0..fl.block_count()).any(|i| {
            let b = fl.blocks[i];
            b.offset == 10 && b.len == 6
        }));
    }

    #[test]
    fn alloc_larger_than_heap_is_none() {
        let mut fl = FreeList::new(4096);
        assert!(fl.alloc(5000, 1).is_none());
        // Free space untouched by a failed allocation.
        assert_eq!(fl.free_bytes(), 4096);
    }

    #[test]
    fn free_then_realloc_reuses_space() {
        let mut fl = FreeList::new(4096);
        let a = fl.alloc(100, 1).unwrap();
        let _b = fl.alloc(100, 1).unwrap();
        assert_eq!(a, 0);
        fl.free(a, 100);
        // The freed hole at offset 0 is first-fit reused.
        assert_eq!(fl.alloc(100, 1).unwrap(), 0);
    }

    #[test]
    fn adjacent_frees_coalesce() {
        let mut fl = FreeList::new(4096);
        let a = fl.alloc(100, 1).unwrap(); // 0..100
        let b = fl.alloc(100, 1).unwrap(); // 100..200
        assert_eq!(a, 0);
        assert_eq!(b, 100);
        fl.free(a, 100);
        fl.free(b, 100);
        // The two 100-byte holes must have merged back into the rest of the heap: one block, 4096 free.
        assert_eq!(fl.block_count(), 1);
        assert_eq!(fl.free_bytes(), 4096);
        assert!(fl.largest_free() >= 200);
        assert_eq!(fl.largest_free(), 4096);
    }

    #[test]
    fn coalesce_middle_between_two_neighbors() {
        let mut fl = FreeList::new(300);
        let a = fl.alloc(100, 1).unwrap(); // 0..100
        let b = fl.alloc(100, 1).unwrap(); // 100..200
        let c = fl.alloc(100, 1).unwrap(); // 200..300
        assert_eq!((a, b, c), (0, 100, 200));
        assert_eq!(fl.free_bytes(), 0);
        // Free the two ends, then the middle: middle must merge both sides into one 300-byte block.
        fl.free(a, 100);
        fl.free(c, 100);
        assert_eq!(fl.block_count(), 2);
        fl.free(b, 100);
        assert_eq!(fl.block_count(), 1);
        assert_eq!(fl.largest_free(), 300);
    }

    #[test]
    fn free_bytes_conserved_across_cycles() {
        let mut fl = FreeList::new(4096);
        let start = fl.free_bytes();
        for _ in 0..1000 {
            let x = fl.alloc(64, 8).unwrap();
            let y = fl.alloc(128, 16).unwrap();
            let z = fl.alloc(32, 4).unwrap();
            fl.free(y, 128);
            fl.free(x, 64);
            fl.free(z, 32);
        }
        // Every byte handed out came back and coalesced: heap is whole again.
        assert_eq!(fl.free_bytes(), start);
        assert_eq!(fl.free_bytes(), 4096);
        assert_eq!(fl.block_count(), 1);
    }

    #[test]
    fn round_up_math() {
        assert_eq!(round_up(0, 16), Some(0));
        assert_eq!(round_up(1, 16), Some(16));
        assert_eq!(round_up(16, 16), Some(16));
        assert_eq!(round_up(17, 16), Some(32));
        assert_eq!(round_up(10, 1), Some(10));
    }
}

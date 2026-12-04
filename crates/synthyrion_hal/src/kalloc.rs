// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE ONE KERNEL ALLOCATOR -- the pointer half of `synthyrion_heap::kheap`** (HEAP-1, owner 2026-10-25; K16: one copy, not one per loader).
//!
//! `synthyrion_heap::kheap` DECIDES (size-class pages and page runs over integer offsets, byte metadata, every failure a value, measured panic-free by the
//! kernel-math census). This file is everything that cannot be expressed without `unsafe`, and only that: a static arena, a lock, and the conversion
//! between an OFFSET the heap hands back and a POINTER the `GlobalAlloc` contract wants.
//!
//! # What lives where
//!
//! * The arena is one static of `N` bytes (`N` = [`total_for`]`(region)`: the region plus [`MAX_ALIGN`] of slack). The REGION the heap manages starts at the first
//!   `MAX_ALIGN`-aligned address inside it, computed at run time -- a PE/COFF image (the UEFI target) cannot align a section beyond 8 KiB, and LLVM aborts if asked
//!   to (found on the first compile of this file), so the alignment is made, not requested. The heap's metadata occupies the region's FIRST pages (`KHeap::format`
//!   marks them reserved, so no block is ever issued over them); the rest is data. The region's alignment is what turns an aligned OFFSET into an aligned ADDRESS,
//!   for every alignment up to [`MAX_ALIGN`]; a request for more is refused (null), as the allocator this replaces did.
//! * The first allocation formats the heap, under the lock (`state`). Nothing allocates while it does.
//! * `alloc` = lock, `KHeap::alloc`, `base + offset`. `dealloc` = lock, `ptr - base`, `KHeap::free`: a free the heap refuses (double, interior, foreign,
//!   mis-sized, outside) is DROPPED and counted, never acted on -- the heap's refusal is the proof it was not a live block.
//! * `realloc` = the heap's `realloc_plan` (same shape -> same block; else a new block, `min(old, new)` bytes copied, the old block freed).
//! * Out of memory is a NULL pointer. Nothing here panics on any input: every refusal is a value.
//!
//! # The lock, and why it cannot deadlock against an interrupt
//!
//! The critical section runs with interrupts MASKED on the executing core (`IrqGate::save_disable`) and then takes a test-and-set spin lock. An
//! interrupt handler therefore cannot preempt a holder on its own core and then spin on the lock it holds; across cores the holder is always
//! running (it cannot be preempted by anything but an NMI, and the critical section does no I/O, no allocation and no panic), so a waiter spins for at
//! most one section. Masking does NOT stop an NMI, a machine check or a CPU exception, so those handlers must never allocate: that half is MEASURED on the
//! merged image by `proofs/isr_alloc_scan.py` (a FAULT-class handler that reaches the allocator fails; a maskable handler that reaches it must be listed
//! with its reason -- today the SMP scene's `tick_rs`, through the microkernel scheduler's candidate `Vec`s).
//!
//! # What this file does NOT prove
//!
//! The decision core is measured by the census. This pointer half is argued per `unsafe` site below and tested on the host (`tests/kalloc_ptr.rs`:
//! the offset <-> pointer mapping is exact at both ends of the arena; null on exhaustion; refused frees change nothing). It is NOT in the census:
//! the census measures safe Rust.

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;
use core::marker::PhantomData;
use core::sync::atomic::{AtomicBool, AtomicU8, Ordering};

use synthyrion_heap::kheap::{meta_bytes_for, HeapError, KHeap, Stats, MAX_PAGES, PAGE};

/// The largest alignment served: the arena's own alignment.
pub const MAX_ALIGN: usize = 64 * 1024;

/// How the lock keeps an interrupt from landing inside the critical section.
pub trait IrqGate {
    /// Mask interrupts on this core; return what `restore` needs to put the previous state back.
    fn save_disable() -> usize;
    /// Put back the state `save_disable` returned (re-enable only if they were enabled).
    fn restore(saved: usize);
}

/// No masking: for the host tests, which have no interrupts.
pub struct NoIrq;
impl IrqGate for NoIrq {
    fn save_disable() -> usize {
        0
    }
    fn restore(_saved: usize) {}
}

/// x86-64: `pushfq; cli` / restore IF.
#[cfg(target_arch = "x86_64")]
pub struct X86Irq;
#[cfg(target_arch = "x86_64")]
impl IrqGate for X86Irq {
    fn save_disable() -> usize {
        let flags: u64;
        // SAFETY: CLASS 1 (`asm!`). `pushfq; pop` reads RFLAGS (no privilege needed) and `cli` clears IF: it can only PREVENT control transfers, never create
        // one (THE MASKING ARGUMENT at `disable_interrupts`). `nomem` is not claimed (the push touches the stack), `nostack` is not claimed for the same reason.
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!("pushfq", "pop {0}", "cli", out(reg) flags, options(preserves_flags));
        }
        flags as usize
    }
    fn restore(saved: usize) {
        if saved & (1 << 9) != 0 {
            // SAFETY: CLASS 1. `sti` re-enables interrupts that were enabled when `save_disable` ran; the critical section it closes is over (the lock is released
            // before `restore` is called), so no handler can now run against a half-updated heap.
            #[allow(unsafe_code)]
            unsafe {
                core::arch::asm!("sti", options(nomem, nostack, preserves_flags));
            }
        }
    }
}

/// AArch64: `mrs daif; msr daifset, #3` (mask IRQ and FIQ) / `msr daif` to put the saved mask back.
#[cfg(target_arch = "aarch64")]
pub struct A64Irq;
#[cfg(target_arch = "aarch64")]
impl IrqGate for A64Irq {
    fn save_disable() -> usize {
        let daif: u64;
        // SAFETY: CLASS 1 (`asm!`). `mrs` reads DAIF (readable at EL1 and above, where this runs) and `msr daifset, #3` sets the I and F mask bits: masking can only PREVENT
        // exceptions from being taken, never create one (THE MASKING ARGUMENT at `disable_interrupts`). No memory is touched.
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!("mrs {0}, daif", "msr daifset, #3", out(reg) daif, options(nomem, nostack));
        }
        daif as usize
    }
    fn restore(saved: usize) {
        // SAFETY: CLASS 1. Writes back exactly the DAIF value `save_disable` read, so the mask is what it was before the critical section (a section entered with IRQs masked
        // leaves them masked); the section it closes is over (the lock was released first).
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!("msr daif, {0}", in(reg) saved as u64, options(nomem, nostack));
        }
    }
}

/// The storage: `N` bytes, no alignment attribute (see the module header).
struct Arena<const N: usize>(UnsafeCell<[u8; N]>);

/// The storage size that gives a region of `region` bytes: the region plus the slack the run-time alignment may consume.
pub const fn total_for(region: usize) -> usize {
    region + MAX_ALIGN
}

const UNFORMATTED: u8 = 0;
const READY: u8 = 1;
const BROKEN: u8 = 2;

/// The kernel allocator over an `N`-byte static arena (`N = total_for(region)`; the region is `N - MAX_ALIGN` bytes). The region must be a multiple of [`PAGE`] and
/// at most `MAX_PAGES` pages (checked at compile time).
pub struct KAlloc<const N: usize, G: IrqGate> {
    arena: Arena<N>,
    lock: AtomicBool,
    state: AtomicU8,
    _gate: PhantomData<G>,
}

// SAFETY: CLASS 4 (`unsafe impl Sync`). Every access to `arena` (metadata slice and block pointers alike) is made either inside the lock-held critical section
// (`with_heap`) or through a block pointer the heap issued to exactly one caller; `lock` is a test-and-set with Acquire/Release, so two holders never overlap, and
// `state` is only written under it.
#[allow(unsafe_code)]
unsafe impl<const N: usize, G: IrqGate> Sync for KAlloc<N, G> {}

impl<const N: usize, G: IrqGate> KAlloc<N, G> {
    /// The bytes the heap manages (the storage minus the alignment slack).
    pub const REGION: usize = N - MAX_ALIGN;

    const OK: () = {
        assert!(N > MAX_ALIGN, "the storage must exceed the alignment slack");
        assert!(Self::REGION % PAGE == 0, "the region is whole pages");
        assert!(Self::REGION / PAGE <= MAX_PAGES, "the heap indexes at most MAX_PAGES pages");
        assert!(Self::REGION / PAGE > meta_bytes_for(Self::REGION) / PAGE + 1, "the region must hold its own metadata and at least one data page");
    };

    pub const fn new() -> Self {
        let () = Self::OK;
        Self { arena: Arena(UnsafeCell::new([0u8; N])), lock: AtomicBool::new(false), state: AtomicU8::new(UNFORMATTED), _gate: PhantomData }
    }

    /// The REGION's base pointer: the first `MAX_ALIGN`-aligned byte of the storage (safe: `wrapping_add` on the storage's own pointer, so provenance is the
    /// arena's; the pad is less than `MAX_ALIGN` and the storage is `MAX_ALIGN` longer than the region, so the whole region lies inside the storage).
    fn region_base(&self) -> *mut u8 {
        let p = self.arena.0.get() as *mut u8;
        let pad = (p as usize).wrapping_neg() & (MAX_ALIGN - 1);
        p.wrapping_add(pad)
    }

    /// The region's base ADDRESS, as an integer; a multiple of [`MAX_ALIGN`].
    pub fn base_addr(&self) -> usize {
        self.region_base() as usize
    }

    /// The offset of `ptr` into the region, or `None` if it does not point at a byte of it.
    pub fn offset_of(&self, ptr: *mut u8) -> Option<usize> {
        offset_in(self.base_addr(), Self::REGION, ptr as usize)
    }

    /// Run `f` on the heap with interrupts masked and the lock held. `None` if the heap could not be formatted (or `f` was refused the lock's state).
    fn with_heap<T>(&self, f: impl FnOnce(&mut KHeap<'_>) -> T) -> Option<T> {
        let saved = G::save_disable();
        while self.lock.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            core::hint::spin_loop();
        }
        let out = self.locked(f);
        self.lock.store(false, Ordering::Release);
        G::restore(saved);
        out
    }

    fn locked<T>(&self, f: impl FnOnce(&mut KHeap<'_>) -> T) -> Option<T> {
        let state = self.state.load(Ordering::Relaxed);
        if state == BROKEN {
            return None;
        }
        // SAFETY: CLASS 6 (raw-pointer / `UnsafeCell` deref). The slice covers the first `meta_bytes_for(REGION)` bytes of the region, which are inside the storage (the
        // compile-time check in `OK` makes the metadata smaller than the region, and the region lies inside the storage -- `region_base`) and which `format` reserves as
        // metadata pages: no block pointer ever points into them (the heap never issues a reserved page -- INV-IN-HEAP, `kheap_model.rs`). It is the only live reference
        // to those bytes: we hold the lock, and it ends before the lock is released.
        #[allow(unsafe_code)]
        let meta = unsafe { core::slice::from_raw_parts_mut(self.region_base(), meta_bytes_for(Self::REGION)) };
        let mut heap = if state == UNFORMATTED {
            match KHeap::format(meta, Self::REGION) {
                Ok(h) => {
                    self.state.store(READY, Ordering::Relaxed);
                    h
                }
                Err(_) => {
                    self.state.store(BROKEN, Ordering::Relaxed);
                    return None;
                }
            }
        } else {
            match KHeap::attach(meta) {
                Ok(h) => h,
                Err(_) => {
                    self.state.store(BROKEN, Ordering::Relaxed);
                    return None;
                }
            }
        };
        Some(f(&mut heap))
    }

    /// The heap's counters (`None` if the heap is unusable). `used` for the old `BumpAllocator::used` readers is `high_water_bytes`: the most bytes the heap has
    /// ever held live at once -- NOT bytes ever handed out (a freeing heap has no such number), so a reader that treated it as cumulative must be re-read.
    pub fn stats(&self) -> Option<Stats> {
        self.with_heap(|h| h.stats())
    }


    /// Forget every allocation and unlock: the next use formats the heap afresh. For a single-core image between scenarios (everything a finished scenario allocated is
    /// dead) and for a boot that must not rely on its RAM being zero.
    ///
    /// # Safety
    /// No block this allocator issued may be used after the call, and no other core may be inside the allocator (it unlocks without taking the lock). Both are the caller's:
    /// neither is visible from here.
    #[allow(unsafe_code)] // CLASS 3: a contract pushed to the caller
    pub unsafe fn reset(&self) {
        self.lock.store(false, Ordering::Release);
        self.state.store(UNFORMATTED, Ordering::Release);
    }

    /// The heap's own invariant audit (`KHeap::check`) under the lock: `true` if the metadata is self-consistent (`false` also when the heap is unusable).
    pub fn audit(&self) -> bool {
        matches!(self.with_heap(|h| h.check().is_ok()), Some(true))
    }

    /// `(live allocations, live bytes)` right now (the K7 serve figures).
    pub fn live(&self) -> (usize, usize) {
        match self.stats() {
            Some(s) => (s.live_allocs, s.live_bytes),
            None => (0, 0),
        }
    }

    /// Bytes the heap can hand out at most: the region minus its metadata pages. What a headroom calculation (`capacity - used`) must use -- the region size overstates it by the metadata (1.5 MiB of a 128 MiB region).
    pub fn capacity(&self) -> usize {
        match self.stats() {
            Some(s) => s.pages.saturating_sub(s.meta_pages).saturating_mul(PAGE),
            None => 0,
        }
    }

    /// The high-water mark of live bytes (see [`stats`](Self::stats)).
    pub fn used(&self) -> usize {
        match self.stats() {
            Some(s) => s.high_water_bytes,
            None => 0,
        }
    }

    /// The pointer for `offset`, or null if it is not inside the region. Safe: `wrapping_add` after the bound check (in bounds, so it is also the address `add` would give).
    fn ptr_at(&self, offset: usize) -> *mut u8 {
        if offset >= Self::REGION {
            return core::ptr::null_mut();
        }
        self.region_base().wrapping_add(offset)
    }
}

impl<const N: usize, G: IrqGate> Default for KAlloc<N, G> {
    fn default() -> Self {
        Self::new()
    }
}

/// The offset of address `addr` in the region `[base, base + len)`, or `None`.
pub const fn offset_in(base: usize, len: usize, addr: usize) -> Option<usize> {
    if addr < base {
        return None;
    }
    let off = addr - base;
    if off < len {
        Some(off)
    } else {
        None
    }
}

// SAFETY: CLASS 4 (`unsafe impl GlobalAlloc`). `alloc` returns null or a pointer to `layout.size()` bytes inside the arena, aligned to `layout.align()` (the arena is
// aligned to MAX_ALIGN and the heap places a block at an offset that is a multiple of its alignment -- INV-ALIGNED -- and a request above MAX_ALIGN is refused), overlapping
// no live block (INV-NO-OVERLAP) and no metadata (INV-IN-HEAP), all model-checked in `synthyrion_heap/tests/kheap_model.rs`. `dealloc` acts only on a block the heap accepts as
// live with exactly this layout; anything else is refused by name and changes nothing (INV-DOUBLE-FREE / INV-FOREIGN-FREE).
#[allow(unsafe_code)]
unsafe impl<const N: usize, G: IrqGate> GlobalAlloc for KAlloc<N, G> {
    // SAFETY: CLASS 3 (`unsafe fn` declared by the trait): the caller's obligation is a valid `Layout`, which `Layout` itself guarantees; nothing here relies on more.
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.align() > MAX_ALIGN {
            return core::ptr::null_mut();
        }
        match self.with_heap(|h| h.alloc(layout.size(), layout.align())) {
            Some(Ok(off)) => self.ptr_at(off),
            _ => core::ptr::null_mut(),
        }
    }

    // SAFETY: CLASS 3: the trait's contract is that `ptr` came from `alloc` with this `layout`; a violation is REFUSED by the heap (named), not acted on.
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        let Some(off) = self.offset_of(ptr) else { return };
        let _ = self.with_heap(|h| h.free(off, layout.size(), layout.align()));
    }

    // SAFETY: CLASS 3 + CLASS 6. `ptr`/`layout` are the trait's contract (refused by the heap if not live). The copy below reads `copy_len = min(old, new)` bytes from
    // the old block -- live and at least `old` bytes (the heap validated the layout) -- into the NEW block, which the heap just issued, disjoint from every live block
    // including the old one (INV-NO-OVERLAP), and at least `new` bytes; `copy_nonoverlapping`'s preconditions are exactly those.
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let Some(off) = self.offset_of(ptr) else { return core::ptr::null_mut() };
        if layout.align() > MAX_ALIGN {
            return core::ptr::null_mut();
        }
        let plan = match self.with_heap(|h| h.realloc_plan(off, layout.size(), layout.align(), new_size)) {
            Some(Ok(p)) => p,
            Some(Err(HeapError::Exhausted { .. })) | Some(Err(_)) | None => return core::ptr::null_mut(),
        };
        if !plan.moved {
            return ptr;
        }
        let new_ptr = self.ptr_at(plan.offset);
        if new_ptr.is_null() {
            return core::ptr::null_mut();
        }
        core::ptr::copy_nonoverlapping(ptr, new_ptr, plan.copy_len);
        let _ = self.with_heap(|h| h.free(off, layout.size(), layout.align()));
        new_ptr
    }
}

/// The alignment a caller can always ask this heap for (a page): above it the caller rounds inside a bigger block ([`aligned_request`], [`rounded_base`]).
pub const PAGE_ALIGN: usize = 4096;

/// F28d unit E: what to ask the heap for a block of `size` bytes aligned to `align`, as `(bytes, alignment to request)`. The heap serves alignments only up to [`MAX_ALIGN`] and REFUSES more
/// (a 2 MiB-aligned request returns null however much is free), and the alignment of a mapping is the mapping's property, not the allocator's: up to a page the request is made as is; above a page
/// it is `size + align` bytes at page alignment, inside which [`rounded_base`] finds the aligned base. `None` when `align` is not a power of two or the size overflows.
pub fn aligned_request(size: usize, align: usize) -> Option<(usize, usize)> {
    if !align.is_power_of_two() {
        return None;
    }
    if align <= PAGE_ALIGN {
        return Some((size, align));
    }
    Some((size.checked_add(align)?, PAGE_ALIGN))
}

/// The first address at or above `base` that is a multiple of `align` (a power of two): inside an allocation of [`aligned_request`]'s bytes starting at `base`, `rounded_base + size` stays within the
/// allocation. `None` when `align` is not a power of two or the address overflows.
pub fn rounded_base(base: u64, align: usize) -> Option<u64> {
    if !align.is_power_of_two() {
        return None;
    }
    let a = align as u64;
    Some(base.checked_add(a - 1)? & !(a - 1))
}

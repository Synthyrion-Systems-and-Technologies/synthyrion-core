// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — x86-64 4-level paging LOGIC (`synthyrion_vmm`).
//!
//! This crate computes the *bit-patterns* and *indices* that x86-64 long-mode paging is made of:
//! page-table-entry (PTE) flag encoding/decoding, physical-address extraction, and the four 9-bit
//! table indices (PML4/PDPT/PD/PT) plus page offset carved out of a 48-bit virtual address. It also
//! decides whether a virtual address is *canonical* (bits 48..63 sign-extended from bit 47).
//!
//! It is pure arithmetic — no I/O, no privileged instructions, no allocation. The actual `mov cr3`
//! address-space switch and the writes into physical page-table memory are `unsafe` and live in
//! `synthyrion_hal`, NOT here.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
pub mod armasid;
pub mod armcache;
pub mod asid;
pub mod bigpage;
pub mod cachemaint;
pub mod tablelink;
pub mod treerec;
mod treeview;
pub use treeview::{NoMem, ReadHealth, RoView, RwView};
use alloc::boxed::Box;
#[cfg(feature = "plant_f28d_table_shadow_on_heap")]
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use synthyrion_kheal::{Fault, Guarded, GuardedRef, GuardedView, Heal, RegionStep, Scan, ScrubStats};
use core::cell::Cell;

// ── PTE flag bits (Intel SDM Vol.3 §4.5, 4 KiB pages) ────────────────────────────────────────────

/// Page is present; a translation exists. Bit 0.
pub const PRESENT: u64 = 1 << 0;
/// Writes are allowed to the region. Bit 1.
pub const WRITABLE: u64 = 1 << 1;
/// User-mode (ring 3) access is allowed. Bit 2.
pub const USER: u64 = 1 << 2;
/// Page-level write-through caching. Bit 3.
pub const WRITE_THROUGH: u64 = 1 << 3;
/// Page-level cache disable. Bit 4.
pub const NO_CACHE: u64 = 1 << 4;
/// Set by the CPU when the entry has been used for translation. Bit 5.
pub const ACCESSED: u64 = 1 << 5;
/// Set by the CPU on write to the mapped page. Bit 6.
pub const DIRTY: u64 = 1 << 6;
/// Maps a large page at this level (2 MiB at PD, 1 GiB at PDPT). Bit 7 (PS).
pub const HUGE: u64 = 1 << 7;
/// Global page — not flushed from the TLB on a CR3 reload. Bit 8.
pub const GLOBAL: u64 = 1 << 8;
/// Execute-disable (requires EFER.NXE). Bit 63.
pub const NO_EXECUTE: u64 = 1 << 63;

/// Physical-address field of a PTE: bits 12..51, 4 KiB-aligned.
pub const PHYS_MASK: u64 = 0x000F_FFFF_FFFF_F000;

/// Bytes per 4 KiB page.
pub const PAGE_SIZE: u64 = 4096;
/// The upper levels a table walk reads (PML4, PDPT, PD): the length of `tables_needed`'s level array (a compile-time check; the WCET table names it).
const PT_UPPER_LEVELS: usize = 3;
/// The 2 MiB regions the table-count walk steps over for a span of at most 1024 pages starting anywhere: ceil((2 MiB - 4 KiB + 4 MiB) / 2 MiB), the span written as the literal 0x5F_F000.
const MAP_RANGE_REGIONS: usize = 3;
const _: () = assert!(MAP_RANGE_REGIONS == 0x5F_F000u64.div_ceil(0x20_0000) as usize, "three regions for a span of at most 1024 pages");

/// Entries per page table (each table is 512 * 8 bytes = one 4 KiB frame).
pub const ENTRIES: usize = 512;

// ── PTE encode / decode ──────────────────────────────────────────────────────────────────────────

/// Build a PTE from a physical frame address and a set of flag bits.
///
/// **Both fields are masked to their own bits.** The physical address is masked to the 4 KiB-aligned bits
/// 12..51, so an unaligned input cannot corrupt the flag field — and the flags are masked to everything
/// *outside* that field, so a stray flag bit cannot corrupt the address.
///
/// The second half used to be missing: `flags` was OR-ed in whole, so
/// `pte_addr(make_pte(0x1000, PRESENT | 1 << 20))` returned `0x101000`. The mapping was installed
/// successfully, reported `Ok(())`, and pointed at a physical page 1 MiB away from the one requested —
/// a silent redirection with nothing anywhere to check. The proof that stood here swept only
/// PRESENT/WRITABLE/NO_EXECUTE, none of which lie inside `PHYS_MASK`, so it could not reach the case.
///
/// Masking is a no-op for every flag this crate declares (all of them live in bits 0..8 or bit 63), so no
/// valid caller changes behaviour.
#[inline]
pub const fn make_pte(phys: u64, flags: u64) -> u64 {
    (phys & PHYS_MASK) | (flags & !PHYS_MASK)
}

/// Extract the physical frame address from a PTE (bits 12..51).
#[inline]
pub const fn pte_addr(pte: u64) -> u64 {
    pte & PHYS_MASK
}

/// Extract the flag bits of a PTE (everything outside the physical-address field).
#[inline]
pub const fn pte_flags(pte: u64) -> u64 {
    pte & !PHYS_MASK
}

/// True when the PTE's PRESENT bit is set.
#[inline]
pub const fn pte_present(pte: u64) -> bool {
    pte & PRESENT != 0
}

// ── Virtual-address index extraction ─────────────────────────────────────────────────────────────

/// PML4 index: virtual-address bits 39..47.
///
/// `wrapping_shr` by a literal below 64 is the same shift as `>>` (the amount is masked to itself), written
/// so that no shift-overflow check exists at all: the first-party model checker (K21 / `synthyrion_kmath`) proves
/// this function panic-free in this form, and reported a candidate panic for `>>`, whose literal-amount
/// overflow `assert` its MIR front end reads without its polarity (KERNEL-MATH-3, 2026-10-09).
#[inline]
pub const fn pml4_index(v: u64) -> usize {
    (v.wrapping_shr(39) & 0x1FF) as usize
}

/// PDPT (page-directory-pointer) index: virtual-address bits 30..38.
///
/// `wrapping_shr` by a literal below 64 is the same shift as `>>` (the amount is masked to itself), written
/// so that no shift-overflow check exists at all: the first-party model checker (K21 / `synthyrion_kmath`) proves
/// this function panic-free in this form, and reported a candidate panic for `>>`, whose literal-amount
/// overflow `assert` its MIR front end reads without its polarity (KERNEL-MATH-3, 2026-10-09).
#[inline]
pub const fn pdpt_index(v: u64) -> usize {
    (v.wrapping_shr(30) & 0x1FF) as usize
}

/// PD (page-directory) index: virtual-address bits 21..29.
///
/// `wrapping_shr` by a literal below 64 is the same shift as `>>` (the amount is masked to itself), written
/// so that no shift-overflow check exists at all: the first-party model checker (K21 / `synthyrion_kmath`) proves
/// this function panic-free in this form, and reported a candidate panic for `>>`, whose literal-amount
/// overflow `assert` its MIR front end reads without its polarity (KERNEL-MATH-3, 2026-10-09).
#[inline]
pub const fn pd_index(v: u64) -> usize {
    (v.wrapping_shr(21) & 0x1FF) as usize
}

/// PT (page-table) index: virtual-address bits 12..20.
///
/// `wrapping_shr` by a literal below 64 is the same shift as `>>` (the amount is masked to itself), written
/// so that no shift-overflow check exists at all: the first-party model checker (K21 / `synthyrion_kmath`) proves
/// this function panic-free in this form, and reported a candidate panic for `>>`, whose literal-amount
/// overflow `assert` its MIR front end reads without its polarity (KERNEL-MATH-3, 2026-10-09).
#[inline]
pub const fn pt_index(v: u64) -> usize {
    (v.wrapping_shr(12) & 0x1FF) as usize
}

/// Offset within the 4 KiB page: virtual-address bits 0..11.
#[inline]
pub const fn page_offset(v: u64) -> u64 {
    v & 0xFFF
}

/// All four table indices for a virtual address, as `(pml4, pdpt, pd, pt)`.
#[inline]
pub const fn indices(v: u64) -> (usize, usize, usize, usize) {
    (pml4_index(v), pdpt_index(v), pd_index(v), pt_index(v))
}

/// True when `v` is canonical: bits 48..63 must all equal bit 47 (sign extension). A non-canonical
/// address faults the CPU on use, so the mapper must reject one before touching a table.
#[inline]
pub const fn is_canonical(v: u64) -> bool {
    // `wrapping_shr(47)` == `>> 47` (see `pml4_index` for why it is spelled this way).
    let top = v.wrapping_shr(47);
    top == 0 || top == 0x1_FFFF
}

// ── Per-process address space — the real thing: each process gets its OWN page-table tree ────────

/// Why a `map` couldn't be installed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapError {
    /// The virtual address is non-canonical (bits 48..63 not sign-extended from bit 47).
    NonCanonical,
    /// The virtual address is not 4 KiB-aligned.
    Unaligned,
    /// B13: the slot a large leaf would take already holds an entry (a smaller page's table, or another leaf), or a larger leaf already covers the address.
    Occupied,
    /// SELF-HEAL: a page-table entry on the path failed its check word and could not be repaired. The map was REFUSED and the space is poisoned
    /// ([`AddressSpace::is_poisoned`]): the kernel must contain it (kill the owning task), never continue on a table it cannot trust.
    Corrupt,
    /// LLC-2: the space draws its intermediate table frames from a SUPPLY (a coloured domain's own frames) and the supply does not hold enough for this map. Nothing was written.
    NoTableFrame,
}

// ── SELF-HEAL (L5-PREFREEZE-1): every page table is a `Guarded` table ──────────────────────────────
/// The bits of a PTE the check words and the parity cover: everything except ACCESSED and DIRTY, which the CPU writes on its own.
pub const PTE_COVERED: u64 = !(ACCESSED | DIRTY);
/// One page table: 512 entries, each with a CRC-32C check word (non-cryptographic; accidents only) and one XOR parity word for repair.
pub type PageTable = Guarded<ENTRIES, PTE_COVERED>;
/// The `domain` of a page table's check words ("PT").
pub const PT_DOMAIN: u64 = 0x5054;

/// What the integrity machinery of one address space has seen.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IntegrityStats {
    /// Reads that found a bad entry (the entry read as ABSENT: fail closed).
    pub read_faults: u64,
    /// Entries or check words repaired from the parity.
    pub repaired: u64,
    /// Tables that could not be repaired: the space is poisoned.
    pub contained: u64,
}

// -- F7 HEAP-1 steps 2 and 3b-2: where an address space keeps its table pages is a STORE ---------------------------------------------

/// The address bits of a page-table entry (4 KiB frame address, bits 12..51).
const XLATE_ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;

/// **A model-to-real address map**: `(model base address, real base address, bytes)` per region, as the kernel lays its arena out over real memory. EMPTY = identity (the host model, where model and real
/// addresses are the same number). A table frame in charged memory is the HARDWARE table, so its entries hold REAL addresses; the tree code works in MODEL addresses; the store translates at its boundary.
pub type AddrMap<'a> = &'a [(u64, u64, u64)];

/// A model-format entry as it is stored in a hardware table frame: a PRESENT entry's address bits move from the model arena to the real region that backs it (an address in no region is left alone).
fn to_stored(map: AddrMap<'_>, e: u64) -> u64 {
    if e & PRESENT == 0 {
        return e;
    }
    let a = e & XLATE_ADDR_MASK;
    for &(model, real, len) in map {
        if a >= model && a.wrapping_sub(model) < len {
            #[cfg(feature = "plant_xlate_off_by_one")]
            let real = real.wrapping_add(PAGE_SIZE); // the plant: every translated address lands one page too high
            return (e & !XLATE_ADDR_MASK) | (real.wrapping_add(a.wrapping_sub(model)) & XLATE_ADDR_MASK);
        }
    }
    e
}

/// A stored (hardware-format) entry as the tree code reads it: the inverse of [`to_stored`].
fn from_stored(map: AddrMap<'_>, e: u64) -> u64 {
    if e & PRESENT == 0 {
        return e;
    }
    let a = e & XLATE_ADDR_MASK;
    for &(model, real, len) in map {
        if a >= real && a.wrapping_sub(real) < len {
            return (e & !XLATE_ADDR_MASK) | (model.wrapping_add(a.wrapping_sub(real)) & XLATE_ADDR_MASK);
        }
    }
    e
}

/// The non-zero verifying entries of a table in index order, each translated to MODEL format (a corrupt entry is an error, as for the heap table).
pub struct TableScan<'a> {
    inner: Scan<'a, PTE_COVERED>,
    map: AddrMap<'a>,
}

impl Iterator for TableScan<'_> {
    type Item = Result<(usize, u64), Fault>;

    fn next(&mut self) -> Option<Self::Item> {
        match self.inner.next() {
            Some(Ok((i, w))) => Some(Ok((i, from_stored(self.map, w)))),
            other => other,
        }
    }
}

/// **A table page SEEN for reading**: either the heap model (`PageTable`, check words and parity inside it) or a table that lives in MEMORY the space does not own (the hardware frame as `words`, the
/// sidecar frame as check words and parity). An ENUM, not a trait object and not a closure: the walk code asks one question of either and the census can read every arm.
pub enum TableRef<'a> {
    Mem(GuardedRef<'a, PTE_COVERED>, AddrMap<'a>),
}

impl<'a> TableRef<'a> {
    /// CHECK ON READ: entry `i` if it verifies.
    pub fn get(&self, i: usize) -> Result<u64, Fault> {
        match self {
            TableRef::Mem(t, map) => {
                #[cfg(feature = "plant_charged_read_unchecked")]
                return t.raw(i).ok_or(Fault::Range); // the plant: a table in memory is read WITHOUT its check word, so a frame and a sidecar that disagree are not noticed
                #[cfg(not(feature = "plant_charged_read_unchecked"))]
                match t.get(i) {
                    Ok(w) => Ok(from_stored(map, w)),
                    Err(e) => Err(e),
                }
            }
        }
    }

    /// The stored word without a check.
    pub fn raw(&self, i: usize) -> Option<u64> {
        match self {
            TableRef::Mem(t, map) => match t.raw(i) {
                Some(w) => Some(from_stored(map, w)),
                None => None,
            },
        }
    }

    /// Every non-zero verifying word in index order, and every corrupt one as an error (a page-table walk's scan).
    pub fn scan(&self) -> TableScan<'_> {
        match self {
            TableRef::Mem(t, map) => TableScan { inner: t.scan(), map },
        }
    }
}

/// **A table page SEEN for writing** (see [`TableRef`]).
pub enum TableMut<'a> {
    Mem(GuardedView<'a, PTE_COVERED>, AddrMap<'a>),
}

impl<'a> TableMut<'a> {
    /// Verify entry `i`; if bad and everything else verifies, rebuild it.
    pub fn heal_word(&mut self, i: usize) -> Result<Heal, Fault> {
        match self {
            TableMut::Mem(t, _) => t.heal_word(i),
        }
    }

    /// The stored word without a check.
    pub fn raw(&self, i: usize) -> Option<u64> {
        match self {
            TableMut::Mem(t, map) => {
                #[cfg(feature = "plant_xlate_raw_untranslated")]
                return t.raw(i); // the plant: the stored (hardware) word is handed to the tree code as if it were a model word
                #[cfg(not(feature = "plant_xlate_raw_untranslated"))]
                match t.raw(i) {
                    Some(w) => Some(from_stored(map, w)),
                    None => None,
                }
            }
        }
    }

    /// Write entry `i` (the entry it replaces is verified first); the number of repairs made on the way.
    pub fn set_counted(&mut self, i: usize, v: u64) -> Result<u8, Fault> {
        match self {
            TableMut::Mem(t, map) => {
                #[cfg(feature = "plant_check_over_model_words")]
                {
                    // the plant: the check word is computed over the MODEL word, then the frame is given the hardware word: the frame and its check disagree
                    let r = t.set_counted(i, v);
                    let _ = t.set_unsummed(i, to_stored(map, v));
                    return r;
                }
                #[cfg(not(feature = "plant_check_over_model_words"))]
                t.set_counted(i, to_stored(map, v))
            }
        }
    }

    /// Write entry `i` that the caller verified just before.
    pub fn set_prechecked(&mut self, i: usize, v: u64) -> Result<(), Fault> {
        match self {
            TableMut::Mem(t, map) => {
                #[cfg(feature = "plant_check_over_model_words")]
                {
                    let r = t.set_prechecked(i, v);
                    let _ = t.set_unsummed(i, to_stored(map, v));
                    return r;
                }
                #[cfg(not(feature = "plant_check_over_model_words"))]
                t.set_prechecked(i, to_stored(map, v))
            }
        }
    }

    /// Write entry `i` as a HARDWARE word, NOT translated (the supervisor half the kernel freezes at boot is already a real entry): the check word and parity cover it like any other.
    pub fn set_hardware(&mut self, i: usize, v: u64) -> Result<u8, Fault> {
        match self {
            TableMut::Mem(t, _) => t.set_counted(i, v),
        }
    }

    /// Scrub `count` slots from `from` (slot 512 is the parity word).
    pub fn scrub_range(&mut self, from: usize, count: usize) -> (ScrubStats, usize) {
        match self {
            TableMut::Mem(t, _) => t.scrub_range(from, count),
        }
    }

    /// TEST HOOK: flip one bit of a stored field.
    #[cfg(any(test, feature = "fault_injection"))]
    pub fn inject(&mut self, t: synthyrion_kheal::Target, bit: u32) -> bool {
        match self {
            TableMut::Mem(g, _) => g.inject(t, bit),
        }
    }
}

/// **A bounded place to put frame addresses** (DESTROY-HEAP-1 kind B, U-B3): a caller-owned slice and a count. It never grows and never allocates; `push` answers `false` when it is full and stores nothing. The `_into`
/// walks of a space and of a table store write here instead of returning a `Vec`, so tearing a space down allocates nothing. A concrete type, not a closure: a call through it is one derived row.
pub struct FrameSink<'a> {
    buf: &'a mut [u64],
    n: &'a mut usize,
}

impl<'a> FrameSink<'a> {
    /// A sink over `buf` whose first `*n` entries are already in use.
    pub fn new(buf: &'a mut [u64], n: &'a mut usize) -> Self {
        FrameSink { buf, n }
    }
    /// Store `f`. `false` (nothing stored) when the sink is full.
    pub fn push(&mut self, f: u64) -> bool {
        match self.buf.get_mut(*self.n) {
            Some(slot) => {
                *slot = f;
                *self.n = self.n.saturating_add(1);
                true
            }
            // PLANT `plant_framesink_cap_unchecked`: a full sink overwrites its last place and says it stored the frame (the capacity is not enforced)
            #[cfg(feature = "plant_framesink_cap_unchecked")]
            None => {
                if let Some(slot) = self.buf.last_mut() {
                    *slot = f;
                }
                true
            }
            #[cfg(not(feature = "plant_framesink_cap_unchecked"))]
            None => false,
        }
    }
    /// Entries still free.
    pub fn room(&self) -> usize {
        // PLANT `plant_framesink_cap_unchecked`: the sink claims room it does not have (the capacity is not enforced anywhere)
        #[cfg(feature = "plant_framesink_cap_unchecked")]
        return usize::MAX / 2;
        #[cfg(not(feature = "plant_framesink_cap_unchecked"))]
        self.buf.len().saturating_sub(*self.n)
    }
    /// Entries in use.
    pub fn len(&self) -> usize {
        *self.n
    }
    /// Whether no entry is in use.
    pub fn is_empty(&self) -> bool {
        *self.n == 0
    }
    /// The entry at `i` (0 when `i` is not in use).
    pub fn get(&self, i: usize) -> u64 {
        if i < *self.n {
            self.buf.get(i).copied().unwrap_or(0)
        } else {
            0
        }
    }
    /// Forget every entry from `to` on (a walk that found the sink full gives back what it stored).
    pub fn truncate(&mut self, to: usize) {
        if to < *self.n {
            *self.n = to;
        }
    }
    /// Take `k` entries at the end (zeroed): the index of the first, or `None` (nothing taken) when fewer than `k` are free.
    fn reserve(&mut self, k: usize) -> Option<usize> {
        if self.room() < k {
            return None;
        }
        let at = *self.n;
        for i in at..at.saturating_add(k) {
            if let Some(slot) = self.buf.get_mut(i) {
                *slot = 0;
            }
        }
        *self.n = at.saturating_add(k);
        Some(at)
    }
    /// Overwrite the entry at `i` (in use).
    fn set(&mut self, i: usize, f: u64) {
        if i < *self.n {
            if let Some(slot) = self.buf.get_mut(i) {
                *slot = f;
            }
        }
    }
    /// Sort the entries from `from` on, ascending, and drop the duplicates (in place: nothing is allocated).
    pub fn sort_dedup_from(&mut self, from: usize) {
        let end = *self.n;
        let Some(tail) = self.buf.get_mut(from..end) else { return };
        // F29-SYSCALL: a counted heap sort (`heap_sort`), not `slice::sort_unstable` (a core sort the WCET table cannot cost); same result (ascending), still in place: nothing is allocated
        heap_sort(tail);
        let mut w = 0usize;
        for r in 0..tail.len() {
            let v = tail.get(r).copied().unwrap_or(0);
            if w == 0 || tail.get(w.saturating_sub(1)).copied() != Some(v) {
                if let Some(slot) = tail.get_mut(w) {
                    *slot = v;
                }
                w = w.saturating_add(1);
            }
        }
        *self.n = from.saturating_add(w);
    }
}

/// The most entries a [`FrameSink`] holds, so the most `heap_sort` ever sorts: the kernel's frame lists have at most MEM_MAX_FRAMES = 2^20 places (`frame_list_capacity`; the microkernel test
/// `f29_syscall_loop_rows` pins this literal to it). A LITERAL: the named capacity of the sort's loops (F29-SYSCALL).
pub const SORT_MAX_ENTRIES: usize = 1048576;
/// R12: the most steps one chain walk (`walk_into`, `walk_rev_into`, `links_into`, the unlink loop of `release_links_into`) takes: a chain holds frames of one space's store, at most MEM_MAX_FRAMES = 2^20 = SORT_MAX_ENTRIES of them. A LITERAL (the named capacity of those loops; the assert pins it to SORT_MAX_ENTRIES). A walk that is still going at the bound is a CHAIN FAULT (counted, the tree is poisoned), never a longer walk: a cyclic chain with a large count stops here.
pub const CHAIN_MAX_STEPS: usize = 1048576;
const _: () = assert!(CHAIN_MAX_STEPS == SORT_MAX_ENTRIES && CHAIN_MAX_STEPS == 1usize << 20, "CHAIN_MAX_STEPS is the frame-count ceiling MEM_MAX_FRAMES = 1 << 20 (microkernel/tests/f29_syscall_loop_rows.rs pins the kernel constant to it)");
/// The levels a sift-down can descend: ceil(log2(SORT_MAX_ENTRIES + 1)) = 21 (a LITERAL, the named capacity of `sift_down`'s loop; the assert pins 2^21 above SORT_MAX_ENTRIES).
const SIFT_LEVELS: usize = 21;
const _: () = assert!((1usize << SIFT_LEVELS) > SORT_MAX_ENTRIES, "2^SIFT_LEVELS exceeds the longest sorted list");
/// The most table pages `leaf_frames_into` opens below the root: a space holds at most MEM_MAX_FRAMES = 2^20 table pages (each is a frame), and the walk COUNTS the pages it opens, so a tree that links a page twice (corruption) is refused instead of walked again (a LITERAL; the assert pins it to SORT_MAX_ENTRIES, the same frame-count ceiling).
pub const LEAF_WALK_TABLES: u64 = 1048576;
const _: () = assert!(LEAF_WALK_TABLES == SORT_MAX_ENTRIES as u64, "LEAF_WALK_TABLES is the frame-count ceiling");
/// The most table entries `leaf_frames_into` can read: the root's ENTRIES plus ENTRIES for each page opened, `(LEAF_WALK_TABLES + 1) * ENTRIES` (a LITERAL, the named bound of the walk's one loop SCC; the assert pins it to the formula).
pub const LEAF_WALK_SCANS: u64 = 536871424;
/// R14 (LEAF-PASSES-1): the most passes `leaf_frames_into_capped` makes (one walk of the tree each, the sink compacted between): the first, and one more per time the sink filled. A literal: the named capacity of the pass loop. A tree that needs more is refused.
pub const LEAF_WALK_PASSES: u64 = 64;
/// How one pass of the leaf walk ended (R14).
enum LeafPass {
    /// The whole tree was read.
    Done,
    /// The sink filled after this many leaf entries were consumed.
    Full(u64),
    /// More table pages than a space can hold.
    Refused,
}
const _: () = assert!(LEAF_WALK_SCANS == (LEAF_WALK_TABLES + 1) * (ENTRIES as u64), "LEAF_WALK_SCANS is (tables + 1) x entries");

/// Restore the max-heap property of `a[..end]` below `root`: at most SIFT_LEVELS steps (a counted loop). Writes through `get_mut` only (no swap call, no panic edge).
fn sift_down(a: &mut [u64], mut root: usize, end: usize) {
    for _ in 0..SIFT_LEVELS {
        let left = root.saturating_mul(2).saturating_add(1);
        if left >= end {
            return;
        }
        let right = left.saturating_add(1);
        let lv = a.get(left).copied().unwrap_or(0);
        let mut big = left;
        let mut bv = lv;
        if right < end {
            let rv = a.get(right).copied().unwrap_or(0);
            if rv > lv {
                big = right;
                bv = rv;
            }
        }
        let top = a.get(root).copied().unwrap_or(0);
        if top >= bv {
            return;
        }
        if let Some(x) = a.get_mut(root) {
            *x = bv;
        }
        if let Some(y) = a.get_mut(big) {
            *y = top;
        }
        root = big;
    }
}

/// Sort `a` ascending in place: a heap sort made of counted loops (build the heap, then take the maximum to the end `len - 1` times), O(n log n), no allocation. At most SORT_MAX_ENTRIES entries.
fn heap_sort(a: &mut [u64]) {
    let n = a.len();
    let half = n / 2;
    for k in 0..half {
        sift_down(a, half.saturating_sub(1).saturating_sub(k), n);
    }
    for k in 0..n.saturating_sub(1) {
        let end = n.saturating_sub(1).saturating_sub(k);
        let top = a.get(0).copied().unwrap_or(0);
        let last = a.get(end).copied().unwrap_or(0);
        if let Some(x) = a.get_mut(0) {
            *x = last;
        }
        if let Some(y) = a.get_mut(end) {
            *y = top;
        }
        sift_down(a, 0, end);
    }
}

/// **Where the table pages of one address space live.** The model keeps one table page (512 entries, their check words and the parity word) per table frame, keyed by the frame's base. This trait is
/// the whole surface the tree code uses: [`ChargedTables`] keeps them in memory the arch layer provides (the donated table frame and ONE sidecar frame
/// for the check words and the parity), and the walk, the map, the scrub and the heal are the same code over either.
pub trait TableStore: Default {
    /// The table page at frame `base`, for reading.
    fn get(&self, base: u64) -> Option<TableRef<'_>>;
    /// The table page at frame `base`, for writing.
    fn get_mut(&mut self, base: u64) -> Option<TableMut<'_>>;
    /// A fresh, empty table page at frame `base` (replacing any page already there). `false`: the store could not make it (a memory-backed store whose memory does not hold that frame).
    fn insert_new(&mut self, base: u64) -> bool;
    /// Whether a table page exists at frame `base`.
    fn contains(&self, base: u64) -> bool;
    /// How many table pages the store holds.
    fn len(&self) -> usize;
    /// Whether the store holds no table page.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// The frame bases of every table page, ascending.
    fn bases(&self) -> Vec<u64>;
    /// [`TableStore::bases`] into `out`, ascending, appended. `false` (and `out` as it was) when `out` is too small: a read-only walk, nothing changed.
    fn bases_into(&self, out: &mut FrameSink<'_>) -> bool;
    /// The first table page of the store's table chain (the scrubber and the teardown walk the chain ONCE from here with a cursor: no indexing per step). `None`: no table.
    fn first_table(&self) -> Option<u64>;
    /// The table page after `base` on the chain (`None` at the end, or when `base`'s link record cannot be trusted).
    fn next_table(&self, base: u64) -> Option<u64>;
    /// Whether the memory behind the store holds NO table frame at `base` (a window that refuses it, or a frame never provided): a read or write that finds a table the memory cannot give is a counted fault, the one a bad check word is.
    fn refuses(&self, base: u64) -> bool;
    /// Record the root of the tree these tables belong to (the owner written in every frame's link record). Idempotent; the first call wins.
    fn set_owner(&mut self, root: u64);
    /// How many link records were found UNREPAIRABLE (both copies bad): the tree cannot be trusted and is poisoned.
    fn link_faults(&self) -> u64;
    /// Push a donated frame onto the SUPPLY chain. `false`: the memory behind the store holds no sidecar for it, or its link record cannot be trusted (nothing changed).
    fn sup_push(&mut self, f: u64) -> bool;
    /// Pop the top of the supply chain.
    fn sup_pop(&mut self) -> Option<u64>;
    /// How many frames wait in the supply.
    fn sup_len(&self) -> usize;
    /// Whether `f` waits in THIS store's supply.
    fn sup_contains(&self, f: u64) -> bool;
    /// Push a frame onto the SUPPLIED chain (a frame taken from the supply). `false` as `sup_push`.
    fn sd_push(&mut self, f: u64) -> bool;
    /// Pop the newest frame of the supplied chain.
    fn sd_pop(&mut self) -> Option<u64>;
    /// How many frames were taken from the supply.
    fn sd_len(&self) -> usize;
    /// Whether `f` was taken from THIS store's supply.
    fn sd_contains(&self, f: u64) -> bool;
    /// The supplied frames, oldest first (one walk of the chain).
    fn sd_frames(&self) -> Vec<u64>;
    /// Walk all three chains with their counts and report whether every link verified (no fault was counted by the walk).
    fn verify_chains(&self) -> bool;
    /// How many frames of this store carry a recorded SIDECAR (the table pairs its creator allocated): each frame once, whichever chains it is on.
    fn pair_count(&self) -> usize;
    /// Unlink everything: the supplied frames (oldest first) then the waiting ones (bottom first), and blank the link record of every frame on any chain, table chain included. The store forgets its chains. The
    /// LAST `n` frames of the returned list (`n` is the second value) are the frames the tree's CREATOR allocated as table PAIRS: every recorded sidecar frame, and the root table frame when its sidecar was recorded
    /// (what a legacy tree's teardown hands back). One list and a count, so no caller owns a second `Vec` it has to drop.
    fn release_links(&mut self) -> (Vec<u64>, usize);
    /// [`TableStore::release_links`] into `out` (the same list in the same order, appended); the value is the pair count. `None` when `out` cannot hold the whole list: the list is read FIRST, so a refusal
    /// unlinks nothing and `out` is as it was.
    fn release_links_into(&mut self, out: &mut FrameSink<'_>) -> Option<usize>;
    /// How many table pages this store keeps ON THE KERNEL HEAP (the census reads it): every page of a heap store, none of a charged one (whose pages live in the memory it was given).
    fn heap_pages(&self) -> usize;
    /// Make the table frame `table` (and its sidecar frame `sidecar`) available to this store before a table is made in it: a heap store needs nothing (`true`), a charged store asks its memory.
    fn provide(&mut self, table: u64, sidecar: u64) -> bool;
    /// Whether the memory behind this store can take the pair `(table, sidecar)` (asked BEFORE the sidecar is carved, so a refusal leaves nothing behind): a heap store always can.
    fn can_provide(&self, table: u64, sidecar: u64) -> bool;
    /// How many table frames the memory behind this store holds (`0` for a heap store).
    fn window_frames(&self) -> usize;
}

/// **A LEAF table memory** (F29-MAP, WCET-LEAFMEM-1): a table memory that is a window onto real or emulated memory and holds NO other table memory. The kernel's shared window (`KWindow`) keeps its inner memory as
/// `Box<dyn LeafTableMem>`, so a call through it can only reach the leaves, and the WCET dispatch row of `<dyn LeafTableMem as TableMem>` is the maximum over the implementors of THIS trait. The implementors are
/// `synthyrion_vmm::NoMem`, `microkernel::KTableMem` (host emulation, `host-emu`) and the boot windows `boot_uefi` / `boot_aarch64` `TableWindow`. A wrapper (the kernel's `KWindow` and `KView`, the lent views) must NOT
/// implement it: that would let a wrapper sit inside a wrapper, and the dispatch row would contain itself. `crates/synthyrion_vmm_host/tests/leaf_seal.rs` pins the implementor set (and convicts a planted
/// `impl LeafTableMem for HostMem`).
pub trait LeafTableMem: TableMem {
    /// A copy of this leaf handle (what `Clone` of the window needs: `TableMem::clone_box` answers a plain `dyn TableMem`).
    fn clone_leaf(&self) -> Box<dyn LeafTableMem>;
}

/// **The memory behind a charged store**, provided by the arch layer (the one place a physical window lives; this crate stays safe code): for a table frame `base`, the HARDWARE table (512 words) and
/// its SIDECAR (the `u32`s of one more frame: 512 check words, the parity word, its check word), or `None` when the memory holds no such frame.
pub trait TableMem {
    /// The words of the table frame `base` and its sidecar, for reading.
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])>;
    /// The same, for writing.
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])>;
    /// Make the table frame `table` and its sidecar frame `sidecar` (both MODEL addresses) available in this memory, zeroed. `false`: the memory cannot (a window that does not cover either frame, a bound reached).
    fn provide(&mut self, table: u64, sidecar: u64) -> bool;
    /// Whether [`TableMem::provide`] would succeed for this pair (the window's `covers` check, without changing anything).
    fn can_provide(&self, _table: u64, _sidecar: u64) -> bool {
        true
    }
    /// A copy of this memory handle (a plain handle onto the same window), so the stores that hold one stay `Clone`.
    fn clone_box(&self) -> Box<dyn TableMem>;
    /// How many table frames this memory holds.
    fn frames(&self) -> usize;
    /// The model-to-real address map the entries of its frames are stored through (BYROOT-1 unit 2: a window SHARED by every tree holds the one map; empty = identity, the default).
    fn entry_map(&self) -> &[(u64, u64, u64)] {
        default_entry_map()
    }
    /// The table frame `table` and ITS sidecar frame `side`, for reading. A memory that finds a frame's sidecar itself (the host emulations, keyed by table frame) ignores `side`; a window over real memory is told it
    /// (the kernel keeps each table frame's sidecar in the frame table, so the window needs no map of its own).
    fn pair(&self, table: u64, _side: u64) -> Option<(&[u64], &[u32])> {
        self.tables(table)
    }
    /// [`TableMem::pair`] for writing.
    fn pair_mut(&mut self, table: u64, _side: u64) -> Option<(&mut [u64], &mut [u32])> {
        self.tables_mut(table)
    }
    /// [`TableMem::pair_mut`] together with the entry map (two disjoint borrows of the memory).
    fn pair_mut_map(&mut self, table: u64, side: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
        // F29-MAP B2: `match`, not `?` (no core Try / FromResidual instance to cost)
        match self.pair_mut(table, side) {
            Some((w, sd)) => Some((w, sd, &[])),
            None => None,
        }
    }
    /// Release the frame `table` (and its sidecar) from this memory: a host emulation drops its copy (so a tree's teardown frees what the tree provided); a window over real memory has nothing to release (the
    /// frames belong to the arena). Releasing a frame this memory does not hold is a no-op.
    fn unprovide(&mut self, _table: u64) {}
    /// The frame `base` for writing together with the entry map (two disjoint borrows of the memory): a memory with no map answers the empty one.
    fn tables_mut_map(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
        default_tables_mut_map(self, base)
    }
}

/// F29-MAP B2 (DISPATCH-DEFAULT-BODY-1): the body of the trait default [`TableMem::tables_mut_map`], as ONE free function: the default calls it, and every shipped implementor forwards to it in a one-line method,
/// so the WCET dispatch row can name a derived body for each implementor and there is one body to cost. A memory with no map answers the empty one. `match`, not `?` (no core Try / FromResidual instance).
pub fn default_tables_mut_map<M: TableMem + ?Sized>(m: &mut M, base: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
    match m.tables_mut(base) {
        Some((w, sd)) => Some((w, sd, &[])),
        None => None,
    }
}

/// The body of the trait default [`TableMem::entry_map`]: no map (the identity). See [`default_tables_mut_map`].
pub fn default_entry_map() -> &'static [(u64, u64, u64)] {
    &[]
}

/// **The charged store**: every table page is a hardware frame plus ONE sidecar frame in memory the arch layer provides ([`TableMem`]), so nothing about a table's contents lives on the kernel heap. The
/// store keeps only the set of frame bases it was told are tables (a registry of numbers, not table state). The check and parity logic is [`GuardedView`] / [`GuardedRef`]: the very same method bodies as the
/// heap table's, so a table in memory and a table on the heap cannot drift.
#[derive(Clone, Debug, Default)]
pub struct ChargedTables<M: TableMem> {
    mem: M,
    /// BYROOT-1: the tree's root (the owner written in each link record) and the heads and counts of its three chains. The chains themselves live in the frames' own sidecars (`tablelink`): these are scalars.
    owner: u64,
    tab_head: u64,
    tab_n: usize,
    sup_head: u64,
    sup_n: usize,
    sd_head: u64,
    sd_n: usize,
    /// Link records found unrepairable (both copies bad), counted by `&self` readers too.
    link_bad: Cell<u64>,
    /// PLANT `plant_f28d_table_shadow_on_heap` (replaces the retired `plant_backend_charged_is_heap`): a copy of every table a `Box` of the global allocator holds -- table state back on the kernel heap by another route. `heap_pages` reports it,
    /// so the census that fails on heap-resident table state must convict it.
    #[cfg(feature = "plant_f28d_table_shadow_on_heap")]
    shadow: BTreeMap<u64, alloc::boxed::Box<[u64; 512]>>,
    /// The model-to-real address map the frames' entries are stored through (empty = identity; a VIEW over a shared window leaves it empty and reads the memory's own, `TableMem::entry_map`).
    /// A `ManuallyDrop` Vec: the store then has NO drop glue, so a kernel function that holds a view is not charged a `drop (a destructor may panic)` the census refuses (BYROOT-1 unit 3). The one cost: a store built
    /// with a NON-EMPTY map (`with_map`, host tests only) leaks that map when it is dropped; an empty map allocates nothing.
    map: core::mem::ManuallyDrop<Vec<(u64, u64, u64)>>,
    /// BYROOT-1 unit 2: the tree record as it was when the view attached (what `commit` compares against, so only a changed field is written), and whether that record could be trusted.
    snap: [u64; treerec::N_FIELDS],
    rec_trusted: bool,
    /// BYROOT-1 unit 2: how many frames this tree provided to the memory (its root table included): the tree's share of a window every tree shares. Persisted in the tree record.
    prov_n: usize,
}

impl<M: TableMem> ChargedTables<M> {
    /// A store over `mem` with no table yet.
    pub fn new(mem: M) -> Self {
        ChargedTables { mem, owner: 0, tab_head: 0, tab_n: 0, sup_head: 0, sup_n: 0, sd_head: 0, sd_n: 0, link_bad: Cell::new(0), #[cfg(feature = "plant_f28d_table_shadow_on_heap")] shadow: BTreeMap::new(), map: core::mem::ManuallyDrop::new(Vec::new()), snap: [0; treerec::N_FIELDS], rec_trusted: false, prov_n: 0 }
    }

    /// A store over `mem` whose frames hold HARDWARE-format entries: every entry is stored through `map` (model base, real base, bytes per region) and read back through its inverse, so the table frame is
    /// the table the CPU walks while the tree code keeps working in model addresses.
    pub fn with_map(mem: M, map: Vec<(u64, u64, u64)>) -> Self {
        ChargedTables { mem, owner: 0, tab_head: 0, tab_n: 0, sup_head: 0, sup_n: 0, sd_head: 0, sd_n: 0, link_bad: Cell::new(0), #[cfg(feature = "plant_f28d_table_shadow_on_heap")] shadow: BTreeMap::new(), map: core::mem::ManuallyDrop::new(map), snap: [0; treerec::N_FIELDS], rec_trusted: false, prov_n: 0 }
    }

    /// The model-to-real map entries are stored through: this store's own, or (a view over a shared window, which keeps none) the memory's.
    fn region_map(&self) -> &[(u64, u64, u64)] {
        if self.map.is_empty() {
            self.mem.entry_map()
        } else {
            &self.map
        }
    }

    /// The memory (a test reads or corrupts the frames behind the model's back through it).
    pub fn mem(&self) -> &M {
        &self.mem
    }

    /// The memory, for writing.
    pub fn mem_mut(&mut self) -> &mut M {
        &mut self.mem
    }

    /// The frame `f`'s link record, verified, answered from the good copy WITHOUT writing (a `&self` reader). `None`: the memory holds no sidecar for `f`, or both copies are bad (counted).
    fn link_of(&self, f: u64) -> Option<tablelink::Link> {
        let (_, sd) = self.mem.tables(f)?;
        match tablelink::peek(sd, f) {
            Ok(tablelink::LinkRead::Clean(l)) | Ok(tablelink::LinkRead::Healed(l)) => Some(l),
            Err(_) => {
                self.link_bad.set(self.link_bad.get().saturating_add(1));
                None
            }
        }
    }

    /// The frame `f`'s link record, verified and HEALED (a bad copy is rewritten from the good one). `None` as [`ChargedTables::link_of`].
    fn link_heal(&mut self, f: u64) -> Option<tablelink::Link> {
        let (_, sd) = self.mem.tables_mut(f)?;
        match tablelink::read(sd, f) {
            Ok(tablelink::LinkRead::Clean(l)) | Ok(tablelink::LinkRead::Healed(l)) => Some(l),
            Err(_) => {
                self.link_bad.set(self.link_bad.get().saturating_add(1));
                None
            }
        }
    }

    fn link_put(&mut self, f: u64, l: tablelink::Link) -> bool {
        match self.mem.tables_mut(f) {
            Some((_, sd)) => tablelink::write(sd, f, l),
            None => false,
        }
    }

    /// The marker of a frame this store owns, carrying the flags `flags`.
    fn marker(&self, flags: u64) -> u64 {
        (flags & tablelink::FLAG_MASK) | (self.owner & tablelink::OWNER_MASK)
    }

    /// A frame's flags as THIS store sees them: its record's flags when the owner is this tree's, none otherwise (a stale record of another tree is not ours).
    fn mine(&self, l: &tablelink::Link) -> u64 {
        // PLANT `plant_tree_owner_unchecked`: any tree's record counts as this tree's: on a window every tree shares, a tree can read and write another tree's table frames
        #[cfg(feature = "plant_tree_owner_unchecked")]
        return l.marker & tablelink::FLAG_MASK;
        #[cfg(not(feature = "plant_tree_owner_unchecked"))]
        if l.owner() == self.owner & tablelink::OWNER_MASK {
            l.marker & tablelink::FLAG_MASK
        } else {
            0
        }
    }

    /// After popping one of `n` frames, the link `next` must agree with the count: no link when it was the last, a member of the chain otherwise.
    fn head_agrees(&self, next: u64, n: usize, flag: u64) -> bool {
        if n <= 1 {
            return next == 0;
        }
        next != 0 && self.link_of(next).is_some_and(|l| self.member(&l, flag))
    }

    /// Count one chain fault (the tree is poisoned: [`TableStore::link_faults`]).
    fn chain_fault(&self) {
        self.link_bad.set(self.link_bad.get().saturating_add(1));
    }

    /// Whether the record `l`, ARRIVED AT by a link, is a member of this tree's chain of kind `flag` (a blank record, another tree's, or one without the flag is not: a walk that arrives there is a FAULT).
    fn member(&self, l: &tablelink::Link, flag: u64) -> bool {
        // PLANT `plant_blank_arrival_ok`: a blank record is read as "never linked" and ends the walk quietly (the chain silently truncates)
        #[cfg(feature = "plant_blank_arrival_ok")]
        if l.marker == 0 {
            return true;
        }
        self.mine(l) & flag != 0
    }

    /// How many frames of `fs` carry a recorded sidecar (a link record with `side != 0`); with `skip_table`, a frame that is also on the table chain is not counted again. A counted loop over the list, not
    /// `.iter().filter(closure).count()` (a closure-taking adaptor cannot be costed by the WCET table: F29-MAP B2). The lists come from `walk`, whose length is the store's own chain count.
    fn count_paired(&self, fs: &[u64], skip_table: bool) -> usize {
        let mut n = 0usize;
        for f in fs {
            if let Some(l) = self.link_of(*f) {
                if l.side != 0 && !(skip_table && l.has(tablelink::F_TABLE)) {
                    n = n.saturating_add(1);
                }
            }
        }
        n
    }

    /// Walk a chain from `head`, newest first, `n` frames long by the store's own count. EVERY frame arrived at must be a member of the chain (flag `flag`, this tree's owner); a blank or foreign record, a chain
    /// that ends before `n` frames, or one that goes on past them is a FAULT (counted, and the walk stops): never a silent truncation. `flag` picks the link: the table link for [`tablelink::F_TABLE`], else the supply/supplied link.
    fn walk(&self, head: u64, n: usize, flag: u64) -> Vec<u64> {
        let mut it = Chain { store: self, at: head, left: n, flag };
        let v: Vec<u64> = it.by_ref().collect();
        // the length check: the chain must end exactly where the count says (PLANT `plant_blank_arrival_ok` skips it too: the silent truncation)
        #[cfg(not(feature = "plant_blank_arrival_ok"))]
        if v.len() != n || it.at != 0 {
            self.chain_fault();
        }
        v
    }

    /// [`ChargedTables::walk`] into `out`, newest first, appended. `false` (the entries already stored stay: the caller truncates) when `out` fills. The same fault check as `walk`.
    fn walk_into(&self, head: u64, n: usize, flag: u64, out: &mut FrameSink<'_>) -> bool {
        let mut it = Chain { store: self, at: head, left: n, flag };
        let mut seen = 0usize;
        for _ in 0..CHAIN_MAX_STEPS {
            let Some(f) = it.step() else { break };
            if !out.push(f) {
                return false;
            }
            seen = seen.saturating_add(1);
        }
        #[cfg(not(feature = "plant_blank_arrival_ok"))]
        if seen != n || it.at != 0 {
            self.chain_fault();
        }
        true
    }

    /// The same chain OLDEST first (what `walk` then `reverse` gives), appended to `out`: `n` places are taken first and filled from the end, so nothing is moved. A chain that ends early (a fault, counted)
    /// leaves the shorter list, as `walk` did. `false` when fewer than `n` places are free (nothing taken).
    fn walk_rev_into(&self, head: u64, n: usize, flag: u64, out: &mut FrameSink<'_>) -> bool {
        let Some(base) = out.reserve(n) else { return false };
        let mut it = Chain { store: self, at: head, left: n, flag };
        let mut seen = 0usize;
        for _ in 0..CHAIN_MAX_STEPS {
            let Some(f) = it.step() else { break };
            out.set(base.saturating_add(n).saturating_sub(1).saturating_sub(seen), f);
            seen = seen.saturating_add(1);
        }
        #[cfg(not(feature = "plant_blank_arrival_ok"))]
        if seen != n || it.at != 0 {
            self.chain_fault();
        }
        if seen < n {
            // the walk stopped early: the `seen` entries sit at the top of the places taken; move them down and give the rest back
            let hole = n.saturating_sub(seen);
            for i in 0..seen {
                let v = out.get(base.saturating_add(hole).saturating_add(i));
                out.set(base.saturating_add(i), v);
            }
            out.truncate(base.saturating_add(seen));
        }
        true
    }

    /// The whole `release_links` list (supplied frames oldest first, the waiting ones bottom first, then the pair frames), appended to `out`, WITHOUT unlinking anything: `Some(pairs)` or `None` when `out` fills
    /// (the entries stored so far stay: the caller truncates).
    fn links_into(&self, out: &mut FrameSink<'_>) -> Option<usize> {
        let first = out.len();
        if !self.walk_rev_into(self.sd_head, self.sd_n, tablelink::F_SUPPLIED, out) {
            return None;
        }
        if !self.walk_rev_into(self.sup_head, self.sup_n, tablelink::F_SUPPLY, out) {
            return None;
        }
        let listed_end = out.len();
        // the pair frames the creator allocated, read BEFORE any record is blanked: the sidecar recorded on every frame of any chain, each frame once (a table that came from the supply is on two chains)
        let mut it = Chain { store: self, at: self.tab_head, left: self.tab_n, flag: tablelink::F_TABLE };
        let mut seen = 0usize;
        for _ in 0..CHAIN_MAX_STEPS {
            let Some(f) = it.step() else { break };
            seen = seen.saturating_add(1);
            if let Some(l) = self.link_of(f) {
                if l.side != 0 {
                    if !out.push(l.side) {
                        return None;
                    }
                    if f == self.owner & tablelink::OWNER_MASK && !out.push(f) {
                        return None;
                    }
                }
            }
        }
        // PLANT `plant_chain_past_bound_silent`: the end-of-walk check of the pair loop is skipped (a walk stopped at CHAIN_MAX_STEPS is not counted as a fault)
        #[cfg(not(any(feature = "plant_blank_arrival_ok", feature = "plant_chain_past_bound_silent")))]
        if seen != self.tab_n || it.at != 0 {
            self.chain_fault();
        }
        for i in first..listed_end {
            let f = out.get(i);
            if let Some(l) = self.link_of(f) {
                if l.side != 0 && !l.has(tablelink::F_TABLE) && !out.push(l.side) {
                    return None;
                }
            }
        }
        Some(out.len().saturating_sub(listed_end))
    }
}

/// One chain, one link per step (the iterator behind [`ChargedTables::walk`]): `at` is the next frame (0 = the end), `left` how many the store's count still allows. Every frame arrived at must verify and be a member of
/// the chain; one that does not is a fault and ends the walk.
struct Chain<'a, M: TableMem> {
    store: &'a ChargedTables<M>,
    at: u64,
    left: usize,
    flag: u64,
}

impl<M: TableMem> Iterator for Chain<'_, M> {
    type Item = u64;
    fn next(&mut self) -> Option<u64> {
        self.step()
    }
}

impl<M: TableMem> Chain<'_, M> {
    /// One link of the walk (what `next` does): the loops of `walk_into`, `walk_rev_into` and `links_into` call this inside a COUNTED loop of CHAIN_MAX_STEPS, not through `for f in it.by_ref()` (an `Iterator` adaptor the WCET table cannot cost).
    fn step(&mut self) -> Option<u64> {
        if self.at == 0 || self.left == 0 {
            return None;
        }
        let f = self.at;
        let l = self.store.link_of(f)?;
        if !self.store.member(&l, self.flag) {
            self.store.chain_fault();
            return None;
        }
        self.at = if self.flag == tablelink::F_TABLE { l.next_t } else { l.next_s };
        self.left = self.left.saturating_sub(1);
        Some(f)
    }
}

impl<M: TableMem + Default> TableStore for ChargedTables<M> {
    fn get(&self, base: u64) -> Option<TableRef<'_>> {
        if !self.contains(base) {
            return None;
        }
        let (w, sd) = self.mem.tables(base)?;
        match GuardedRef::open(w, sd, PT_DOMAIN, base) {
            Ok(r) => Some(TableRef::Mem(r, self.region_map())),
            Err(_) => None,
        }
    }
    fn get_mut(&mut self, base: u64) -> Option<TableMut<'_>> {
        if !self.contains(base) {
            return None;
        }
        if !self.map.is_empty() {
            let (w, sd) = self.mem.tables_mut(base)?;
            return match GuardedView::open(w, sd, PT_DOMAIN, base) {
                Ok(v) => Some(TableMut::Mem(v, &self.map)),
                Err(_) => None,
            };
        }
        // a view over a shared window keeps no map of its own: the memory hands out its frame and its map together (two disjoint borrows)
        let (w, sd, map) = self.mem.tables_mut_map(base)?;
        match GuardedView::open(w, sd, PT_DOMAIN, base) {
            Ok(v) => Some(TableMut::Mem(v, map)),
            Err(_) => None,
        }
    }
    fn insert_new(&mut self, base: u64) -> bool {
        // PLANT (never shipped): chains a table whose frame the memory never provided, so the table count is no longer bounded by the arena's frames (tests/f29_scrub_loop_rows.rs must go RED)
        #[cfg(feature = "plant_table_insert_without_frame")]
        if self.mem.tables_mut(base).is_none() {
            self.tab_n = self.tab_n.saturating_add(1);
            return true;
        }
        let Some((w, sd)) = self.mem.tables_mut(base) else { return false };
        match GuardedView::<PTE_COVERED>::format(w, sd, PT_DOMAIN, base) {
            Ok(_) => {
                // the table joins the tree's TABLE chain through its own sidecar (a frame already on it, by this tree, is not chained twice)
                let l = self.link_heal(base).unwrap_or_default();
                let flags = self.mine(&l);
                if flags & tablelink::F_TABLE == 0 {
                    let nl = tablelink::Link { marker: self.marker(flags | tablelink::F_TABLE), next_t: self.tab_head, next_s: if flags != 0 { l.next_s } else { 0 }, side: l.side };
                    if !self.link_put(base, nl) {
                        return false;
                    }
                    self.tab_head = base;
                    self.tab_n = self.tab_n.saturating_add(1);
                }
                #[cfg(feature = "plant_f28d_table_shadow_on_heap")]
                self.shadow.insert(base, alloc::boxed::Box::new([0u64; 512]));
                true
            }
            Err(_) => false,
        }
    }
    fn contains(&self, base: u64) -> bool {
        self.link_of(base).is_some_and(|l| self.mine(&l) & tablelink::F_TABLE != 0)
    }
    fn len(&self) -> usize {
        self.tab_n
    }
    fn bases(&self) -> Vec<u64> {
        let mut v = self.walk(self.tab_head, self.tab_n, tablelink::F_TABLE);
        v.sort_unstable();
        v
    }
    fn bases_into(&self, out: &mut FrameSink<'_>) -> bool {
        let start = out.len();
        if !self.walk_into(self.tab_head, self.tab_n, tablelink::F_TABLE, out) {
            out.truncate(start);
            return false;
        }
        out.sort_dedup_from(start);
        true
    }
    fn first_table(&self) -> Option<u64> {
        (self.tab_head != 0).then_some(self.tab_head)
    }
    fn refuses(&self, base: u64) -> bool {
        self.mem.tables(base).is_none()
    }
    fn next_table(&self, base: u64) -> Option<u64> {
        let next = self.link_of(base)?.next_t;
        if next == 0 {
            return None;
        }
        // arriving at a blank or foreign record is a fault, not an end
        match self.link_of(next) {
            Some(l) if self.member(&l, tablelink::F_TABLE) => Some(next),
            _ => {
                self.chain_fault();
                None
            }
        }
    }
    fn set_owner(&mut self, root: u64) {
        if self.owner == 0 {
            self.owner = root & tablelink::OWNER_MASK;
        }
    }
    fn link_faults(&self) -> u64 {
        self.link_bad.get()
    }
    fn sup_push(&mut self, f: u64) -> bool {
        let Some(l) = self.link_heal(f) else { return false };
        let flags = self.mine(&l);
        if flags & tablelink::F_SUPPLY != 0 {
            return false;
        }
        let nl = tablelink::Link { marker: self.marker(flags | tablelink::F_SUPPLY), next_t: if flags != 0 { l.next_t } else { 0 }, next_s: self.sup_head, side: l.side };
        if !self.link_put(f, nl) {
            return false;
        }
        self.sup_head = f;
        self.sup_n = self.sup_n.saturating_add(1);
        true
    }
    fn sup_pop(&mut self) -> Option<u64> {
        let f = self.sup_head;
        if f == 0 {
            return None;
        }
        let l = self.link_heal(f)?;
        if !self.member(&l, tablelink::F_SUPPLY) || !self.head_agrees(l.next_s, self.sup_n, tablelink::F_SUPPLY) {
            self.chain_fault();
            return None;
        }
        let nl = tablelink::Link { marker: l.marker & !tablelink::F_SUPPLY, next_t: l.next_t, next_s: 0, side: l.side };
        if !self.link_put(f, nl) {
            return None;
        }
        self.sup_head = l.next_s;
        self.sup_n = self.sup_n.saturating_sub(1);
        Some(f)
    }
    fn sup_len(&self) -> usize {
        self.sup_n
    }
    fn sup_contains(&self, f: u64) -> bool {
        self.link_of(f).is_some_and(|l| self.mine(&l) & tablelink::F_SUPPLY != 0)
    }
    fn sd_push(&mut self, f: u64) -> bool {
        let Some(l) = self.link_heal(f) else { return false };
        let flags = self.mine(&l);
        if flags & tablelink::F_SUPPLIED != 0 {
            return false;
        }
        let nl = tablelink::Link { marker: self.marker(flags | tablelink::F_SUPPLIED), next_t: if flags != 0 { l.next_t } else { 0 }, next_s: self.sd_head, side: l.side };
        if !self.link_put(f, nl) {
            return false;
        }
        self.sd_head = f;
        self.sd_n = self.sd_n.saturating_add(1);
        true
    }
    fn sd_pop(&mut self) -> Option<u64> {
        let f = self.sd_head;
        if f == 0 {
            return None;
        }
        let l = self.link_heal(f)?;
        if !self.member(&l, tablelink::F_SUPPLIED) || !self.head_agrees(l.next_s, self.sd_n, tablelink::F_SUPPLIED) {
            self.chain_fault();
            return None;
        }
        let nl = tablelink::Link { marker: l.marker & !tablelink::F_SUPPLIED, next_t: l.next_t, next_s: 0, side: l.side };
        if !self.link_put(f, nl) {
            return None;
        }
        self.sd_head = l.next_s;
        self.sd_n = self.sd_n.saturating_sub(1);
        Some(f)
    }
    fn sd_len(&self) -> usize {
        self.sd_n
    }
    fn sd_contains(&self, f: u64) -> bool {
        self.link_of(f).is_some_and(|l| self.mine(&l) & tablelink::F_SUPPLIED != 0)
    }
    fn sd_frames(&self) -> Vec<u64> {
        let mut v = self.walk(self.sd_head, self.sd_n, tablelink::F_SUPPLIED);
        v.reverse();
        v
    }
    fn verify_chains(&self) -> bool {
        let before = self.link_bad.get();
        let _ = self.walk(self.tab_head, self.tab_n, tablelink::F_TABLE);
        let _ = self.walk(self.sd_head, self.sd_n, tablelink::F_SUPPLIED);
        let _ = self.walk(self.sup_head, self.sup_n, tablelink::F_SUPPLY);
        self.link_bad.get() == before
    }
    fn pair_count(&self) -> usize {
        let tabs = self.walk(self.tab_head, self.tab_n, tablelink::F_TABLE);
        let mut n = self.count_paired(&tabs, false);
        let mut others = self.walk(self.sd_head, self.sd_n, tablelink::F_SUPPLIED);
        others.extend(self.walk(self.sup_head, self.sup_n, tablelink::F_SUPPLY));
        n = n.saturating_add(self.count_paired(&others, true));
        n
    }
    fn release_links(&mut self) -> (Vec<u64>, usize) {
        let mut out = self.sd_frames();
        let mut waiting = self.walk(self.sup_head, self.sup_n, tablelink::F_SUPPLY);
        waiting.reverse();
        let tabs = self.walk(self.tab_head, self.tab_n, tablelink::F_TABLE);
        out.extend(waiting);
        // the pair frames the creator allocated, read BEFORE the records are blanked: the sidecar recorded on every frame of any chain, each frame once (a table that came from the supply is on two chains)
        let mut pairs = Vec::new();
        for f in tabs.iter() {
            if let Some(l) = self.link_of(*f) {
                if l.side != 0 {
                    pairs.push(l.side);
                    if *f == self.owner & tablelink::OWNER_MASK {
                        pairs.push(*f);
                    }
                }
            }
        }
        for f in out.iter() {
            if let Some(l) = self.link_of(*f) {
                if l.side != 0 && !l.has(tablelink::F_TABLE) {
                    pairs.push(l.side);
                }
            }
        }
        // every frame that was on any chain goes back to the blank record (no stale membership survives into the next owner of the frame)
        for f in out.iter().chain(tabs.iter()) {
            let _ = self.link_put(*f, tablelink::Link::default());
        }
        self.tab_head = 0;
        self.tab_n = 0;
        self.sup_head = 0;
        self.sup_n = 0;
        self.sd_head = 0;
        self.sd_n = 0;
        let n = pairs.len();
        out.extend(pairs);
        (out, n)
    }
    fn release_links_into(&mut self, out: &mut FrameSink<'_>) -> Option<usize> {
        let start = out.len();
        // the list is read first (nothing unlinked yet): a full sink refuses here and `out` is as it was
        let Some(pairs) = self.links_into(out) else {
            out.truncate(start);
            return None;
        };
        let listed_end = out.len().saturating_sub(pairs);
        // every frame that was on any chain goes back to the blank record (no stale membership survives into the next owner of the frame): the table chain first (it is followed link by link, so it is
        // blanked before the frames that share its records), then the supplied and waiting frames
        let mut at = self.tab_head;
        for _ in 0..self.tab_n.min(CHAIN_MAX_STEPS) {
            let Some(l) = self.link_of(at) else { break };
            if !self.member(&l, tablelink::F_TABLE) {
                break;
            }
            let next = l.next_t;
            let _ = self.link_put(at, tablelink::Link::default());
            at = next;
        }
        for i in start..listed_end {
            let f = out.get(i);
            let _ = self.link_put(f, tablelink::Link::default());
        }
        self.tab_head = 0;
        self.tab_n = 0;
        self.sup_head = 0;
        self.sup_n = 0;
        self.sd_head = 0;
        self.sd_n = 0;
        Some(pairs)
    }
    fn heap_pages(&self) -> usize {
        #[cfg(feature = "plant_f28d_table_shadow_on_heap")]
        return self.shadow.len();
        #[cfg(not(feature = "plant_f28d_table_shadow_on_heap"))]
        0
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        if !self.mem.provide(table, sidecar) {
            return false;
        }
        self.prov_n = self.prov_n.saturating_add(1);
        // the sidecar frame is recorded in the table frame's own link record (what a legacy tree's teardown hands back)
        let l = self.link_heal(table).unwrap_or_default();
        let _ = self.link_put(table, tablelink::Link { side: sidecar, ..l });
        true
    }
    fn can_provide(&self, table: u64, sidecar: u64) -> bool {
        self.mem.can_provide(table, sidecar)
    }
    fn window_frames(&self) -> usize {
        self.prov_n
    }
}

/// Record the sidecar frame `sidecar` in the link record of the table frame `table` held by `mem` (for a window handle provided BEFORE its tree exists: the kernel's staged root pair). `false`: the memory holds no
/// table frame there, or its record cannot be trusted.
pub fn record_table_side<M: TableMem + ?Sized>(mem: &mut M, table: u64, sidecar: u64) -> bool {
    let Some((_, sd)) = mem.tables_mut(table) else { return false };
    let l = match tablelink::peek(sd, table) {
        Ok(tablelink::LinkRead::Clean(l)) | Ok(tablelink::LinkRead::Healed(l)) => l,
        Err(_) => return false,
    };
    tablelink::write(sd, table, tablelink::Link { side: sidecar, ..l })
}

/// **The store type a kernel keeps all its trees in** (F7 step 3b-3a; F28d unit A retired the heap variant): every tree's tables live in charged memory ([`ChargedTables`]) -- the arch layer's table window, or the
/// host emulation of it. There is NO heap-resident table state in a kernel's trees: a tree is born from a window handle that already holds its root table frame. Every method delegates by `match` (enum dispatch,
/// no closure), so `AddressSpace<TableBackend<M>>` is the single concrete type. The standalone `synthyrion_vmm_host::AddressSpace` (charged tables over the host memory `HostMem`, in the crate `synthyrion_vmm_host` the kernel never depends on) is a different type; the heap store is gone (F28d unit B).
#[derive(Clone, Debug)]
pub enum TableBackend<M: TableMem> {
    Charged(ChargedTables<M>),
}

impl<M: TableMem + Default> Default for TableBackend<M> {
    /// An INERT backend: a window handle that holds no frame, so it has no table and every read of it is refused. Used only for a placeholder; a real tree is born with `new_charged` over a handle that holds its root.
    fn default() -> Self {
        TableBackend::Charged(ChargedTables::new(M::default()))
    }
}

impl<M: TableMem> TableBackend<M> {
    /// A backend whose tables live in `mem` (no table yet).
    pub fn charged(mem: M) -> Self {
        TableBackend::Charged(ChargedTables::new(mem))
    }

    /// A backend whose tables live in `mem` as HARDWARE-format entries stored through `map` (see [`ChargedTables::with_map`]).
    pub fn charged_mapped(mem: M, map: Vec<(u64, u64, u64)>) -> Self {
        TableBackend::Charged(ChargedTables::with_map(mem, map))
    }

    /// Whether the tables live in charged memory (and not on the heap).
    pub fn is_charged(&self) -> bool {
        matches!(self, TableBackend::Charged(_))
    }

    /// The memory behind a charged backend (`None` for a heap one).
    pub fn mem(&self) -> Option<&M> {
        match self {
            TableBackend::Charged(c) => Some(c.mem()),
        }
    }
}

impl<M: TableMem + Default> TableStore for TableBackend<M> {
    fn get(&self, base: u64) -> Option<TableRef<'_>> {
        match self {
            TableBackend::Charged(c) => c.get(base),
        }
    }
    fn get_mut(&mut self, base: u64) -> Option<TableMut<'_>> {
        match self {
            TableBackend::Charged(c) => c.get_mut(base),
        }
    }
    fn insert_new(&mut self, base: u64) -> bool {
        match self {
            TableBackend::Charged(c) => c.insert_new(base),
        }
    }
    fn contains(&self, base: u64) -> bool {
        match self {
            TableBackend::Charged(c) => c.contains(base),
        }
    }
    fn len(&self) -> usize {
        match self {
            TableBackend::Charged(c) => c.len(),
        }
    }
    fn bases(&self) -> Vec<u64> {
        match self {
            TableBackend::Charged(c) => c.bases(),
        }
    }
    fn bases_into(&self, out: &mut FrameSink<'_>) -> bool {
        match self {
            TableBackend::Charged(c) => c.bases_into(out),
        }
    }
    fn first_table(&self) -> Option<u64> {
        match self {
            TableBackend::Charged(c) => c.first_table(),
        }
    }
    fn refuses(&self, base: u64) -> bool {
        match self {
            TableBackend::Charged(c) => c.refuses(base),
        }
    }
    fn next_table(&self, base: u64) -> Option<u64> {
        match self {
            TableBackend::Charged(c) => c.next_table(base),
        }
    }
    fn set_owner(&mut self, root: u64) {
        match self {
            TableBackend::Charged(c) => c.set_owner(root),
        }
    }
    fn link_faults(&self) -> u64 {
        match self {
            TableBackend::Charged(c) => c.link_faults(),
        }
    }
    fn sup_push(&mut self, f: u64) -> bool {
        match self {
            TableBackend::Charged(c) => c.sup_push(f),
        }
    }
    fn sup_pop(&mut self) -> Option<u64> {
        match self {
            TableBackend::Charged(c) => c.sup_pop(),
        }
    }
    fn sup_len(&self) -> usize {
        match self {
            TableBackend::Charged(c) => c.sup_len(),
        }
    }
    fn sup_contains(&self, f: u64) -> bool {
        match self {
            TableBackend::Charged(c) => c.sup_contains(f),
        }
    }
    fn sd_push(&mut self, f: u64) -> bool {
        match self {
            TableBackend::Charged(c) => c.sd_push(f),
        }
    }
    fn sd_pop(&mut self) -> Option<u64> {
        match self {
            TableBackend::Charged(c) => c.sd_pop(),
        }
    }
    fn sd_len(&self) -> usize {
        match self {
            TableBackend::Charged(c) => c.sd_len(),
        }
    }
    fn sd_contains(&self, f: u64) -> bool {
        match self {
            TableBackend::Charged(c) => c.sd_contains(f),
        }
    }
    fn sd_frames(&self) -> Vec<u64> {
        match self {
            TableBackend::Charged(c) => c.sd_frames(),
        }
    }
    fn verify_chains(&self) -> bool {
        match self {
            TableBackend::Charged(c) => c.verify_chains(),
        }
    }
    fn pair_count(&self) -> usize {
        match self {
            TableBackend::Charged(c) => c.pair_count(),
        }
    }
    fn release_links(&mut self) -> (Vec<u64>, usize) {
        match self {
            TableBackend::Charged(c) => c.release_links(),
        }
    }
    fn release_links_into(&mut self, out: &mut FrameSink<'_>) -> Option<usize> {
        match self {
            TableBackend::Charged(c) => c.release_links_into(out),
        }
    }
    fn heap_pages(&self) -> usize {
        match self {
            TableBackend::Charged(c) => c.heap_pages(),
        }
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        match self {
            TableBackend::Charged(c) => c.provide(table, sidecar),
        }
    }
    fn can_provide(&self, table: u64, sidecar: u64) -> bool {
        match self {
            TableBackend::Charged(c) => c.can_provide(table, sidecar),
        }
    }
    fn window_frames(&self) -> usize {
        match self {
            TableBackend::Charged(c) => c.window_frames(),
        }
    }
}

/// F7 step 3a (MAPFRAME-NO-CAPS-1): what one address range of a space holds, answered by [`AddressSpace::range_occupancy`] in AT MOST 4 table levels plus one scan of AT MOST 512 entries of ONE child
/// table (never a walk of every mapping): the cost does not depend on how many mappings the space has, and there is no cap on that number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Occupancy {
    /// Nothing is mapped anywhere in the range (an absent entry on the way, or a child table with no present entry).
    Free,
    /// The range lies inside ONE leaf: its base virtual address, base physical address, size and leaf flags (the leaf may be larger than the range).
    Leaf { va: u64, pa: u64, size: bigpage::PageSize, flags: u64 },
    /// The range is a whole table entry that points at a child table holding this many (at least one) present entries.
    Children(usize),
    /// A table on the way is missing or an entry failed its check word: the answer cannot be trusted, so a caller REFUSES (it is never read as `Free`).
    Unreadable,
    /// The range itself is not a valid question: `vaddr` is not canonical or not a multiple of `size`. The query REFUSES it itself (it does not rely on the caller having checked).
    Invalid,
}

/// Where the walk for a range ended (private): the entry at the level of the requested size.
enum Target {
    Absent,
    Unreadable,
    Invalid,
    Leaf(Occupancy),
    Table(u64),
}

/// A per-process virtual **address space**: a distinct 4-level page-table tree rooted at a unique PML4 frame.
///
/// This is what makes processes *isolated* — each has its own `root` (the value loaded into CR3 on switch),
/// so the SAME virtual address translates independently in each, and one process can neither read nor address
/// another's memory. This is the software model of the hardware walk: it uses this crate's index + PTE
/// arithmetic ([`indices`], [`make_pte`], [`pte_addr`], [`pte_present`]) over an in-memory table tree, and
/// allocates intermediate tables on demand. The real `mov cr3` and the writes into physical table frames are
/// the `synthyrion_hal` step; here the LOGIC — distinct roots, faithful walk, isolation, W^X — is exhaustively
/// testable with `#![forbid(unsafe_code)]`.
#[derive(Clone, Debug)]
pub struct AddressSpace<S: TableStore> {
    root: u64,                             // CR3 value — the PML4 frame base, unique per process
    tables: S, // table-frame base -> its 512 PTEs, each with its check word, plus one parity word. BOXED: a `PageTable` is about 8 KB, and a BTreeMap insert or node split holds several of its VALUES on the stack (measured: +14.6 KB on the boot path under `efi_main` when the table grew from 4 KB to 8 KB); a Box keeps the node values at pointer size
    next_frame: u64,                  // bump source for intermediate table frames
    /// LLC-2: `Some` = SUPPLIED mode: intermediate tables are taken ONLY from this list (frames the kernel drew from the owning domain's cache colours), never from the bump source; an empty list refuses the map.
    /// `None` (the default) = the bump source, exactly as before.
    // (the SUPPLY and SUPPLIED lists live in the store's chains, BYROOT-1: only the flag below stays here)
    /// LLC-2: SUPPLIED mode is on (a plain flag, so switching it never drops a value: the census reads a drop as a panic edge).
    supply_on: bool,
    /// SELF-HEAL: a read found a bad entry; `heal` (or a scrub) should run. Set from `&self` readers, so a Cell.
    suspect: Cell<bool>,
    read_faults: Cell<u64>,
    /// How many table entries the readers have read (a counter for the cost tests: the occupancy query must cost the same however many mappings the space holds).
    reads: Cell<u64>,
    repaired: u64,
    contained: u64,
    /// SELF-HEAL: a table could not be repaired. Every later `map` is refused; the kernel must kill the owner.
    poisoned: bool,
    /// U-C (HEAP-UC): the kernel's two words for this mapper's mapping-record frames (the frame being filled, the free-record list head). Opaque here: the space only carries them.
    rec: [u64; 2],
}

impl<S: TableStore> AddressSpace<S> {
    /// A fresh, empty address space rooted at PML4 frame `root` whose tables live in `tables` (the root table is made in it). `Err(tables)` when the store cannot make the root table (a memory-backed
    /// store whose memory does not hold the root frame).
    pub fn new_in(root: u64, mut tables: S) -> Result<Self, S> {
        let base = root & PHYS_MASK;
        tables.set_owner(base);
        if !tables.insert_new(base) {
            return Err(tables);
        }
        Ok(Self::with_root_table(base, tables))
    }

    /// [`AddressSpace::new_in`] that cannot fail (what the retired `AddressSpace::<HostTables>::new` did): the root table is made in `tables` when the store can make it. A store that cannot (a memory-backed
    /// store whose memory does not hold the root frame) leaves the space with no root table: every read of it is refused and counted. For a store that makes every frame it is asked for (the host memories) this is
    /// the same as `new_in`.
    pub fn new_lenient(root: u64, mut tables: S) -> Self {
        let base = root & PHYS_MASK;
        tables.set_owner(base);
        let _ = tables.insert_new(base);
        Self::with_root_table(base, tables)
    }

    /// The space whose root table `base` is already made in `tables`.
    fn with_root_table(base: u64, tables: S) -> Self {
        AddressSpace {
            root: base,
            tables,
            next_frame: base.wrapping_add(PAGE_SIZE),
            supply_on: false,
            suspect: Cell::new(false),
            read_faults: Cell::new(0),
            reads: Cell::new(0),
            repaired: 0,
            contained: 0,
            poisoned: false,
            rec: [0, 0],
        }
    }
}

impl<M: TableMem + Default> AddressSpace<TableBackend<M>> {
    /// A fresh, empty address space whose tables live in `mem`, which ALREADY holds the root table frame (provided by the caller); infallible, so a caller that owns a staged window has nothing to drop on a refusal.
    /// A root frame the memory does not hold leaves the space with no root table (every read of it is refused and counted).
    pub fn new_charged(root: u64, mem: M) -> Self {
        let base = root & PHYS_MASK;
        let mut tables = TableBackend::charged(mem);
        tables.set_owner(base);
        let _ = tables.insert_new(base);
        Self::with_root_table(base, tables)
    }

    /// `new_charged` whose frames hold HARDWARE-format entries stored through `map` (model base, real base, bytes per region; empty = identity).
    pub fn new_charged_mapped(root: u64, mem: M, map: Vec<(u64, u64, u64)>) -> Self {
        let base = root & PHYS_MASK;
        let mut tables = TableBackend::charged_mapped(mem, map);
        tables.set_owner(base);
        let _ = tables.insert_new(base);
        Self::with_root_table(base, tables)
    }
}

impl<S: TableStore> AddressSpace<S> {

    /// CHECK ON READ. Entry `idx` of table `table`; `None` when the table is not there OR the entry fails its check word (it then reads as ABSENT, so
    /// a translation through it is refused, never made from a value that cannot be trusted) and the space is marked suspect.
    fn rd(&self, table: u64, idx: usize) -> Option<u64> {
        self.reads.set(self.reads.get().wrapping_add(1));
        #[cfg(feature = "plant_pt_read_unchecked")]
        return self.tables.get(table)?.raw(idx);
        #[cfg(not(feature = "plant_pt_read_unchecked"))]
        let Some(t) = self.tables.get(table) else {
            // a table the store HOLDS but whose memory refused (a charged store whose window cannot give the frame) is a counted fault, the same one a bad check word is; a table that is simply not there is not
            if !cfg!(feature = "plant_window_refusal_silent") {
                self.note_fault();
            }
            return None;
        };
        #[cfg(not(feature = "plant_pt_read_unchecked"))]
        match t.get(idx) {
            Ok(v) => Some(v),
            Err(_) => {
                self.suspect.set(true);
                self.read_faults.set(self.read_faults.get().saturating_add(1));
                None
            }
        }
    }

    fn note_fault(&self) {
        self.suspect.set(true);
        self.read_faults.set(self.read_faults.get().saturating_add(1));
    }

    /// Check on read for a `&mut` caller: a repairable entry is repaired and read. `Ok(0)` for a table that is not there (as before); `Err(())` for an
    /// entry that cannot be trusted, which POISONS the space.
    fn rd_heal(&mut self, table: u64, idx: usize) -> Result<u64, ()> {
        let Some(mut t) = self.tables.get_mut(table) else {
            if self.tables.contains(table) || self.tables.refuses(table) {
                self.note_fault();
                self.poison();
                return Err(());
            }
            return Ok(0);
        };
        match t.heal_word(idx) {
            Ok(Heal::Clean) => {}
            Ok(_) => self.repaired = self.repaired.saturating_add(1),
            Err(_) => {
                self.poison();
                return Err(());
            }
        }
        // the word verified (or was just rebuilt and re-summed), so the raw read is the checked value
        t.raw(idx).ok_or(())
    }

    /// Write entry `idx` (the entry and the parity are verified first, so a flip is never folded into the parity). `false`: the write was dropped, either
    /// because the table is not there (as before) or because it cannot be trusted (which POISONS the space).
    fn wr(&mut self, table: u64, idx: usize, v: u64) -> bool {
        let Some(mut t) = self.tables.get_mut(table) else {
            if self.tables.contains(table) || self.tables.refuses(table) {
                self.note_fault();
                self.poison();
            }
            return false;
        };
        match t.set_counted(idx, v) {
            Ok(n) => {
                self.repaired = self.repaired.saturating_add(n as u64);
                true
            }
            Err(_) => {
                self.poison();
                false
            }
        }
    }

    /// `wr` for an entry the caller verified (`rd_heal`) just before, with no write to that table in between: one check less. The entry is NOT checked again.
    fn wr_prechecked(&mut self, table: u64, idx: usize, v: u64) -> bool {
        let Some(mut t) = self.tables.get_mut(table) else {
            if self.tables.contains(table) || self.tables.refuses(table) {
                self.note_fault();
                self.poison();
            }
            return false;
        };
        match t.set_prechecked(idx, v) {
            Ok(()) => true,
            Err(_) => {
                self.poison();
                false
            }
        }
    }

    fn poison(&mut self) {
        if !self.poisoned {
            self.contained = self.contained.saturating_add(1);
        }
        self.poisoned = true;
    }

    /// U-C: the kernel's two record-frame words of this space (see `rec`).
    pub fn rec_words(&self) -> [u64; 2] {
        self.rec
    }

    /// U-C: replace the kernel's two record-frame words of this space.
    pub fn set_rec_words(&mut self, w: [u64; 2]) {
        self.rec = w;
    }

    /// True once a table of this space was found corrupt and could not be repaired. CONTAIN: the kernel kills the task that owns the space.
    pub fn is_poisoned(&self) -> bool {
        self.poisoned || self.tables.link_faults() != 0
    }

    /// True when a read found a bad entry since the last `heal`; call `heal` (or let the scrubber run).
    pub fn needs_heal(&self) -> bool {
        self.suspect.get()
    }

    pub fn integrity(&self) -> IntegrityStats {
        IntegrityStats { read_faults: self.read_faults.get(), repaired: self.repaired, contained: self.contained }
    }

    /// Slots the scrubber covers in this space: for every table, its 512 entries and its parity word.
    pub fn scrub_slots(&self) -> usize {
        self.tables.len().saturating_mul(ENTRIES + 1)
    }

    /// SCRUB `count` slots from slot `from` (tables in ascending frame order; a table is `ENTRIES + 1` slots). Repairs what the parity allows; a table that
    /// cannot be repaired POISONS the space. WCET: `count` slots, O(1) each when clean.
    pub fn scrub(&mut self, from: usize, count: usize) -> RegionStep {
        let per = ENTRIES + 1;
        let total = self.scrub_slots();
        #[cfg(feature = "plant_pt_scrub_skips_last_table")]
        let total = total.saturating_sub(per);
        let end = from.saturating_add(count).min(total);
        let mut stats = ScrubStats::default();
        let mut slot = from;
        let mut bad = false;
        let mut fixed = 0u64;
        // ONE walk of the table chain with a cursor (no per-step indexing): table `k` is slots `k * per ..`
        let mut cursor = self.tables.first_table();
        let mut k = 0usize;
        while let Some(base) = cursor {
            if k >= self.tables.len() {
                break;
            }
            let next = self.tables.next_table(base);
            let lo = k.saturating_mul(per);
            let hi = lo + per;
            k = k.saturating_add(1);
            cursor = next;
            if hi <= slot || lo >= end {
                continue;
            }
            let Some(mut t) = self.tables.get_mut(base) else { continue };
            let a = slot.max(lo) - lo;
            let n = end.min(hi) - lo - a;
            let (st, _) = t.scrub_range(a, n);
            stats.add(st);
            fixed += st.repaired;
            bad |= st.unrepairable > 0;
            slot = hi;
        }
        // the chain must have been `len` tables long: a short walk is a fault, never a smaller space
        #[cfg(not(feature = "plant_blank_arrival_ok"))]
        if k < self.tables.len() {
            bad = true;
        }
        self.repaired = self.repaired.saturating_add(fixed);
        if bad {
            self.poison();
        }
        if stats.unrepairable == 0 && end >= total {
            // a whole pass without a failure: nothing is suspect any more
            self.suspect.set(false);
        }
        RegionStep { stats, total_slots: total }
    }

    /// Scrub the whole space now (what the kernel calls when `needs_heal`).
    pub fn heal(&mut self) -> ScrubStats {
        let total = self.scrub_slots();
        let r = self.scrub(0, total);
        if !self.poisoned {
            self.suspect.set(false);
        }
        r.stats
    }

    /// TEST HOOK (feature `fault_injection`): flip one bit of a stored field of the table at frame `table`.
    #[cfg(any(test, feature = "fault_injection"))]
    pub fn inject(&mut self, table: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        match self.tables.get_mut(table) {
            Some(mut g) => g.inject(t, bit),
            None => false,
        }
    }

    /// TEST HOOK (feature `fault_injection`): flip bit `bit` of the stored word, in the table at `level` (4 = PML4 .. 1 = PT) on the walk of `vaddr`, that holds `vaddr`'s entry for that level.
    /// `false` when the walk does not reach that table (an absent entry above it).
    #[cfg(any(test, feature = "fault_injection"))]
    pub fn inject_walk(&mut self, vaddr: u64, level: u8, bit: u32) -> bool {
        let (i4, i3, i2, i1) = indices(vaddr);
        let mut table = self.root;
        for (lv, idx) in [(4u8, i4), (3, i3), (2, i2), (1, i1)] {
            if lv == level {
                return self.inject(table, synthyrion_kheal::Target::Word(idx), bit);
            }
            let Some(g) = self.tables.get(table) else { return false };
            let Some(e) = g.raw(idx) else { return false };
            if !pte_present(e) {
                return false;
            }
            table = pte_addr(e);
        }
        false
    }

    /// Make the table frame `base` available to this space's store (a charged store asks its memory; a heap store always can).
    pub fn provide_table_frame(&mut self, table: u64, sidecar: u64) -> bool {
        self.tables.provide(table, sidecar)
    }

    /// Whether the memory behind this space's store can take the pair (asked before anything is carved).
    pub fn can_provide_table_frame(&self, table: u64, sidecar: u64) -> bool {
        self.tables.can_provide(table, sidecar)
    }

    /// Whether every link of every chain of this space verifies, each chain exactly as long as its count (the scan the kernel's tests run after every operation).
    pub fn verify_links(&self) -> bool {
        self.tables.verify_chains()
    }

    /// How many frames of this space carry a recorded sidecar (the table pairs its creator allocated).
    pub fn recorded_pair_count(&self) -> usize {
        self.tables.pair_count()
    }

    /// How many table frames the memory behind this space's store holds (`0` for a heap tree).
    pub fn window_table_frames(&self) -> usize {
        self.tables.window_frames()
    }

    /// Write the stored (hardware) word `i` of the table at `table`, untranslated, through the checked writer (poisons on an unrepairable table, as every write does). `false`: no such table or the write was dropped.
    pub fn set_hardware_entry(&mut self, table: u64, i: usize, v: u64) -> bool {
        let Some(mut t) = self.tables.get_mut(table) else {
            if self.tables.contains(table) || self.tables.refuses(table) {
                self.note_fault();
                self.poison();
            }
            return false;
        };
        match t.set_hardware(i, v) {
            Ok(n) => {
                self.repaired = self.repaired.saturating_add(n as u64);
                true
            }
            Err(_) => {
                self.poison();
                false
            }
        }
    }

    /// The word the table frame at `table` HOLDS at slot `i`, as the hardware reads it (stored form, untranslated, unchecked): what the CPU would walk. For tests and for the dispatch cross-check.
    pub fn hardware_word(&self, table: u64, i: usize) -> Option<u64> {
        match self.tables.get(table)? {
            TableRef::Mem(t, _) => t.raw(i),
        }
    }

    /// How many table pages of this space the kernel keeps ON ITS HEAP: all of them for a heap-born tree, none for a charged one (the census reads this).
    pub fn heap_table_pages(&self) -> usize {
        self.tables.heap_pages()
    }

    /// The table store (a test reads the memory of a charged store through it).
    pub fn store(&self) -> &S {
        &self.tables
    }

    /// TEST HOOK (feature `fault_injection`): the table store for writing, so a test can corrupt the memory behind the model's back.
    #[cfg(any(test, feature = "fault_injection"))]
    pub fn store_mut(&mut self) -> &mut S {
        &mut self.tables
    }

    /// The frame bases of every table of this space, ascending (for the injection tests and the scrubber's table).
    pub fn table_frames(&self) -> Vec<u64> {
        self.tables.bases()
    }

    /// [`AddressSpace::table_frames`] into `out` (ascending, appended). `false` when `out` is too small: a read-only walk, `out` as it was.
    pub fn table_frames_into(&self, out: &mut FrameSink<'_>) -> bool {
        self.tables.bases_into(out)
    }

    /// F7 HEAP census: how many table pages the MODEL of this space holds on the kernel heap (the root table and every intermediate table), each a boxed [`PageTable`].
    pub fn table_page_count(&self) -> usize {
        self.tables.len()
    }

    /// F7 HEAP census: how many of those table pages are NOT the root table and NOT a frame taken from the donated supply -- that is, intermediate tables whose frame came from the kernel's own bump
    /// source and so are charged to no untyped. Zero for a space in supplied mode (every intermediate table is a donated frame).
    pub fn unsupplied_table_count(&self) -> usize {
        self.tables.len().saturating_sub(1usize.saturating_add(self.tables.sd_len()))
    }

    /// F24: whether `f` is one of this space's table pages: a table it holds, a frame waiting in its supply, or a supplied frame it already turned into a table.
    pub fn holds_table_frame(&self, f: u64) -> bool {
        #[cfg(feature = "test_hooks")]
        TABLE_PROBES.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        self.tables.contains(f) || self.tables.sup_contains(f) || self.tables.sd_contains(f)
    }

    /// F24: every PRESENT entry of the table page at `base` as `(index, raw entry)`, ascending (empty for an unknown page). Read through the checked reader, so a corrupt entry is skipped and flagged.
    pub fn table_present_entries(&self, base: u64) -> Vec<(usize, u64)> {
        if !self.tables.contains(base) {
            return Vec::new();
        }
        (0..512usize).filter_map(|i| self.rd(base, i).filter(|e| pte_present(*e)).map(|e| (i, e))).collect()
    }

    /// The CR3 value for this space — the physical base of its PML4. Distinct per process by construction.
    pub fn root(&self) -> u64 {
        self.root
    }

    /// A new empty table: from the supply in SUPPLIED mode (`None` when the supply is empty: the callers pre-check with [`AddressSpace::tables_needed`], so that is unreachable through `map`), else from the bump source.
    fn alloc_table(&mut self) -> Option<u64> {
        let f = if self.supply_on {
            // taken from the END (no shifting, no panic edge); `add_table_frames` stores them so the lowest comes out first
            let f = self.tables.sup_pop()?;
            // PLANT `plant_supplied_not_chained`: a table taken from the supply is not put on the supplied chain: teardown never hands it back, and the census sees an unsupplied table
            #[cfg(feature = "plant_supplied_not_chained")]
            let pushed = true;
            #[cfg(not(feature = "plant_supplied_not_chained"))]
            let pushed = self.tables.sd_push(f);
            if !pushed {
                let _ = self.tables.sup_push(f);
                return None;
            }
            f
        } else {
            let f = self.next_frame;
            self.next_frame = self.next_frame.wrapping_add(PAGE_SIZE);
            f
        };
        if !self.tables.insert_new(f) {
            // the store could not make the table (memory-backed store, frame not provided): give a supplied frame back and refuse
            if self.supply_on {
                let _ = self.tables.sd_pop();
                let _ = self.tables.sup_push(f);
            } else {
                self.next_frame = f;
            }
            return None;
        }
        Some(f)
    }

    /// LLC-2: switch to SUPPLIED mode (idempotent): from now on every new intermediate table comes from frames handed in with [`AddressSpace::add_table_frames`]. Tables already built keep their frames.
    pub fn use_table_supply(&mut self) {
        self.supply_on = true;
    }

    /// U-C: take one frame still WAITING in the supply (not yet a table), for the kernel's mapping records of this space: a real-memory kernel has no free arena frame outside its untyped regions, so the record
    /// frame is drawn from the memory the mapper donated. `None` when the space is not in supplied mode or its supply is empty.
    pub fn take_spare_supply_frame(&mut self) -> Option<u64> {
        if self.supply_on {
            let f = self.tables.sup_pop()?;
            // the frame stays THIS space's (a table-class page for good: never mappable as data, never retypable) and is handed back with the others when the space is torn down
            if !cfg!(feature = "plant_uc_record_frame_mappable") {
                if !self.tables.sd_push(f) {
                    let _ = self.tables.sup_push(f);
                    return None;
                } // PLANT `plant_uc_record_frame_mappable`: the frame is forgotten and becomes mappable as user data
            }
            Some(f)
        } else {
            None
        }
    }

    /// LLC-2: frames waiting in the supply (`None` = not in supplied mode).
    pub fn table_supply_len(&self) -> Option<usize> {
        if self.supply_on {
            Some(self.tables.sup_len())
        } else {
            None
        }
    }

    /// LLC-2: hand frames to the supply (switches to supplied mode). The caller guarantees they are free, 4 KiB-aligned and not used elsewhere.
    pub fn add_table_frames(&mut self, frames: &[u64]) {
        self.supply_on = true;
        // F29-MAP B2: a counted loop, the last frame first (not `iter().rev()`, an adaptor the WCET table cannot cost); at most MAX_TABLE_RESERVE frames (every caller: microkernel/tests/f29_map_loop_rows.rs)
        let mut i = frames.len();
        while i > 0 {
            i -= 1;
            if let Some(&f) = frames.get(i) {
                // a frame the store cannot link (no sidecar behind it) never enters the supply: the caller's later `table_supply_len` shows the shortfall and the map is refused, nothing is installed
                let _ = self.tables.sup_push(f);
            }
        }
    }

    /// LLC-2: every frame this space took from its supply plus every one still waiting in it (the used ones first, in the order they were taken): what teardown hands back. The set is what matters, not the order.
    pub fn drain_table_frames(&mut self) -> Vec<u64> {
        self.supply_on = false;
        self.tables.release_links().0
    }

    /// [`AddressSpace::drain_table_frames`] with the pair frames the tree's creator allocated appended: the LAST `n` frames of the list, `n` the second value (see [`TableStore::release_links`]).
    pub fn drain_table_frames_with_pairs(&mut self) -> (Vec<u64>, usize) {
        self.supply_on = false;
        self.tables.release_links()
    }

    /// [`AddressSpace::drain_table_frames_with_pairs`] into `out`: the same list, appended, and the pair count. `None` when `out` cannot hold it: the list is read first, so nothing is unlinked and `out` is as it
    /// was (the space is untouched, and its supply mode too).
    pub fn drain_table_frames_with_pairs_into(&mut self, out: &mut FrameSink<'_>) -> Option<usize> {
        let pairs = self.tables.release_links_into(out)?;
        self.supply_on = false;
        Some(pairs)
    }

    /// LLC-2: the frames of this space's tables that came from the supply, in the order they were taken (the tables a coloured domain's colours must cover; the PML4 root is chosen by the creator and is not among them).
    pub fn supplied_table_frames(&self) -> Vec<u64> {
        self.tables.sd_frames()
    }

    /// LLC-2: how many NEW intermediate tables mapping a leaf at `vaddr` would allocate, for a leaf at `leaf_level` (1 = a 4 KiB page in a PT, 2 = a 2 MiB leaf in a PD, 3 = a 1 GiB leaf in a PDPT). Reads
    /// only: an absent entry at level L (4 = PML4) means every table below it is absent too, which is `L - leaf_level` new tables. `0` for a present huge entry (the map refuses it anyway) and for an entry
    /// that cannot be read (the map reports it).
    pub fn tables_needed(&self, vaddr: u64, leaf_level: u8) -> usize {
        let (i4, i3, i2, _) = indices(vaddr);
        let mut table = self.root;
        let levels: [(u8, usize); PT_UPPER_LEVELS] = [(4u8, i4), (3, i3), (2, i2)];
        for (level, idx) in levels {
            if level <= leaf_level {
                break;
            }
            let Some(e) = self.rd(table, idx) else { return 0 };
            if !pte_present(e) {
                return match level.checked_sub(leaf_level) {
                    Some(d) => usize::from(d),
                    None => 0,
                };
            }
            if e & HUGE != 0 {
                return 0;
            }
            table = pte_addr(e);
        }
        0
    }

    /// LLC-2: how many distinct NEW intermediate tables mapping `pages` consecutive 4 KiB pages from `vaddr` would allocate (a table shared by neighbouring pages is counted once). Works region by region
    /// (one 2 MiB region = one PT): a PDPT is counted at the first region of its PML4 slot, a PD at the first region of its PDPT slot, only when the entry above it is absent. No allocation, no
    /// arithmetic that can wrap: an address range that wraps or a count that cannot be represented answers `0` / `usize::MAX` (the map is then refused or reported by `map` itself).
    pub fn tables_needed_range(&self, vaddr: u64, pages: u64) -> usize {
        // masks written as literals (a `CONST - 1` is an overflow assert to the census): 2 MiB = 0x1F_FFFF, 1 GiB = 0x3FFF_FFFF, 512 GiB = 0x7F_FFFF_FFFF
        const REGION: u64 = 0x20_0000;
        if pages == 0 {
            return 0;
        }
        let Some(span) = pages.checked_mul(PAGE_SIZE) else { return 0 };
        let Some(end) = vaddr.checked_add(span) else { return 0 };
        let first = vaddr & !0x1F_FFFF;
        let mut base = first;
        let mut n: usize = 0;
        while base < end {
            let a = if base < vaddr { vaddr } else { base };
            let (i4, i3, i2, _) = indices(a);
            let first_pd = base == first || base & 0x3FFF_FFFF == 0;
            let first_pdpt = base == first || base & 0x7F_FFFF_FFFF == 0;
            let add: usize = match self.rd(self.root, i4) {
                None => 0,
                Some(e4) if !pte_present(e4) => match (first_pdpt, first_pd) {
                    (true, true) => 3,
                    (true, false) | (false, true) => 2,
                    (false, false) => 1,
                },
                Some(e4) => match self.rd(pte_addr(e4), i3) {
                    None => 0,
                    Some(e3) if !pte_present(e3) => {
                        if first_pd {
                            2
                        } else {
                            1
                        }
                    }
                    Some(e3) if e3 & HUGE != 0 => 0,
                    Some(e3) => match self.rd(pte_addr(e3), i2) {
                        Some(e2) if !pte_present(e2) => 1,
                        _ => 0,
                    },
                },
            };
            n = match n.checked_add(add) {
                Some(v) => v,
                None => return usize::MAX,
            };
            base = match base.checked_add(REGION) {
                Some(b) => b,
                None => break,
            };
        }
        n
    }

    /// Follow `table[idx]`, allocating a child table if the entry is absent. Returns the child frame base, or `None` when the entry cannot be trusted
    /// (the space is then poisoned and nothing was written).
    fn descend(&mut self, table: u64, idx: usize) -> Option<u64> {
        // KERNEL-MATH-5 (2026-10-14): a missing table (a broken invariant) reads as an all-zero table and a write to it is dropped, instead of panicking.
        let entry = self.rd_heal(table, idx).ok()?;
        self.descend_with(table, idx, entry)
    }

    /// `descend` for a caller that already read `table[idx]` through `rd_heal` (value `entry`): follow it, or allocate and install a child table when it is absent.
    fn descend_with(&mut self, table: u64, idx: usize, entry: u64) -> Option<u64> {
        if pte_present(entry) {
            Some(pte_addr(entry))
        } else {
            let child = self.alloc_table()?;
            // Intermediate entries permit user + write; the LEAF flags decide the actual page rights.
            if !self.wr_prechecked(table, idx, make_pte(child, PRESENT | WRITABLE | USER)) && self.poisoned {
                return None;
            }
            Some(child)
        }
    }

    /// Follow `table[idx]` to a child TABLE. A present entry with [`HUGE`] set is a LEAF (a 2 MiB or 1 GiB page), not a table: it is never followed.
    fn step(&self, table: u64, idx: usize) -> Option<u64> {
        let e = self.rd(table, idx)?;
        (pte_present(e) && e & HUGE == 0).then(|| pte_addr(e))
    }

    /// B13: map a LARGE page: a 2 MiB leaf in the PD or a 1 GiB leaf in the PDPT (PS = 1). `vaddr` and `paddr` must be multiples of the size (`Unaligned`), `vaddr` canonical,
    /// and the slot EMPTY: an existing smaller-page table under it, another leaf, or a larger leaf above it is `Occupied` and nothing changes.
    pub fn map_large(&mut self, vaddr: u64, paddr: u64, flags: u64, size: bigpage::PageSize) -> Result<(), MapError> {
        if !is_canonical(vaddr) {
            return Err(MapError::NonCanonical);
        }
        let n = size.bytes();
        if vaddr & (n - 1) != 0 || paddr & (n - 1) != 0 {
            return Err(MapError::Unaligned);
        }
        let (i4, i3, i2, _) = indices(vaddr);
        let leaf = make_pte(paddr, flags | PRESENT | HUGE);
        // LLC-2: in SUPPLIED mode the tables this leaf needs must be in the supply before anything is written.
        let need = match size {
            bigpage::PageSize::K4 => 0,
            bigpage::PageSize::M2 => self.tables_needed(vaddr, 2),
            bigpage::PageSize::G1 => self.tables_needed(vaddr, 3),
        };
        if self.supply_on && self.tables.sup_len() < need {
            return Err(MapError::NoTableFrame);
        }
        match size {
            bigpage::PageSize::K4 => self.map(vaddr, paddr, flags),
            bigpage::PageSize::G1 => {
                let Some(pdpt) = self.descend(self.root, i4) else { return Err(MapError::Corrupt) };
                match self.rd_heal(pdpt, i3) {
                    Ok(e) if cfg!(feature = "plant_large_leaf_overwrites") || !pte_present(e) => {
                        if self.wr(pdpt, i3, leaf) {
                            Ok(())
                        } else {
                            Err(MapError::Corrupt)
                        }
                    }
                    Ok(_) => Err(MapError::Occupied),
                    Err(()) => Err(MapError::Corrupt),
                }
            }
            bigpage::PageSize::M2 => {
                let Some(pdpt) = self.descend(self.root, i4) else { return Err(MapError::Corrupt) };
                match self.rd_heal(pdpt, i3) {
                    Ok(e3) if pte_present(e3) && e3 & HUGE != 0 => return Err(MapError::Occupied), // a 1 GiB leaf covers it
                    Ok(_) => {}
                    Err(()) => return Err(MapError::Corrupt),
                }
                let Some(pd) = self.descend(pdpt, i3) else { return Err(MapError::Corrupt) };
                match self.rd_heal(pd, i2) {
                    Ok(e) if cfg!(feature = "plant_large_leaf_overwrites") || !pte_present(e) => {
                        if self.wr(pd, i2, leaf) {
                            Ok(())
                        } else {
                            Err(MapError::Corrupt)
                        }
                    }
                    Ok(_) => Err(MapError::Occupied),
                    Err(()) => Err(MapError::Corrupt),
                }
            }
        }
    }

    /// B13: remove the large page whose BASE is `vaddr` (2 MiB or 1 GiB, per `size`). `false` when no such leaf is there (an address inside a large page is not its base).
    pub fn unmap_large(&mut self, vaddr: u64, size: bigpage::PageSize) -> bool {
        if !is_canonical(vaddr) || vaddr & (size.bytes() - 1) != 0 {
            return false;
        }
        let (i4, i3, i2, _) = indices(vaddr);
        let Some(pdpt) = self.step(self.root, i4) else { return false };
        match size {
            bigpage::PageSize::K4 => self.unmap(vaddr),
            bigpage::PageSize::G1 => match self.rd_heal(pdpt, i3) {
                Ok(e) if pte_present(e) && e & HUGE != 0 => self.wr(pdpt, i3, 0),
                _ => false,
            },
            bigpage::PageSize::M2 => {
                let Some(pd) = self.step(pdpt, i3) else { return false };
                match self.rd_heal(pd, i2) {
                    Ok(e) if pte_present(e) && e & HUGE != 0 => self.wr(pd, i2, 0),
                    _ => false,
                }
            }
        }
    }

    /// B13: EVERY present leaf of this tree, handed to `f` as `(virtual base, physical base, size, leaf flags)`, ascending by virtual address within each level of the walk: 4 KiB pages, 2 MiB
    /// leaves and 1 GiB leaves. A VISITOR, not a `Vec`: nothing is allocated. NOT on the map path (a full enumeration for the arch layer and the tests); the map path uses [`range_occupancy`](Self::range_occupancy). Read from the tables, never from a record, so it cannot disagree with what the hardware walk would find.
    pub fn for_each_leaf(&self, f: &mut impl FnMut(u64, u64, bigpage::PageSize, u64)) {
        let canon = |v: u64| if v & (1 << 47) != 0 { v | 0xFFFF_0000_0000_0000 } else { v };
        let Some(t4) = self.tables.get(self.root) else { return };
        for item in t4.scan() {
            let Ok((i4, e4)) = item else {
                self.note_fault();
                continue;
            };
            if !pte_present(e4) {
                continue;
            }
            let Some(t3) = self.tables.get(pte_addr(e4)) else { continue };
            for item in t3.scan() {
                let Ok((i3, e3)) = item else {
                    self.note_fault();
                    continue;
                };
                if !pte_present(e3) {
                    continue;
                }
                let v3 = ((i4 as u64) << 39) | ((i3 as u64) << 30);
                if e3 & HUGE != 0 {
                    f(canon(v3), pte_addr(e3) & !((1 << 30) - 1), bigpage::PageSize::G1, pte_flags(e3));
                    continue;
                }
                let Some(t2) = self.tables.get(pte_addr(e3)) else { continue };
                for item in t2.scan() {
                    let Ok((i2, e2)) = item else {
                        self.note_fault();
                        continue;
                    };
                    if !pte_present(e2) {
                        continue;
                    }
                    let v2 = v3 | ((i2 as u64) << 21);
                    if e2 & HUGE != 0 {
                        f(canon(v2), pte_addr(e2) & !((1 << 21) - 1), bigpage::PageSize::M2, pte_flags(e2));
                        continue;
                    }
                    let Some(t1) = self.tables.get(pte_addr(e2)) else { continue };
                    for item in t1.scan() {
                        if let Ok((i1, e1)) = item.map_err(|_| self.note_fault()) {
                            if pte_present(e1) {
                                f(canon(v2 | ((i1 as u64) << 12)), pte_addr(e1), bigpage::PageSize::K4, pte_flags(e1));
                            }
                        }
                    }
                }
            }
        }
    }

    /// Where the walk for the range `[vaddr, vaddr + size)` ends: AT MOST 4 levels, each entry read once (a fixed straight-line walk, no loop).
    fn target(&self, vaddr: u64, size: bigpage::PageSize) -> Target {
        // the question must be valid: canonical, and a multiple of the size (masks written as literals: a `size - 1` is an overflow assert to the census)
        let low: u64 = match size {
            bigpage::PageSize::K4 => 0xFFF,
            bigpage::PageSize::M2 => 0x1F_FFFF,
            bigpage::PageSize::G1 => 0x3FFF_FFFF,
        };
        if !is_canonical(vaddr) || vaddr & low != 0 {
            return Target::Invalid;
        }
        let (i4, i3, i2, i1) = indices(vaddr);
        let Some(e4) = self.rd(self.root, i4) else { return Target::Unreadable };
        if !pte_present(e4) {
            return Target::Absent;
        }
        let pdpt = pte_addr(e4);
        let Some(e3) = self.rd(pdpt, i3) else { return Target::Unreadable };
        if !pte_present(e3) {
            return Target::Absent;
        }
        if e3 & HUGE != 0 {
            return Target::Leaf(Occupancy::Leaf { va: vaddr & !0x3FFF_FFFF, pa: pte_addr(e3) & !0x3FFF_FFFF, size: bigpage::PageSize::G1, flags: pte_flags(e3) });
        }
        if size == bigpage::PageSize::G1 {
            return Target::Table(pte_addr(e3));
        }
        let pd = pte_addr(e3);
        let Some(e2) = self.rd(pd, i2) else { return Target::Unreadable };
        #[cfg(feature = "plant_vmm_range_reads_neighbour")]
        let e2 = if size == bigpage::PageSize::M2 { self.rd(pd, (i2 + 1) & 511).unwrap_or(0) } else { e2 }; // the plant: the NEXT 2 MiB slot is read instead of the one asked about
        if !pte_present(e2) {
            return Target::Absent;
        }
        if e2 & HUGE != 0 {
            return Target::Leaf(Occupancy::Leaf { va: vaddr & !0x1F_FFFF, pa: pte_addr(e2) & !0x1F_FFFF, size: bigpage::PageSize::M2, flags: pte_flags(e2) });
        }
        if size == bigpage::PageSize::M2 {
            return Target::Table(pte_addr(e2));
        }
        #[cfg(feature = "plant_vmm_walk_skips_level")]
        let pt = pd; // the plant: the walk skips the PD -> PT step and reads the 4 KiB slot in the PD itself
        #[cfg(not(feature = "plant_vmm_walk_skips_level"))]
        let pt = pte_addr(e2);
        let Some(e1) = self.rd(pt, i1) else { return Target::Unreadable };
        if pte_present(e1) {
            Target::Leaf(Occupancy::Leaf { va: vaddr & !0xFFF, pa: pte_addr(e1), size: bigpage::PageSize::K4, flags: pte_flags(e1) })
        } else {
            Target::Absent
        }
    }

    /// How many entries of the table `t` are present: a COUNTED scan of exactly 512 entries (`for i in 0..512`), each read through the checked reader. `None`: a table or entry that cannot be read.
    fn present_children(&self, t: u64) -> Option<usize> {
        let mut n = 0usize;
        for i in 0..512usize {
            // F29-MAP B2: `match`, not `?` (no core Try instance to cost)
            let e = match self.rd(t, i) {
                Some(e) => e,
                None => return None,
            };
            if pte_present(e) {
                n = n.saturating_add(1);
            }
        }
        Some(n)
    }

    /// **What the range `[vaddr, vaddr + size)` holds**: nothing ([`Occupancy::Free`]), the inside of one leaf ([`Occupancy::Leaf`], possibly larger than the range) or a child table with this many present
    /// entries ([`Occupancy::Children`]). COST: at most 4 table levels, then (only when the range is a whole table entry) one scan of 512 entries of the child table it points at; independent of how
    /// many mappings the space holds, and there is no cap on that number. THE MAP PATH costs more than this one call: for a `Children` answer the kernel then scans the same child table once more to name a frozen overlap, so a large-frame map reads up to about 2 x 516 entries (2 x (4 + 512)); on a fault the healing form adds the repair of the same entries. A `vaddr` that is not canonical or not a multiple of `size` answers `Invalid` (the query refuses it itself).
    pub fn range_occupancy(&self, vaddr: u64, size: bigpage::PageSize) -> Occupancy {
        match self.target(vaddr, size) {
            Target::Absent => Occupancy::Free,
            Target::Unreadable => Occupancy::Unreadable,
            Target::Invalid => Occupancy::Invalid,
            Target::Leaf(o) => o,
            Target::Table(t) => match self.present_children(t) {
                Some(0) => Occupancy::Free,
                Some(n) => Occupancy::Children(n),
                None => Occupancy::Unreadable,
            },
        }
    }

    /// **`range_occupancy`, healing once**: when the plain query is `Unreadable` (an entry on the walk path, or an entry of the child table, failed its check word), repair what can be repaired along
    /// exactly that path (the 4 entries of the walk, or the 512 entries of the child table; the same `rd_heal` the map paths use) and ask AGAIN, once. Still `Unreadable`: the caller
    /// refuses with a corrupt verdict (never a plain `Occupied`). A clean answer costs nothing extra.
    pub fn range_occupancy_healing(&mut self, vaddr: u64, size: bigpage::PageSize) -> Occupancy {
        let first = self.range_occupancy(vaddr, size);
        // F29-MAP B2: `matches!`, not `!=` (the derived PartialEq of Occupancy is a call to kernel-generated `eq`/`ne` bodies and three core reference comparisons the WCET table would have to cost)
        if !matches!(first, Occupancy::Unreadable) {
            return first;
        }
        self.heal_path(vaddr, size);
        self.range_occupancy(vaddr, size)
    }

    /// Repair, through `rd_heal`, the entries `range_occupancy(vaddr, size)` reads. Straight-line apart from the counted 512-entry child scan.
    fn heal_path(&mut self, vaddr: u64, size: bigpage::PageSize) {
        let (i4, i3, i2, i1) = indices(vaddr);
        let Ok(e4) = self.rd_heal(self.root, i4) else { return };
        if !pte_present(e4) {
            return;
        }
        let pdpt = pte_addr(e4);
        let Ok(e3) = self.rd_heal(pdpt, i3) else { return };
        if !pte_present(e3) || e3 & HUGE != 0 {
            return;
        }
        let pd = pte_addr(e3);
        if size == bigpage::PageSize::G1 {
            self.heal_table(pd);
            return;
        }
        let Ok(e2) = self.rd_heal(pd, i2) else { return };
        if !pte_present(e2) || e2 & HUGE != 0 {
            return;
        }
        let pt = pte_addr(e2);
        if size == bigpage::PageSize::M2 {
            self.heal_table(pt);
            return;
        }
        let _ = self.rd_heal(pt, i1);
    }

    /// `rd_heal` over all 512 entries of the table `t` (a counted loop); stops at the first entry that cannot be repaired.
    fn heal_table(&mut self, t: u64) {
        for i in 0..512usize {
            if self.rd_heal(t, i).is_err() {
                return;
            }
        }
    }

    /// The child table the range `[vaddr, vaddr + size)` points at (a whole 2 MiB or 1 GiB table entry), or `None` when the range is not such an entry (absent, inside a leaf, unreadable). At most 4 level reads.
    pub fn child_table(&self, vaddr: u64, size: bigpage::PageSize) -> Option<u64> {
        match self.target(vaddr, size) {
            Target::Table(t) => Some(t),
            _ => None,
        }
    }

    /// The physical base of the LEAF at entry `i` (0..512) of the child table `t` of a range of `size`: a 4 KiB page of a 2 MiB range, a 2 MiB leaf of a 1 GiB range. `None` for an absent entry, a table
    /// entry (a deeper level), or an unreadable one. The caller loops `for i in 0..512` (used to NAME a frozen overlap; a deeper frozen leaf is refused as occupied either way).
    pub fn child_leaf_pa(&self, t: u64, i: usize, size: bigpage::PageSize) -> Option<u64> {
        let e = self.rd(t, i)?;
        if pte_present(e) && (size == bigpage::PageSize::M2 || e & HUGE != 0) {
            Some(pte_addr(e))
        } else {
            None
        }
    }

    /// How many table entries the checked readers have read so far (for the cost tests).
    pub fn table_reads(&self) -> u64 {
        self.reads.get()
    }

    /// Map a 4 KiB page: virtual `vaddr` -> physical `paddr` with `flags` (PRESENT is added). Builds the
    /// PML4->PDPT->PD->PT path as needed. Rejects a non-canonical or unaligned virtual address.
    pub fn map(&mut self, vaddr: u64, paddr: u64, flags: u64) -> Result<(), MapError> {
        if !is_canonical(vaddr) {
            return Err(MapError::NonCanonical);
        }
        if vaddr & 0xFFF != 0 {
            return Err(MapError::Unaligned);
        }
        let (i4, i3, i2, i1) = indices(vaddr);
        if self.is_poisoned() {
            return Err(MapError::Corrupt);
        }
        // LLC-2: in SUPPLIED mode the new tables must be there BEFORE anything is written (all or nothing).
        if self.supply_on && self.tables.sup_len() < self.tables_needed(vaddr, 1) {
            return Err(MapError::NoTableFrame);
        }
        // ONE walk, each entry read (and checked) once. B13: a 4 KiB page under a present 2 MiB / 1 GiB LEAF is not installable (the leaf's address is data, not a table); refuse
        // rather than descend into it. A table is allocated only under an ABSENT entry, and a fresh table has no leaf in it, so `Occupied` never follows an allocation.
        let Ok(e4) = self.rd_heal(self.root, i4) else { return Err(MapError::Corrupt) };
        let Some(pdpt) = self.descend_with(self.root, i4, e4) else { return Err(MapError::Corrupt) };
        let Ok(e3) = self.rd_heal(pdpt, i3) else { return Err(MapError::Corrupt) };
        if pte_present(e3) && e3 & HUGE != 0 {
            return Err(MapError::Occupied);
        }
        let Some(pd) = self.descend_with(pdpt, i3, e3) else { return Err(MapError::Corrupt) };
        let Ok(e2) = self.rd_heal(pd, i2) else { return Err(MapError::Corrupt) };
        if pte_present(e2) && e2 & HUGE != 0 {
            return Err(MapError::Occupied);
        }
        let Some(pt) = self.descend_with(pd, i2, e2) else { return Err(MapError::Corrupt) };
        if self.tables.contains(pt) && !self.wr(pt, i1, make_pte(paddr, flags | PRESENT)) {
            return Err(MapError::Corrupt);
        }
        Ok(())
    }

    /// Translate a virtual address to `(physical address, leaf flags)`, or `None` if nothing is mapped. The
    /// page offset is carried through, so the returned physical address points at the exact byte.
    pub fn translate(&self, vaddr: u64) -> Option<(u64, u64)> {
        if !is_canonical(vaddr) {
            return None;
        }
        let (i4, i3, i2, i1) = indices(vaddr);
        // each entry is read (and checked) ONCE
        let e4 = self.rd(self.root, i4)?;
        if !pte_present(e4) || e4 & HUGE != 0 {
            return None;
        }
        let pdpt = pte_addr(e4);
        // B13: a PDPT entry with PS set is a 1 GiB leaf, a PD entry with PS set a 2 MiB leaf; the offset is the low bits of the address below the leaf's size.
        let e3 = self.rd(pdpt, i3)?;
        if pte_present(e3) && e3 & HUGE != 0 {
            return Some(((pte_addr(e3) & !((1 << 30) - 1)) | (vaddr & ((1 << 30) - 1)), pte_flags(e3)));
        }
        if !pte_present(e3) {
            return None;
        }
        let pd = pte_addr(e3);
        let e2 = self.rd(pd, i2)?;
        if pte_present(e2) && e2 & HUGE != 0 {
            return Some(((pte_addr(e2) & !((1 << 21) - 1)) | (vaddr & ((1 << 21) - 1)), pte_flags(e2)));
        }
        if !pte_present(e2) {
            return None;
        }
        let pt = pte_addr(e2);
        let leaf = self.rd(pt, i1)?;
        pte_present(leaf).then(|| (pte_addr(leaf) | page_offset(vaddr), pte_flags(leaf)))
    }

    /// Remove the mapping for `vaddr` by clearing its leaf PTE (present -> absent). Returns true if a
    /// present mapping was actually removed. The pager calls this to evict a page.
    pub fn unmap(&mut self, vaddr: u64) -> bool {
        if !is_canonical(vaddr) {
            return false;
        }
        let (i4, i3, i2, i1) = indices(vaddr);
        let pdpt = match self.step(self.root, i4) {
            Some(x) => x,
            None => return false,
        };
        let pd = match self.step(pdpt, i3) {
            Some(x) => x,
            None => return false,
        };
        let pt = match self.step(pd, i2) {
            Some(x) => x,
            None => return false,
        };
        let Ok(old) = self.rd_heal(pt, i1) else { return false };
        let was_present = pte_present(old);
        self.wr_prechecked(pt, i1, 0) && was_present
    }

    /// **EVERY PRESENT LEAF FRAME IN THIS TREE**, ascending, deduplicated — the physical frames a
    /// caller must return to its allocator when this space is torn down.
    ///
    /// # Why this walks the tables instead of returning a recorded list
    ///
    /// The obvious cheaper design is a `Vec<u64>` the mapper pushes to on [`map`](Self::map) and
    /// removes from on [`unmap`](Self::unmap). That list is a **second** record of the same fact, and
    /// the two can disagree: a mapping installed by one path and torn down by another leaves the list
    /// claiming a frame the tree does not hold, or the reverse. A teardown driven from such a list
    /// would then either double-free a frame or leak one, and — the part that matters — **the
    /// bookkeeping would agree with itself either way**, so a count-based test could not tell. This
    /// walk has no second copy to disagree with: it reports what the page tables actually contain, so
    /// a frame is returned if and only if a PTE really points at it.
    ///
    /// Intermediate table frames are deliberately **not** included. Those are allocated by
    /// [`alloc_table`](Self::alloc_table) from this space's own private bump source (`next_frame`,
    /// seeded from `root`), not from the caller's physical allocator, so returning them to that
    /// allocator would free frames it never handed out. Only LEAF frames — the ones a caller passed to
    /// [`map`](Self::map) — are this function's business.
    ///
    /// Deduplicated because two distinct virtual addresses may legitimately map the same physical
    /// frame (shared memory); returning it twice would be a double free. Ascending order is a total
    /// order over the result so a test can compare whole sets rather than sample them.
    pub fn leaf_frames(&self) -> Vec<u64> {
        let mut out = Vec::new();
        // Four real levels, walked in the same order the hardware walker uses. Absent entries prune
        // the subtree, which is why an empty space costs 512 reads and not 512^4.
        let Some(t4) = self.tables.get(self.root) else { return out };
        for item in t4.scan() {
            let Ok((_i4, e4)) = item else {
                self.note_fault();
                continue;
            };
            if !pte_present(e4) {
                continue;
            }
            let Some(t3) = self.tables.get(pte_addr(e4)) else { continue };
            for item in t3.scan() {
                let Ok((_i3, e3)) = item else {
                    self.note_fault();
                    continue;
                };
                if !pte_present(e3) || e3 & HUGE != 0 {
                    continue; // B13: a 1 GiB leaf is an object's memory, not a 4 KiB frame to give back
                }
                let Some(t2) = self.tables.get(pte_addr(e3)) else { continue };
                for item in t2.scan() {
                    let Ok((_i2, e2)) = item else {
                        self.note_fault();
                        continue;
                    };
                    if !pte_present(e2) || e2 & HUGE != 0 {
                        continue; // B13: likewise a 2 MiB leaf
                    }
                    let Some(t1) = self.tables.get(pte_addr(e2)) else { continue };
                    for item in t1.scan() {
                        if let Ok((_i1, e1)) = item.map_err(|_| self.note_fault()) {
                            if pte_present(e1) {
                                out.push(pte_addr(e1));
                            }
                        }
                    }
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// [`AddressSpace::leaf_frames`] into `out` (ascending, deduplicated, appended). `false` (and `out` as it was) when the tree holds more distinct leaf frames than `out` can take. Read-only.
    pub fn leaf_frames_into(&self, out: &mut FrameSink<'_>) -> bool {
        self.leaf_frames_into_capped(out, LEAF_WALK_TABLES)
    }

    /// [`AddressSpace::leaf_frames_into`] opening at most `cap` table pages below the root (never more than LEAF_WALK_TABLES, whatever `cap` says): past it the walk is REFUSED (`false`, `out` as it was; the walk reads only, so nothing is lost). A valid tree opens one page per table frame, at most MEM_MAX_FRAMES, so the refusal cannot be reached by one; it exists to make the walk's cost bound hold for any tree, a page linked twice included. `cap` is a test hook for the refusal.
    ///
    /// R14 (LEAF-PASSES-1): the walk is [`AddressSpace::leaf_walk_pass`] (the four nested scans, ONE loop SCC, nothing else in it) run at most `LEAF_WALK_PASSES` times. A pass ends when the sink is FULL; the sink is then sorted and deduplicated ONCE here, OUTSIDE the scan loops (the sort used to
    /// sit inside them, so the static cost charged a whole sort at every one of the 536,871,424 scan steps), and the next pass walks the same, unchanged tree again SKIPPING the leaf entries the sink already took (`skip`, a count): the same result as compacting in place and carrying on. A tree whose distinct
    /// frames do not fit, or that needs more than `LEAF_WALK_PASSES` compactions (a frame listed at more than ~2^20 addresses of one tree, which no kernel path makes), is REFUSED (`false`, `out` as it was).
    pub fn leaf_frames_into_capped(&self, out: &mut FrameSink<'_>, cap: u64) -> bool {
        self.leaf_frames_into_counted(out, cap).0
    }

    /// [`AddressSpace::leaf_frames_into_capped`] that also says how many passes the walk made. LEAF-WALK-NO-REFUSAL-1: a tree the kernel can build lists DISTINCT frames only (`dispose`'s premise: attach and map never alias a frame within one tree, framelist.rs I1), at most as many as the sink has
    /// places, so its walk is ONE pass and the pass limit below is a fail-closed guard a legal tree never reaches (tests/frame_sinks.rs pins `passes == 1` for the largest distinct tree a sink takes).
    pub fn leaf_frames_into_counted(&self, out: &mut FrameSink<'_>, cap: u64) -> (bool, u64) {
        let start = out.len();
        let mut skip: u64 = 0;
        let mut passes: u64 = 0;
        for _ in 0..LEAF_WALK_PASSES {
            passes = passes.saturating_add(1);
            match self.leaf_walk_pass(out, cap, skip, start) {
                LeafPass::Done => {
                    out.sort_dedup_from(start);
                    return (true, passes);
                }
                LeafPass::Refused => {
                    out.truncate(start);
                    return (false, passes);
                }
                LeafPass::Full(consumed) => {
                    // the entries taken so far are sorted and deduplicated ONCE (a frame mapped at two addresses of one tree is listed once); still full means the tree holds more distinct leaf frames than the sink can take
                    out.sort_dedup_from(start);
                    if out.room() == 0 {
                        out.truncate(start);
                        return (false, passes);
                    }
                    // PLANT `plant_leaf_skip_off_by_one`: the next pass skips one entry too many (the entry that did not fit is lost from the list)
                    #[cfg(feature = "plant_leaf_skip_off_by_one")]
                    let consumed = consumed.saturating_add(1);
                    skip = consumed;
                }
            }
        }
        // PLANT `plant_leaf_passes_ignored`: a walk that used every pass and was not finished answers `true` with the part it listed (a frame of the tree is missing from the list: it is never released)
        #[cfg(feature = "plant_leaf_passes_ignored")]
        return (true, passes);
        #[cfg(not(feature = "plant_leaf_passes_ignored"))]
        {
            out.truncate(start);
            (false, passes)
        }
    }

    /// **One pass of the leaf walk** (R14): the four nested table scans, skipping the first `skip` present leaf entries (already in the sink), pushing the rest until the sink is full. `Full(n)`: `n` leaf entries were consumed before the sink filled (the next pass starts after them);
    /// `Refused`: more table pages than a space can hold (a page linked twice, corruption), `out` truncated to `start`; `Done`: the whole tree was read. The walk reads only, so a second pass reads the same tree.
    fn leaf_walk_pass(&self, out: &mut FrameSink<'_>, cap: u64, skip: u64, start: usize) -> LeafPass {
        let cap = cap.min(LEAF_WALK_TABLES);
        #[cfg(feature = "plant_leaf_walk_uncapped")]
        let cap = u64::MAX; // PLANT: the table-count refusal is gone
        let mut opened: u64 = 0; // table pages opened below the root (bounded by LEAF_WALK_TABLES)
        let mut seen: u64 = 0; // present leaf entries met in this pass
        let mut full: Option<u64> = None; // the entries consumed when the sink filled
        // Four real levels, walked in the same order the hardware walker uses. Absent entries prune
        // the subtree, which is why an empty space costs 512 reads and not 512^4.
        let Some(t4) = self.tables.get(self.root) else { return LeafPass::Done };
        for item in t4.scan() {
            let Ok((_i4, e4)) = item else {
                self.note_fault();
                continue;
            };
            if !pte_present(e4) {
                continue;
            }
            let Some(t3) = self.tables.get(pte_addr(e4)) else { continue };
            opened = opened.saturating_add(1);
            if opened > cap {
                out.truncate(start);
                return LeafPass::Refused; // more table pages than a space can hold: a page linked twice (corruption), refused, `out` as it was
            }
            for item in t3.scan() {
                let Ok((_i3, e3)) = item else {
                    self.note_fault();
                    continue;
                };
                if !pte_present(e3) || e3 & HUGE != 0 {
                    continue; // B13: a 1 GiB leaf is an object's memory, not a 4 KiB frame to give back
                }
                let Some(t2) = self.tables.get(pte_addr(e3)) else { continue };
                opened = opened.saturating_add(1);
                if opened > cap {
                    out.truncate(start);
                    return LeafPass::Refused; // more table pages than a space can hold: a page linked twice (corruption), refused, `out` as it was
                }
                for item in t2.scan() {
                    let Ok((_i2, e2)) = item else {
                        self.note_fault();
                        continue;
                    };
                    if !pte_present(e2) || e2 & HUGE != 0 {
                        continue; // B13: likewise a 2 MiB leaf
                    }
                    let Some(t1) = self.tables.get(pte_addr(e2)) else { continue };
                    opened = opened.saturating_add(1);
                    if opened > cap {
                        out.truncate(start);
                        return LeafPass::Refused; // more table pages than a space can hold: a page linked twice (corruption), refused, `out` as it was
                    }
                    for item in t1.scan() {
                        if let Ok((_i1, e1)) = item.map_err(|_| self.note_fault()) {
                            if pte_present(e1) {
                                seen = seen.saturating_add(1);
                                // R14: a full sink ends the PUSHING (the compaction is the caller's, outside this loop nest); the entry that did not fit is not consumed, the next pass starts with it
                                if seen > skip && full.is_none() && !out.push(pte_addr(e1)) {
                                    full = Some(seen.saturating_sub(1));
                                }
                            }
                        }
                    }
                }
            }
        }
        match full {
            Some(n) => LeafPass::Full(n),
            None => LeafPass::Done,
        }
    }

    /// True if `vaddr` maps to a writable page.
    pub fn is_writable(&self, vaddr: u64) -> bool {
        self.translate(vaddr).map(|(_, f)| f & WRITABLE != 0).unwrap_or(false)
    }

    /// True if `vaddr` maps to an executable page (NX clear). Paired with [`Self::is_writable`], a caller can
    /// assert **W^X**: no page is both writable and executable.
    pub fn is_executable(&self, vaddr: u64) -> bool {
        self.translate(vaddr).map(|(_, f)| f & NO_EXECUTE == 0).unwrap_or(false)
    }
}

// ── WHAT A 4-LEVEL WALK ACTUALLY ENFORCES — and the permission it CANNOT express ──────────────────
// A single PTE does not decide anything on x86-64. The CPU combines every level of the walk (SDM
// Vol.3 §4.6): write and user are the AND down the walk, execute is the negation of the OR of the
// XD bits. So reading one leaf entry and reporting its flags is a measurement of the wrong subject.
//
// The reason this exists in THIS lane: the owner asked for an OS whose code cannot be read. The
// combination that would give him that — executable and NOT readable — IS NOT ENCODABLE HERE, at
// any level, in any combination of these bits. `PRESENT` grants read unconditionally and
// `NO_EXECUTE` only ever SUBTRACTS execute; there is no "no-read" bit in an x86-64 paging entry.
// That is not an opinion about the design, it is a property of the format, and
// `no_page_table_entry_can_express_execute_without_read` below proves it exhaustively.
// Execute-only therefore has to come from the SECOND-level translation (EPT), which has an
// independent read bit — see `hypervisor::Perms::x`.

/// The permissions a 4-level page walk actually grants, after every level has been combined.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EffectivePerms {
    /// Readable. ALWAYS true for a present page — x86-64 has no bit that withholds read.
    pub readable: bool,
    /// Writable: the W bit is set at EVERY level.
    pub writable: bool,
    /// Executable: the XD bit is set at NO level. (Meaningful only when `EFER.NXE` is 1; when NXE
    /// is 0 bit 63 is RESERVED and setting it faults, so a caller must check NXE first — the
    /// kernel's own SMEP guard learned that the hard way, `kernel_legacy/src/main.rs` ~8393.)
    pub executable: bool,
    /// User-accessible: the U/S bit is set at EVERY level.
    pub user: bool,
    /// The size of the page this walk resolved to, in bytes: 4 KiB, 2 MiB or 1 GiB.
    pub page_bytes: u64,
}

impl EffectivePerms {
    /// True when this page is both writable and executable — the injection primitive W^X forbids.
    pub const fn is_write_execute(&self) -> bool {
        self.writable && self.executable
    }
}

/// Combine the entries of a paging walk into the permissions the CPU enforces.
///
/// `walk` is the entry VALUES in walk order — PML4E, PDPTE, PDE, PTE — truncated after whichever
/// entry was the leaf (a PDPTE or PDE with [`HUGE`] set ends the walk). 2, 3 or 4 entries.
/// `None` when any entry is not present, or when the length is not a legal walk.
pub fn effective_perms(walk: &[u64]) -> Option<EffectivePerms> {
    let page_bytes = match walk.len() {
        2 => 1 << 30, // PML4E -> PDPTE(HUGE): 1 GiB
        3 => 1 << 21, // ...  -> PDE(HUGE):    2 MiB
        4 => 1 << 12, // ...  -> PTE:          4 KiB
        _ => return None,
    };
    let mut writable = true;
    let mut user = true;
    let mut nx = false;
    for &e in walk {
        if !pte_present(e) {
            return None; // a not-present level: there is no page here, not a permission answer
        }
        writable &= e & WRITABLE != 0;
        user &= e & USER != 0;
        nx |= e & NO_EXECUTE != 0;
    }
    Some(EffectivePerms {
        // Not a simplification and not a default: a present x86-64 page IS readable, full stop.
        readable: true,
        writable,
        executable: !nx,
        user,
        page_bytes,
    })
}

#[cfg(test)]
mod chain_bound_tests;

#[cfg(test)]
mod tests {
    use super::*;

    // ── EFFECTIVE PERMISSIONS, AND THE ONE THE FORMAT CANNOT EXPRESS ─────────────────────────

    #[test]
    fn no_page_table_entry_can_express_execute_without_read() {
        // THE FINDING THIS LANE EXISTS TO PIN DOWN. Enumerate EVERY combination of the three
        // permission bits at EVERY level of a 4-level walk -- 4096 walks -- and assert that not one
        // of them yields a page that executes and cannot be read. There is no encoding for it,
        // which is why execute-only kernel text cannot come from CR3 paging and has to come from
        // the second-level translation.
        let mut walks = 0usize;
        let mut executable_pages = 0usize;
        for bits in 0u32..4096 {
            let walk: [u64; 4] = core::array::from_fn(|lvl| {
                let b = (bits >> (lvl * 3)) & 0x7;
                let mut e = make_pte(0x1000 * (lvl as u64 + 1), PRESENT);
                if b & 1 != 0 { e |= WRITABLE; }
                if b & 2 != 0 { e |= USER; }
                if b & 4 != 0 { e |= NO_EXECUTE; }
                e
            });
            let p = effective_perms(&walk).expect("every level is PRESENT");
            walks += 1;
            assert!(p.readable, "a present x86-64 page is ALWAYS readable -- there is no no-read bit");
            if p.executable {
                executable_pages += 1;
            }
        }
        assert_eq!(walks, 4096);
        // Non-vacuous in BOTH directions: some of those walks really were executable (so the loop
        // was not trivially skipping the interesting case), and every single one was also readable.
        // Executable requires XD CLEAR at all four levels; W and U are then free at each level.
        // 4 levels x 4 free (W,U) combinations = 4^4 = 256 of the 4096 walks.
        assert_eq!(executable_pages, 256, "XD clear at all 4 levels: 4^4");
    }

    #[test]
    fn effective_permissions_are_the_and_down_the_walk_not_the_leaf_entry() {
        // The defect this guards: reading the leaf and reporting its flags. A leaf that says
        // "writable, executable, user" is none of those things if an upper level says otherwise.
        let leaf = make_pte(0x4000, PRESENT | WRITABLE | USER);
        let permissive = make_pte(0x1000, PRESENT | WRITABLE | USER);
        let all = [permissive, permissive, permissive, leaf];
        let p = effective_perms(&all).unwrap();
        assert!(p.writable && p.user && p.executable && p.readable);
        assert_eq!(p.page_bytes, 4096);
        assert!(p.is_write_execute(), "W+X: exactly what W^X forbids, and it is detectable");

        // One upper level withdraws WRITE -> the page is not writable, however the leaf reads.
        let mut ro = all;
        ro[1] = make_pte(0x1000, PRESENT | USER);
        assert!(!effective_perms(&ro).unwrap().writable, "W is the AND down the walk");
        // One upper level withdraws USER -> supervisor-only, however the leaf reads.
        let mut sup = all;
        sup[0] = make_pte(0x1000, PRESENT | WRITABLE);
        assert!(!effective_perms(&sup).unwrap().user, "U/S is the AND down the walk");
        // XD anywhere kills execute -> and it must be the OR, not the leaf.
        for lvl in 0..4 {
            let mut nx = all;
            nx[lvl] |= NO_EXECUTE;
            let e = effective_perms(&nx).unwrap();
            assert!(!e.executable, "XD at level {} must remove execute", lvl);
            assert!(e.readable, "...and removing execute never removes read");
            assert!(!e.is_write_execute());
        }
    }

    #[test]
    fn a_short_walk_is_a_large_page_and_a_missing_level_is_not_a_permission_answer() {
        let e = make_pte(0x1000, PRESENT | WRITABLE);
        assert_eq!(effective_perms(&[e, e, e, e]).unwrap().page_bytes, 4096);
        assert_eq!(effective_perms(&[e, e, e]).unwrap().page_bytes, 2 * 1024 * 1024);
        assert_eq!(effective_perms(&[e, e]).unwrap().page_bytes, 1024 * 1024 * 1024);
        // Not-present at ANY level is None -- never "no permissions", which would read as a
        // successfully-measured locked-down page.
        for lvl in 0..4 {
            let mut w = [e; 4];
            w[lvl] &= !PRESENT;
            assert_eq!(effective_perms(&w), None, "not-present at level {}", lvl);
        }
        assert_eq!(effective_perms(&[e]), None, "a 1-entry walk is not a walk");
        assert_eq!(effective_perms(&[]), None);
    }

    #[test]
    fn make_pte_present_writable() {
        assert_eq!(make_pte(0x1000, PRESENT | WRITABLE), 0x1003);
    }

    #[test]
    fn decode_addr_flags_present() {
        assert_eq!(pte_addr(0x1003), 0x1000);
        assert_eq!(pte_flags(0x1003), 0x3);
        assert!(pte_present(0x1003));
        assert!(!pte_present(0x1000 & !PRESENT)); // 0x1000 has bit0 clear
    }

    #[test]
    fn make_pte_masks_unaligned_phys() {
        // 0x1FFF is not 4 KiB-aligned; only bits 12..51 survive -> 0x1000, then | PRESENT.
        assert_eq!(make_pte(0x1FFF, PRESENT), 0x1001);
    }

    #[test]
    fn no_execute_sets_bit_63() {
        let pte = make_pte(0x2000, PRESENT | NO_EXECUTE);
        assert_ne!(pte & (1 << 63), 0);
        assert_eq!(pte_addr(pte), 0x2000);
        assert!(pte_flags(pte) & NO_EXECUTE != 0);
    }

    #[test]
    fn huge_flag_set_and_detected() {
        let pte = make_pte(0x20_0000, PRESENT | HUGE);
        assert_ne!(pte & HUGE, 0);
        assert_eq!(pte & (1 << 7), HUGE);
        assert_eq!(pte_addr(pte), 0x20_0000);
    }

    #[test]
    fn indices_of_known_vaddr() {
        let v = (1u64 << 39) | (2 << 30) | (3 << 21) | (4 << 12) | 0x5;
        assert_eq!(pml4_index(v), 1);
        assert_eq!(pdpt_index(v), 2);
        assert_eq!(pd_index(v), 3);
        assert_eq!(pt_index(v), 4);
        assert_eq!(page_offset(v), 5);
        assert_eq!(indices(v), (1, 2, 3, 4));
    }

    #[test]
    fn index_fields_are_9_bits() {
        // All-ones address: every index saturates to 511, offset to 0xFFF.
        let v = u64::MAX;
        assert_eq!(pml4_index(v), 511);
        assert_eq!(pdpt_index(v), 511);
        assert_eq!(pd_index(v), 511);
        assert_eq!(pt_index(v), 511);
        assert_eq!(page_offset(v), 0xFFF);
    }

    #[test]
    fn canonical_check() {
        assert!(is_canonical(0));
        assert!(is_canonical(0xFFFF_8000_0000_0000)); // higher half, sign-extended
        assert!(!is_canonical(0x0000_8000_0000_0000)); // bit 47 set, bits 48+ clear -> non-canonical
        assert!(is_canonical(0x0000_7FFF_FFFF_FFFF)); // top of the lower half
        assert!(is_canonical(0xFFFF_FFFF_FFFF_FFFF)); // all ones -> sign-extended
    }

    #[test]
    fn consts_have_expected_bit_positions() {
        assert_eq!(PRESENT, 1 << 0);
        assert_eq!(WRITABLE, 1 << 1);
        assert_eq!(USER, 1 << 2);
        assert_eq!(WRITE_THROUGH, 1 << 3);
        assert_eq!(NO_CACHE, 1 << 4);
        assert_eq!(ACCESSED, 1 << 5);
        assert_eq!(DIRTY, 1 << 6);
        assert_eq!(HUGE, 1 << 7);
        assert_eq!(GLOBAL, 1 << 8);
        assert_eq!(NO_EXECUTE, 1 << 63);
        assert_eq!(PHYS_MASK, 0x000F_FFFF_FFFF_F000);
        assert_eq!(PAGE_SIZE, 4096);
        assert_eq!(ENTRIES, 512);
    }
}

/// F28d M3 test hook: how many times `holds_table_frame` has been asked (a lookup that scans every space asks once per space).
#[cfg(feature = "test_hooks")]
static TABLE_PROBES: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
/// F28d M3 test hook: the probe count so far.
#[cfg(feature = "test_hooks")]
pub fn table_probe_count() -> u64 {
    TABLE_PROBES.load(core::sync::atomic::Ordering::Relaxed)
}

/// F28d unit A: how many intermediate tables mapping a leaf at `vaddr` at `leaf_level` allocates in a tree that does NOT EXIST yet (every level below the PML4 absent): `4 - leaf_level` (0 for a level outside
/// 1..=3). The question a refused reservation asks about a space nobody has made, answered by arithmetic, so no placeholder tree (and no table page for it) needs to exist.
pub fn tables_needed_in_empty_tree(_vaddr: u64, leaf_level: u8) -> usize {
    match leaf_level {
        1 => 3,
        2 => 2,
        3 => 1,
        _ => 0,
    }
}

/// F28d unit A: [`AddressSpace::tables_needed_range`] for a tree that does not exist yet: the same region walk with every entry absent (a PDPT at the first region of its PML4 slot, a PD at the first of its PDPT
/// slot, a PT per region). Same answers for a wrapping range (`0`) or an unrepresentable count (`usize::MAX`).
pub fn tables_needed_range_in_empty_tree(vaddr: u64, pages: u64) -> usize {
    const REGION: u64 = 0x20_0000;
    if pages == 0 {
        return 0;
    }
    let Some(span) = pages.checked_mul(PAGE_SIZE) else { return 0 };
    let Some(end) = vaddr.checked_add(span) else { return 0 };
    let first = vaddr & !0x1F_FFFF;
    let mut base = first;
    let mut n: usize = 0;
    while base < end {
        let first_pd = base == first || base & 0x3FFF_FFFF == 0;
        let first_pdpt = base == first || base & 0x7F_FFFF_FFFF == 0;
        let add: usize = match (first_pdpt, first_pd) {
            (true, true) => 3,
            (true, false) | (false, true) => 2,
            (false, false) => 1,
        };
        n = match n.checked_add(add) {
            Some(v) => v,
            None => return usize::MAX,
        };
        base = match base.checked_add(REGION) {
            Some(b) => b,
            None => break,
        };
    }
    n
}

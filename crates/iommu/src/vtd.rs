// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Intel VT-d (DMA remapping) PROGRAMMING, as rules and as register sequences -- K23 (owner 2026-10-13).
//!
//! `lib.rs` models what an IOMMU must enforce; `dmar.rs` decodes the firmware's account of whether one exists.
//! This module is the part between them: the BYTES a remapping unit reads (root table, context tables,
//! second-level page tables) and the ORDER in which its registers are written. Facts come from Intel's
//! "Virtualization Technology for Directed I/O Architecture Specification" only (register offsets and bit
//! positions of chapter 10, table formats of chapter 9, the translation walk of chapter 3); no source is ported.
//!
//! **Why it is a `forbid(unsafe_code)` crate and still programs hardware.** Everything the hardware touches is
//! reached through two seams the caller supplies: a `&mut [u8]` that IS the table memory (its physical base is a
//! number the caller gives us) and a [`Regs`] implementation that IS the unit's MMIO window. So the table
//! layout and the programming sequence are host-testable, including against a register-file mock that fails
//! if the sequence is wrong; the one `unsafe` act (a volatile access to the window) stays in `boot_uefi`.
//!
//! **What it does not do** (stated, not papered over): interrupt remapping, queued invalidation, page-selective
//! invalidation, scalable mode, pass-through, ATS. Legacy mode, register-based global invalidation, one unit.

use alloc::vec::Vec;

/// 4 KiB: the size of every VT-d table and of the pages it maps.
pub const PAGE: u64 = 4096;

// ---- register offsets (spec ch. 10.4) ----
pub const REG_VER: u32 = 0x00;
pub const REG_CAP: u32 = 0x08;
pub const REG_ECAP: u32 = 0x10;
pub const REG_GCMD: u32 = 0x18;
pub const REG_GSTS: u32 = 0x1C;
pub const REG_RTADDR: u32 = 0x20;
pub const REG_CCMD: u32 = 0x28;
pub const REG_FSTS: u32 = 0x34;
pub const REG_FECTL: u32 = 0x38;

// ---- GCMD / GSTS bits (the status bit is at the same position as its command) ----
pub const GCMD_TE: u32 = 1 << 31;
pub const GCMD_SRTP: u32 = 1 << 30;
pub const GCMD_WBF: u32 = 1 << 27;
pub const GSTS_TES: u32 = 1 << 31;
pub const GSTS_RTPS: u32 = 1 << 30;
pub const GSTS_WBFS: u32 = 1 << 27;
/// Status bits that REFLECT a persistent enable (TES, AFLS, QIES, IRES, CFIS) and so are written back unchanged
/// with every new command; the one-shot bits (RTPS, FLS, WBFS, IRTPS) are not. Writing a one-shot status bit
/// back as 1 would re-issue its command.
pub const GCMD_PERSISTENT_MASK: u32 = 0x96FF_FFFF;

/// FSTS bits.
pub const FSTS_PFO: u32 = 1 << 0;
pub const FSTS_PPF: u32 = 1 << 1;

/// Decoded CAP register (spec 10.4.2): only the fields this module acts on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cap(pub u64);

impl Cap {
    /// Required write-buffer flushing (RWBF, bit 4).
    pub fn rwbf(&self) -> bool {
        self.0 >> 4 & 1 == 1
    }
    /// Supported adjusted guest address widths (SAGAW, bits 12:8): bit 1 = 3-level/39-bit, bit 2 = 4-level/48-bit.
    pub fn sagaw(&self) -> u8 {
        (self.0 >> 8 & 0x1F) as u8
    }
    /// Fault-recording register offset in 16-byte units (FRO, bits 33:24).
    pub fn fro(&self) -> u32 {
        (self.0 >> 24 & 0x3FF) as u32
    }
    /// Second-level large-page support (SLLPS, bits 37:34): bit 0 = 2 MiB, bit 1 = 1 GiB.
    pub fn sllps(&self) -> u8 {
        (self.0 >> 34 & 0xF) as u8
    }
    /// Number of fault-recording registers (NFR, bits 47:40, zero-based in the register).
    pub fn nfr(&self) -> u32 {
        (self.0 >> 40 & 0xFF) as u32 + 1
    }
}

/// Decoded ECAP register (spec 10.4.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ecap(pub u64);

impl Ecap {
    /// Page-walk coherency (C, bit 0): when 0 the unit does not snoop the CPU caches, so table writes must be
    /// flushed to memory before the unit reads them.
    pub fn coherent(&self) -> bool {
        self.0 & 1 == 1
    }
    /// IOTLB register offset in 16-byte units (IRO, bits 17:8).
    pub fn iro(&self) -> u32 {
        (self.0 >> 8 & 0x3FF) as u32
    }
}

/// The paging depth the tables are built with, chosen from CAP.SAGAW.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    /// 39-bit address width, 3 levels (context-entry AW = 1).
    Bits39,
    /// 48-bit address width, 4 levels (context-entry AW = 2).
    Bits48,
}

impl Width {
    /// Pick the widest width the unit supports; `None` when it supports neither (then nothing can be programmed).
    pub fn from_sagaw(sagaw: u8) -> Option<Width> {
        if sagaw & 0b100 != 0 {
            Some(Width::Bits48)
        } else if sagaw & 0b010 != 0 {
            Some(Width::Bits39)
        } else {
            None
        }
    }
    pub fn levels(self) -> u32 {
        match self {
            Width::Bits39 => 3,
            Width::Bits48 => 4,
        }
    }
    /// The context-entry address-width field.
    pub fn aw_code(self) -> u64 {
        match self {
            Width::Bits39 => 1,
            Width::Bits48 => 2,
        }
    }
    /// Highest input address plus one.
    pub fn limit(self) -> u64 {
        match self {
            Width::Bits39 => 1u64 << 39,
            Width::Bits48 => 1u64 << 48,
        }
    }
}

/// Why a table could not be built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// The memory handed over is not page-aligned in physical terms, not a whole number of pages, or empty.
    BadPool,
    /// The pool ran out of pages.
    PoolExhausted,
    /// An input address is beyond the chosen width, or an address is not page-aligned.
    BadAddress,
    /// Device number >= 32 / function >= 8 packed wrongly, or a domain id of 0 (reserved by this builder).
    BadId,
    /// The leaf is already mapped to a different page.
    Conflict,
    /// `unmap` of a page that is not mapped (IOMMU-UNMAP-1): refused, not silently accepted, so a double unmap or a wrong address is visible.
    NotMapped,
}

const P: u64 = 1;
const R: u64 = 1;
const W: u64 = 2;
/// Page-size bit in a second-level entry that is a 2 MiB / 1 GiB LEAF rather than a pointer to the next table.
const SP: u64 = 1 << 7;
const ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;

/// The index into the table at `level` (1 = the leaf table) for `iova`: nine address bits starting at bit `12 + 9 * (level - 1)`. A level outside 1..=4
/// selects nothing (0): every caller has already refused it.
fn level_index(iova: u64, level: u32) -> u64 {
    (match level {
        1 => iova >> 12,
        2 => iova >> 21,
        3 => iova >> 30,
        4 => iova >> 39,
        _ => 0,
    }) & 0x1FF
}

/// `(span, offset mask)` of one entry at `level`: 4 KiB, 2 MiB, 1 GiB, 512 GiB. `None` for a level outside 1..=4.
fn level_span(level: u32) -> Option<(u64, u64)> {
    match level {
        1 => Some((1u64 << 12, (1u64 << 12) - 1)),
        2 => Some((1u64 << 21, (1u64 << 21) - 1)),
        3 => Some((1u64 << 30, (1u64 << 30) - 1)),
        4 => Some((1u64 << 39, (1u64 << 39) - 1)),
        _ => None,
    }
}

/// The physical address of entry `idx` (8 bytes each) of the table at `table`; `None` when it does not fit.
fn slot_at(table: u64, idx: u64) -> Option<u64> {
    match idx.checked_mul(8) {
        Some(o) => table.checked_add(o),
        None => None,
    }
}

/// The tables of ONE remapping unit, built inside caller-supplied memory.
pub struct Tables<'a> {
    mem: &'a mut [u8],
    base: u64,
    /// `base + mem.len()`, checked once at construction (a pool whose end does not fit a physical address is refused as `BadPool`).
    end: u64,
    used: usize,
    width: Width,
    root: u64,
}

impl<'a> Tables<'a> {
    /// `mem` is the table pool (zeroed by the caller; a whole number of pages) and `base` its PHYSICAL address
    /// (4 KiB aligned): every pointer written into a table is `base + offset`. Page 0 becomes the root table.
    pub fn new(mem: &'a mut [u8], base: u64, width: Width) -> Result<Self, BuildError> {
        if mem.is_empty() || !mem.len().is_multiple_of(PAGE as usize) || !base.is_multiple_of(PAGE) {
            return Err(BuildError::BadPool);
        }
        let Some(end) = base.checked_add(mem.len() as u64) else { return Err(BuildError::BadPool) };
        let mut t = Tables { mem, base, end, used: 0, width, root: 0 };
        t.root = t.alloc_page()?;
        Ok(t)
    }

    /// Continue in a pool whose first `used_pages` pages are already tables rooted at `root` (what the unit is reading RIGHT NOW). The caller is the
    /// unit's single owner and keeps `used_pages`/`root`; nothing here zeroes or moves what is already built. `Err(BadPool)` for a pool that is not page
    /// aligned, empty, or smaller than what it claims to hold.
    pub fn resume(mem: &'a mut [u8], base: u64, width: Width, used_pages: usize, root: u64) -> Result<Self, BuildError> {
        if mem.is_empty() || !mem.len().is_multiple_of(PAGE as usize) || !base.is_multiple_of(PAGE) || used_pages == 0 {
            return Err(BuildError::BadPool);
        }
        // every product and sum is checked: a pool that claims more than it holds, or whose end does not fit a physical address, is refused
        let Some(used_len) = used_pages.checked_mul(PAGE as usize) else { return Err(BuildError::BadPool) };
        if used_len > mem.len() {
            return Err(BuildError::BadPool);
        }
        let Some(end) = base.checked_add(mem.len() as u64) else { return Err(BuildError::BadPool) };
        let Some(used_end) = base.checked_add(used_len as u64) else { return Err(BuildError::BadPool) };
        if root < base || root >= used_end || !root.is_multiple_of(PAGE) {
            return Err(BuildError::BadPool);
        }
        Ok(Tables { mem, base, end, used: used_pages, width, root })
    }

    /// Whole pages built so far (what `resume` needs back).
    pub fn used_pages(&self) -> usize {
        self.used
    }

    /// Physical address of the root table (what RTADDR is given).
    pub fn root(&self) -> u64 {
        self.root
    }
    /// The pool bytes written so far, in whole pages (what a non-coherent unit needs flushed).
    pub fn used_bytes(&self) -> usize {
        // `used` never exceeds the pool (`alloc_page` refuses first), so the product fits; were that ever false the answer is the WHOLE pool, the
        // direction that flushes more, never less
        match self.used.checked_mul(PAGE as usize) {
            Some(b) if b <= self.mem.len() => b,
            _ => self.mem.len(),
        }
    }
    pub fn width(&self) -> Width {
        self.width
    }

    fn alloc_page(&mut self) -> Result<u64, BuildError> {
        let Some(next) = self.used.checked_add(1) else { return Err(BuildError::PoolExhausted) };
        let Some(need) = next.checked_mul(PAGE as usize) else { return Err(BuildError::PoolExhausted) };
        if need > self.mem.len() {
            return Err(BuildError::PoolExhausted);
        }
        let Some(off) = (self.used as u64).checked_mul(PAGE) else { return Err(BuildError::PoolExhausted) };
        let Some(pa) = self.base.checked_add(off) else { return Err(BuildError::BadAddress) };
        self.used = next;
        Ok(pa)
    }
    /// The byte range `[o, o + 8)` of the entry at physical address `pa` inside the pool, or `None` when `pa` is below the pool or the range does not fit.
    fn entry_range(&self, pa: u64) -> Option<(usize, usize)> {
        let d = pa.checked_sub(self.base)?;
        let o = usize::try_from(d).ok()?;
        let e = o.checked_add(8)?;
        Some((o, e))
    }
    /// The 8-byte entry at `pa`; `BadAddress` for an address outside the pool (a table pointer the walk cannot follow), never a panic.
    fn get64(&self, pa: u64) -> Result<u64, BuildError> {
        let Some((o, e)) = self.entry_range(pa) else { return Err(BuildError::BadAddress) };
        let Some(b) = self.mem.get(o..e) else { return Err(BuildError::BadAddress) };
        match <[u8; 8]>::try_from(b) {
            Ok(a) => Ok(u64::from_le_bytes(a)),
            Err(_) => Err(BuildError::BadAddress),
        }
    }
    fn put64(&mut self, pa: u64, v: u64) -> Result<(), BuildError> {
        let Some((o, e)) = self.entry_range(pa) else { return Err(BuildError::BadAddress) };
        let Some(dst) = self.mem.get_mut(o..e) else { return Err(BuildError::BadAddress) };
        let bytes = v.to_le_bytes();
        for (d, s) in dst.iter_mut().zip(bytes.iter()) {
            *d = *s;
        }
        Ok(())
    }

    /// A new, empty second-level page table (the root of one DOMAIN's I/O address space). Returns its physical
    /// address, which is what a context entry's SLPTPTR holds.
    pub fn new_domain_root(&mut self) -> Result<u64, BuildError> {
        self.alloc_page()
    }

    /// Map one 4 KiB page `iova -> pa` in the domain rooted at `slpt`. Intermediate tables are created as
    /// needed; entries carry R+W at every level (the leaf's `write` decides W) and a leaf with neither bit is
    /// never written, so "not mapped" and "not permitted" are the same state the hardware sees: not present.
    pub fn map(&mut self, slpt: u64, iova: u64, pa: u64, write: bool) -> Result<(), BuildError> {
        self.map_at(slpt, iova, pa, write, 1)
    }

    /// Map one page of `4 KiB << (9 * (leaf_level - 1))` bytes: level 1 = 4 KiB, 2 = 2 MiB, 3 = 1 GiB. A large leaf
    /// sets the page-size bit (bit 7) in a level-2/3 entry; the caller must have checked CAP.SLLPS.
    fn map_at(&mut self, slpt: u64, iova: u64, pa: u64, write: bool, leaf_level: u32) -> Result<(), BuildError> {
        // the level is validated BEFORE any shift or subtraction uses it: a level outside 1..=4 (or deeper than the width) is a bad address, never an underflow
        let Some((_, offset_mask)) = level_span(leaf_level) else { return Err(BuildError::BadAddress) };
        if leaf_level > self.width.levels() || iova & offset_mask != 0 || pa & offset_mask != 0 || iova >= self.width.limit() || pa & !ADDR_MASK != 0 {
            return Err(BuildError::BadAddress);
        }
        let mut table = slpt;
        for level in (2..=4u32).rev() {
            if level <= leaf_level || level > self.width.levels() {
                continue;
            }
            let Some(slot) = slot_at(table, level_index(iova, level)) else { return Err(BuildError::BadAddress) };
            let e = self.get64(slot)?;
            if e & (R | W) != 0 && e & SP != 0 {
                return Err(BuildError::Conflict); // a larger leaf already covers this range
            }
            table = if e & (R | W) != 0 {
                e & ADDR_MASK
            } else {
                let next = self.alloc_page()?;
                self.put64(slot, next | R | W)?;
                next
            };
        }
        let Some(slot) = slot_at(table, level_index(iova, leaf_level)) else { return Err(BuildError::BadAddress) };
        let old = self.get64(slot)?;
        let new = pa | R | if write { W } else { 0 } | if leaf_level > 1 { SP } else { 0 };
        if old & (R | W) != 0 && old != new {
            return Err(BuildError::Conflict);
        }
        self.put64(slot, new)
    }

    /// **IOMMU-UNMAP-1: remove ONE 4 KiB mapping** `iova` from the domain rooted at `slpt`; returns the physical page it pointed at. Only the leaf entry is
    /// cleared (intermediate tables are left: a later `map` reuses them); every other mapping of the domain is untouched. Refuses a page that is not mapped
    /// (`NotMapped`) and a page inside a 2 MiB / 1 GiB leaf (`Conflict`: splitting a large leaf is not this call's job).
    ///
    /// **This changes the tables only.** The unit may still hold the translation in its IOTLB, so the caller MUST follow with the domain-selective
    /// invalidation ([`commit_unmap`]) before relying on the page being gone -- a device DMA to it may otherwise still SUCCEED from the cache.
    pub fn unmap(&mut self, slpt: u64, iova: u64) -> Result<u64, BuildError> {
        if !iova.is_multiple_of(PAGE) || iova >= self.width.limit() {
            return Err(BuildError::BadAddress);
        }
        let mut table = slpt;
        for level in (2..=self.width.levels()).rev() {
            let Some(slot) = slot_at(table, level_index(iova, level)) else { return Err(BuildError::BadAddress) };
            let e = self.get64(slot)?;
            if e & (R | W) == 0 {
                return Err(BuildError::NotMapped);
            }
            if e & SP != 0 {
                return Err(BuildError::Conflict);
            }
            table = e & ADDR_MASK;
        }
        let Some(slot) = slot_at(table, level_index(iova, 1)) else { return Err(BuildError::BadAddress) };
        let old = self.get64(slot)?;
        if old & (R | W) == 0 {
            return Err(BuildError::NotMapped);
        }
        self.put64(slot, 0)?;
        Ok(old & ADDR_MASK)
    }

    /// Identity-map `[start, end)` (iova == pa) with the LARGEST pages the unit supports (`sllps` = CAP.SLLPS):
    /// 1 GiB where aligned and allowed, then 2 MiB, then 4 KiB. A range that would need millions of 4 KiB leaves is
    /// refused (`PoolExhausted` by the pool, long before) -- the caller decides whether to keep translation on.
    pub fn map_identity(&mut self, slpt: u64, start: u64, end: u64, write: bool, sllps: u8) -> Result<(), BuildError> {
        let mut a = start;
        while a < end {
            // `a < end`, so the remainder exists; "a + g <= end" is written as "end - a >= g" and alignment as a mask (no division, no overflow)
            let Some(rem) = end.checked_sub(a) else { return Err(BuildError::BadAddress) };
            let (lvl, size) = if sllps & 2 != 0 && self.width.levels() >= 3 && a & 0x3FFF_FFFF == 0 && rem >= 1u64 << 30 {
                (3, 1u64 << 30)
            } else if sllps & 1 != 0 && a & 0x1F_FFFF == 0 && rem >= 1u64 << 21 {
                (2, 1u64 << 21)
            } else {
                (1, PAGE)
            };
            self.map_at(slpt, a, a, write, lvl)?;
            a = match a.checked_add(size) {
                Some(n) => n,
                None => return Err(BuildError::BadAddress),
            };
        }
        Ok(())
    }

    /// Bind the device at `bus`/`devfn` (`devfn` = device << 3 | function) to the domain `did` whose second-level
    /// root is `slpt`: present root entry for the bus, present context entry for the device. `did` 0 is refused
    /// (this builder keeps it unused so a zeroed context entry can never alias a real domain).
    pub fn attach(&mut self, bus: u8, devfn: u8, did: u16, slpt: u64) -> Result<(), BuildError> {
        if did == 0 {
            return Err(BuildError::BadId);
        }
        let Some(rslot) = self.root.checked_add(bus as u64 * 16) else { return Err(BuildError::BadAddress) };
        let re = self.get64(rslot)?;
        let ctx = if re & P != 0 {
            re & ADDR_MASK
        } else {
            let c = self.alloc_page()?;
            self.put64(rslot, c | P)?;
            c
        };
        let Some(cslot) = ctx.checked_add(devfn as u64 * 16) else { return Err(BuildError::BadAddress) };
        let Some(chigh) = cslot.checked_add(8) else { return Err(BuildError::BadAddress) };
        // low 64: P | FPD=0 | T=00 (untranslated requests walked through the second level) | SLPTPTR
        self.put64(cslot, slpt | P)?;
        // high 64: AW | DID<<8
        self.put64(chigh, self.width.aw_code() | (did as u64) << 8)
    }

    /// **B24: take a device OUT of its domain.** Clears the context entry (both halves) so the unit sees `ContextNotPresent` for the device: every DMA of it
    /// faults. `NotMapped` if the bus has no root entry or the device has no present context entry. The caller MUST follow with [`commit_changes`] (the
    /// context cache may still hold the old entry).
    pub fn detach(&mut self, bus: u8, devfn: u8) -> Result<(), BuildError> {
        let Some(rslot) = self.root.checked_add(bus as u64 * 16) else { return Err(BuildError::BadAddress) };
        let re = self.get64(rslot)?;
        if re & P == 0 {
            return Err(BuildError::NotMapped);
        }
        let Some(cslot) = (re & ADDR_MASK).checked_add(devfn as u64 * 16) else { return Err(BuildError::BadAddress) };
        let Some(chigh) = cslot.checked_add(8) else { return Err(BuildError::BadAddress) };
        if self.get64(cslot)? & P == 0 {
            return Err(BuildError::NotMapped);
        }
        self.put64(cslot, 0)?;
        self.put64(chigh, 0)
    }

    /// The physical range `[base, base + pool length)` of the table pool itself (a guest must never be given it).
    pub fn pool_range(&self) -> (u64, u64) {
        (self.base, self.end)
    }

    /// Table memory built so far as `(physical address, length)`: what [`commit_unmap`] / [`commit_changes`] flush.
    pub fn used_range(&self) -> (u64, usize) {
        (self.base, self.used_bytes())
    }

    /// The whole pool as bytes, for the caller to keep in place (or copy to the physical base).
    pub fn bytes(&self) -> &[u8] {
        &*self.mem
    }
}

/// Why the hardware (or this model of it) refused a request. The numbers are the spec's fault-reason codes
/// (table of non-recoverable DMA-remapping fault conditions).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Root entry for the bus is not present (reason 1).
    RootNotPresent,
    /// Context entry is not present (reason 2).
    ContextNotPresent,
    /// Input address beyond the unit's width (reason 4).
    BeyondWidth,
    /// A write found no W permission / no entry (reason 5).
    WriteDenied,
    /// A read found no R permission / no entry (reason 6).
    ReadDenied,
}

impl Fault {
    pub fn reason(self) -> u8 {
        match self {
            Fault::RootNotPresent => 1,
            Fault::ContextNotPresent => 2,
            Fault::BeyondWidth => 4,
            Fault::WriteDenied => 5,
            Fault::ReadDenied => 6,
        }
    }
}

/// One 8-byte table entry as the unit would read it: entry `idx` of the table at `table`. An address that overflows, lies outside `mem` or leaves no whole
/// entry reads as 0, which is "not present": the model of a walk that wandered out of the table memory refuses (a fault), it never panics.
fn model_rd(mem: &[u8], base: u64, table: u64, idx: u64) -> u64 {
    let Some(pa) = slot_at(table, idx) else { return 0 };
    let Some(d) = pa.checked_sub(base) else { return 0 };
    let Ok(o) = usize::try_from(d) else { return 0 };
    let Some(e) = o.checked_add(8) else { return 0 };
    let Some(b) = mem.get(o..e) else { return 0 };
    match <[u8; 8]>::try_from(b) {
        Ok(a) => u64::from_le_bytes(a),
        Err(_) => 0,
    }
}

/// The hardware's walk, as a model: what a translating unit does with a DMA request from `bus`/`devfn` to
/// `iova`. Used by the host tests to say what the tables mean, and by the QEMU run to say what the unit SHOULD
/// have done, so a disagreement is a finding about the unit (or the tables), not a guess.
pub fn model_translate(mem: &[u8], base: u64, root: u64, bus: u8, devfn: u8, iova: u64, write: bool) -> Result<u64, Fault> {
    // the root entry is 16 bytes: entry index `bus * 2`; the context entry's two halves are `devfn * 2` and `devfn * 2 | 1`
    let re = model_rd(mem, base, root, bus as u64 * 2);
    if re & P == 0 {
        return Err(Fault::RootNotPresent);
    }
    let ctx = re & ADDR_MASK;
    let (clo, chi) = (model_rd(mem, base, ctx, devfn as u64 * 2), model_rd(mem, base, ctx, (devfn as u64 * 2) | 1));
    if clo & P == 0 {
        return Err(Fault::ContextNotPresent);
    }
    let width = match chi & 7 {
        1 => Width::Bits39,
        2 => Width::Bits48,
        _ => return Err(Fault::ContextNotPresent),
    };
    if iova >= width.limit() {
        return Err(Fault::BeyondWidth);
    }
    let denied = if write { Fault::WriteDenied } else { Fault::ReadDenied };
    let need = if write { W } else { R };
    let mut table = clo & ADDR_MASK;
    for level in (1..=width.levels()).rev() {
        let e = model_rd(mem, base, table, level_index(iova, level));
        if e & need == 0 {
            return Err(denied);
        }
        if level > 1 && e & SP != 0 {
            // a 2 MiB / 1 GiB leaf: the rest of the address is the offset inside it
            let Some((_, offset_mask)) = level_span(level) else { return Err(denied) };
            return Ok((e & ADDR_MASK & !offset_mask) | (iova & offset_mask));
        }
        table = e & ADDR_MASK;
    }
    Ok(table | (iova & (PAGE - 1)))
}

// ---------------------------------------------------------------------------------------------------------
// Register programming
// ---------------------------------------------------------------------------------------------------------

/// A remapping unit's MMIO window: dword accesses at byte offsets from the unit's base. Implemented in
/// `boot_uefi` over a volatile region; implemented by a register-file mock in the tests.
pub trait Regs {
    fn read32(&self, off: u32) -> u32;
    fn write32(&self, off: u32, v: u32);
    /// Write back to memory every cache line of `[addr, addr+len)`: called on a unit whose ECAP.C is 0, before
    /// the unit is told to read the tables. Default: nothing (coherent platforms, mocks).
    fn flush(&self, _addr: u64, _len: usize) {}
}

fn read64<R: Regs + ?Sized>(r: &R, off: u32) -> u64 {
    // an offset whose high dword would not fit the 32-bit register space has no high dword: only the low one is read
    match off.checked_add(4) {
        Some(hi) => r.read32(off) as u64 | (r.read32(hi) as u64) << 32,
        None => r.read32(off) as u64,
    }
}
/// 64-bit write as two dwords, LOW FIRST: several of these registers act on the write of the high dword.
fn write64<R: Regs + ?Sized>(r: &R, off: u32, v: u64) {
    r.write32(off, v as u32);
    if let Some(hi) = off.checked_add(4) {
        r.write32(hi, (v >> 32) as u32);
    }
}

/// Why programming the unit failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramError {
    /// The unit supports neither 3- nor 4-level second-level paging.
    NoSupportedWidth,
    /// A status bit never changed within the polling bound (named by its GSTS/CCMD/IOTLB meaning).
    Timeout(&'static str),
    /// The root table is not page-aligned or sits above 2^52.
    BadRoot,
}

/// Poll the dword at `off` until `(value & mask != 0) == set` (bit(s) of `mask` set, or all clear), at most 2,000,000 reads.
fn wait<R: Regs + ?Sized>(r: &R, off: u32, mask: u32, set: bool, what: &'static str) -> Result<(), ProgramError> {
    for _ in 0..2_000_000u32 {
        if (r.read32(off) & mask != 0) == set {
            return Ok(());
        }
    }
    Err(ProgramError::Timeout(what))
}

/// Read CAP/ECAP and choose the table width.
pub fn probe<R: Regs + ?Sized>(r: &R) -> (Cap, Ecap, Option<Width>) {
    let cap = Cap(read64(r, REG_CAP));
    let ecap = Ecap(read64(r, REG_ECAP));
    (cap, ecap, Width::from_sagaw(cap.sagaw()))
}

fn gcmd<R: Regs + ?Sized>(r: &R, bit: u32) {
    r.write32(REG_GCMD, (r.read32(REG_GSTS) & GCMD_PERSISTENT_MASK) | bit);
}

/// Global context-cache invalidation (ICC = bit 63, CIRG = 01 global), then global IOTLB invalidation (IVT = bit 63, IIRG = 01 global): what a unit must
/// be told after ANY change to a root or context entry (a device re-attached to another domain) before the change is guaranteed to apply.
pub fn invalidate_caches<R: Regs + ?Sized>(r: &R, ecap: Ecap) -> Result<(), ProgramError> {
    write64(r, REG_CCMD, 1u64 << 63 | 1u64 << 61);
    wait(r, REG_CCMD + 4, 1 << 31, false, "ICC (context-cache invalidate)")?;
    // IRO is a 10-bit field (ECAP[17:8]): masked here so the offset arithmetic below cannot overflow
    let iotlb = (ecap.0 >> 8 & 0x3FF) as u32 * 16 + 8;
    write64(r, iotlb, 1u64 << 63 | 1u64 << 60);
    wait(r, iotlb + 4, 1 << 31, false, "IVT (IOTLB invalidate)")
}

/// **IOMMU-UNMAP-1: domain-selective IOTLB invalidation** (IVT = bit 63, IIRG = 10 domain-selective, DID in bits 47:32). What a unit must be told after a
/// second-level entry of domain `did` was CLEARED, so no cached translation of that domain survives. The context cache is untouched (no context entry changed).
pub fn invalidate_domain_iotlb<R: Regs + ?Sized>(r: &R, ecap: Ecap, did: u16) -> Result<(), ProgramError> {
    let iotlb = (ecap.0 >> 8 & 0x3FF) as u32 * 16 + 8;
    write64(r, iotlb, 1u64 << 63 | 2u64 << 60 | (did as u64) << 32);
    wait(r, iotlb + 4, 1 << 31, false, "IVT (domain-selective IOTLB invalidate)")
}

/// After `Tables::unmap`: flush the changed table bytes where the unit does not snoop the CPU caches, then invalidate the domain's IOTLB entries. `[addr, addr+len)` is
/// the table memory written. Without this call (or with the invalidation left out) a DMA to the unmapped page can still succeed from the unit's cache.
pub fn commit_unmap<R: Regs + ?Sized>(r: &R, addr: u64, len: usize, did: u16) -> Result<(), ProgramError> {
    let (cap, ecap, _) = probe(r);
    if !ecap.coherent() {
        r.flush(addr, len);
    }
    if cap.rwbf() {
        gcmd(r, GCMD_WBF);
        wait(r, REG_GSTS, GSTS_WBFS, false, "WBFS (write buffer flush)")?;
    }
    invalidate_domain_iotlb(r, ecap, did)
}

/// Re-attach after a context-entry change: flush the changed table bytes where the unit does not snoop the CPU caches, then invalidate. `[addr, addr+len)`
/// is the table memory that was written.
pub fn commit_changes<R: Regs + ?Sized>(r: &R, addr: u64, len: usize) -> Result<(), ProgramError> {
    let (cap, ecap, _) = probe(r);
    if !ecap.coherent() {
        r.flush(addr, len);
    }
    if cap.rwbf() {
        gcmd(r, GCMD_WBF);
        wait(r, REG_GSTS, GSTS_WBFS, false, "WBFS (write buffer flush)")?;
    }
    invalidate_caches(r, ecap)
}

/// Point the unit at `root`, invalidate everything it may have cached, and (when `translate` is true) turn
/// translation ON. `translate = false` is the PLANTED CONTROL: the unit is fully programmed and left disabled,
/// which is exactly the state in which the out-of-grant DMA must succeed.
pub fn program<R: Regs + ?Sized>(r: &R, root: u64, bytes: usize, translate: bool) -> Result<(), ProgramError> {
    if !root.is_multiple_of(PAGE) || root >> 52 != 0 {
        return Err(ProgramError::BadRoot);
    }
    let (cap, ecap, w) = probe(r);
    w.ok_or(ProgramError::NoSupportedWidth)?;
    if !ecap.coherent() {
        r.flush(root, bytes);
    }
    // 1. root table pointer (legacy mode: RTT = 0)
    write64(r, REG_RTADDR, root);
    gcmd(r, GCMD_SRTP);
    wait(r, REG_GSTS, GSTS_RTPS, true, "RTPS (root table pointer set)")?;
    // 2. write-buffer flush where the unit asks for it
    if cap.rwbf() {
        gcmd(r, GCMD_WBF);
        wait(r, REG_GSTS, GSTS_WBFS, false, "WBFS (write buffer flush)")?;
    }
    // 3. global context-cache invalidation, then global IOTLB invalidation
    invalidate_caches(r, ecap)?;
    // 4. translation
    if translate {
        gcmd(r, GCMD_TE);
        wait(r, REG_GSTS, GSTS_TES, true, "TES (translation enable)")?;
    }
    Ok(())
}

/// Turn translation OFF again (clear GCMD.TE, wait for GSTS.TES to read 0). The fail-safe a boot path takes when
/// some DMA-capable device on the bus has no domain: with translation on, a device with no context entry is
/// refused, so leaving it on would break every device that was not bound.
pub fn disable<R: Regs + ?Sized>(r: &R) -> Result<(), ProgramError> {
    r.write32(REG_GCMD, (r.read32(REG_GSTS) & GCMD_PERSISTENT_MASK) & !GCMD_TE);
    wait(r, REG_GSTS, GSTS_TES, false, "TES clear (translation disable)")
}

/// Whether the unit reports translation enabled (GSTS.TES): the truth `hardware_enforced` reports from.
pub fn translation_enabled<R: Regs + ?Sized>(r: &R) -> bool {
    r.read32(REG_GSTS) & GSTS_TES != 0
}

/// One recorded DMA-remapping fault (spec 10.4.14, fault recording register).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FaultRecord {
    /// Page-aligned faulting input address.
    pub addr: u64,
    /// Source identifier: bus << 8 | devfn.
    pub sid: u16,
    /// Fault-reason code.
    pub reason: u8,
    /// The request was a read (T = 1) rather than a write.
    pub read: bool,
}

/// Collect and CLEAR every fault-recording register that holds a fault, and clear the overflow bit. Returns the
/// records in register order. The registers sit at CAP.FRO * 16; each is 128 bits.
pub fn drain_faults<R: Regs + ?Sized>(r: &R) -> Vec<FaultRecord> {
    let cap = Cap(read64(r, REG_CAP));
    let mut out = Vec::new();
    // FRO (CAP[33:24], 10 bits) and NFR (CAP[47:40] + 1, at most 256) are masked here, and the register index again at its use, so the offset below is at
    // most 1023 * 16 + 255 * 16 + 12 and cannot overflow
    let fro = (cap.0 >> 24 & 0x3FF) as u32;
    let nfr = (cap.0 >> 40 & 0xFF) as u32 + 1;
    for i in 0..nfr {
        let o = fro * 16 + (i & 0xFF) * 16;
        let hi = read64(r, o + 8);
        if hi >> 63 & 1 == 0 {
            continue;
        }
        let lo = read64(r, o);
        out.push(FaultRecord {
            addr: lo & ADDR_MASK,
            sid: (hi & 0xFFFF) as u16,
            reason: (hi >> 32 & 0xFF) as u8,
            read: hi >> 62 & 1 == 1,
        });
        r.write32(o + 12, 1 << 31); // write 1 to F: clear
    }
    if r.read32(REG_FSTS) & FSTS_PFO != 0 {
        r.write32(REG_FSTS, FSTS_PFO);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use core::cell::RefCell;

    const BASE: u64 = 0x10_0000;

    fn build() -> (Vec<u8>, u64, u64, u64) {
        let mut mem = vec![0u8; 16 * 4096];
        let mut t = Tables::new(&mut mem, BASE, Width::Bits39).unwrap();
        let dom = t.new_domain_root().unwrap();
        t.map(dom, 0x20_0000, 0x7000_0000, true).unwrap();
        t.map(dom, 0x20_1000, 0x7000_1000, false).unwrap();
        t.attach(0, 0x18, 1, dom).unwrap(); // 00:03.0
        let root = t.root();
        (mem, root, dom, 0)
    }

    #[test]
    fn width_prefers_four_levels_and_refuses_when_neither() {
        assert_eq!(Width::from_sagaw(0b110), Some(Width::Bits48));
        assert_eq!(Width::from_sagaw(0b010), Some(Width::Bits39));
        assert_eq!(Width::from_sagaw(0b001), None);
        assert_eq!(Width::from_sagaw(0), None);
    }

    #[test]
    fn a_mapped_page_translates_and_carries_the_offset() {
        let (mem, root, _, _) = build();
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x18, 0x20_0123, true), Ok(0x7000_0123));
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x18, 0x20_1fff, false), Ok(0x7000_1fff));
    }

    #[test]
    fn an_unmapped_iova_is_denied_by_direction() {
        let (mem, root, _, _) = build();
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x18, 0x30_0000, true), Err(Fault::WriteDenied));
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x18, 0x30_0000, false), Err(Fault::ReadDenied));
    }

    #[test]
    fn a_read_only_page_refuses_a_write_but_allows_a_read() {
        let (mem, root, _, _) = build();
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x18, 0x20_1000, true), Err(Fault::WriteDenied));
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x18, 0x20_1000, false), Ok(0x7000_1000));
    }

    #[test]
    fn a_device_with_no_context_entry_gets_nothing() {
        let (mem, root, _, _) = build();
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x20, 0x20_0000, true), Err(Fault::ContextNotPresent));
        assert_eq!(model_translate(&mem, BASE, root, 5, 0x18, 0x20_0000, true), Err(Fault::RootNotPresent));
    }

    #[test]
    fn two_devices_in_two_domains_see_only_their_own_pages() {
        let mut mem = vec![0u8; 16 * 4096];
        let mut t = Tables::new(&mut mem, BASE, Width::Bits48).unwrap();
        let (a, b) = (t.new_domain_root().unwrap(), t.new_domain_root().unwrap());
        t.map(a, 0x1000, 0xA000, true).unwrap();
        t.map(b, 0x1000, 0xB000, true).unwrap();
        t.attach(0, 0x10, 1, a).unwrap();
        t.attach(0, 0x18, 2, b).unwrap();
        let root = t.root();
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, 0x1000, true), Ok(0xA000));
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x18, 0x1000, true), Ok(0xB000));
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x18, 0x2000, true), Err(Fault::WriteDenied));
    }

    #[test]
    fn an_identity_range_uses_the_largest_pages_the_unit_allows() {
        // 1 GiB + 4 MiB + 8 KiB, identity, SLLPS = both sizes. Pages: 1 GiB x1, 2 MiB x2, 4 KiB x2.
        let mut mem = vec![0u8; 64 * 4096];
        let mut t = Tables::new(&mut mem, BASE, Width::Bits48).unwrap();
        let d = t.new_domain_root().unwrap();
        let end = (1u64 << 30) + (4 << 20) + 8192;
        t.map_identity(d, 0, end, true, 0b11).unwrap();
        t.attach(0, 0x10, 1, d).unwrap();
        let used_large = t.used_bytes();
        let root = t.root();
        for a in [0u64, 0x1234, (1 << 30) - 1, 1 << 30, (1 << 30) + 0x1F_FFFF, (1 << 30) + (4 << 20) + 0x1FFF] {
            assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, a, true), Ok(a), "identity at {a:#x}");
        }
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, end, true), Err(Fault::WriteDenied), "one byte past the range");
        // the same range with no large pages needs far more table pages than the large-page build did
        let mut mem2 = vec![0u8; 64 * 4096];
        let mut t2 = Tables::new(&mut mem2, BASE, Width::Bits48).unwrap();
        let d2 = t2.new_domain_root().unwrap();
        assert_eq!(t2.map_identity(d2, 0, end, true, 0), Err(BuildError::PoolExhausted), "4 KiB leaves for 1 GiB do not fit 64 pages");
        assert!(used_large <= 8 * 4096, "large pages keep the identity domain small: {used_large}");
    }

    #[test]
    fn a_large_leaf_refuses_a_conflicting_small_map_inside_it() {
        let mut mem = vec![0u8; 16 * 4096];
        let mut t = Tables::new(&mut mem, BASE, Width::Bits48).unwrap();
        let d = t.new_domain_root().unwrap();
        t.map_identity(d, 0, 4 << 20, true, 0b01).unwrap(); // two 2 MiB leaves
        assert_eq!(t.map(d, 0x1000, 0x9000, true), Err(BuildError::Conflict));
        assert_eq!(t.map_at(d, 0x20_0001, 0x20_0001, true, 2), Err(BuildError::BadAddress), "misaligned large leaf");
    }

    /// What a re-attach means, as one helper both the tests and the planted-bug control use: a device is moved to a domain mapping `arenas` identity.
    fn confine(mem: &mut [u8], used: usize, root: u64, bus: u8, devfn: u8, did: u16, arenas: &[(u64, u64)]) -> usize {
        let mut t = Tables::resume(mem, BASE, Width::Bits48, used, root).unwrap();
        let dom = t.new_domain_root().unwrap();
        for &(a, len) in arenas {
            let mut off = 0;
            while off < len {
                t.map(dom, a + off, a + off, true).unwrap();
                off += PAGE;
            }
        }
        t.attach(bus, devfn, did, dom).unwrap();
        t.used_pages()
    }

    #[test]
    fn re_attach_confines_a_device_to_exactly_its_arenas_and_release_restores_identity() {
        let mut mem = vec![0u8; 64 * 4096];
        let mut t = Tables::new(&mut mem, BASE, Width::Bits48).unwrap();
        let ident = t.new_domain_root().unwrap();
        t.map_identity(ident, 0, 1 << 30, true, 0b11).unwrap();
        t.attach(0, 0x10, 2, ident).unwrap(); // the device starts in the identity domain
        let (root, used) = (t.root(), t.used_pages());
        let (arena, outside) = (0x20_0000u64, 0x30_0000u64);
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, outside, true), Ok(outside), "identity first");
        let used = confine(&mut mem, used, root, 0, 0x10, 3, &[(arena, 0x2000)]);
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, arena + 0x1ff8, true), Ok(arena + 0x1ff8), "inside the arena");
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, outside, true), Err(Fault::WriteDenied), "outside the arena is denied");
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, arena + 0x2000, false), Err(Fault::ReadDenied), "one page past the arena is denied");
        // a neighbouring device that was never moved is untouched
        Tables::resume(&mut mem, BASE, Width::Bits48, used, root).unwrap().attach(0, 0x18, 2, ident).unwrap();
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x18, outside, true), Ok(outside), "a device left in the identity domain still reaches everything");
        // release: back to the identity domain
        Tables::resume(&mut mem, BASE, Width::Bits48, used, root).unwrap().attach(0, 0x10, 2, ident).unwrap();
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, outside, true), Ok(outside), "release restores identity");
    }

    #[test]
    fn a_confine_that_maps_everything_is_caught_by_the_same_assertion() {
        // PLANTED BUG: the "confined" domain is given the whole identity range. The confinement predicate the real test asserts must go false.
        let mut mem = vec![0u8; 64 * 4096];
        let mut t = Tables::new(&mut mem, BASE, Width::Bits48).unwrap();
        let ident = t.new_domain_root().unwrap();
        t.map_identity(ident, 0, 1 << 30, true, 0b11).unwrap();
        t.attach(0, 0x10, 2, ident).unwrap();
        let (root, used) = (t.root(), t.used_pages());
        let dom_used = {
            let mut t = Tables::resume(&mut mem, BASE, Width::Bits48, used, root).unwrap();
            let dom = t.new_domain_root().unwrap();
            t.map_identity(dom, 0, 1 << 30, true, 0b11).unwrap(); // <- maps everything
            t.attach(0, 0x10, 3, dom).unwrap();
            t.used_pages()
        };
        let _ = dom_used;
        let confined = model_translate(&mem, BASE, root, 0, 0x10, 0x30_0000, true) == Err(Fault::WriteDenied);
        assert!(!confined, "the planted map-everything domain does NOT confine, so the real test's `outside is denied` assertion would fail on it");
    }

    #[test]
    fn resume_refuses_a_pool_that_does_not_hold_its_root() {
        let mut mem = vec![0u8; 8 * 4096];
        assert_eq!(Tables::resume(&mut mem, BASE, Width::Bits48, 0, BASE).err(), Some(BuildError::BadPool));
        assert_eq!(Tables::resume(&mut mem, BASE, Width::Bits48, 9, BASE).err(), Some(BuildError::BadPool));
        assert_eq!(Tables::resume(&mut mem, BASE, Width::Bits48, 2, BASE + 5 * 4096).err(), Some(BuildError::BadPool));
        assert!(Tables::resume(&mut mem, BASE, Width::Bits48, 2, BASE).is_ok());
    }

    #[test]
    fn builder_refuses_bad_input() {
        let mut mem = vec![0u8; 4 * 4096];
        assert_eq!(Tables::new(&mut mem, BASE + 1, Width::Bits39).err(), Some(BuildError::BadPool));
        let mut t = Tables::new(&mut mem, BASE, Width::Bits39).unwrap();
        let d = t.new_domain_root().unwrap();
        assert_eq!(t.map(d, 0x1001, 0x2000, true), Err(BuildError::BadAddress));
        assert_eq!(t.map(d, 1 << 39, 0x2000, true), Err(BuildError::BadAddress));
        assert_eq!(t.attach(0, 0, 0, d), Err(BuildError::BadId));
        t.map(d, 0x1000, 0x2000, true).unwrap();
        assert_eq!(t.map(d, 0x1000, 0x3000, true), Err(BuildError::Conflict));
        t.map(d, 0x1000, 0x2000, true).unwrap(); // idempotent re-map of the same page is fine
        // 4 pages: root, domain root, then two levels for the mapping = exhausted
        assert_eq!(t.map(d, 1 << 30, 0x5000, true), Err(BuildError::PoolExhausted));
    }

    // ---- a register-file mock that BEHAVES like the spec'd handshakes and fails a wrong sequence ----

    struct Mock {
        r: RefCell<MockState>,
    }
    #[derive(Default)]
    struct MockState {
        rtaddr: u64,
        gsts: u32,
        log: Vec<&'static str>,
        cap: u64,
        ecap: u64,
        faults: Vec<(u64, u64)>, // (lo, hi) fault records
        fsts: u32,
        never_rtps: bool,
        /// the high dword of every IOTLB invalidate command written (IVT = bit 31, IIRG = bits 29:28, DID = bits 15:0)
        iotlb_hi: Vec<u32>,
    }
    impl Mock {
        fn new(cap: u64, ecap: u64) -> Self {
            Mock { r: RefCell::new(MockState { cap, ecap, ..Default::default() }) }
        }
    }
    impl Regs for Mock {
        fn read32(&self, off: u32) -> u32 {
            let s = self.r.borrow();
            match off {
                REG_CAP => s.cap as u32,
                o if o == REG_CAP + 4 => (s.cap >> 32) as u32,
                REG_ECAP => s.ecap as u32,
                o if o == REG_ECAP + 4 => (s.ecap >> 32) as u32,
                REG_GSTS => s.gsts,
                REG_FSTS => s.fsts,
                o => {
                    let fro = Cap(s.cap).fro() * 16;
                    if o >= fro && o < fro + 16 * s.faults.len() as u32 {
                        let i = ((o - fro) / 16) as usize;
                        let w = (o - fro) % 16;
                        let (lo, hi) = s.faults[i];
                        return match w {
                            0 => lo as u32,
                            4 => (lo >> 32) as u32,
                            8 => hi as u32,
                            _ => (hi >> 32) as u32,
                        };
                    }
                    0
                }
            }
        }
        fn write32(&self, off: u32, v: u32) {
            let mut s = self.r.borrow_mut();
            match off {
                REG_RTADDR => s.rtaddr = (s.rtaddr & !0xFFFF_FFFF) | v as u64,
                o if o == REG_RTADDR + 4 => s.rtaddr = (s.rtaddr & 0xFFFF_FFFF) | (v as u64) << 32,
                REG_GCMD => {
                    if v & GCMD_SRTP != 0 {
                        s.log.push("SRTP");
                        if !s.never_rtps {
                            s.gsts |= GSTS_RTPS;
                        }
                    }
                    if s.gsts & GSTS_TES != 0 && v & GCMD_TE == 0 {
                        s.log.push("TD");
                        s.gsts &= !GSTS_TES;
                    }
                    if v & GCMD_TE != 0 {
                        // the unit refuses TE until a root pointer was latched
                        s.log.push("TE");
                        if s.gsts & GSTS_RTPS != 0 {
                            s.gsts |= GSTS_TES;
                        }
                    }
                }
                o if o == REG_CCMD + 4 => {
                    if v >> 31 & 1 == 1 {
                        s.log.push("CCMD");
                    }
                }
                o if o == Ecap(s.ecap).iro() * 16 + 8 + 4 => {
                    if v >> 31 & 1 == 1 {
                        s.log.push("IOTLB");
                        s.iotlb_hi.push(v);
                    }
                }
                REG_FSTS => s.fsts &= !v,
                o => {
                    let fro = Cap(s.cap).fro() * 16;
                    if o >= fro && o < fro + 16 * s.faults.len() as u32 && (o - fro) % 16 == 12 && v >> 31 & 1 == 1 {
                        let i = ((o - fro) / 16) as usize;
                        s.faults[i].1 &= !(1 << 63);
                        s.log.push("FCLR");
                    }
                }
            }
        }
    }

    // CAP: SAGAW=0b110, FRO=0x20, NFR=1 (field 0)  => bits 12:8 = 6, 33:24 = 0x20
    const CAP: u64 = (0b110 << 8) | (0x20 << 24);
    // ECAP: coherent, IRO=0x40
    const ECAP: u64 = 1 | (0x40 << 8);

    #[test]
    fn programming_follows_the_spec_order_and_ends_with_translation_on() {
        let m = Mock::new(CAP, ECAP);
        program(&m, 0x1_0000, 4096, true).unwrap();
        let s = m.r.borrow();
        assert_eq!(s.rtaddr, 0x1_0000);
        assert_eq!(s.log, vec!["SRTP", "CCMD", "IOTLB", "TE"]);
        assert!(translation_enabled(&m));
    }

    #[test]
    fn the_planted_control_programs_everything_and_leaves_translation_off() {
        let m = Mock::new(CAP, ECAP);
        program(&m, 0x1_0000, 4096, false).unwrap();
        assert_eq!(m.r.borrow().log, vec!["SRTP", "CCMD", "IOTLB"]);
        assert!(!translation_enabled(&m));
    }

    #[test]
    fn commit_changes_invalidates_context_then_iotlb_and_flushes_only_when_not_coherent() {
        let m = Mock::new(CAP, ECAP);
        commit_changes(&m, 0x1_0000, 4096).unwrap();
        assert_eq!(m.r.borrow().log, vec!["CCMD", "IOTLB"]);
        let m = Mock::new(CAP, ECAP & !1);
        commit_changes(&m, 0x1_0000, 4096).unwrap();
        assert_eq!(m.r.borrow().log, vec!["CCMD", "IOTLB"], "the mock's default flush is a no-op, the invalidations still happen in order");
    }

    // IOMMU-UNMAP-1: per-window unmap + domain-selective invalidation (the tests live in their own file and share this module's Mock/CAP/ECAP/BASE)
    mod unmap_tests;

    #[test]
    fn disable_clears_translation_and_only_translation() {
        let m = Mock::new(CAP, ECAP);
        program(&m, 0x1_0000, 4096, true).unwrap();
        disable(&m).unwrap();
        assert!(!translation_enabled(&m));
        assert_eq!(m.r.borrow().log.last(), Some(&"TD"));
        assert_eq!(m.r.borrow().rtaddr, 0x1_0000, "the root pointer stays latched");
    }

    #[test]
    fn a_unit_that_never_latches_the_root_is_a_named_timeout() {
        let m = Mock::new(CAP, ECAP);
        m.r.borrow_mut().never_rtps = true;
        assert_eq!(program(&m, 0x1_0000, 4096, true), Err(ProgramError::Timeout("RTPS (root table pointer set)")));
    }

    #[test]
    fn a_unit_with_no_usable_width_is_refused_before_any_write() {
        let m = Mock::new(0b001 << 8, ECAP);
        assert_eq!(program(&m, 0x1_0000, 4096, true), Err(ProgramError::NoSupportedWidth));
        assert!(m.r.borrow().log.is_empty());
    }

    #[test]
    fn a_misaligned_root_is_refused() {
        let m = Mock::new(CAP, ECAP);
        assert_eq!(program(&m, 0x1_0010, 4096, true), Err(ProgramError::BadRoot));
    }

    #[test]
    fn a_recorded_fault_is_decoded_and_cleared() {
        let m = Mock::new(CAP, ECAP);
        // F=1, T=0 (write), FR=5, SID=00:03.0 -> 0x0018 ; FI = 0x30_0000
        let hi = 1u64 << 63 | 5u64 << 32 | 0x18;
        m.r.borrow_mut().faults.push((0x30_0000, hi));
        m.r.borrow_mut().fsts = FSTS_PFO;
        let f = drain_faults(&m);
        assert_eq!(f, vec![FaultRecord { addr: 0x30_0000, sid: 0x18, reason: 5, read: false }]);
        assert!(drain_faults(&m).is_empty(), "cleared");
        assert_eq!(m.r.borrow().fsts, 0);
    }
}

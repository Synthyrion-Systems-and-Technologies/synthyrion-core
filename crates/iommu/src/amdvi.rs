// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! AMD-Vi (AMD I/O Virtualization Technology, "IOMMU") PROGRAMMING, as rules and as register sequences -- F20 (owner ruling Q-F: Intel AND AMD).
//!
//! The twin of [`crate::vtd`]. `vtd` builds what an Intel remapping unit reads; this builds what an AMD one reads: the DEVICE TABLE (one 256-bit entry per
//! 16-bit device id), the I/O page tables it points at, the COMMAND BUFFER the unit is told to invalidate through, and the EVENT LOG it reports faults in. The
//! facts are those of AMD's public "I/O Virtualization Technology (IOMMU) Specification", publication 48882, **Rev 2.62, February 2015** (saved at
//! `<local>\refs\amd_iommu_48882_rev2.62.pdf`, SHA-512 in the `.sha512` beside it); no source is ported. EVERY constant below carries its citation as
//! `[48882 section, Table/Figure, p.N]`, page numbers being the spec's PRINTED pages. Anything the spec leaves to the implementation is stated here as a
//! choice, and the boot proof under QEMU's `amd-iommu` device (labelled VM, not bare metal) checks the formats against a second, independent implementation.
//!
//! **Corrections made when the constants were checked against the spec** (the first draft was written from memory): (1) a device-table entry with **V=0
//! passes the device's DMA through UNTRANSLATED** [Table 8, p.64], it does not refuse it, so "default deny" must be built (`deny_all`: V=1, TV=1, Mode 0,
//! IR=IW=0) rather than assumed from a zeroed table; (2) INVALIDATE_IOMMU_PAGES for a whole domain needs **PDE=1** as well as S=1 [Table 38, p.113];
//! (3) the control register's `Coherent` bit [p.181] is the coherent attribute of the unit's own table reads, NOT a "this unit does not snoop" flag, so the
//! table-flush hook is now unconditional; (4) the enable sequence is ONE control write with the enables together [section 2.3.1, p.106]. Confirmed
//! unchanged: DTE bit positions, device-table size field, ComLen position, PTE/PDE layout, command opcodes and word layouts, IO_PAGE_FAULT event layout,
//! register offsets, the head/tail pointer position (bits 18:4).
//!
//! Same seams as `vtd`: the table memory is a caller-supplied `&mut [u8]` whose physical base is a number the caller gives, and the unit's registers are a
//! [`Regs64`] the caller implements (a volatile window in `boot_uefi`, a register-file mock in the tests). `forbid(unsafe_code)`.
//!
//! **What it does not do** (stated, not papered over): interrupt remapping (every DTE leaves IV/IntCtl zero), guest translation / PASID / ATS / PPR, large
//! pages (every mapping is 4 KiB), more than one unit. A device with no valid DTE is REFUSED by the unit (default deny): the table starts all zero.

use alloc::vec::Vec;
use core::cell::Cell;

/// 4 KiB: every table, the command ring, and the pages it maps. [section 2.2.3 p.69: "a multi-level tree of 4-Kbyte tables indexed by groups of 9 virtual
/// address bits ... to obtain 8-byte entries"]
pub const PAGE: u64 = 4096;
/// Paging levels this builder emits (48-bit IOVA). The DTE `Mode` field holds this number: Mode 100b = 4 levels, 48-bit DVA [Table 7 DTE[11:9], p.63].
/// Every unit supports it: MMIO 0030h[HATS] 00b = 4 levels is the minimum [p.188].
pub const LEVELS: u32 = 4;
/// IOVA limit of [`LEVELS`] levels: a DVA with a bit set above the root level's range ends in IO_PAGE_FAULT [section 2.2.3 p.71].
pub const IOVA_LIMIT: u64 = 1 << 48;
/// Bytes per device-table entry: "an array of 256-bit entries with the DeviceID being used as an index" [section 2.2.2 p.55].
pub const DTE_BYTES: u64 = 32;
/// The most device-table pages (65,536 device ids x 32 bytes = 2 MiB = 512 pages) [section 2.2.2 p.55; Size[8:0] maximum 1FFh = 2 Mbytes, p.176].
pub const MAX_DT_PAGES: usize = 512;
/// Command-buffer entries: 256 (ComLen 1000b, the minimum) = exactly one page [MMIO 0008h ComLen, p.177].
pub const CMD_ENTRIES: usize = 256;
/// Event-log entries: 256 (EventLen 1000b, the minimum) = exactly one page [MMIO 0010h EventLen, p.178].
pub const EVT_ENTRIES: usize = 256;
/// Bytes per command / event entry: 128 bits [section 2.4 Figure 39 p.108; section 2.5 p.127: "128 bits (16 bytes) per record"].
pub const ENTRY_BYTES: usize = 16;
/// The DomainID given to a "deny everything" entry. A valid entry needs a DomainID [DTE[79:64], Table 7 p.62]; this builder keeps 0 unused and 0xFFFF for deny.
pub const DENY_DOMAIN: u16 = 0xFFFF;

// MMIO register offsets (bytes from the unit's base). All 64-bit; accesses must be aligned and no larger than 64 bits [section 3.3 p.176].
/// Device Table Base Address Register: DevTabBase[51:12], Size[8:0] = pages - 1 [p.176].
pub const REG_DEVTAB: u32 = 0x0000;
/// Command Buffer Base Address Register: ComBase[51:12], ComLen[59:56] [p.176-177].
pub const REG_CMDBUF: u32 = 0x0008;
/// Event Log Base Address Register: EventBase[51:12], EventLen[59:56] [p.178].
pub const REG_EVTLOG: u32 = 0x0010;
/// IOMMU Control Register [p.179-183].
pub const REG_CONTROL: u32 = 0x0018;
/// IOMMU Extended Feature Register [p.186-188].
pub const REG_EFR: u32 = 0x0030;
/// Command Buffer Head Pointer Register: the offset in bits 18:4, 16-byte aligned [section 3.3.12, p.209].
pub const REG_CMD_HEAD: u32 = 0x2000;
/// Command Buffer Tail Pointer Register: bits 18:4 [p.209-210].
pub const REG_CMD_TAIL: u32 = 0x2008;
/// Event Log Head Pointer Register: bits 18:4 [p.210].
pub const REG_EVT_HEAD: u32 = 0x2010;
/// Event Log Tail Pointer Register: bits 18:4 [p.211].
pub const REG_EVT_TAIL: u32 = 0x2018;
/// IOMMU Status Register [section 3.3.13, p.212-214].
pub const REG_STATUS: u32 = 0x2020;

// Control register bits [figure p.179; descriptions p.179-183].
/// IommuEn, bit 0.
pub const CTRL_IOMMU_EN: u64 = 1 << 0;
/// EventLogEn, bit 2.
pub const CTRL_EVT_LOG_EN: u64 = 1 << 2;
/// Coherent, bit 10: the coherent attribute of the unit's own table reads (reset 1b). NOT a "unit does not snoop" flag [p.181].
pub const CTRL_COHERENT: u64 = 1 << 10;
/// CmdBufEn, bit 12.
pub const CTRL_CMDBUF_EN: u64 = 1 << 12;
// Status register bits [figure p.212].
/// EventOverflow, bit 0, RW1C.
pub const STS_EVT_OVERFLOW: u64 = 1 << 0;
/// EventLogRun, bit 3, RO.
pub const STS_EVT_RUN: u64 = 1 << 3;
/// CmdBufRun, bit 4, RO.
pub const STS_CMD_RUN: u64 = 1 << 4;

/// NpCache, bit 26 of the IOMMU Capability Header (PCI capability Offset 00h, so PCI CONFIGURATION space, not the MMIO window) [section 3.2 "IOMMU Base
/// Capability Block Registers", p.170]: 1 = the unit caches page-table entries that are marked NOT present, so software must issue an invalidate after ANY change
/// to a PDE or PTE (making an entry present included); 0 = it caches only present entries, so an invalidate is owed only after changing an entry that was
/// present. "For hardware implementations of the IOMMU, this bit must be 0b": a set bit is a virtual unit (QEMU's `amd-iommu` sets it:
/// `AMDVI_CAPAB_FLAG_NPCACHE (1 << 26)` in `hw/i386/amd_iommu.h`, part of `AMDVI_CAPAB_FEATURES`).
pub const CAP_NPCACHE: u32 = 1 << 26;

/// Whether the unit caches not-present entries, from the IOMMU Capability Header dword the boot path read from PCI configuration space.
pub fn np_cache(cap_header: u32) -> bool {
    cap_header & CAP_NPCACHE != 0
}

// Command opcodes: bits 31:28 of the second dword (+04) [section 2.4].
/// COMPLETION_WAIT, 01h [Figure 41, Table 36, p.110].
pub const OP_COMPLETION_WAIT: u32 = 0x1;
/// INVALIDATE_DEVTAB_ENTRY, 02h [Figure 42, Table 37, p.111].
pub const OP_INV_DEVTAB_ENTRY: u32 = 0x2;
/// INVALIDATE_IOMMU_PAGES, 03h [Figure 43, Table 38, p.112-113].
pub const OP_INV_IOMMU_PAGES: u32 = 0x3;
// Event codes: bits 31:28 of the second dword (+04) [Table 44, section 2.5].
/// IO_PAGE_FAULT, 0010b [Figure 53, Table 57, p.137-138].
pub const EV_IO_PAGE_FAULT: u32 = 0x2;
/// ILLEGAL_DEV_TABLE_ENTRY, 0001b [section 2.5.2, Table 44].
pub const EV_ILLEGAL_DEV_TABLE_ENTRY: u32 = 0x1;

/// Address field of a DTE root pointer, a PDE and a PTE: bits 51:12 [DTE[51:12] Table 7 p.63; Table 17/18 p.73-74].
const ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;

/// The index into the page table at `level` (1 = the leaf table) for `iova`: nine address bits starting at bit `12 + 9 * (level - 1)`. A level outside 1..=4
/// selects nothing (0): every caller walks levels 1..=[`LEVELS`].
fn level_index(iova: u64, level: u32) -> u64 {
    (match level {
        1 => iova >> 12,
        2 => iova >> 21,
        3 => iova >> 30,
        4 => iova >> 39,
        _ => 0,
    }) & 0x1FF
}

/// The physical address of entry `idx` (8 bytes each) of the table at `table`; `None` when it does not fit.
fn slot_at(table: u64, idx: u64) -> Option<u64> {
    match idx.checked_mul(8) {
        Some(o) => table.checked_add(o),
        None => None,
    }
}
/// PR, bit 0 of a PTE/PDE [Table 17/18 p.73-74].
const PR: u64 = 1;
/// IR, I/O read permission: bit 61 of DTE qword 0, of a PTE and of a PDE [Table 7 p.62; Table 17/18].
const IR: u64 = 1 << 61;
/// IW, I/O write permission: bit 62 of DTE qword 0, of a PTE and of a PDE [same].
const IW: u64 = 1 << 62;
/// NextLevel, bits 11:9 of a PDE (the level of the table pointed at) or of a PTE (000b = a page translation entry) [Table 17/18 p.73-74; section 2.2.3 p.70].
const NL_SHIFT: u32 = 9;
/// V, DTE bit 0 [Table 7 p.64].
const DTE_V: u64 = 1;
/// TV, DTE bit 1 [Table 7 p.64].
const DTE_TV: u64 = 1 << 1;
/// Mode, DTE bits 11:9 [Table 7 p.63]: 000b translation disabled (access controlled by IR and IW), 100b = 4 levels.
const DTE_MODE_SHIFT: u32 = 9;

/// Why a table could not be built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// The memory handed over is not a whole number of pages, is empty, is smaller than its device table, or its base is not page aligned.
    BadPool,
    /// The pool ran out of pages.
    PoolExhausted,
    /// An address is beyond the IOVA limit, beyond the 52-bit physical limit, or not page aligned.
    BadAddress,
    /// A domain id of 0 (kept unused so a zeroed entry can never alias a real domain), or a device id beyond the device table.
    BadId,
    /// The leaf is already mapped to a different page.
    Conflict,
    /// `unmap` of a page that is not mapped: refused, so a double unmap or a wrong address is visible.
    NotMapped,
}

/// The tables of ONE unit, built inside caller-supplied memory: `dt_pages` device-table pages first, then I/O page tables from the rest of the pool.
pub struct Tables<'a> {
    mem: &'a mut [u8],
    base: u64,
    dt_pages: usize,
    used: usize,
}

impl<'a> Tables<'a> {
    /// `mem` is the zeroed pool (whole pages) and `base` its PHYSICAL address (4 KiB aligned). The first `dt_pages` pages become the device table.
    pub fn new(mem: &'a mut [u8], base: u64, dt_pages: usize) -> Result<Self, BuildError> {
        if mem.is_empty() || !mem.len().is_multiple_of(PAGE as usize) || !base.is_multiple_of(PAGE) || base & !ADDR_MASK != 0 {
            return Err(BuildError::BadPool);
        }
        let Some(dt_len) = dt_pages.checked_mul(PAGE as usize) else { return Err(BuildError::BadPool) };
        if dt_pages == 0 || dt_pages > MAX_DT_PAGES || dt_len > mem.len() {
            return Err(BuildError::BadPool);
        }
        Ok(Tables { mem, base, dt_pages, used: dt_pages })
    }

    /// Physical address of the device table (what the Device Table Base register is given).
    pub fn devtab(&self) -> u64 {
        self.base
    }

    /// The value for the Device Table Base register: DevTabBase[51:12] | Size[8:0] = pages - 1, "(n + 1) * 4 Kbytes" [MMIO 0000h, figure and Size row, p.176].
    pub fn devtab_register(&self) -> u64 {
        // `new` refuses 0 pages; were it 0 the answer is the smallest table (Size field 0), never an underflow
        match (self.dt_pages as u64).checked_sub(1) {
            Some(n) => self.base | n,
            None => self.base,
        }
    }

    /// Device ids the table covers.
    pub fn device_capacity(&self) -> u32 {
        // a product that does not fit covers NO device (every devid is then refused as BadId), never a wrapped, small capacity
        match (self.dt_pages as u64).checked_mul(PAGE) {
            Some(bytes) => (bytes / DTE_BYTES).min(1 << 16) as u32,
            None => 0,
        }
    }

    /// Whole pages in use (device table included).
    pub fn used_pages(&self) -> usize {
        self.used
    }

    /// The bytes the unit reads (device table and page tables), in whole pages.
    pub fn used_bytes(&self) -> usize {
        // `used` never exceeds the pool (`alloc_page` refuses first), so the product fits; were that ever false the answer is the WHOLE pool, the
        // direction that flushes more, never less
        match self.used.checked_mul(PAGE as usize) {
            Some(b) if b <= self.mem.len() => b,
            _ => self.mem.len(),
        }
    }

    /// The whole pool.
    pub fn bytes(&self) -> &[u8] {
        &*self.mem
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

    fn get64(&self, pa: u64) -> Option<u64> {
        let o = pa.checked_sub(self.base)? as usize;
        let b = self.mem.get(o..o.checked_add(8)?)?;
        Some(u64::from_le_bytes(b.try_into().ok()?))
    }

    fn put64(&mut self, pa: u64, v: u64) -> Result<(), BuildError> {
        let o = pa.checked_sub(self.base).ok_or(BuildError::BadAddress)? as usize;
        let end = o.checked_add(8).ok_or(BuildError::BadAddress)?;
        self.mem.get_mut(o..end).ok_or(BuildError::BadAddress)?.copy_from_slice(&v.to_le_bytes());
        Ok(())
    }

    /// A new, empty top-level I/O page table: the root of one DOMAIN's address space. Returns its physical address (what a DTE's root pointer holds).
    pub fn new_domain_root(&mut self) -> Result<u64, BuildError> {
        self.alloc_page()
    }

    /// Map one 4 KiB page `iova -> pa` in the domain rooted at `root`. Every non-leaf entry carries IR+IW and its next-level number; the leaf carries IR, and IW
    /// only when `write`. A level-1 leaf has NextLevel 0.
    pub fn map(&mut self, root: u64, iova: u64, pa: u64, write: bool) -> Result<(), BuildError> {
        if !iova.is_multiple_of(PAGE) || !pa.is_multiple_of(PAGE) || iova >= IOVA_LIMIT || pa & !ADDR_MASK != 0 {
            return Err(BuildError::BadAddress);
        }
        let mut table = root;
        for level in (2..=LEVELS).rev() {
            let Some(slot) = slot_at(table, level_index(iova, level)) else { return Err(BuildError::BadAddress) };
            let e = self.get64(slot).ok_or(BuildError::BadAddress)?;
            table = if e & PR != 0 {
                e & ADDR_MASK
            } else {
                let Some(lower) = level.checked_sub(1) else { return Err(BuildError::BadAddress) };
                let next = self.alloc_page()?;
                self.put64(slot, next | PR | IR | IW | ((lower as u64) << NL_SHIFT))?;
                next
            };
        }
        let Some(slot) = slot_at(table, level_index(iova, 1)) else { return Err(BuildError::BadAddress) };
        let old = self.get64(slot).ok_or(BuildError::BadAddress)?;
        let new = pa | PR | IR | if write { IW } else { 0 };
        if old & PR != 0 && old != new {
            return Err(BuildError::Conflict);
        }
        self.put64(slot, new)
    }

    /// **Remove ONE 4 KiB mapping** `iova` from the domain rooted at `root`; returns the physical page it pointed at. Only the leaf is cleared. Refuses a page
    /// that is not mapped. **This changes the tables only**: the unit may hold the translation in its IOTLB, so the caller must follow with
    /// [`Command::inv_pages`] (and wait for it) before relying on the page being gone.
    pub fn unmap(&mut self, root: u64, iova: u64) -> Result<u64, BuildError> {
        if !iova.is_multiple_of(PAGE) || iova >= IOVA_LIMIT {
            return Err(BuildError::BadAddress);
        }
        let mut table = root;
        for level in (2..=LEVELS).rev() {
            let Some(slot) = slot_at(table, level_index(iova, level)) else { return Err(BuildError::BadAddress) };
            let e = self.get64(slot).ok_or(BuildError::BadAddress)?;
            if e & PR == 0 {
                return Err(BuildError::NotMapped);
            }
            table = e & ADDR_MASK;
        }
        let Some(slot) = slot_at(table, level_index(iova, 1)) else { return Err(BuildError::BadAddress) };
        let old = self.get64(slot).ok_or(BuildError::BadAddress)?;
        if old & PR == 0 {
            return Err(BuildError::NotMapped);
        }
        self.put64(slot, 0)?;
        Ok(old & ADDR_MASK)
    }

    /// The physical addresses of the four qwords of `devid`'s device-table entry, every sum checked.
    fn dte_slot(&self, devid: u16) -> Result<[u64; 4], BuildError> {
        if devid as u32 >= self.device_capacity() {
            return Err(BuildError::BadId);
        }
        let Some(q0) = self.base.checked_add(devid as u64 * DTE_BYTES) else { return Err(BuildError::BadAddress) };
        let Some(q1) = q0.checked_add(8) else { return Err(BuildError::BadAddress) };
        let Some(q2) = q0.checked_add(16) else { return Err(BuildError::BadAddress) };
        let Some(q3) = q0.checked_add(24) else { return Err(BuildError::BadAddress) };
        Ok([q0, q1, q2, q3])
    }

    /// Bind the device `devid` (bus << 8 | devfn) to domain `domid` whose I/O page-table root is `root`: a valid, translation-valid entry in [`LEVELS`]-level
    /// mode with IR+IW (the page tables decide per page). The three upper qwords are written first and the qword holding V last, so a unit that reads the entry
    /// mid-update sees either the old entry or the new one. The spec allows any order when V is 0 before the change; for an entry that is ALREADY V=1 (the deny
    /// baseline) the spec's own safe order is IW/IR first then Mode, V and TV in the final change, or one 128-bit write [section 2.2.2.2, p.67-68], which a
    /// device that is quiesced while it is re-bound (every use in this tree) does not need. The caller must follow with [`Command::inv_devtab_entry`].
    pub fn attach(&mut self, devid: u16, domid: u16, root: u64) -> Result<(), BuildError> {
        if domid == 0 {
            return Err(BuildError::BadId);
        }
        if !root.is_multiple_of(PAGE) || root & !ADDR_MASK != 0 {
            return Err(BuildError::BadAddress);
        }
        let q = self.dte_slot(devid)?;
        self.put64(q[1], domid as u64)?; // qword 1 bits 15:0 = DTE[79:64] DomainID [Table 7, p.62]
        self.put64(q[2], 0)?;
        self.put64(q[3], 0)?;
        self.put64(q[0], DTE_V | DTE_TV | ((LEVELS as u64) << DTE_MODE_SHIFT) | root | IR | IW)
    }

    /// Bind `devid` to domain `domid` with NO translation: DMA goes through at its own address (Mode 0), with read+write permission. The "unconfined" state for a
    /// device the boot has not confined, so enabling the unit does not silence it. The caller must follow with [`Command::inv_devtab_entry`].
    pub fn attach_passthrough(&mut self, devid: u16, domid: u16) -> Result<(), BuildError> {
        if domid == 0 {
            return Err(BuildError::BadId);
        }
        let q = self.dte_slot(devid)?;
        self.put64(q[1], domid as u64)?; // DTE[79:64] DomainID [Table 7, p.62]
        self.put64(q[2], 0)?;
        self.put64(q[3], 0)?;
        self.put64(q[0], DTE_V | DTE_TV | IR | IW)
    }

    /// Put `devid` in the DENY state: V=1, TV=1, Mode 000b (no page tables), IR=IW=0, so every DMA from it is target-aborted and logged [Table 7 IR/IW p.62,
    /// Mode p.63; Table 8 p.64]. **This is the only way to refuse a device**: an entry with V=0 passes the device's DMA through untranslated [Table 8, V=0 row,
    /// p.64], so a zeroed device table protects nothing. The caller must follow with [`Command::inv_devtab_entry`].
    pub fn deny(&mut self, devid: u16) -> Result<(), BuildError> {
        let q = self.dte_slot(devid)?;
        self.put64(q[1], DENY_DOMAIN as u64)?;
        self.put64(q[2], 0)?;
        self.put64(q[3], 0)?;
        self.put64(q[0], DTE_V | DTE_TV)
    }

    /// [`deny`](Self::deny) every device id the table covers: the default-deny baseline a boot path builds BEFORE attaching the devices it grants anything to,
    /// and before the unit is enabled. Without it a device nobody attached is a device the unit does not protect against.
    pub fn deny_all(&mut self) -> Result<(), BuildError> {
        for devid in 0..self.device_capacity() {
            self.deny(devid as u16)?;
        }
        Ok(())
    }

    /// Return `devid` to the deny state (see [`deny`](Self::deny)): a detached device is refused, never passed through. The caller must follow with
    /// [`Command::inv_devtab_entry`] and [`Command::inv_pages`] for its domain.
    pub fn detach(&mut self, devid: u16) -> Result<(), BuildError> {
        self.deny(devid)
    }
}

/// Why the model refused a DMA, in the terms the unit reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// The device id is beyond the end of the device table: "denied I/O permission (the IOMMU target aborts the access)" [section 2.2.2 p.55].
    NoDevice,
    /// The entry or a page entry is not present, or the walk left the supplied memory.
    NotPresent,
    /// Present, but not for this access (a write to a read-only page, or a permission the entry lacks).
    Denied,
    /// An entry shape this builder never emits (translation info not valid; a mode other than 0 or [`LEVELS`]).
    Unsupported,
}

/// **The unit's translation walk, as a function** (the model the hardware must agree with): the DMA `iova` of `devid` through the tables in `mem` (the pool
/// whose first `dt_pages` pages are the device table at physical `base`). **V=0 passes the address through untranslated** [Table 8 p.64]; Mode 0 passes it
/// through subject to the entry's IR/IW [Table 7 p.63]; mode [`LEVELS`] walks, AND-ing the IR/IW permission down the walk [Table 17/18 p.73-74].
pub fn model_translate(mem: &[u8], base: u64, dt_pages: usize, devid: u16, iova: u64, write: bool) -> Result<u64, Fault> {
    let get = |pa: u64| -> Option<u64> {
        let o = pa.checked_sub(base)? as usize;
        Some(u64::from_le_bytes(mem.get(o..o.checked_add(8)?)?.try_into().ok()?))
    };
    let Some(dt_bytes) = (dt_pages as u64).checked_mul(PAGE) else { return Err(Fault::NoDevice) };
    let Some(dte_end) = (devid as u64 * DTE_BYTES).checked_add(DTE_BYTES) else { return Err(Fault::NoDevice) };
    if dte_end > dt_bytes {
        return Err(Fault::NoDevice);
    }
    let Some(dte_pa) = base.checked_add(devid as u64 * DTE_BYTES) else { return Err(Fault::NoDevice) };
    let dte0 = get(dte_pa).ok_or(Fault::NoDevice)?;
    if dte0 & DTE_V == 0 {
        return Ok(iova);
    }
    if dte0 & DTE_TV == 0 {
        return Err(Fault::Unsupported);
    }
    let need = if write { IW } else { IR };
    if dte0 & need == 0 {
        return Err(Fault::Denied);
    }
    let mode = (dte0 >> DTE_MODE_SHIFT) & 7;
    if mode == 0 {
        return Ok(iova);
    }
    if mode != LEVELS as u64 {
        return Err(Fault::Unsupported);
    }
    if iova >= IOVA_LIMIT {
        return Err(Fault::NotPresent);
    }
    let mut table = dte0 & ADDR_MASK;
    for level in (1..=LEVELS).rev() {
        let Some(slot) = slot_at(table, level_index(iova, level)) else { return Err(Fault::NotPresent) };
        let e = get(slot).ok_or(Fault::NotPresent)?;
        if e & PR == 0 {
            return Err(Fault::NotPresent);
        }
        if e & need == 0 {
            return Err(Fault::Denied);
        }
        table = e & ADDR_MASK;
    }
    Ok(table | (iova & (PAGE - 1)))
}

// ---------------------------------------------------------------------------------------------------------
// Commands and events
// ---------------------------------------------------------------------------------------------------------

/// One 128-bit command, as four little-endian dwords.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Command(pub [u32; 4]);

impl Command {
    /// INVALIDATE_DEVTAB_ENTRY: the unit re-reads `devid`'s device-table entry. DeviceID in +00 bits 15:0, opcode in +04 [Figure 42, Table 37, p.111]. It does NOT
    /// invalidate cached translations (a domain may be shared): follow it with [`Command::inv_pages`] for the domain [p.111].
    pub fn inv_devtab_entry(devid: u16) -> Self {
        Command([devid as u32, OP_INV_DEVTAB_ENTRY << 28, 0, 0])
    }

    /// INVALIDATE_IOMMU_PAGES for domain `domid`: the page at `addr` (4 KiB, `addr` page aligned: S=0, PDE=0), or EVERY page of the domain when `all`
    /// (S=1, PDE=1, GN=0, Address[63:12] = 7_FFFF_FFFF_FFFFh) [Table 38 p.113 and the software note p.112]. Word layout: +00 PASID (0), +04 DomainID[15:0] and
    /// opcode, +08 Address[31:12] with S in bit 0, PDE bit 1, GN bit 2, +12 Address[63:32] [Figure 43 p.112].
    pub fn inv_pages(domid: u16, addr: u64, all: bool) -> Self {
        let a = if all { 0x7FFF_FFFF_FFFF_F000 } else { addr & ADDR_MASK };
        let flags: u32 = if all { 0b11 } else { 0 };
        Command([0, domid as u32 | OP_INV_IOMMU_PAGES << 28, (a as u32 & !0xFFF) | flags, (a >> 32) as u32])
    }

    /// COMPLETION_WAIT with the store bit: when every earlier command has completed the unit writes the 64-bit `data` to the 8-byte-aligned physical `addr`.
    /// Word layout: +00 Store Address[31:3] with s in bit 0 (i bit 1, f bit 2), +04 Store Address[51:32] and the opcode, +08 and +12 Store Data [Figure 41,
    /// Table 36, p.110].
    pub fn completion_wait(addr: u64, data: u64) -> Self {
        Command([(addr as u32 & !7) | 1, (addr >> 32) as u32 & 0xF_FFFF | OP_COMPLETION_WAIT << 28, data as u32, (data >> 32) as u32])
    }

    /// The opcode.
    pub fn opcode(&self) -> u32 {
        self.0[1] >> 28
    }
}

/// One decoded event-log entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Event {
    /// Event code (bits 31:28 of the second dword).
    pub code: u32,
    /// The device id (low 16 bits of the first dword).
    pub devid: u16,
    /// The domain id (low 16 bits of the second dword) for an IO_PAGE_FAULT.
    pub domid: u16,
    /// The faulting I/O virtual address.
    pub addr: u64,
    /// The flag bits (bits 27:16 of the second dword): bit 5 write, bit 4 present, bit 8 translation request.
    pub flags: u16,
    /// The four dwords as the unit wrote them (for a diagnostic print).
    pub raw: [u32; 4],
}

impl Event {
    /// Decode four dwords of an IO_PAGE_FAULT: +00 DeviceID[15:0]; +04 opcode in 31:28, flag bits 27:16 (TR 24, RZ 23, PE 22, RW 21, PR 20, I 19, US 18, NX 17, GN 16),
    /// D/P (DomainID when guest translation is not in use) in 15:0; +08 and +12 the faulting DVA [Figure 53, Table 57, p.137-138].
    pub fn decode(w: [u32; 4]) -> Self {
        Event { code: w[1] >> 28, devid: w[0] as u16, domid: w[1] as u16, addr: w[2] as u64 | (w[3] as u64) << 32, flags: (w[1] >> 16 & 0xFFF) as u16, raw: w }
    }

    /// The access was a write: RW, event bit 21 = flag bit 5 [Table 57, p.138].
    pub fn is_write(&self) -> bool {
        self.flags & 0x020 != 0
    }
}

// ---------------------------------------------------------------------------------------------------------
// Register programming
// ---------------------------------------------------------------------------------------------------------

/// A unit's MMIO window: qword accesses at byte offsets from the unit's base. Implemented in `boot_uefi` over a volatile region; by a register-file mock in
/// the tests.
pub trait Regs64 {
    fn read64(&self, off: u32) -> u64;
    fn write64(&self, off: u32, v: u64);
    /// Write back to memory every cache line of `[addr, addr+len)`: called on a unit that does not snoop (control bit Coherent clear). Default: nothing.
    fn flush(&self, _addr: u64, _len: usize) {}
}

/// Why programming the unit failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramError {
    /// A status bit never changed within the polling bound.
    Timeout(&'static str),
    /// A table or ring address is not page aligned or is above 2^52.
    BadAddress,
    /// The command ring is full.
    RingFull,
}

/// Poll the qword at `off` until `(value & mask != 0) == set` (bit(s) of `mask` set, or all clear), at most 2,000,000 reads.
fn wait<R: Regs64 + ?Sized>(r: &R, off: u32, mask: u64, set: bool, what: &'static str) -> Result<(), ProgramError> {
    for _ in 0..2_000_000u32 {
        if (r.read64(off) & mask != 0) == set {
            return Ok(());
        }
    }
    Err(ProgramError::Timeout(what))
}

/// The command ring and its completion semaphore, in one two-page block of memory the UNIT ALSO WRITES (hence `Cell` bytes: shared mutation without
/// `unsafe`, the same view the hardware or a test mock holds): page 0 is [`CMD_ENTRIES`] commands, bytes 4096..4104 of the block the 8-byte word
/// COMPLETION_WAIT stores into.
pub struct CmdRing<'a> {
    mem: &'a [Cell<u8>],
    base: u64,
    tail: usize,
    seq: u64,
}

impl<'a> CmdRing<'a> {
    /// `mem` is 8192 zeroed bytes at physical `base` (page aligned).
    pub fn new(mem: &'a [Cell<u8>], base: u64) -> Result<Self, BuildError> {
        if mem.len() != 2 * PAGE as usize || !base.is_multiple_of(PAGE) || base & !ADDR_MASK != 0 {
            return Err(BuildError::BadPool);
        }
        Ok(CmdRing { mem, base, tail: 0, seq: 0 })
    }

    /// Physical address of the ring (the Command Buffer Base register's address).
    pub fn ring_pa(&self) -> u64 {
        self.base
    }

    /// The value for the Command Buffer Base register: ComBase[51:12] | ComLen 1000b (256 entries, 4 Kbytes) in bits 59:56 [MMIO 0008h figure p.176, ComLen row p.177].
    pub fn register(&self) -> u64 {
        self.base | 8 << 56
    }

    fn sem_pa(&self) -> Result<u64, ProgramError> {
        match self.base.checked_add(PAGE) {
            Some(pa) => Ok(pa),
            None => Err(ProgramError::BadAddress),
        }
    }

    fn sem(&self) -> u64 {
        let mut b = [0u8; 8];
        for (i, d) in b.iter_mut().enumerate() {
            *d = match self.mem.get(PAGE as usize + (i & 7)) {
                Some(c) => c.get(),
                None => 0,
            };
        }
        u64::from_le_bytes(b)
    }

    /// Append `cmd` and move the tail register. Refused when the ring would overrun the head the unit has reached.
    pub fn push<R: Regs64 + ?Sized>(&mut self, r: &R, cmd: Command) -> Result<(), ProgramError> {
        let head = (r.read64(REG_CMD_HEAD) as usize >> 4) & (CMD_ENTRIES - 1);
        // the tail is always below CMD_ENTRIES (it only ever takes `next`, masked); masked again here so the arithmetic below needs no bound the reader must trust
        let tail = self.tail & (CMD_ENTRIES - 1);
        let next = (tail + 1) & (CMD_ENTRIES - 1);
        if next == head {
            return Err(ProgramError::RingFull);
        }
        let o = tail * ENTRY_BYTES;
        let Some(entry_pa) = self.base.checked_add(o as u64) else { return Err(ProgramError::BadAddress) };
        let words = cmd.0;
        for k in 0..16usize {
            // byte `k` of the 128-bit command is byte `k % 4` (little endian) of dword `k / 4`
            let byte = (words[(k >> 2) & 3] >> (8 * (k & 3))) as u8;
            if let Some(c) = self.mem.get(o + (k & 15)) {
                c.set(byte);
            }
        }
        r.flush(entry_pa, ENTRY_BYTES);
        self.tail = next;
        r.write64(REG_CMD_TAIL, (next * ENTRY_BYTES) as u64);
        Ok(())
    }

    /// Push COMPLETION_WAIT and poll its semaphore: when this returns `Ok`, every command pushed before it has been executed by the unit.
    pub fn sync<R: Regs64 + ?Sized>(&mut self, r: &R) -> Result<(), ProgramError> {
        self.seq = self.seq.wrapping_add(1);
        let want = self.seq;
        let sem_pa = self.sem_pa()?;
        self.push(r, Command::completion_wait(sem_pa, want))?;
        for _ in 0..2_000_000u32 {
            if self.sem() == want {
                return Ok(());
            }
        }
        Err(ProgramError::Timeout("COMPLETION_WAIT semaphore"))
    }

    /// The semantic order of a per-page unmap's invalidation: tell the unit to drop the page, then wait until it has.
    pub fn invalidate_page<R: Regs64 + ?Sized>(&mut self, r: &R, domid: u16, iova: u64) -> Result<(), ProgramError> {
        self.push(r, Command::inv_pages(domid, iova, false))?;
        self.sync(r)
    }

    /// After a device-table entry changed: tell the unit to re-read it and drop the domain's cached translations, then wait.
    pub fn invalidate_device<R: Regs64 + ?Sized>(&mut self, r: &R, devid: u16, domid: u16) -> Result<(), ProgramError> {
        self.push(r, Command::inv_devtab_entry(devid))?;
        self.push(r, Command::inv_pages(domid, 0, true))?;
        self.sync(r)
    }
}

/// Point the unit at its device table, command ring and event log, then enable it [section 2.3.1 p.106]. Order: the three base registers, head/tail zeroed, then
/// ONE control write enabling the event log, the command buffer and (when `translate`) the unit (CmdBufRun and EventLogRun only run when IommuEn is set, so they are
/// polled only then). `translate = false` is the PLANTED CONTROL: the unit is fully programmed and left disabled, which is
/// exactly the state in which an out-of-grant DMA must succeed.
pub fn program<R: Regs64 + ?Sized>(r: &R, t: &Tables<'_>, ring: &CmdRing<'_>, evt_pa: u64, translate: bool) -> Result<(), ProgramError> {
    if !evt_pa.is_multiple_of(PAGE) || evt_pa >> 52 != 0 {
        return Err(ProgramError::BadAddress);
    }
    // The unit reads the tables with the coherent attribute set (Control.Coherent resets to 1) [p.181]; whether the CALLER's stores are visible to it is the
    // `flush` seam's business, so it is called unconditionally and a platform that needs nothing makes it a no-op.
    r.flush(t.devtab(), t.used_bytes());
    r.write64(REG_DEVTAB, t.devtab_register());
    r.write64(REG_CMDBUF, ring.register());
    r.write64(REG_EVTLOG, evt_pa | 8 << 56); // EventBase[51:12] | EventLen 1000b in bits 59:56 [MMIO 0010h, p.178]
    for off in [REG_CMD_HEAD, REG_CMD_TAIL, REG_EVT_HEAD, REG_EVT_TAIL] {
        r.write64(off, 0);
    }
    // ONE control write with EventLogEn, CmdBufEn and IommuEn together, after every base and pointer register is set [section 2.3.1, p.106]; the running bits
    // are then polled [Status.CmdBufRun bit 4, EventLogRun bit 3, p.212].
    let ctrl = r.read64(REG_CONTROL) | CTRL_CMDBUF_EN | CTRL_EVT_LOG_EN | if translate { CTRL_IOMMU_EN } else { 0 };
    r.write64(REG_CONTROL, ctrl);
    if translate {
        wait(r, REG_STATUS, STS_CMD_RUN, true, "CmdBufRun")?;
        wait(r, REG_STATUS, STS_EVT_RUN, true, "EventLogRun")?;
    }
    Ok(())
}

/// Turn the unit OFF (clear IommuEn). The fail-safe a boot path takes when a DMA-capable device has no entry.
pub fn disable<R: Regs64 + ?Sized>(r: &R) {
    r.write64(REG_CONTROL, r.read64(REG_CONTROL) & !CTRL_IOMMU_EN);
}

/// Whether the unit has translation enabled (IommuEn): the truth `hardware_enforced` reports from.
pub fn translation_enabled<R: Regs64 + ?Sized>(r: &R) -> bool {
    r.read64(REG_CONTROL) & CTRL_IOMMU_EN != 0
}

/// Read and consume every event the unit has logged. `evt` is the event-log page (the caller's view of the memory at the physical address given to
/// [`program`], `Cell` bytes because the unit writes it). Moves the head register to the tail and clears an overflow flag.
pub fn drain_events<R: Regs64 + ?Sized>(r: &R, evt: &[Cell<u8>]) -> Vec<Event> {
    let mut out = Vec::new();
    let tail = (r.read64(REG_EVT_TAIL) as usize >> 4) & (EVT_ENTRIES - 1);
    let mut head = (r.read64(REG_EVT_HEAD) as usize >> 4) & (EVT_ENTRIES - 1);
    while head != tail {
        // `head` is masked at each use: the loop-carried value is below EVT_ENTRIES by construction, and the arithmetic does not rely on it
        let o = (head & (EVT_ENTRIES - 1)) * ENTRY_BYTES;
        let mut raw = [0u8; ENTRY_BYTES];
        let mut whole = true;
        for (k, d) in raw.iter_mut().enumerate() {
            match evt.get(o + (k & 15)) {
                Some(c) => *d = c.get(),
                None => whole = false,
            }
        }
        if whole {
            let w = [
                u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]),
                u32::from_le_bytes([raw[4], raw[5], raw[6], raw[7]]),
                u32::from_le_bytes([raw[8], raw[9], raw[10], raw[11]]),
                u32::from_le_bytes([raw[12], raw[13], raw[14], raw[15]]),
            ];
            out.push(Event::decode(w));
        }
        head = ((head & (EVT_ENTRIES - 1)) + 1) & (EVT_ENTRIES - 1);
    }
    r.write64(REG_EVT_HEAD, ((head & (EVT_ENTRIES - 1)) * ENTRY_BYTES) as u64);
    if r.read64(REG_STATUS) & STS_EVT_OVERFLOW != 0 {
        r.write64(REG_STATUS, STS_EVT_OVERFLOW);
    }
    out
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22b -- ARM STAGE-2 TRANSLATION TABLES** (VMSAv8-64, 4 KiB granule), built from the SAME [`Ept`] model the Intel EPT and the AMD nested tables are built from.
//!
//! Facts, from the Arm Architecture Reference Manual (ARM DDI 0487), D5 "The AArch64 Virtual Memory System Architecture" and the `VTCR_EL2` / `VTTBR_EL2` / `ESR_ELx` /
//! `HPFAR_EL2` register descriptions -- nothing ported from another kernel:
//!   * The stage-2 input is an intermediate physical address (IPA). With `VTCR_EL2.T0SZ = 25` the IPA is 39 bits (512 GiB) and with `SL0 = 0b01` the walk STARTS at level 1:
//!     the root is ONE 4 KiB table of 512 entries indexed by IPA[38:30], then level 2 by IPA[29:21], level 3 by IPA[20:12].
//!   * A table descriptor has bits [1:0] = `0b11` and the next table's address in bits [47:12]. A level-3 page descriptor has bits [1:0] = `0b11` as well. Bits [1:0] = `0b01`
//!     at level 1 or 2 is a BLOCK: a level-2 block maps 2 MiB (output address bits [47:21]), a level-1 block maps 1 GiB (bits [47:30]); the attribute bits are those of a page. Bit 0 clear
//!     is an invalid (faulting) entry. The builder emits a block for every aligned run it can prove contiguous (F22 unit 3) and pages for the rest.
//!   * Leaf attributes: `MemAttr[3:0]` in bits [5:2] (`0b1111` Normal Inner+Outer Write-Back, `0b0000` Device-nGnRnE), `S2AP[1:0]` in bits [7:6] (bit 6 = READ, bit 7 = WRITE),
//!     `SH[1:0]` in bits [9:8], `AF` bit 10 (must be set or the first access takes an Access-flag fault), `XN` bit 54 (set = no instruction fetch from EL1 and EL0).
//!   * This encoder offers no write-only page and no execute-only page (an execute-only stage-2 page needs FEAT_XNX, which is not assumed): every page it builds is READABLE,
//!     and the capability call refuses the others by name, as it does for AMD NPT. A writable page may also be executable only when the caller says the space holds a W+X
//!     mapping (GUEST-WX-1).
//!   * `VTTBR_EL2` holds the root table's physical address in bits [47:1] (the table is 4 KiB aligned here) and the VMID in bits [63:48].
//!   * A guest access that stage 2 refuses is taken to EL2 as a Data Abort (EC `0x24`) or Instruction Abort (EC `0x20`) from a lower exception level; `ESR_EL2.ISS` carries the
//!     fault status code (`DFSC` / `IFSC`: `0b0001LL` translation fault at level LL, `0b0010LL` access-flag fault, `0b0011LL` permission fault), `WnR` in bit 6 and `S1PTW`
//!     in bit 7; `HPFAR_EL2[39:4]` holds IPA[47:12] of the faulting address.
use crate::svm::{NeutralExit, NEUTRAL_EPT_VIOLATION, NEUTRAL_EXTERNAL_INTERRUPT, NEUTRAL_OTHER, NEUTRAL_VMCALL};
use crate::{Access, BuildError, Ept, FrameAllocator, Perms};
use alloc::collections::BTreeMap;

const PAGE: u64 = 4096;
const IDX: u64 = 0x1FF;
/// Bits [47:12]: the output address of a descriptor.
pub const S2_ADDR_MASK: u64 = 0x0000_FFFF_FFFF_F000;
/// `0b11` in bits [1:0]: a table descriptor at level 1 or 2, a page descriptor at level 3.
pub const S2_TABLE_OR_PAGE: u64 = 0b11;
/// Bit 0: the entry is valid.
pub const S2_VALID: u64 = 1;
/// `MemAttr` = Normal memory, Inner and Outer Write-Back (bits [5:2] = `0b1111`).
pub const S2_ATTR_NORMAL_WB: u64 = 0b1111 << 2;
/// `MemAttr` = Device-nGnRnE (bits [5:2] = `0b0000`).
pub const S2_ATTR_DEVICE: u64 = 0;
/// `S2AP[0]` (bit 6): the guest may READ.
pub const S2AP_READ: u64 = 1 << 6;
/// `S2AP[1]` (bit 7): the guest may WRITE.
pub const S2AP_WRITE: u64 = 1 << 7;
/// `SH` = Inner Shareable (bits [9:8] = `0b11`).
pub const S2_SH_INNER: u64 = 0b11 << 8;
/// `AF` (bit 10): the access flag, set at build time so no access takes an Access-flag fault.
pub const S2_AF: u64 = 1 << 10;
/// `XN` (bit 54): the guest may not fetch instructions from the page.
pub const S2_XN: u64 = 1 << 54;
/// The IPA width of the tables this module builds (`T0SZ = 25`).
pub const S2_IPA_BITS: u32 = 39;

/// The memory type a leaf gets. RAM is Normal write-back; a device page (the virtual CPU interface, an MMIO window) is Device-nGnRnE and never executable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage2Mem {
    Normal,
    Device,
}

/// Why a leaf cannot be encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage2EncodeError {
    /// The host address is not 4 KiB aligned, or has bits above 47.
    Misaligned,
    /// Write + execute, and the caller did not allow it.
    WriteExecute,
    /// Stage 2 here has no execute-only or write-only page: the page must be readable.
    NotReadable,
    /// An executable device page.
    DeviceExecutable,
}

/// The stage-2 leaf (level-3 page descriptor) for host page `host_phys` with `perms`. `allow_wx` is the space's record that it holds a writable+executable mapping (GUEST-WX-1).
pub fn s2_leaf_entry(host_phys: u64, perms: Perms, mem: Stage2Mem, allow_wx: bool) -> Result<u64, Stage2EncodeError> {
    if host_phys & !S2_ADDR_MASK != 0 {
        return Err(Stage2EncodeError::Misaligned);
    }
    if perms.write && perms.execute && !allow_wx {
        return Err(Stage2EncodeError::WriteExecute);
    }
    // PLANT (`plant_s2_any_perm`): the encoder takes an execute-only (or write-only) page: the one rule "a present stage-2 entry is readable" is gone.
    #[cfg(not(feature = "plant_s2_any_perm"))]
    if !perms.read {
        return Err(Stage2EncodeError::NotReadable);
    }
    if mem == Stage2Mem::Device && perms.execute {
        return Err(Stage2EncodeError::DeviceExecutable);
    }
    // PLANT (`plant_s2_device_as_normal`): a Device page is encoded as Normal write-back memory.
    #[cfg(not(feature = "plant_s2_device_as_normal"))]
    let attr = if mem == Stage2Mem::Device { S2_ATTR_DEVICE } else { S2_ATTR_NORMAL_WB };
    #[cfg(feature = "plant_s2_device_as_normal")]
    let attr = S2_ATTR_NORMAL_WB;
    // PLANT (`plant_s2_no_af`): the access flag is left clear.
    #[cfg(not(feature = "plant_s2_no_af"))]
    let af = S2_AF;
    #[cfg(feature = "plant_s2_no_af")]
    let af = 0;
    let mut e = host_phys | S2_TABLE_OR_PAGE | attr | S2AP_READ | af;
    // a device page is Outer Shareable by architecture (SH is ignored for Device); Normal is Inner Shareable
    if mem == Stage2Mem::Normal {
        e |= S2_SH_INNER;
    }
    // PLANT (`plant_s2_perm_ignored`): every leaf is writable, whatever the model says.
    if perms.write || cfg!(feature = "plant_s2_perm_ignored") {
        e |= S2AP_WRITE;
    }
    if !perms.execute {
        e |= S2_XN;
    }
    Ok(e)
}

/// The size of a stage-2 block descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockLevel {
    /// Level 2: 2 MiB.
    M2,
    /// Level 1: 1 GiB.
    G1,
}

impl BlockLevel {
    /// The bytes the block maps.
    pub const fn bytes(self) -> u64 {
        match self {
            BlockLevel::M2 => 2 << 20,
            BlockLevel::G1 => 1 << 30,
        }
    }
}

/// The stage-2 BLOCK descriptor for the host range starting at `host_phys` (aligned to the block size), with `perms`: bits [1:0] = `0b01`, the attribute bits of a page leaf, the output address in
/// bits [47:21] (level 2) or [47:30] (level 1).
pub fn s2_block_entry(host_phys: u64, perms: Perms, mem: Stage2Mem, allow_wx: bool, level: BlockLevel) -> Result<u64, Stage2EncodeError> {
    if host_phys & !S2_ADDR_MASK != 0 || host_phys & (level.bytes() - 1) != 0 {
        return Err(Stage2EncodeError::Misaligned);
    }
    // the attributes are exactly a page leaf's: encode a leaf at address 0, keep everything but the type bits, then put the block's own type and address in
    let leaf = s2_leaf_entry(0, perms, mem, allow_wx)?;
    // PLANT (`plant_s2_block_perm_ignored`): a block is always writable, whatever the model says (pages are untouched).
    #[cfg(feature = "plant_s2_block_perm_ignored")]
    let leaf = leaf | S2AP_WRITE;
    // PLANT (`plant_s2_block_as_page`): the block carries the page / table type bits (`0b11`) -- at level 2 the hardware reads it as a TABLE pointer.
    #[cfg(not(feature = "plant_s2_block_as_page"))]
    let ty = S2_VALID;
    #[cfg(feature = "plant_s2_block_as_page")]
    let ty = S2_TABLE_OR_PAGE;
    Ok((leaf & !S2_TABLE_OR_PAGE) | ty | host_phys)
}

/// The rights a valid leaf carries.
pub const fn s2_entry_perms(e: u64) -> Perms {
    let valid = e & S2_VALID != 0;
    Perms { read: valid && e & S2AP_READ != 0, write: valid && e & S2AP_WRITE != 0, execute: valid && e & S2_XN == 0 }
}

/// `VTCR_EL2` for these tables: `T0SZ = 25` (39-bit IPA), `SL0 = 0b01` (start at level 1), `IRGN0 = ORGN0 = 0b01` (write-back, write-allocate), `SH0 = 0b11`, `TG0 = 0b00`
/// (4 KiB), `PS = 0b010` (40-bit physical), bit 31 RES1.
pub const VTCR_EL2_VALUE: u64 = 25 | (0b01 << 6) | (0b01 << 8) | (0b01 << 10) | (0b11 << 12) | (0b010 << 16) | (1 << 31);

/// `VTTBR_EL2`: the root table's physical address and the VMID (bits [63:48]).
pub const fn vttbr(root: u64, vmid: u8) -> u64 {
    root | ((vmid as u64) << 48)
}

/// The assembled stage-2 tables: the level-1 root frame and every table's 512 entries keyed by the physical frame it lives in.
pub struct Stage2Tables {
    pub root: u64,
    pub tables: BTreeMap<u64, [u64; 512]>,
}

/// Why a stage-2 tree could not be assembled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage2BuildError {
    Build(BuildError),
    Encode(Stage2EncodeError),
    /// The hardware-address callback has no address for a model host page.
    HostUnmapped,
}

impl Stage2Tables {
    fn descend<A: FrameAllocator>(&mut self, alloc: &mut A, parent: u64, idx: usize) -> Result<u64, Stage2BuildError> {
        let existing = self.tables.get(&parent).and_then(|t| t.get(idx)).copied().unwrap_or(0);
        if existing & S2_TABLE_OR_PAGE == S2_VALID {
            return Err(Stage2BuildError::Build(BuildError::Misaligned)); // a block already sits here: a table below it would overlap it
        }
        if existing != 0 {
            return Ok(existing & S2_ADDR_MASK);
        }
        let child = alloc.alloc_frame().ok_or(Stage2BuildError::Build(BuildError::OutOfFrames))?;
        self.tables.insert(child, [0u64; 512]);
        if let Some(slot) = self.tables.get_mut(&parent).and_then(|t| t.get_mut(idx)) {
            // a table descriptor only grants traversal (stage 2 has no hierarchical permission bits): the leaf restricts
            *slot = child | S2_TABLE_OR_PAGE;
        }
        Ok(child)
    }

    /// The descriptor that decides `ipa` and the span it covers: a level-1 block (1 GiB), a level-2 block (2 MiB) or a level-3 page (4 KiB). `None` for any entry that is not valid.
    fn walk_desc(&self, ipa: u64) -> Option<(u64, u64)> {
        if ipa >> S2_IPA_BITS != 0 {
            return None;
        }
        let e1 = *self.tables.get(&self.root)?.get(((ipa >> 30) & IDX) as usize)?;
        match e1 & S2_TABLE_OR_PAGE {
            0b01 => return Some((e1, 1 << 30)),
            0b11 => {}
            _ => return None,
        }
        let e2 = *self.tables.get(&(e1 & S2_ADDR_MASK))?.get(((ipa >> 21) & IDX) as usize)?;
        match e2 & S2_TABLE_OR_PAGE {
            0b01 => return Some((e2, 2 << 20)),
            0b11 => {}
            _ => return None,
        }
        let e3 = *self.tables.get(&(e2 & S2_ADDR_MASK))?.get(((ipa >> 12) & IDX) as usize)?;
        if e3 & S2_TABLE_OR_PAGE == S2_TABLE_OR_PAGE {
            Some((e3, PAGE))
        } else {
            None
        }
    }

    /// How many BLOCK descriptors (level 1 or 2) the tree holds.
    pub fn block_count(&self) -> usize {
        let mut n = 0usize;
        for (_, t) in self.tables.iter() {
            for e in t.iter() {
                if e & S2_TABLE_OR_PAGE == S2_VALID {
                    n = n.saturating_add(1);
                }
            }
        }
        n
    }

    /// The VTTBR_EL2 base for the assembled tree.
    pub fn vttbr(&self, vmid: u8) -> u64 {
        vttbr(self.root, vmid)
    }

    /// The hardware walk as a model: IPA to output physical address, `None` for any level that is not valid. A block adds the offset inside the block.
    pub fn translate(&self, ipa: u64) -> Option<u64> {
        let (e, span) = self.walk_desc(ipa)?;
        Some((e & S2_ADDR_MASK & !(span - 1)) + (ipa & (span - 1)))
    }

    /// The rights on the leaf (page or block) covering `ipa`.
    pub fn leaf_perms(&self, ipa: u64) -> Option<Perms> {
        let (e, _) = self.walk_desc(ipa)?;
        Some(s2_entry_perms(e))
    }

    /// The memory attribute of the leaf (page or block) covering `ipa`.
    pub fn leaf_mem(&self, ipa: u64) -> Option<Stage2Mem> {
        let (e, _) = self.walk_desc(ipa)?;
        Some(if e & (0b1111 << 2) == S2_ATTR_DEVICE { Stage2Mem::Device } else { Stage2Mem::Normal })
    }

    /// The span of the descriptor covering `ipa`: 4 KiB, 2 MiB or 1 GiB.
    pub fn leaf_span(&self, ipa: u64) -> Option<u64> {
        self.walk_desc(ipa).map(|(_, span)| span)
    }

    /// What the hardware does with a guest access: translate it and check the rights.
    pub fn walk(&self, ipa: u64, access: Access) -> Result<u64, crate::AccessFault> {
        let hpa = self.translate(ipa).ok_or(crate::AccessFault::Unmapped)?;
        match self.leaf_perms(ipa) {
            Some(p) if p.allows(access) => Ok(hpa),
            _ => Err(crate::AccessFault::Protection),
        }
    }

    pub fn frame_count(&self) -> usize {
        self.tables.len()
    }
}

/// Prove that the `level`-sized run of MODEL host pages starting at `mhpa` maps to CONTIGUOUS hardware pages starting at a block-aligned address, all of one memory type; returns the first
/// page's hardware address and memory type. `None` when any page differs (the caller then emits pages).
fn contiguous(host: &dyn Fn(u64) -> Option<(u64, Stage2Mem)>, mhpa: u64, level: BlockLevel) -> Option<(u64, Stage2Mem)> {
    let (hpa0, mem0) = host(mhpa)?;
    if hpa0 & (level.bytes() - 1) != 0 {
        return None;
    }
    // PLANT (`plant_s2_block_noncontig`): only the first page is looked at -- a run whose later pages live elsewhere is emitted as a block anyway.
    #[cfg(feature = "plant_s2_block_noncontig")]
    return Some((hpa0, mem0));
    #[cfg(not(feature = "plant_s2_block_noncontig"))]
    {
        let mut p = 1u64;
        let pages = level.bytes() / PAGE;
        while p < pages {
            let (h, m) = host(mhpa.checked_add(p * PAGE)?)?;
            if h != hpa0.checked_add(p * PAGE)? || m != mem0 {
                return None;
            }
            p += 1;
        }
        Some((hpa0, mem0))
    }
}

impl Ept {
    /// Assemble stage-2 tables for this model's mappings: the SAME model, a different leaf encoder. `host` turns a MODEL host page (what `ept_map` recorded) into the hardware
    /// address the leaf must carry and its memory type (identity + Normal for RAM; a device window for the virtual CPU interface). Every refusal of `Ept::map` (protected ranges,
    /// overlap, W^X) already happened when the model was built, so none of it can appear in a leaf here either.
    pub fn build_stage2<A: FrameAllocator>(&self, alloc: &mut A, host: &dyn Fn(u64) -> Option<(u64, Stage2Mem)>) -> Result<Stage2Tables, Stage2BuildError> {
        let root = alloc.alloc_frame().ok_or(Stage2BuildError::Build(BuildError::OutOfFrames))?;
        let mut out = Stage2Tables { root, tables: BTreeMap::new() };
        out.tables.insert(root, [0u64; 512]);
        // the model's mappings, in guest order, with adjacent ones that continue each other (same rights, contiguous guest AND model-host addresses) joined into one run
        let mut maps = self.mappings();
        maps.sort_by_key(|m| m.0);
        let mut runs: alloc::vec::Vec<(u64, u64, u64, Perms)> = alloc::vec::Vec::new();
        for (g, h, l, p) in maps {
            if let Some(last) = runs.last_mut() {
                if last.0.checked_add(last.2) == Some(g) && last.1.checked_add(last.2) == Some(h) && last.3 == p {
                    last.2 = last.2.saturating_add(l);
                    continue;
                }
            }
            runs.push((g, h, l, p));
        }
        for (gstart, hstart, len, perms) in runs {
            if gstart & (PAGE - 1) != 0 || hstart & (PAGE - 1) != 0 || len & (PAGE - 1) != 0 {
                return Err(Stage2BuildError::Build(BuildError::Misaligned));
            }
            let mut off = 0u64;
            while off < len {
                let ipa = gstart.checked_add(off).ok_or(Stage2BuildError::Build(BuildError::AddressTooLarge))?;
                let mhpa = hstart.checked_add(off).ok_or(Stage2BuildError::Build(BuildError::AddressTooLarge))?;
                let rem = len - off;
                if ipa >> S2_IPA_BITS != 0 {
                    return Err(Stage2BuildError::Build(BuildError::AddressTooLarge));
                }
                // a BLOCK where the IPA is aligned to the block size, the run covers it, and the hardware addresses of its pages are contiguous, aligned to the block size and of one memory type
                let level = if ipa & ((1 << 30) - 1) == 0 && rem >= (1 << 30) && contiguous(host, mhpa, BlockLevel::G1).is_some() {
                    Some(BlockLevel::G1)
                } else if ipa & ((2 << 20) - 1) == 0 && rem >= (2 << 20) && contiguous(host, mhpa, BlockLevel::M2).is_some() {
                    Some(BlockLevel::M2)
                } else {
                    None
                };
                if let Some(level) = level {
                    let (hpa, mem) = contiguous(host, mhpa, level).ok_or(Stage2BuildError::HostUnmapped)?;
                    // PLANT (`plant_s2_block_off_by_page`): the block's output address is one BLOCK too high (still aligned, so the encoder accepts it) -- every guest access lands a block away from where the model says.
                    #[cfg(feature = "plant_s2_block_off_by_page")]
                    let hpa = hpa + level.bytes();
                    let desc = s2_block_entry(hpa, perms, mem, self.holds_write_execute(), level).map_err(Stage2BuildError::Encode)?;
                    let table = match level {
                        BlockLevel::G1 => root,
                        BlockLevel::M2 => out.descend(alloc, root, ((ipa >> 30) & IDX) as usize)?,
                    };
                    let idx = match level {
                        BlockLevel::G1 => ((ipa >> 30) & IDX) as usize,
                        BlockLevel::M2 => ((ipa >> 21) & IDX) as usize,
                    };
                    match out.tables.get_mut(&table).and_then(|t| t.get_mut(idx)) {
                        Some(slot) if *slot == 0 => *slot = desc,
                        _ => return Err(Stage2BuildError::Build(BuildError::Misaligned)), // something is already here: an overlap the model would have refused
                    }
                    off = off.saturating_add(level.bytes());
                    continue;
                }
                let (hpa, mem) = host(mhpa).ok_or(Stage2BuildError::HostUnmapped)?;
                let l2 = out.descend(alloc, root, ((ipa >> 30) & IDX) as usize)?;
                let l3 = out.descend(alloc, l2, ((ipa >> 21) & IDX) as usize)?;
                let leaf = s2_leaf_entry(hpa, perms, mem, self.holds_write_execute()).map_err(Stage2BuildError::Encode)?;
                if let Some(slot) = out.tables.get_mut(&l3).and_then(|t| t.get_mut(((ipa >> 12) & IDX) as usize)) {
                    *slot = leaf;
                }
                off = off.saturating_add(PAGE);
            }
        }
        Ok(out)
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------
// Exits: ESR_EL2 / HPFAR_EL2
// ---------------------------------------------------------------------------------------------------------------------------------------------

/// ESR_ELx.EC: Data Abort from a lower exception level.
pub const EC_DABT_LOWER: u64 = 0x24;
/// ESR_ELx.EC: Instruction Abort from a lower exception level.
pub const EC_IABT_LOWER: u64 = 0x20;
/// ESR_ELx.EC: HVC executed in AArch64 state.
pub const EC_HVC64: u64 = 0x16;

/// The kind of a stage-2 fault (DFSC / IFSC bits [5:2]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage2FaultKind {
    /// `0b0001LL`: no valid entry (the IPA is not mapped).
    Translation,
    /// `0b0010LL`: the entry's AF is clear.
    AccessFlag,
    /// `0b0011LL`: the entry is valid and refuses this access (the model's `Protection`).
    Permission,
    /// Anything else (an external abort, an alignment fault, ...).
    Other(u8),
}

/// A decoded stage-2 abort.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage2Abort {
    pub kind: Stage2FaultKind,
    /// The level of the walk that faulted (0..3).
    pub level: u8,
    /// The access was a write (data abort `WnR`).
    pub write: bool,
    /// The access was an instruction fetch.
    pub fetch: bool,
    /// The fault was on the stage-2 walk of a stage-1 table access.
    pub s1ptw: bool,
    /// The faulting IPA, page granular (HPFAR_EL2[39:4] << 8), plus the page offset from FAR_EL2 is the caller's.
    pub ipa_page: u64,
}

/// HPFAR_EL2.FIPA (bits [39:4]) holds IPA[47:12]: the faulting IPA's page base is `(hpfar >> 4) << 12`.
pub const fn hpfar_ipa_page(hpfar: u64) -> u64 {
    ((hpfar >> 4) & 0x0FFF_FFFF_FF) << 12
}

/// Decode an abort taken to EL2 from a lower level, or `None` for any other exception class.
pub const fn decode_stage2_abort(esr: u64, hpfar: u64) -> Option<Stage2Abort> {
    let ec = (esr >> 26) & 0x3F;
    let fetch = ec == EC_IABT_LOWER;
    if ec != EC_DABT_LOWER && !fetch {
        return None;
    }
    let fsc = (esr & 0x3F) as u8;
    let kind = match fsc >> 2 {
        0b0001 => Stage2FaultKind::Translation,
        0b0010 => Stage2FaultKind::AccessFlag,
        0b0011 => Stage2FaultKind::Permission,
        _ => Stage2FaultKind::Other(fsc),
    };
    Some(Stage2Abort { kind, level: fsc & 3, write: !fetch && esr & (1 << 6) != 0, fetch, s1ptw: esr & (1 << 7) != 0, ipa_page: hpfar_ipa_page(hpfar) })
}

/// Translate an exit taken to EL2 into the neutral form the kernel's VCPU object takes (the Intel exit-reason numbering, as for the AMD one): a stage-2 translation or permission
/// fault is an EPT violation (access bits from `WnR` / the class), an HVC is a VMCALL, and everything else is `Other` carrying the exception class.
pub fn to_neutral(esr: u64, hpfar: u64, far: u64) -> NeutralExit {
    if let Some(a) = decode_stage2_abort(esr, hpfar) {
        let access = if a.fetch {
            crate::EPTQ_ACCESS_FETCH
        } else if a.write {
            crate::EPTQ_ACCESS_WRITE
        } else {
            crate::EPTQ_ACCESS_READ
        };
        let fin = if a.s1ptw { 0 } else { crate::EPTQ_FINAL_TRANSLATION };
        return NeutralExit { reason: NEUTRAL_EPT_VIOLATION, qualification: access | fin, gpa: a.ipa_page | (far & (PAGE - 1)) };
    }
    match (esr >> 26) & 0x3F {
        EC_HVC64 => NeutralExit { reason: NEUTRAL_VMCALL, qualification: esr & 0xFFFF, gpa: 0 },
        c => NeutralExit { reason: NEUTRAL_OTHER, qualification: c, gpa: 0 },
    }
}

/// The neutral form of a PHYSICAL interrupt that arrived while the guest ran (taken to EL2 because `HCR_EL2.IMO` is set).
pub const fn neutral_physical_irq() -> NeutralExit {
    NeutralExit { reason: NEUTRAL_EXTERNAL_INTERRUPT, qualification: 0, gpa: 0 }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Protected, Range};

    struct Bump(u64);
    impl FrameAllocator for Bump {
        fn alloc_frame(&mut self) -> Option<u64> {
            let f = self.0;
            self.0 += PAGE;
            Some(f)
        }
    }
    fn ident(h: u64) -> Option<(u64, Stage2Mem)> {
        Some((h, Stage2Mem::Normal))
    }
    fn model() -> Ept {
        let mut e = Ept::new(alloc::vec![Protected(Range::new(0x9000_0000, 0x1000))]);
        e.map(Range::new(0x4000_0000, 0x1000), Range::new(0x8000_0000, 0x1000), Perms::rx()).unwrap();
        e.map(Range::new(0x4000_1000, 0x1000), Range::new(0x8000_1000, 0x1000), Perms::rw()).unwrap();
        e.map(Range::new(0x4000_2000, 0x1000), Range::new(0x8000_2000, 0x1000), Perms::ro()).unwrap();
        e
    }

    /// The register values are the ARM ARM's: T0SZ 25, SL0 1, 4 KiB, 40-bit PS, RES1 bit 31; VMID at bit 48.
    #[test]
    fn vtcr_and_vttbr_carry_the_documented_fields() {
        assert_eq!(VTCR_EL2_VALUE & 0x3F, 25, "T0SZ = 25 -> 39-bit IPA");
        assert_eq!((VTCR_EL2_VALUE >> 6) & 3, 1, "SL0 = 01 -> the walk starts at level 1");
        assert_eq!((VTCR_EL2_VALUE >> 14) & 3, 0, "TG0 = 4 KiB");
        assert_eq!((VTCR_EL2_VALUE >> 16) & 7, 2, "PS = 40 bits");
        assert_eq!(VTCR_EL2_VALUE >> 31, 1, "RES1");
        assert_eq!(vttbr(0x8000_0000, 0x5A), 0x005A_0000_8000_0000);
    }

    /// A leaf carries exactly the model's rights, and the walk agrees with the model for every page (mapped or not).
    #[test]
    fn the_built_tables_agree_with_the_model_on_every_access() {
        let m = model();
        let t = m.build_stage2(&mut Bump(0x10_0000), &ident).unwrap();
        for gpa in (0x3FFF_F000u64..0x4000_4000).step_by(0x800) {
            for a in [Access::Read, Access::Write, Access::Execute] {
                assert_eq!(t.walk(gpa, a), m.access(gpa, a), "gpa {gpa:#x} {a:?}");
            }
        }
        assert_eq!(t.leaf_perms(0x4000_0000), Some(Perms::rx()));
        assert_eq!(t.leaf_perms(0x4000_1000), Some(Perms::rw()));
        assert_eq!(t.leaf_perms(0x4000_2000), Some(Perms::ro()));
        assert_eq!(t.leaf_perms(0x4000_3000), None);
        assert_eq!(t.translate(0x4000_1234), Some(0x8000_1234));
        // root + one level-2 table + one level-3 table: adjacent pages share them
        assert_eq!(t.frame_count(), 3);
    }

    /// The descriptor bits are the architecture's: a RW page has S2AP = 11, XN set, AF set, MemAttr = WB; an RX page has S2AP = 01 and XN clear.
    #[test]
    fn leaf_bits_are_the_architectures() {
        let rw = s2_leaf_entry(0x8000_1000, Perms::rw(), Stage2Mem::Normal, false).unwrap();
        assert_eq!(rw & 0b11, 0b11);
        assert_eq!((rw >> 6) & 3, 0b11);
        assert_ne!(rw & S2_XN, 0);
        assert_ne!(rw & S2_AF, 0);
        assert_eq!((rw >> 2) & 0xF, 0b1111);
        assert_eq!(rw & S2_ADDR_MASK, 0x8000_1000);
        let rx = s2_leaf_entry(0x8000_0000, Perms::rx(), Stage2Mem::Normal, false).unwrap();
        assert_eq!((rx >> 6) & 3, 0b01);
        assert_eq!(rx & S2_XN, 0);
        let dev = s2_leaf_entry(0x0804_0000, Perms::rw(), Stage2Mem::Device, false).unwrap();
        assert_eq!((dev >> 2) & 0xF, 0, "Device-nGnRnE");
        assert_ne!(dev & S2_XN, 0);
    }

    /// What stage 2 cannot express is REFUSED at the encoder: execute-only, write-only, W+X without the space's record, and an executable device page.
    #[test]
    fn what_stage2_cannot_express_is_refused() {
        assert_eq!(s2_leaf_entry(0x8000_0000, Perms::x(), Stage2Mem::Normal, false), Err(Stage2EncodeError::NotReadable));
        let wo = Perms { read: false, write: true, execute: false };
        assert_eq!(s2_leaf_entry(0x8000_0000, wo, Stage2Mem::Normal, false), Err(Stage2EncodeError::NotReadable));
        assert_eq!(s2_leaf_entry(0x8000_0000, Perms::rwx(), Stage2Mem::Normal, false), Err(Stage2EncodeError::WriteExecute));
        assert!(s2_leaf_entry(0x8000_0000, Perms::rwx(), Stage2Mem::Normal, true).is_ok(), "a space that holds a W+X mapping encodes it");
        assert_eq!(s2_leaf_entry(0x0804_0000, Perms::rx(), Stage2Mem::Device, false), Err(Stage2EncodeError::DeviceExecutable));
        assert_eq!(s2_leaf_entry(0x8000_0800, Perms::ro(), Stage2Mem::Normal, false), Err(Stage2EncodeError::Misaligned));
    }

    /// The model's hardware redirect: a model page can land at a different hardware address and memory type; an unmapped model page fails the build.
    #[test]
    fn the_host_callback_redirects_and_can_refuse() {
        let m = model();
        let redirect = |h: u64| -> Option<(u64, Stage2Mem)> {
            if h == 0x8000_2000 {
                Some((0x0804_0000, Stage2Mem::Device))
            } else {
                Some((h + 0x1000_0000, Stage2Mem::Normal))
            }
        };
        let t = m.build_stage2(&mut Bump(0x10_0000), &redirect).unwrap();
        assert_eq!(t.translate(0x4000_0000), Some(0x9000_0000));
        assert_eq!(t.translate(0x4000_2010), Some(0x0804_0010));
        assert_eq!(t.leaf_mem(0x4000_2000), Some(Stage2Mem::Device));
        assert_eq!(t.leaf_mem(0x4000_1000), Some(Stage2Mem::Normal));
        let none = |_h: u64| -> Option<(u64, Stage2Mem)> { None };
        assert!(matches!(m.build_stage2(&mut Bump(0x10_0000), &none), Err(Stage2BuildError::HostUnmapped)));
    }

    /// Out of table frames and an IPA beyond 39 bits are refused, never papered over.
    #[test]
    fn build_refusals() {
        struct Stingy(u32);
        impl FrameAllocator for Stingy {
            fn alloc_frame(&mut self) -> Option<u64> {
                if self.0 == 0 {
                    return None;
                }
                self.0 -= 1;
                Some(0x20_0000 + u64::from(self.0) * PAGE)
            }
        }
        assert!(matches!(model().build_stage2(&mut Stingy(2), &ident), Err(Stage2BuildError::Build(BuildError::OutOfFrames))));
        let mut wide = Ept::new(alloc::vec![]);
        wide.map(Range::new(1 << 39, 0x1000), Range::new(0x8000_0000, 0x1000), Perms::ro()).unwrap();
        assert!(matches!(wide.build_stage2(&mut Bump(0x10_0000), &ident), Err(Stage2BuildError::Build(BuildError::AddressTooLarge))));
    }

    /// ESR / HPFAR decoding: translation, permission and access-flag faults, WnR, the instruction-abort class, and the page base from HPFAR_EL2.
    #[test]
    fn aborts_decode_as_the_architecture_says() {
        // data abort from a lower EL (EC 0x24), translation fault level 3 (DFSC 0b000111), a read; FIPA = 0x4000_3000
        let esr = (0x24u64 << 26) | (1 << 25) | 0b000111;
        let hpfar = (0x4000_3000u64 >> 12) << 4;
        let a = decode_stage2_abort(esr, hpfar).unwrap();
        assert_eq!((a.kind, a.level, a.write, a.fetch, a.ipa_page), (Stage2FaultKind::Translation, 3, false, false, 0x4000_3000));
        // a write to a read-only page: permission fault level 3 (0b001111), WnR
        let esr = (0x24u64 << 26) | (1 << 25) | (1 << 6) | 0b001111;
        let a = decode_stage2_abort(esr, (0x4000_2000u64 >> 12) << 4).unwrap();
        assert_eq!((a.kind, a.level, a.write), (Stage2FaultKind::Permission, 3, true));
        // an instruction abort, access-flag fault level 2 (0b001010)
        let esr = (0x20u64 << 26) | 0b001010;
        let a = decode_stage2_abort(esr, 0).unwrap();
        assert_eq!((a.kind, a.level, a.fetch, a.write), (Stage2FaultKind::AccessFlag, 2, true, false));
        assert_eq!(decode_stage2_abort(0x16u64 << 26, 0), None, "an HVC is not an abort");
        // neutral form: the same EPT-violation shape the VMM already reads
        let n = to_neutral((0x24u64 << 26) | (1 << 6) | 0b001111, (0x4000_2000u64 >> 12) << 4, 0xFFFF_0123);
        assert_eq!(n.reason, NEUTRAL_EPT_VIOLATION);
        assert_ne!(n.qualification & crate::EPTQ_ACCESS_WRITE, 0);
        assert_eq!(n.gpa, 0x4000_2123, "page from HPFAR_EL2, offset from FAR_EL2");
        let h = to_neutral((0x16u64 << 26) | 7, 0, 0);
        assert_eq!((h.reason, h.qualification), (NEUTRAL_VMCALL, 7));
    }

    // ───────────────────────────── F22 unit 3: 2 MiB / 1 GiB BLOCK descriptors ─────────────────────────────

    const M2: u64 = 2 << 20;
    const G1: u64 = 1 << 30;

    /// A block descriptor has type bits `01`, a page's attribute bits, and its output address aligned to the block size (bits [47:21] / [47:30]); a misaligned address is refused.
    /// Planted fault (`plant_s2_block_as_page`): the block carries the page / table type bits -> RED.
    #[test]
    fn a_block_descriptor_has_the_architectures_bits() {
        let b = s2_block_entry(0x8020_0000, Perms::rw(), Stage2Mem::Normal, false, BlockLevel::M2).unwrap();
        assert_eq!(b & 0b11, 0b01, "type: block");
        assert_eq!(b & S2_ADDR_MASK, 0x8020_0000);
        let page = s2_leaf_entry(0, Perms::rw(), Stage2Mem::Normal, false).unwrap();
        assert_eq!(b & !(S2_ADDR_MASK | 0b11), page & !(S2_ADDR_MASK | 0b11), "the attribute bits are a page's");
        let g = s2_block_entry(0xC000_0000, Perms::ro(), Stage2Mem::Normal, false, BlockLevel::G1).unwrap();
        assert_eq!(g & 0b11, 0b01);
        assert_eq!((g >> 6) & 3, 0b01, "read-only: S2AP = 01");
        assert_eq!(s2_block_entry(0x8010_0000, Perms::rw(), Stage2Mem::Normal, false, BlockLevel::M2), Err(Stage2EncodeError::Misaligned), "a 2 MiB block is 2 MiB aligned");
        assert_eq!(s2_block_entry(0x8000_0000 + M2, Perms::rw(), Stage2Mem::Normal, false, BlockLevel::G1), Err(Stage2EncodeError::Misaligned), "a 1 GiB block is 1 GiB aligned");
        assert_eq!(s2_block_entry(0x8000_0000, Perms::x(), Stage2Mem::Normal, false, BlockLevel::M2), Err(Stage2EncodeError::NotReadable), "execute-only is refused for a block as for a page");
    }

    /// A 2 MiB-aligned, contiguous, 2 MiB mapping is ONE block: two table pages (root, level-2), a walk that agrees with the model on every probed access, rights enforced across the block.
    /// Planted faults: `plant_s2_block_off_by_page` (the block's address is one block too high) and `plant_s2_block_perm_ignored` (a read-only block is writable) -> RED.
    #[test]
    fn an_aligned_contiguous_2mib_mapping_is_one_block() {
        let mut e = Ept::new(alloc::vec![]);
        e.map(Range::new(0x4020_0000, M2), Range::new(0x8020_0000, M2), Perms::rw()).unwrap();
        e.map(Range::new(0x4040_0000, M2), Range::new(0x8040_0000, M2), Perms::ro()).unwrap();
        let t = e.build_stage2(&mut Bump(0x10_0000), &ident).unwrap();
        assert_eq!(t.block_count(), 2, "two blocks");
        assert_eq!(t.frame_count(), 2, "the root and one level-2 table: no level-3 tables at all");
        for ipa in [0x4020_0000u64, 0x4020_0008, 0x4020_1000, 0x4030_0000, 0x403F_FFF8, 0x4040_0000, 0x4050_0004, 0x405F_F000, 0x405F_FFF8] {
            for a in [Access::Read, Access::Write, Access::Execute] {
                assert_eq!(t.walk(ipa, a), e.access(ipa, a), "ipa {ipa:#x} {a:?}");
            }
        }
        assert_eq!(t.translate(0x403F_FFF8), Some(0x803F_FFF8), "the offset inside the block is added");
        assert_eq!(t.leaf_span(0x4030_0000), Some(M2));
        assert_eq!(t.translate(0x4060_0000), None, "the byte after the last block is unmapped");
        assert_eq!(t.walk(0x405F_FFF8, Access::Write), Err(crate::AccessFault::Protection), "read-only across the whole block, to its last word");
    }

    /// A 1 GiB-aligned, contiguous, 1 GiB mapping is ONE level-1 block (a single table page: the root).
    #[test]
    fn an_aligned_contiguous_1gib_mapping_is_one_level1_block() {
        let mut e = Ept::new(alloc::vec![]);
        e.map(Range::new(G1, G1), Range::new(0x1_4000_0000, G1), Perms::rw()).unwrap();
        let t = e.build_stage2(&mut Bump(0x10_0000), &ident).unwrap();
        assert_eq!(t.block_count(), 1);
        assert_eq!(t.frame_count(), 1, "only the root");
        assert_eq!(t.leaf_span(G1 + 0x1234_5678), Some(G1));
        for off in [0u64, 0x1000, M2, G1 / 2, G1 - 8] {
            assert_eq!(t.translate(G1 + off), Some(0x1_0000_0000 + G1 + off), "offset {off:#x}");
        }
        assert_eq!(t.translate(2 * G1), None);
    }

    /// Where a block cannot be proven, PAGES are emitted and the walk still agrees with the host callback: a host callback whose pages are not contiguous, a host base that is only page-aligned,
    /// a run shorter than a block, and a run whose memory type changes inside the block.
    /// Planted fault (`plant_s2_block_noncontig`): the contiguity proof looks at the first page only -> RED.
    #[test]
    fn a_block_is_not_emitted_unless_the_hardware_pages_are_contiguous() {
        let mut e = Ept::new(alloc::vec![]);
        e.map(Range::new(0x4020_0000, M2), Range::new(0x8020_0000, M2), Perms::rw()).unwrap();
        // page 100 of the block lives somewhere else in hardware
        let moved = |h: u64| -> Option<(u64, Stage2Mem)> {
            if h == 0x8020_0000 + 100 * 4096 {
                Some((0xA000_0000, Stage2Mem::Normal))
            } else {
                Some((h, Stage2Mem::Normal))
            }
        };
        let t = e.build_stage2(&mut Bump(0x10_0000), &moved).unwrap();
        assert_eq!(t.block_count(), 0, "no block: the pages are not contiguous");
        assert_eq!(t.translate(0x4020_0000 + 100 * 4096 + 8), Some(0xA000_0008), "the moved page is where the callback says");
        assert_eq!(t.translate(0x4020_0000 + 99 * 4096 + 8), Some(0x8020_0000 + 99 * 4096 + 8));
        assert_eq!(t.frame_count(), 3, "root, level-2, one level-3 table");
        // the hardware base is page-aligned only
        let shifted = |h: u64| -> Option<(u64, Stage2Mem)> { Some((h + 0x1000, Stage2Mem::Normal)) };
        let t = e.build_stage2(&mut Bump(0x10_0000), &shifted).unwrap();
        assert_eq!(t.block_count(), 0, "a 2 MiB block needs a 2 MiB-aligned hardware base");
        assert_eq!(t.translate(0x4020_0010), Some(0x8020_1010));
        // a run shorter than a block
        let mut short = Ept::new(alloc::vec![]);
        short.map(Range::new(0x4020_0000, M2 - 4096), Range::new(0x8020_0000, M2 - 4096), Perms::rw()).unwrap();
        assert_eq!(short.build_stage2(&mut Bump(0x10_0000), &ident).unwrap().block_count(), 0);
        // the memory type changes inside the block
        let mixed = |h: u64| -> Option<(u64, Stage2Mem)> { Some((h, if h >= 0x8030_0000 { Stage2Mem::Device } else { Stage2Mem::Normal })) };
        let mut dev = Ept::new(alloc::vec![]);
        dev.map(Range::new(0x4020_0000, M2), Range::new(0x8020_0000, M2), Perms::rw()).unwrap();
        let t = dev.build_stage2(&mut Bump(0x10_0000), &mixed).unwrap();
        assert_eq!(t.block_count(), 0);
        assert_eq!(t.leaf_mem(0x4030_0000), Some(Stage2Mem::Device));
        assert_eq!(t.leaf_mem(0x402F_F000), Some(Stage2Mem::Normal));
    }

    /// Adjacent model mappings that continue each other join into one run, so two adjacent 2 MiB frames with the same rights are two blocks and a block next to pages leaves the pages as pages.
    #[test]
    fn adjacent_mappings_join_and_blocks_sit_beside_pages() {
        let mut e = Ept::new(alloc::vec![]);
        e.map(Range::new(0x4000_0000, 0x1000), Range::new(0x8000_0000, 0x1000), Perms::rx()).unwrap();
        e.map(Range::new(0x4020_0000, M2), Range::new(0x8020_0000, M2), Perms::rw()).unwrap();
        e.map(Range::new(0x4040_0000, M2), Range::new(0x8040_0000, M2), Perms::rw()).unwrap();
        let t = e.build_stage2(&mut Bump(0x10_0000), &ident).unwrap();
        assert_eq!(t.block_count(), 2);
        assert_eq!(t.leaf_span(0x4000_0000), Some(4096));
        assert_eq!(t.leaf_span(0x4050_0000), Some(M2));
        for ipa in [0x4000_0000u64, 0x4000_0FF8, 0x4020_0000, 0x403F_FFF8, 0x4040_0000, 0x405F_FFF8, 0x4060_0000] {
            for a in [Access::Read, Access::Write, Access::Execute] {
                assert_eq!(t.walk(ipa, a), e.access(ipa, a), "ipa {ipa:#x} {a:?}");
            }
        }
    }
}

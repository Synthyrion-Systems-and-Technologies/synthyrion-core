// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The Linux x86 boot-protocol LOADER (F27a U2): read a bzImage's own setup header, place the protected-mode kernel, the initramfs, the command line, the zero page (boot_params),
//! a GDT and identity page tables in guest RAM, and say where the guest starts. Written from the FORMAT of the header (offsets and meanings as documented in the kernel's
//! `boot.rst`), not from any loader's source. The guest is entered at the kernel's 64-bit entry (`load address + 0x200`, `XLF_KERNEL_64`), in long mode with the identity map this module builds, `RSI` = the
//! zero page, interrupts off.
//!
//! Every address and length that comes from the image or the caller is `checked_*`; a layout that does not fit is a named [`LoadError`], never a wrap.

use crate::mem::{GuestMemory, MemError};
use alloc::vec;
use alloc::vec::Vec;

// -- offsets in the bzImage / zero page (the setup header sits at 0x1F1 in both) --
const SETUP_SECTS: usize = 0x1F1;
const BOOT_FLAG: usize = 0x1FE;
const JUMP: usize = 0x200;
const HEADER_MAGIC: usize = 0x202;
const VERSION: usize = 0x206;
const TYPE_OF_LOADER: usize = 0x210;
const LOADFLAGS: usize = 0x211;
const RAMDISK_IMAGE: usize = 0x218;
const RAMDISK_SIZE: usize = 0x21C;
const CMD_LINE_PTR: usize = 0x228;
const INITRD_ADDR_MAX: usize = 0x22C;
const KERNEL_ALIGNMENT: usize = 0x230;
const RELOCATABLE: usize = 0x234;
const XLOADFLAGS: usize = 0x236;
const CMDLINE_SIZE: usize = 0x238;
const PREF_ADDRESS: usize = 0x258;
const INIT_SIZE: usize = 0x260;
// zero-page fields outside the setup header
const E820_ENTRIES: usize = 0x1E8;
const E820_TABLE: usize = 0x2D0;
const EXT_RAMDISK_IMAGE: usize = 0x0C0;
const EXT_RAMDISK_SIZE: usize = 0x0C4;
const EXT_CMD_LINE_PTR: usize = 0x0C8;
const E820_MAX: usize = 128;

/// `boot_flag` of a bzImage.
pub const BOOT_FLAG_VALUE: u16 = 0xAA55;
/// `HdrS` as the little-endian u32 at 0x202.
pub const HDRS: u32 = 0x5372_6448;
/// `loadflags` bit 0: the protected-mode code is loaded high (at 0x100000 or above).
pub const LOADED_HIGH: u8 = 1;
/// `xloadflags` bit 0: the kernel has a 64-bit entry at +0x200.
pub const XLF_KERNEL_64: u16 = 1;
/// The first protocol version with `cmdline_size`, and the first with `xloadflags` / the 64-bit entry.
pub const MIN_PROTOCOL_CMDLINE: u16 = 0x0206;
pub const MIN_PROTOCOL_64: u16 = 0x020C;

/// Fixed low-memory addresses the loader uses (all below the 1 MiB mark, all inside the first E820 RAM range).
pub const ZERO_PAGE_GPA: u64 = 0x7000;
pub const GDT_GPA: u64 = 0x8000;
pub const PML4_GPA: u64 = 0x9000;
pub const CMDLINE_GPA: u64 = 0x2_0000;
/// Page-table pages from PML4: PML4, PDPT, then one PD per GiB of identity map (up to 4).
const PT_PAGES_MAX: u64 = 2 + 4;

/// What the loader refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoadError {
    TooShort,
    BadBootFlag,
    NoHdrS,
    /// The protocol is older than the field the loader needs.
    ProtocolTooOld { have: u16, need: u16 },
    /// No 64-bit entry (`XLF_KERNEL_64` clear).
    No64BitEntry,
    NotLoadedHigh,
    /// The command line is longer than the kernel accepts.
    CmdlineTooLong,
    /// The image is shorter than its own `setup_sects` / `syssize` say.
    TruncatedKernel,
    /// RAM is too small for the kernel's `init_size` at its address, the initramfs and the low structures.
    RamTooSmall,
    /// The initramfs cannot be placed at or below `initrd_addr_max`.
    InitrdAboveMax,
    /// Address arithmetic overflowed.
    Overflow,
    Mem(MemError),
}

impl From<MemError> for LoadError {
    fn from(e: MemError) -> LoadError {
        LoadError::Mem(e)
    }
}

/// What the image says about itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImageInfo {
    pub version: u16,
    pub setup_sects: u8,
    pub loadflags: u8,
    pub xloadflags: u16,
    pub kernel_alignment: u32,
    pub relocatable: bool,
    pub pref_address: u64,
    pub init_size: u32,
    pub cmdline_size: u32,
    pub initrd_addr_max: u32,
    /// Offset in the file of the protected-mode kernel.
    pub kernel_off: usize,
    /// Length of the protected-mode kernel in the file.
    pub kernel_len: usize,
    /// Length of the setup header to copy into the zero page, from 0x1F1.
    pub header_len: usize,
}

fn u8_at(b: &[u8], o: usize) -> Option<u8> {
    b.get(o).copied()
}
fn u16_at(b: &[u8], o: usize) -> Option<u16> {
    Some(u16::from_le_bytes(b.get(o..o.checked_add(2)?)?.try_into().ok()?))
}
fn u32_at(b: &[u8], o: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(o..o.checked_add(4)?)?.try_into().ok()?))
}
fn u64_at(b: &[u8], o: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(o..o.checked_add(8)?)?.try_into().ok()?))
}

/// Parse and validate a bzImage's setup header.
pub fn parse(bz: &[u8]) -> Result<ImageInfo, LoadError> {
    let t = LoadError::TooShort;
    if bz.len() < 0x268 {
        return Err(t);
    }
    if u16_at(bz, BOOT_FLAG).ok_or(t)? != BOOT_FLAG_VALUE {
        return Err(LoadError::BadBootFlag);
    }
    if u32_at(bz, HEADER_MAGIC).ok_or(t)? != HDRS {
        return Err(LoadError::NoHdrS);
    }
    let version = u16_at(bz, VERSION).ok_or(t)?;
    if version < MIN_PROTOCOL_64 {
        return Err(LoadError::ProtocolTooOld { have: version, need: MIN_PROTOCOL_64 });
    }
    let loadflags = u8_at(bz, LOADFLAGS).ok_or(t)?;
    if loadflags & LOADED_HIGH == 0 {
        return Err(LoadError::NotLoadedHigh);
    }
    let xloadflags = u16_at(bz, XLOADFLAGS).ok_or(t)?;
    if xloadflags & XLF_KERNEL_64 == 0 {
        return Err(LoadError::No64BitEntry);
    }
    let raw_sects = u8_at(bz, SETUP_SECTS).ok_or(t)?;
    // setup_sects == 0 means 4 (the format's own rule)
    let setup_sects = if raw_sects == 0 { 4 } else { raw_sects };
    let kernel_off = (usize::from(setup_sects).checked_add(1).ok_or(LoadError::Overflow)?).checked_mul(512).ok_or(LoadError::Overflow)?;
    if kernel_off >= bz.len() {
        return Err(LoadError::TruncatedKernel);
    }
    let kernel_len = bz.len() - kernel_off;
    let jump_len = usize::from(u8_at(bz, JUMP + 1).ok_or(t)?);
    let header_len = (JUMP + 2).checked_add(jump_len).and_then(|e| e.checked_sub(SETUP_SECTS)).ok_or(LoadError::Overflow)?;
    Ok(ImageInfo {
        version,
        setup_sects,
        loadflags,
        xloadflags,
        kernel_alignment: u32_at(bz, KERNEL_ALIGNMENT).ok_or(t)?,
        relocatable: u8_at(bz, RELOCATABLE).ok_or(t)? != 0,
        pref_address: u64_at(bz, PREF_ADDRESS).ok_or(t)?,
        init_size: u32_at(bz, INIT_SIZE).ok_or(t)?,
        cmdline_size: u32_at(bz, CMDLINE_SIZE).ok_or(t)?,
        initrd_addr_max: u32_at(bz, INITRD_ADDR_MAX).ok_or(t)?,
        kernel_off,
        kernel_len,
        header_len,
    })
}

/// Round `v` up to a multiple of `a` (a power of two or any non-zero value). `None` on overflow or `a == 0`.
fn round_up(v: u64, a: u64) -> Option<u64> {
    if a == 0 {
        return None;
    }
    let r = v % a;
    if r == 0 {
        Some(v)
    } else {
        v.checked_add(a - r)
    }
}

/// A defect to plant in the loader, so a named test can be shown to convict it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// The initramfs is placed above `initrd_addr_max` instead of refused.
    IgnoreInitrdMax,
    /// The kernel is placed at an address that is not `kernel_alignment`-aligned.
    MisalignKernel,
    /// The command line is not NUL-terminated in guest memory.
    NoCmdlineNul,
    /// A RAM too small for `init_size` is accepted.
    IgnoreInitSize,
}

/// The result of loading: where the guest starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loaded {
    pub entry_rip: u64,
    pub zero_page: u64,
    pub kernel_gpa: u64,
    pub initrd_gpa: u64,
    pub initrd_len: u64,
    pub cr3: u64,
    pub gdt_base: u64,
    pub gdt_limit: u16,
    /// Bytes of guest RAM the identity map covers.
    pub identity_top: u64,
}

/// Guest RAM `[0, ram_len)` is what the E820 map describes (all one RAM range above the 1 MiB hole and one below 0x9FC00).
pub fn load(mem: &mut dyn GuestMemory, ram_len: u64, bz: &[u8], initrd: &[u8], cmdline: &[u8], plant: Plant) -> Result<Loaded, LoadError> {
    load_with_acpi(mem, ram_len, bz, initrd, cmdline, plant, None)
}

/// [`load`] with the ACPI tables' place named: `acpi` = (RSDP address, region start, region length). The zero page then carries `acpi_rsdp_addr` and an E820 type-3 entry for
/// the region (see [`crate::acpi::patch_zero_page`]); the tables themselves are written by [`crate::acpi::build`].
pub fn load_with_acpi(mem: &mut dyn GuestMemory, ram_len: u64, bz: &[u8], initrd: &[u8], cmdline: &[u8], plant: Plant, acpi: Option<(u64, u64, u64)>) -> Result<Loaded, LoadError> {
    let info = parse(bz)?;
    if cmdline.len() >= info.cmdline_size as usize {
        return Err(LoadError::CmdlineTooLong);
    }
    // -- where the kernel goes: its preferred address, rounded up to its alignment (a relocatable kernel may go anywhere aligned) --
    let align = u64::from(info.kernel_alignment).max(0x1000);
    let mut kernel_gpa = round_up(info.pref_address.max(0x10_0000), align).ok_or(LoadError::Overflow)?;
    if plant == Plant::MisalignKernel {
        kernel_gpa = kernel_gpa.checked_add(0x1000).ok_or(LoadError::Overflow)?;
    }
    let kernel_end = kernel_gpa.checked_add(u64::from(info.init_size).max(info.kernel_len as u64)).ok_or(LoadError::Overflow)?;
    if kernel_end > ram_len && plant != Plant::IgnoreInitSize {
        return Err(LoadError::RamTooSmall);
    }
    // -- the initramfs: at the top of RAM (or of what the protocol allows), 4 KiB aligned, clear of the kernel --
    let initrd_len = initrd.len() as u64;
    let limit = u64::from(info.initrd_addr_max).checked_add(1).ok_or(LoadError::Overflow)?.min(ram_len);
    let top = if plant == Plant::IgnoreInitrdMax { ram_len } else { limit };
    if initrd_len > top {
        // it cannot fit below the protocol's ceiling (or below the top of RAM)
        return Err(if limit < ram_len { LoadError::InitrdAboveMax } else { LoadError::RamTooSmall });
    }
    let initrd_gpa = (top - initrd_len) & !0xFFF;
    if initrd_len > 0 && initrd_gpa < kernel_end {
        return Err(LoadError::RamTooSmall);
    }
    // -- the low structures must fit under the kernel --
    let pt_end = PML4_GPA.checked_add(PT_PAGES_MAX * 0x1000).ok_or(LoadError::Overflow)?;
    if pt_end > CMDLINE_GPA || CMDLINE_GPA + 0x1000 > 0x9_F000 || ram_len < 0x10_0000 {
        return Err(LoadError::RamTooSmall);
    }

    // -- the protected-mode kernel --
    mem.write(kernel_gpa, &bz[info.kernel_off..])?;
    // -- the initramfs --
    if initrd_len > 0 {
        mem.write(initrd_gpa, initrd)?;
    }
    // -- the command line, NUL-terminated --
    let mut cl = cmdline.to_vec();
    if plant != Plant::NoCmdlineNul {
        cl.push(0);
    }
    mem.write(CMDLINE_GPA, &cl)?;
    // -- the zero page: the setup header copied from the image, then the loader's own fields, then the E820 map --
    let mut zp = vec![0u8; 4096];
    let h = &bz[SETUP_SECTS..SETUP_SECTS + info.header_len];
    zp[SETUP_SECTS..SETUP_SECTS + info.header_len].copy_from_slice(h);
    zp[TYPE_OF_LOADER] = 0xFF; // "undefined bootloader" (the protocol's value for a loader with no assigned id)
    let put32 = |zp: &mut Vec<u8>, off: usize, v: u32| zp[off..off + 4].copy_from_slice(&v.to_le_bytes());
    put32(&mut zp, CMD_LINE_PTR, CMDLINE_GPA as u32);
    put32(&mut zp, EXT_CMD_LINE_PTR, (CMDLINE_GPA >> 32) as u32);
    if initrd_len > 0 {
        put32(&mut zp, RAMDISK_IMAGE, initrd_gpa as u32);
        put32(&mut zp, EXT_RAMDISK_IMAGE, (initrd_gpa >> 32) as u32);
        put32(&mut zp, RAMDISK_SIZE, initrd_len as u32);
        put32(&mut zp, EXT_RAMDISK_SIZE, (initrd_len >> 32) as u32);
    }
    // E820: low RAM below the EBDA, then everything from 1 MiB. [0x9FC00, 0x100000) is left out (reserved by omission).
    let e820: Vec<(u64, u64, u32)> = vec![(0, 0x9_F000, 1), (0x10_0000, ram_len.checked_sub(0x10_0000).ok_or(LoadError::RamTooSmall)?, 1)];
    if e820.len() > E820_MAX {
        return Err(LoadError::Overflow);
    }
    zp[E820_ENTRIES] = e820.len() as u8;
    for (i, (a, s, t)) in e820.iter().enumerate() {
        let o = E820_TABLE + i * 20;
        zp[o..o + 8].copy_from_slice(&a.to_le_bytes());
        zp[o + 8..o + 16].copy_from_slice(&s.to_le_bytes());
        zp[o + 16..o + 20].copy_from_slice(&t.to_le_bytes());
    }
    if let Some((rsdp, region, len)) = acpi {
        crate::acpi::patch_zero_page(&mut zp, rsdp, region, len).map_err(|_| LoadError::Overflow)?;
    }
    mem.write(ZERO_PAGE_GPA, &zp)?;
    // -- a GDT: null, (unused), __BOOT_CS = 0x10 (64-bit code), __BOOT_DS = 0x18 (data) --
    let gdt: [u64; 4] = [0, 0, 0x00AF_9A00_0000_FFFF, 0x00CF_9200_0000_FFFF];
    let mut gb = Vec::with_capacity(32);
    for e in gdt {
        gb.extend_from_slice(&e.to_le_bytes());
    }
    mem.write(GDT_GPA, &gb)?;
    // -- identity map of [0, ram_len) with 2 MiB pages: PML4 -> PDPT -> one PD per GiB --
    let gib = round_up(ram_len, 1 << 30).ok_or(LoadError::Overflow)? >> 30;
    if gib == 0 || gib > 4 {
        return Err(LoadError::RamTooSmall);
    }
    let pdpt = PML4_GPA + 0x1000;
    let pd0 = PML4_GPA + 0x2000;
    let flags: u64 = 0x3; // present | writable
    // the PML4 and PDPT pages are written WHOLE (zero, then the entries): guest RAM is not assumed to be zero
    let mut top = vec![0u8; 4096];
    top[..8].copy_from_slice(&(pdpt | flags).to_le_bytes());
    mem.write(PML4_GPA, &top)?;
    let mut pdpt_page = vec![0u8; 4096];
    for g in 0..gib {
        let o = (g * 8) as usize;
        pdpt_page[o..o + 8].copy_from_slice(&((pd0 + g * 0x1000) | flags).to_le_bytes());
    }
    mem.write(pdpt, &pdpt_page)?;
    for g in 0..gib {
        let mut pd = vec![0u8; 4096];
        for i in 0..512u64 {
            let phys = (g << 30) + (i << 21);
            pd[(i * 8) as usize..(i * 8 + 8) as usize].copy_from_slice(&(phys | flags | 0x80).to_le_bytes()); // PS = 2 MiB page
        }
        mem.write(pd0 + g * 0x1000, &pd)?;
    }
    Ok(Loaded {
        entry_rip: kernel_gpa.checked_add(0x200).ok_or(LoadError::Overflow)?,
        zero_page: ZERO_PAGE_GPA,
        kernel_gpa,
        initrd_gpa: if initrd_len > 0 { initrd_gpa } else { 0 },
        initrd_len,
        cr3: PML4_GPA,
        gdt_base: GDT_GPA,
        gdt_limit: 31,
        identity_top: gib << 30,
    })
}

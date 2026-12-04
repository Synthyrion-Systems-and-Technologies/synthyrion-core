// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERN-STEP-4 (lane KSTEP4, 2026-10-13) — the three ring-3 dependency classes that were still open.
//!
//! A driver at CPL 3 cannot execute `in`/`out`, cannot touch `0xCF8`/`0xCFC`, and cannot reach a device
//! BAR. Three of the six things a real driver needs from ring 0 already had a mediated path in `lib.rs`
//! (byte port I/O, IRQ delivery, CPU-side DMA bounding). This file is the other three, built on exactly
//! the same split — **ring 0 performs ONE primitive per request and asks an authority first; the device
//! knowledge stays in the safe driver crate at CPL 3; with no authority installed everything is refused**:
//!
//! | class | syscalls | what ring 0 does | who decides |
//! |---|---|---|---|
//! | 1. word/long port I/O | `SYS_PORT_{OUT,IN}{16,32}` | one `out`/`in` of that width | `set_ioport_wide_hook(port, width, write)` — the WHOLE width must lie in a grant |
//! | 2. PCI config space | `SYS_PCI_CFG_{READ,WRITE}` | one CF8/CFC cycle (or one ECAM load/store for offsets >= 256) | `set_pci_cfg_hook(bdf, offset, width, write, value)` — own function only, register policy |
//! | 3. MMIO windows | `SYS_MMIO_MAP` | maps ONE granted physical window into the live page tables: 4 KiB leaves, uncached, user-accessible, identity | `set_mmio_hook(base, len)`, then a HAL-owned refusal of anything that is RAM |
//!
//! Facts used (never source): Intel SDM Vol 3A 4.5 (paging-structure entry formats, 1 GiB / 2 MiB / 4 KiB
//! leaves, PAT/PCD/PWT, NX), 11.12 (PAT; with the power-on PAT, `PCD:PWT = 11b` selects entry 3 = UC),
//! 6.12/7.x on I/O privilege (CPL > IOPL and no I/O permission bitmap => `#GP`); PCI Local Bus 3.0 section 3.2.2.3.2
//! (configuration mechanism #1: `CONFIG_ADDRESS` 0xCF8 = enable|bus|dev|func|dword, `CONFIG_DATA` 0xCFC..0xCFF
//! carries the byte lanes); PCI Express Base 6.2.2 (ECAM: `base + bus<<20 | dev<<15 | func<<12 | offset`).
//!
//! Nothing here knows what a UART, a NIC or a GPU is.

#![allow(clippy::too_many_arguments)]

use core::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering::SeqCst};

#[cfg(target_arch = "x86_64")]
use super::{
    frame_is_usable_ram, inb, inl, inw, outb, outl, outw, read_cr0, read_cr3, read_msr, usable_ram_ranges_are_set,
    write_cr0, SYS_DENIED,
};

// ── Syscall numbers ──────────────────────────────────────────────────────────────────────────────────
// All below `SYS_HOOK_BASE` (the compile-time assertion in `lib.rs` lists them) and clear of 1, 10, 11,
// 14..=18, 20..=22 and 42, the numbers `lib.rs` already interprets.

/// Write 16 bits to an I/O port. `arg0 = (port << 32) | value`.
pub const SYS_PORT_OUT16: u64 = 23;
/// Read 16 bits from an I/O port. `arg0 = port << 32`.
pub const SYS_PORT_IN16: u64 = 24;
/// Write 32 bits to an I/O port. `arg0 = (port << 32) | value`.
pub const SYS_PORT_OUT32: u64 = 25;
/// Read 32 bits from an I/O port. `arg0 = port << 32`.
pub const SYS_PORT_IN32: u64 = 26;
/// Read 1, 2 or 4 bytes of a function's PCI config space. `arg0` is built by [`pci_cfg_arg`].
pub const SYS_PCI_CFG_READ: u64 = 27;
/// Write 1, 2 or 4 bytes of a function's PCI config space. `arg0` is built by [`pci_cfg_arg`].
pub const SYS_PCI_CFG_WRITE: u64 = 28;
/// Map one granted physical window into the caller's address space. `arg0` is built by [`mmio_arg`].
pub const SYS_MMIO_MAP: u64 = 29;

/// Every number this file interprets, for the compile-time collision assertion in `lib.rs`.
pub const RING3_HW_SYSCALLS: [u64; 7] = [
    SYS_PORT_OUT16,
    SYS_PORT_IN16,
    SYS_PORT_OUT32,
    SYS_PORT_IN32,
    SYS_PCI_CFG_READ,
    SYS_PCI_CFG_WRITE,
    SYS_MMIO_MAP,
];

/// True iff `num` is one of this file's syscalls (the dispatcher's single test).
pub fn is_ring3_hw_syscall(num: u64) -> bool {
    RING3_HW_SYSCALLS.contains(&num)
}

// ── Argument packing: pure, so the host proves it round-trips ───────────────────────────────────────

/// Pack a wide-port request: `(port << 32) | value`.
pub const fn wide_port_arg(port: u16, value: u32) -> u64 {
    ((port as u64) << 32) | value as u64
}

/// Unpack [`wide_port_arg`] into `(port, value)`.
pub const fn wide_port_decode(arg0: u64) -> (u16, u32) {
    (((arg0 >> 32) & 0xFFFF) as u16, arg0 as u32)
}

/// A config-space request as it crosses the syscall boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PciCfgReq {
    /// `bus << 8 | dev << 3 | func`.
    pub bdf: u16,
    /// Byte offset, 0..4096.
    pub offset: u16,
    /// 1, 2 or 4.
    pub width: u8,
    /// The value to write (ignored by a read).
    pub value: u32,
}

/// Build the BDF word from its parts. `dev` is masked to 5 bits and `func` to 3.
pub const fn bdf(bus: u8, dev: u8, func: u8) -> u16 {
    ((bus as u16) << 8) | (((dev & 0x1F) as u16) << 3) | (func & 7) as u16
}

/// Pack a config request into the single `arg0` register the ring-3 syscall ABI carries:
/// `value[0..32] | offset[32..44] | bdf[44..60] | width_code[60..62]` (width code 0/1/2 = 1/2/4 bytes).
/// A width that is not 1, 2 or 4 packs to the reserved code 3, which [`pci_cfg_decode`] refuses.
pub const fn pci_cfg_arg(bdf: u16, offset: u16, width: u8, value: u32) -> u64 {
    let code: u64 = match width {
        1 => 0,
        2 => 1,
        4 => 2,
        _ => 3,
    };
    (value as u64) | (((offset & 0xFFF) as u64) << 32) | ((bdf as u64) << 44) | (code << 60)
}

/// Unpack [`pci_cfg_arg`]. `None` for the reserved width code or for any of the top two bits being set
/// (a request the encoder cannot have produced is not a request).
pub const fn pci_cfg_decode(arg0: u64) -> Option<PciCfgReq> {
    if arg0 >> 62 != 0 {
        return None;
    }
    let width = match (arg0 >> 60) & 3 {
        0 => 1,
        1 => 2,
        2 => 4,
        _ => return None,
    };
    Some(PciCfgReq { bdf: ((arg0 >> 44) & 0xFFFF) as u16, offset: ((arg0 >> 32) & 0xFFF) as u16, width, value: arg0 as u32 })
}

/// The longest window one map request may name: 4095 pages (just under 16 MiB). A BAR bigger than this is
/// mapped in several requests, each of which the authority sees.
pub const MMIO_MAP_MAX_PAGES: u64 = 0xFFF;

/// Pack a map request: the page-aligned physical base with the page count in the low 12 bits.
/// `None` for an unaligned base, a zero or oversized count, or a window that runs past 2^52.
pub const fn mmio_arg(base: u64, pages: u64) -> Option<u64> {
    if base & 0xFFF != 0 || pages == 0 || pages > MMIO_MAP_MAX_PAGES {
        return None;
    }
    if base >= (1u64 << 52) || (base >> 12) + pages > (1u64 << 40) {
        return None;
    }
    Some(base | pages)
}

/// Unpack [`mmio_arg`] into `(base, len_bytes)`. `None` for a zero page count or a window past 2^52.
pub const fn mmio_decode(arg0: u64) -> Option<(u64, u64)> {
    let pages = arg0 & 0xFFF;
    let base = arg0 & !0xFFF;
    if pages == 0 || base >= (1u64 << 52) {
        return None;
    }
    Some((base, pages << 12))
}

// ── Page-table entry arithmetic: pure ───────────────────────────────────────────────────────────────

/// Paging-structure entry bits (Intel SDM Vol 3A, Table 4-19 and friends).
pub mod pte {
    pub const P: u64 = 1 << 0;
    pub const RW: u64 = 1 << 1;
    pub const US: u64 = 1 << 2;
    pub const PWT: u64 = 1 << 3;
    pub const PCD: u64 = 1 << 4;
    pub const PS: u64 = 1 << 7;
    /// PAT bit in a 4 KiB PTE.
    pub const PTE_PAT: u64 = 1 << 7;
    /// PAT bit in a 2 MiB / 1 GiB leaf (bit 12).
    pub const LEAF_PAT: u64 = 1 << 12;
    pub const NX: u64 = 1 << 63;
    /// Frame field of a 4 KiB entry (bits 51:12).
    pub const FRAME_4K: u64 = 0x000F_FFFF_FFFF_F000;
    /// Frame field of a 2 MiB leaf (bits 51:21).
    pub const FRAME_2M: u64 = 0x000F_FFFF_FFE0_0000;
    /// Frame field of a 1 GiB leaf (bits 51:30).
    pub const FRAME_1G: u64 = 0x000F_FFFF_C000_0000;
}

/// The 4 KiB PTE that maps `pa` for a ring-3 MMIO driver: present, writable, user, write-through and
/// cache-disabled with PAT clear (index 3 of the PAT = uncacheable under the architectural power-on
/// PAT, which [`mmio_pat_is_uc`] verifies before anything is mapped), and non-executable when the CPU
/// honours NX. Global is NOT set, so the entry never outlives a CR3 reload by accident.
pub const fn uc_user_pte(pa: u64, nxe: bool) -> u64 {
    (pa & pte::FRAME_4K) | pte::P | pte::RW | pte::US | pte::PWT | pte::PCD | if nxe { pte::NX } else { 0 }
}

/// Entry `i` (0..512) of the page directory that replaces a 1 GiB leaf `leaf`: the same flags, a 2 MiB
/// frame `i * 2 MiB` further on. PAT is bit 12 in both formats, so it carries across unchanged.
pub const fn split_1g_entry(leaf: u64, i: u64) -> u64 {
    (leaf & !pte::FRAME_1G) | ((leaf & pte::FRAME_1G) + i * (1 << 21))
}

/// Entry `i` (0..512) of the page table that replaces a 2 MiB leaf `leaf`: the same flags minus PS, a
/// 4 KiB frame `i * 4 KiB` further on. PAT MOVES from bit 12 (leaf) to bit 7 (PTE) — the detail that
/// `split_to_4k`'s history shows is easy to get wrong.
pub const fn split_2m_entry(leaf: u64, i: u64) -> u64 {
    let pat = if leaf & pte::LEAF_PAT != 0 { pte::PTE_PAT } else { 0 };
    let flags = leaf & !pte::FRAME_2M & !pte::PS & !pte::LEAF_PAT;
    flags | pat | ((leaf & pte::FRAME_2M) + i * 4096)
}

/// True iff PAT entry 3 (`PCD:PWT = 11b`) is uncacheable (type 0x00) in the `IA32_PAT` value `pat`.
pub const fn mmio_pat_is_uc(pat: u64) -> bool {
    (pat >> 24) & 0xFF == 0x00
}

// ── The authorities (all fail-closed: 0 = unset = refuse) ───────────────────────────────────────────

static WIDE_PORT_HOOK: AtomicUsize = AtomicUsize::new(0);
static PCI_CFG_HOOK: AtomicUsize = AtomicUsize::new(0);
static MMIO_HOOK: AtomicUsize = AtomicUsize::new(0);

/// Register the authority for 16/32-bit port I/O: `hook(port, width_bytes, is_write) -> permitted`.
/// The authority is asked about the WHOLE `port..port+width` extent.
pub fn set_ioport_wide_hook(hook: fn(u16, u8, bool) -> bool) {
    WIDE_PORT_HOOK.store(hook as usize, SeqCst);
}

/// Register the authority for PCI config-space access:
/// `hook(bdf, offset, width_bytes, is_write, value) -> permitted`.
pub fn set_pci_cfg_hook(hook: fn(u16, u16, u8, bool, u32) -> bool) {
    PCI_CFG_HOOK.store(hook as usize, SeqCst);
}

/// Register the authority for MMIO window maps: `hook(base, len) -> permitted`.
pub fn set_mmio_hook(hook: fn(u64, u64) -> bool) {
    MMIO_HOOK.store(hook as usize, SeqCst);
}

// ── Class 1: word/long port I/O ──────────────────────────────────────────────────────────────────────

/// Perform a mediated 16/32-bit port access for a ring-3 driver, or refuse it. Returns the value read
/// (zero-extended), `0` for a performed write, or [`SYS_DENIED`] (which no 32-bit value can equal).
#[cfg(target_arch = "x86_64")]
// CLASS 7 — THE HOOK-INDIRECTION ARGUMENT at `mediated_port_access`: same erased-fn-pointer seam, same
// private static, same `h == 0` branch REFUSING. Difference: the authority is asked about the access
// WIDTH as well as the port, so an access that STARTS inside a window and runs past its end is refused.
#[allow(unsafe_code)]
pub(crate) fn mediated_wide_port_access(num: u64, arg0: u64) -> u64 {
    let (port, value) = wide_port_decode(arg0);
    let (width, is_write): (u8, bool) = match num {
        SYS_PORT_OUT16 => (2, true),
        SYS_PORT_IN16 => (2, false),
        SYS_PORT_OUT32 => (4, true),
        SYS_PORT_IN32 => (4, false),
        _ => return SYS_DENIED,
    };
    // A 16-bit write carries 16 bits. Bits above that are not a value, they are an encoding error.
    if width == 2 && value > 0xFFFF {
        return SYS_DENIED;
    }
    let h = WIDE_PORT_HOOK.load(SeqCst);
    if h == 0 {
        return SYS_DENIED; // fail closed: no authority installed, no access
    }
    // SAFETY: h is only ever set by `set_ioport_wide_hook` from a valid `fn(u16, u8, bool) -> bool`.
    #[allow(unsafe_code)]
    let authorize: fn(u16, u8, bool) -> bool = unsafe { core::mem::transmute(h) };
    if !authorize(port, width, is_write) {
        return SYS_DENIED;
    }
    match (width, is_write) {
        (2, true) => {
            outw(port, value as u16);
            0
        }
        (2, false) => inw(port) as u64,
        (_, true) => {
            outl(port, value);
            0
        }
        (_, false) => inl(port) as u64,
    }
}

// ── Class 2: PCI configuration space ─────────────────────────────────────────────────────────────────

/// ECAM base, first and last bus, set once from the ACPI MCFG table. 0 = no ECAM (mechanism #1 only).
static ECAM_BASE: AtomicU64 = AtomicU64::new(0);
static ECAM_BUS_RANGE: AtomicU32 = AtomicU32::new(0); // start_bus << 8 | end_bus

/// How many config cycles went through each mechanism, so a report can say which one it exercised.
static CFG_VIA_CF8: AtomicU32 = AtomicU32::new(0);
static CFG_VIA_ECAM: AtomicU32 = AtomicU32::new(0);

/// Record the ECAM window from MCFG. Refused (returns false) unless the base is 1 MiB-aligned, the window
/// lies wholly below 4 GiB (the only memory the UEFI identity map is guaranteed to cover — a base above
/// that would be a ring-0 `#PF` on the first access, not a refusal), and `start_bus <= end_bus`.
pub fn pci_ecam_set(base: u64, start_bus: u8, end_bus: u8) -> bool {
    if base == 0 || base & 0xF_FFFF != 0 || start_bus > end_bus {
        return false;
    }
    let span = (end_bus as u64 - start_bus as u64 + 1) << 20;
    if base + span > (1u64 << 32) {
        return false;
    }
    ECAM_BUS_RANGE.store(((start_bus as u32) << 8) | end_bus as u32, SeqCst);
    ECAM_BASE.store(base, SeqCst);
    true
}

/// `(base, start_bus, end_bus)` if an ECAM window was recorded.
pub fn pci_ecam() -> Option<(u64, u8, u8)> {
    let base = ECAM_BASE.load(SeqCst);
    if base == 0 {
        return None;
    }
    let r = ECAM_BUS_RANGE.load(SeqCst);
    Some((base, (r >> 8) as u8, r as u8))
}

/// Config cycles performed through `(CF8/CFC, ECAM)` since boot.
pub fn pci_cfg_cycles() -> (u32, u32) {
    (CFG_VIA_CF8.load(SeqCst), CFG_VIA_ECAM.load(SeqCst))
}

/// The CONFIG_ADDRESS dword for mechanism #1: enable (bit 31), bus (23:16), device (15:11), function
/// (10:8), dword-aligned register (7:2). Pure.
pub const fn cf8_address(bdf: u16, offset: u16) -> u32 {
    0x8000_0000 | ((bdf as u32) << 8) | (offset as u32 & 0xFC)
}

/// The ECAM byte address of `offset` in function `bdf` for a window starting at `base` whose first bus is
/// `start_bus`; `None` if the bus lies outside the window. Pure.
pub const fn ecam_address(base: u64, start_bus: u8, end_bus: u8, bdf: u16, offset: u16) -> Option<u64> {
    let bus = (bdf >> 8) as u8;
    if bus < start_bus || bus > end_bus || offset >= 4096 {
        return None;
    }
    Some(base + (((bus - start_bus) as u64) << 20) + (((bdf & 0xFF) as u64) << 12) + offset as u64)
}

/// One config cycle. `None` when the mechanism cannot express it (offset >= 256 without an ECAM window,
/// or a bus outside it).
#[cfg(target_arch = "x86_64")]
// CLASS 2 (MMIO volatile access) for the ECAM arm — the address is `ecam_address`'s, which is inside the
// window `pci_ecam_set` accepted (below 4 GiB, so inside the boot identity map) and is naturally aligned
// to the access width because `mediated_pci_cfg` refuses a misaligned request first. Config space is
// device registers: the access must not be elided, merged or reordered, hence volatile. The CF8/CFC arm
// is plain port I/O under `PciConfigIo`'s exclusivity argument: this runs in the ring-0 syscall handler
// with interrupts masked on a single CPU, so no other user of the pair can interleave.
#[allow(unsafe_code)]
fn cfg_cycle(req: PciCfgReq, is_write: bool) -> Option<u32> {
    if req.offset < 256 {
        let saved = inl(0xCF8);
        outl(0xCF8, cf8_address(req.bdf, req.offset));
        let port = 0xCFC + (req.offset & 3);
        let out = if is_write {
            match req.width {
                1 => outb(port, req.value as u8),
                2 => outw(port, req.value as u16),
                _ => outl(port, req.value),
            }
            0
        } else {
            match req.width {
                1 => inb(port) as u32,
                2 => inw(port) as u32,
                _ => inl(port),
            }
        };
        outl(0xCF8, saved);
        CFG_VIA_CF8.fetch_add(1, SeqCst);
        return Some(out);
    }
    let (base, sb, eb) = pci_ecam()?;
    let addr = ecam_address(base, sb, eb, req.bdf, req.offset)?;
    CFG_VIA_ECAM.fetch_add(1, SeqCst);
    // SAFETY: see the CLASS 2 note above: in-window, below 4 GiB, aligned to the width.
    unsafe {
        let p = addr as usize;
        if is_write {
            match req.width {
                1 => core::ptr::write_volatile(p as *mut u8, req.value as u8),
                2 => core::ptr::write_volatile(p as *mut u16, req.value as u16),
                _ => core::ptr::write_volatile(p as *mut u32, req.value),
            }
            Some(0)
        } else {
            Some(match req.width {
                1 => core::ptr::read_volatile(p as *const u8) as u32,
                2 => core::ptr::read_volatile(p as *const u16) as u32,
                _ => core::ptr::read_volatile(p as *const u32),
            })
        }
    }
}

/// Perform a mediated config-space access for a ring-3 driver, or refuse it.
#[cfg(target_arch = "x86_64")]
// CLASS 7 — THE HOOK-INDIRECTION ARGUMENT at `mediated_port_access`; the authority is asked with the
// fully DECODED request (function, register, width, direction, value) so it can enforce both "your own
// function only" and "these registers only".
#[allow(unsafe_code)]
pub(crate) fn mediated_pci_cfg(num: u64, arg0: u64) -> u64 {
    let is_write = num == SYS_PCI_CFG_WRITE;
    let req = match pci_cfg_decode(arg0) {
        Some(r) => r,
        None => return SYS_DENIED,
    };
    // Structural validity is the MECHANISM's, not policy: a PCI config access never straddles a dword
    // and the space is 4096 bytes. Refused before the authority is even asked.
    if req.offset % (req.width as u16) != 0 || req.offset as u32 + req.width as u32 > 4096 {
        return SYS_DENIED;
    }
    let h = PCI_CFG_HOOK.load(SeqCst);
    if h == 0 {
        return SYS_DENIED; // fail closed
    }
    // SAFETY: h is only ever set by `set_pci_cfg_hook` from a valid `fn(u16, u16, u8, bool, u32) -> bool`.
    #[allow(unsafe_code)]
    let authorize: fn(u16, u16, u8, bool, u32) -> bool = unsafe { core::mem::transmute(h) };
    if !authorize(req.bdf, req.offset, req.width, is_write, req.value) {
        return SYS_DENIED;
    }
    match cfg_cycle(req, is_write) {
        Some(v) => v as u64,
        None => SYS_DENIED,
    }
}

// ── Class 3: MMIO windows ────────────────────────────────────────────────────────────────────────────

/// Why a window could not be mapped, for the boot report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MmioMapError {
    /// The request did not decode, or names a window past the physical-address space.
    BadRequest,
    /// A page of the window is usable RAM (or no firmware memory map was ever recorded, so RAM cannot be
    /// told from MMIO). Mapping RAM into ring 3 is the one thing this path must never do, and it is
    /// refused here whatever the authority said.
    IsRam,
    /// `IA32_PAT` entry 3 is not UC: `PCD:PWT = 11b` would not give an uncached mapping.
    PatNotUncacheable,
    /// A paging structure on the walk is read-only at an intermediate level, or maps a frame that is not
    /// the identity — this path edits only the identity map it can reason about.
    NotIdentityOrReadOnly,
    /// The table pool is spent.
    PoolExhausted,
}

impl MmioMapError {
    /// A stable name for the log line.
    pub fn label(self) -> &'static str {
        match self {
            MmioMapError::BadRequest => "bad-request",
            MmioMapError::IsRam => "is-ram",
            MmioMapError::PatNotUncacheable => "pat-not-uncacheable",
            MmioMapError::NotIdentityOrReadOnly => "not-identity-or-readonly-path",
            MmioMapError::PoolExhausted => "pool-exhausted",
        }
    }
}

/// How many 4 KiB tables the MMIO mapper may take. A 64-bit BAR above 4 GiB costs up to three (PDPT, PD,
/// PT) and splitting a 1 GiB leaf costs one more plus one per 2 MiB split.
pub const MMIO_POOL_PAGES: usize = 24;

#[cfg(target_arch = "x86_64")]
#[repr(C, align(4096))]
struct MmioPool([[u64; 512]; MMIO_POOL_PAGES]);

#[cfg(target_arch = "x86_64")]
struct MmioPoolCell(core::cell::UnsafeCell<MmioPool>);
// SAFETY: pages are handed out one at a time by an atomic `fetch_add`, so two callers never receive the
// same page, and each page is fully populated by its single caller before it is installed.
// CLASS 4 — THE ONE-SHOT-LATCH ARGUMENT at `PtPoolCell`, unchanged.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
unsafe impl Sync for MmioPoolCell {}

#[cfg(target_arch = "x86_64")]
static MMIO_POOL: MmioPoolCell = MmioPoolCell(core::cell::UnsafeCell::new(MmioPool([[0; 512]; MMIO_POOL_PAGES])));
static MMIO_POOL_NEXT: AtomicUsize = AtomicUsize::new(0);

/// Windows mapped for ring 3 and not yet revoked, so [`mmio_revoke_all`] can close exactly those.
const MMIO_LIVE_MAX: usize = 8;
#[cfg(target_arch = "x86_64")] // read and written only by the x86 mapping code; ungated it is dead on every other target (cross_arch_build)
static MMIO_LIVE_BASE: [AtomicU64; MMIO_LIVE_MAX] = [const { AtomicU64::new(0) }; MMIO_LIVE_MAX];
static MMIO_LIVE_PAGES: [AtomicU32; MMIO_LIVE_MAX] = [const { AtomicU32::new(0) }; MMIO_LIVE_MAX];

static MMIO_PAGES_MAPPED: AtomicU32 = AtomicU32::new(0);
static MMIO_REFUSED_BY_HAL: AtomicU32 = AtomicU32::new(0);
static MMIO_SPLIT_1G: AtomicU32 = AtomicU32::new(0);
static MMIO_SPLIT_2M: AtomicU32 = AtomicU32::new(0);

/// What the MMIO mapper has done since boot: `(pages mapped, refused by the HAL's own rules, 1 GiB leaves
/// split, 2 MiB leaves split, pool tables used)`.
pub fn mmio_stats() -> (u32, u32, u32, u32, usize) {
    (
        MMIO_PAGES_MAPPED.load(SeqCst),
        MMIO_REFUSED_BY_HAL.load(SeqCst),
        MMIO_SPLIT_1G.load(SeqCst),
        MMIO_SPLIT_2M.load(SeqCst),
        MMIO_POOL_NEXT.load(SeqCst).min(MMIO_POOL_PAGES),
    )
}

#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
// CLASS 6 (UnsafeCell deref) — THE ONE-SHOT-LATCH ARGUMENT at `pt_pool_take`: a distinct index per
// caller from the atomic, bounds-checked before the deref.
fn mmio_pool_take() -> Option<*mut u64> {
    let i = MMIO_POOL_NEXT.fetch_add(1, SeqCst);
    if i >= MMIO_POOL_PAGES {
        return None;
    }
    // SAFETY: `i` is below the pool length and belongs to exactly one caller.
    #[allow(unsafe_code)]
    Some(unsafe { (*MMIO_POOL.0.get()).0.as_mut_ptr().add(i) as *mut u64 })
}

#[cfg(target_arch = "x86_64")]
fn efer_nxe() -> bool {
    read_msr(0xC000_0080) & (1 << 11) != 0
}

/// Walk to `pa`'s page-table entry, creating or splitting whatever is needed, and return a pointer to
/// the 4 KiB PTE. Every intermediate entry gains U/S (the AND of the levels is what ring 3 sees), but
/// only when it is already writable: an intermediate entry that is read-only would make this path
/// widen permissions on pages it has not been asked about.
///
/// # Safety
/// Ring 0, the paging structures identity-mapped and writable (CR0.WP clear), single CPU with interrupts
/// masked. Reached only from [`mediated_mmio_map`], which establishes all four.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PAGE-TABLE-WALK ARGUMENT at `set_user_accessible`. Difference:
// this one also ALLOCATES and SPLITS, and each new table is fully populated before the entry pointing at
// it is written, so the MMU never sees a half-built table.
#[allow(unsafe_code)]
unsafe fn walk_to_pte(pa: u64) -> Result<*mut u64, MmioMapError> {
    use pte::*;
    let mut table = (read_cr3() & FRAME_4K) as *mut u64;
    // Level 4 -> 3 -> 2: every level but the last must be a table, never a leaf, by the end.
    for &shift in &[39u32, 30, 21] {
        let e = table.add(((pa >> shift) & 0x1FF) as usize);
        let v = *e;
        if v & P == 0 {
            // Nothing mapped here: build the next level empty and install it.
            let next = mmio_pool_take().ok_or(MmioMapError::PoolExhausted)?;
            *e = (next as u64) | P | RW | US;
            table = next;
            continue;
        }
        if v & PS != 0 && shift != 39 {
            // A large leaf. Split it into the next level down, preserving every flag, so the single page
            // we are about to open is the ONLY page that changes.
            let next = mmio_pool_take().ok_or(MmioMapError::PoolExhausted)?;
            if shift == 30 {
                if (v & FRAME_1G) != (pa & FRAME_1G) {
                    return Err(MmioMapError::NotIdentityOrReadOnly);
                }
                for i in 0..512u64 {
                    *next.add(i as usize) = split_1g_entry(v, i);
                }
                MMIO_SPLIT_1G.fetch_add(1, SeqCst);
            } else {
                if (v & FRAME_2M) != (pa & FRAME_2M) {
                    return Err(MmioMapError::NotIdentityOrReadOnly);
                }
                for i in 0..512u64 {
                    *next.add(i as usize) = split_2m_entry(v, i);
                }
                MMIO_SPLIT_2M.fetch_add(1, SeqCst);
            }
            // The new non-leaf entry is P|RW|US: effective permissions are the AND of the levels, and the
            // copied children carry the original leaf's own U/S, R/W and NX, so nothing but our page moves.
            *e = (next as u64) | P | RW | US;
            table = next;
            continue;
        }
        if v & RW == 0 {
            return Err(MmioMapError::NotIdentityOrReadOnly);
        }
        *e = v | US;
        table = (v & FRAME_4K) as *mut u64;
    }
    Ok(table.add(((pa >> 12) & 0x1FF) as usize))
}

/// Map `pages` pages at `base` into ring 3's view, uncached and non-executable. All-or-nothing on the
/// checks that can be made before any entry is written.
///
/// # Safety
/// Ring 0, boot identity map, single CPU, interrupts masked; reached only from [`mediated_mmio_map`].
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PAGE-TABLE-WALK ARGUMENT at `walk_to_pte`. CR0.WP is cleared
// across the edits and restored from the value read, exactly as `run_ring3_task` does for its marks.
#[allow(unsafe_code)]
unsafe fn map_window_user_uc(base: u64, pages: u64) -> Result<(), MmioMapError> {
    // Refusals first, all of them, before a single entry is touched.
    if !usable_ram_ranges_are_set() {
        return Err(MmioMapError::IsRam); // cannot tell RAM from MMIO: fail closed
    }
    if !mmio_pat_is_uc(read_msr(0x277)) {
        return Err(MmioMapError::PatNotUncacheable);
    }
    for i in 0..pages {
        if frame_is_usable_ram(base + i * 4096) {
            return Err(MmioMapError::IsRam);
        }
    }
    let nxe = efer_nxe();
    let cr0 = read_cr0();
    write_cr0(cr0 & !(1u64 << 16));
    let mut result = Ok(());
    for i in 0..pages {
        let pa = base + i * 4096;
        match walk_to_pte(pa) {
            Ok(p) => {
                // A present 4 KiB entry must already be the identity; anything else is not ours to reshape.
                if *p & pte::P != 0 && (*p & pte::FRAME_4K) != pa {
                    result = Err(MmioMapError::NotIdentityOrReadOnly);
                    break;
                }
                *p = uc_user_pte(pa, nxe);
                // CLASS 1 — invlpg is the architectural way to drop one translation (SDM Vol 3A 4.10.4).
                core::arch::asm!("invlpg [{}]", in(reg) pa, options(nostack, preserves_flags));
                MMIO_PAGES_MAPPED.fetch_add(1, SeqCst);
            }
            Err(e) => {
                result = Err(e);
                break;
            }
        }
    }
    write_cr0(cr0);
    result
}

/// Perform a mediated MMIO window map for a ring-3 driver, or refuse it. Returns the window's address in
/// the caller's address space (identical to the physical address) or [`SYS_DENIED`].
#[cfg(target_arch = "x86_64")]
// CLASS 7 — THE HOOK-INDIRECTION ARGUMENT at `mediated_port_access`. Two independent refusals stand in a
// row: the authority (a capability) AND the HAL's own RAM rule inside `map_window_user_uc`. A
// rubber-stamping authority therefore still cannot hand ring 3 kernel memory.
#[allow(unsafe_code)]
pub(crate) fn mediated_mmio_map(arg0: u64) -> u64 {
    let (base, len) = match mmio_decode(arg0) {
        Some(x) => x,
        None => return SYS_DENIED,
    };
    let h = MMIO_HOOK.load(SeqCst);
    if h == 0 {
        return SYS_DENIED; // fail closed
    }
    // SAFETY: h is only ever set by `set_mmio_hook` from a valid `fn(u64, u64) -> bool`.
    #[allow(unsafe_code)]
    let authorize: fn(u64, u64) -> bool = unsafe { core::mem::transmute(h) };
    if !authorize(base, len) {
        return SYS_DENIED;
    }
    // SAFETY: ring 0 inside the syscall handler (interrupts masked by FMASK, single CPU) on the boot
    // identity map; the authority has agreed and `map_window_user_uc` applies its own refusals first.
    #[allow(unsafe_code)]
    let r = unsafe { map_window_user_uc(base, len >> 12) };
    match r {
        Ok(()) => {
            // Remember it so `mmio_revoke_all` can close exactly this window.
            for i in 0..MMIO_LIVE_MAX {
                if MMIO_LIVE_PAGES[i].load(SeqCst) == 0 {
                    MMIO_LIVE_BASE[i].store(base, SeqCst);
                    MMIO_LIVE_PAGES[i].store((len >> 12) as u32, SeqCst);
                    break;
                }
            }
            base
        }
        Err(_) => {
            MMIO_REFUSED_BY_HAL.fetch_add(1, SeqCst);
            SYS_DENIED
        }
    }
}

/// Why the last map the HAL itself refused was refused. Written by [`mediated_mmio_map`]'s caller path
/// only through [`mmio_probe_map`]; a ring-3 driver cannot read it.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn`-free entry to the same mechanism) — ring-0-only, for the boot path to test the HAL's
// OWN refusal independently of any authority (`mediated_mmio_map` always asks the authority first, so a
// rubber-stamping authority could otherwise never be observed being overruled).
#[allow(unsafe_code)]
pub fn mmio_probe_map(base: u64, pages: u64) -> Result<(), MmioMapError> {
    if base & 0xFFF != 0 || pages == 0 || pages > MMIO_MAP_MAX_PAGES || base >= (1u64 << 52) {
        return Err(MmioMapError::BadRequest);
    }
    // SAFETY: as `mediated_mmio_map`; called from the ring-0 boot path with interrupts masked.
    unsafe { map_window_user_uc(base, pages) }
}

/// Close every window [`SYS_MMIO_MAP`] opened: clear U/S on each mapped leaf (the entry stays present and
/// uncached, which is the safer state for MMIO) and forget the windows. Returns the pages closed. Ring 0
/// only — there is no syscall for it, because a driver that could revoke would not need the authority.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe` page-table edit behind a safe signature) — THE PAGE-TABLE-WALK ARGUMENT at
// `walk_to_pte`, the clearing direction, with the same WP discipline. Safe to call because it only ever
// clears a bit on entries this file itself made present, found by a read-only walk that stops at a
// non-present entry or a large leaf.
#[allow(unsafe_code)]
pub fn mmio_revoke_all() -> u32 {
    use pte::*;
    let mut closed = 0u32;
    let cr0 = read_cr0();
    // SAFETY: ring 0 at boot; WP is restored from the value just read.
    #[allow(unsafe_code)]
    unsafe {
        write_cr0(cr0 & !(1u64 << 16));
        for i in 0..MMIO_LIVE_MAX {
            let pages = MMIO_LIVE_PAGES[i].load(SeqCst) as u64;
            if pages == 0 {
                continue;
            }
            let base = MMIO_LIVE_BASE[i].load(SeqCst);
            for k in 0..pages {
                let pa = base + k * 4096;
                let mut table = (read_cr3() & FRAME_4K) as *mut u64;
                let mut leaf: Option<*mut u64> = None;
                for &shift in &[39u32, 30, 21, 12] {
                    let e = table.add(((pa >> shift) & 0x1FF) as usize);
                    if *e & P == 0 {
                        break;
                    }
                    if shift == 12 {
                        leaf = Some(e);
                        break;
                    }
                    if *e & PS != 0 {
                        break; // a large leaf: not ours (we always map 4 KiB), leave it alone
                    }
                    table = (*e & FRAME_4K) as *mut u64;
                }
                if let Some(e) = leaf {
                    if *e & US != 0 {
                        *e &= !US;
                        closed += 1;
                    }
                    // CLASS 1 — invlpg, as in `map_window_user_uc`.
                    core::arch::asm!("invlpg [{}]", in(reg) pa, options(nostack, preserves_flags));
                }
            }
            MMIO_LIVE_PAGES[i].store(0, SeqCst);
            MMIO_LIVE_BASE[i].store(0, SeqCst);
        }
        write_cr0(cr0);
    }
    closed
}

/// The paging-structure LEAF that translates `pa` in the live tables, and its level (`12` = 4 KiB PTE,
/// `21` = 2 MiB PDE, `30` = 1 GiB PDPTE), or `None` if the walk meets a non-present entry. **Read-only**:
/// the ring-0 boot path uses it to check the mapping this file made against the CPU's own tables rather
/// than against the value `map_window_user_uc` returned.
#[cfg(target_arch = "x86_64")]
// CLASS 6 (raw-pointer deref of live paging structures) — THE PAGE-TABLE-WALK ARGUMENT at `walk_to_pte`,
// read direction only, stopping at the first non-present entry, so it never dereferences a table frame
// the tables do not themselves name. Under the boot identity map a table's physical address is a valid
// pointer, the same precondition every walk in this crate rests on.
#[allow(unsafe_code)]
pub fn leaf_entry(pa: u64) -> Option<(u64, u8)> {
    use pte::*;
    let mut table = (read_cr3() & FRAME_4K) as *const u64;
    for &shift in &[39u32, 30, 21, 12] {
        // SAFETY: `table` is CR3's frame or a frame a present entry just named; the index is 9 bits.
        let v = unsafe { core::ptr::read_volatile(table.add(((pa >> shift) & 0x1FF) as usize)) };
        if v & P == 0 {
            return None;
        }
        if shift == 12 || (v & PS != 0 && shift != 39) {
            return Some((v, shift as u8));
        }
        table = (v & FRAME_4K) as *const u64;
    }
    None
}

/// Windows currently open to ring 3.
pub fn mmio_live_windows() -> u32 {
    (0..MMIO_LIVE_MAX).filter(|&i| MMIO_LIVE_PAGES[i].load(SeqCst) != 0).count() as u32
}

// ── #GP resume length ───────────────────────────────────────────────────────────────────────────────

/// Length in bytes of the port instruction that starts with `b0` (and, if `b0` is the operand-size prefix
/// 0x66, `b1`), or `None` if those bytes are not a register-form `in`/`out`.
///
/// The four register forms are one opcode byte each — `in al,dx` 0xEC, `in eax,dx` 0xED, `out dx,al`
/// 0xEE, `out dx,eax` 0xEF — and the 16-bit forms are the same opcode behind the 0x66 operand-size
/// prefix, so two bytes. (Intel SDM Vol 2, `IN`/`OUT`.) The resuming `#GP` handler used to advance RIP by
/// a constant 1, which was right for the one instruction the first demo executed and silently wrong for
/// `in ax, dx`: it would resume on the opcode byte and fault a second time.
pub const fn port_insn_len(b0: u8, b1: u8) -> Option<u64> {
    match b0 {
        0xEC..=0xEF => Some(1),
        0x66 => match b1 {
            0xEC..=0xEF => Some(2),
            _ => None,
        },
        _ => None,
    }
}

/// How far the `#GP` handler resumes past the instruction at `rip`: the decoded port-instruction length,
/// or 1 (the historical behaviour) for bytes that are not one. Reads two bytes at `rip`.
#[cfg(target_arch = "x86_64")]
// CLASS 2 (volatile read of memory the CPU just fetched from) — the address is the saved RIP of a CPL-3
// `#GP`, i.e. an instruction the CPU has already fetched through a user-accessible page, so both bytes
// are mapped unless the instruction ends exactly at the page boundary and the second byte is on an
// unmarked page; the code-address span `run_ring3_task` marks (one page below, two above) covers that.
#[allow(unsafe_code)]
pub(crate) fn gp_resume_len(rip: u64) -> u64 {
    // SAFETY: see the CLASS 2 note above.
    let (b0, b1) = unsafe { (core::ptr::read_volatile(rip as *const u8), core::ptr::read_volatile((rip + 1) as *const u8)) };
    port_insn_len(b0, b1).unwrap_or(1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_port_args_round_trip_and_cannot_alias_the_denial() {
        for (port, v) in [(0u16, 0u32), (0xC040, 0xDEAD_BEEF), (0xFFFF, 0xFFFF_FFFF), (0x3F8, 1)] {
            assert_eq!(wide_port_decode(wide_port_arg(port, v)), (port, v));
        }
        // The denial is u64::MAX; a 32-bit read can never produce it.
        assert!(u32::MAX as u64 != u64::MAX);
    }

    #[test]
    fn pci_cfg_args_round_trip_over_the_whole_field_space() {
        for bus in [0u8, 1, 0x7F, 0xFF] {
            for dev in [0u8, 1, 17, 31] {
                for func in 0..8u8 {
                    for off in [0u16, 4, 0x3C, 0xFC, 0x100, 0xFFC, 0xFFF] {
                        for (w, v) in [(1u8, 0xABu32), (2, 0xBEEF), (4, 0xDEAD_BEEF), (4, 0)] {
                            let b = bdf(bus, dev, func);
                            let got = pci_cfg_decode(pci_cfg_arg(b, off, w, v)).expect("decodes");
                            assert_eq!(got, PciCfgReq { bdf: b, offset: off, width: w, value: v });
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_bad_width_or_stray_high_bits_do_not_decode() {
        assert_eq!(pci_cfg_decode(pci_cfg_arg(0, 0, 3, 0)), None, "width 3 packs to the reserved code");
        assert_eq!(pci_cfg_decode(pci_cfg_arg(0, 0, 8, 0)), None);
        assert_eq!(pci_cfg_decode(pci_cfg_arg(0, 0, 0, 0)), None);
        assert_eq!(pci_cfg_decode(1u64 << 62), None);
        assert_eq!(pci_cfg_decode(1u64 << 63), None);
        assert_eq!(pci_cfg_decode(u64::MAX), None, "the denial value is not a request");
    }

    #[test]
    fn bdf_masks_device_and_function() {
        assert_eq!(bdf(1, 31, 7), 0x01FF);
        assert_eq!(bdf(0, 0x20, 0), 0, "device is five bits");
        assert_eq!(bdf(0, 0, 8), 0, "function is three bits");
    }

    #[test]
    fn mmio_args_round_trip_and_refuse_the_unrepresentable() {
        for (base, pages) in [(0x1000u64, 1u64), (0xB000_0000, 16), (0x8_0000_0000, 4), (0x000F_FFFF_FFFF_F000, 1)] {
            let a = mmio_arg(base, pages).expect("encodes");
            assert_eq!(mmio_decode(a), Some((base, pages << 12)));
        }
        assert_eq!(mmio_arg(0x1001, 1), None, "unaligned base");
        assert_eq!(mmio_arg(0x1000, 0), None, "zero pages");
        assert_eq!(mmio_arg(0x1000, MMIO_MAP_MAX_PAGES + 1), None, "oversized");
        assert_eq!(mmio_arg(1u64 << 52, 1), None, "past the physical-address space");
        assert_eq!(mmio_decode(0x1000), None, "zero page count");
        assert_eq!(mmio_decode(u64::MAX), None, "the denial value is not a window");
    }

    #[test]
    fn cf8_and_ecam_addresses_match_the_pci_spec() {
        // 00:03.0 register 0x10: enable | bus 0 | dev 3 | func 0 | dword 0x10.
        assert_eq!(cf8_address(bdf(0, 3, 0), 0x10), 0x8000_1810);
        // The two low register bits are dropped (dword-aligned), the sub-dword lane is CFC+(off&3).
        assert_eq!(cf8_address(bdf(0, 3, 0), 0x13), 0x8000_1810);
        assert_eq!(cf8_address(bdf(2, 31, 7), 0xFC), 0x8002_FFFC);
        // ECAM: base + bus<<20 | dev<<15 | func<<12 | offset.
        assert_eq!(ecam_address(0xB000_0000, 0, 255, bdf(0, 3, 0), 0x100), Some(0xB001_8100));
        assert_eq!(ecam_address(0xB000_0000, 0, 255, bdf(1, 0, 0), 0), Some(0xB010_0000));
        // A window that starts at bus 4: bus 4 is its first.
        assert_eq!(ecam_address(0xE000_0000, 4, 9, bdf(4, 0, 0), 0), Some(0xE000_0000));
        assert_eq!(ecam_address(0xE000_0000, 4, 9, bdf(3, 0, 0), 0), None);
        assert_eq!(ecam_address(0xE000_0000, 4, 9, bdf(10, 0, 0), 0), None);
        assert_eq!(ecam_address(0xE000_0000, 0, 255, bdf(0, 0, 0), 4096), None);
    }

    #[test]
    fn the_uncached_user_pte_has_exactly_the_bits_the_sdm_names() {
        let e = uc_user_pte(0x8_0000_1000, true);
        assert_eq!(e & pte::FRAME_4K, 0x8_0000_1000);
        for (bit, name) in [(pte::P, "P"), (pte::RW, "RW"), (pte::US, "US"), (pte::PWT, "PWT"), (pte::PCD, "PCD"), (pte::NX, "NX")] {
            assert!(e & bit != 0, "{name} missing");
        }
        assert_eq!(e & pte::PTE_PAT, 0, "PAT must be clear so PCD:PWT=11 selects PAT entry 3");
        assert_eq!(e & (1 << 8), 0, "not global");
        assert_eq!(uc_user_pte(0x1000, false) & pte::NX, 0, "no NX bit on a CPU without NXE (it would be a reserved-bit fault)");
        // A frame bit above 51 must not leak through.
        assert_eq!(uc_user_pte(u64::MAX, false) & !pte::FRAME_4K & !0xFFF, 0);
    }

    #[test]
    fn splitting_a_1g_leaf_preserves_flags_and_walks_the_frames() {
        // A supervisor, writable, executable 1 GiB leaf at 4 GiB with PAT set.
        let leaf = 0x1_0000_0000u64 | pte::P | pte::RW | pte::PS | pte::LEAF_PAT;
        assert_eq!(split_1g_entry(leaf, 0), leaf);
        let e5 = split_1g_entry(leaf, 5);
        assert_eq!(e5 & pte::FRAME_2M, 0x1_0000_0000 + 5 * (1 << 21));
        assert_eq!(e5 & pte::PS, pte::PS);
        assert_eq!(e5 & pte::US, 0, "a supervisor leaf stays supervisor after the split");
        assert_eq!(e5 & pte::LEAF_PAT, pte::LEAF_PAT);
        assert_eq!(split_1g_entry(leaf, 511) & pte::FRAME_2M, 0x1_0000_0000 + 511 * (1 << 21));
        // A user leaf stays user.
        assert!(split_1g_entry(leaf | pte::US, 3) & pte::US != 0);
    }

    #[test]
    fn splitting_a_2m_leaf_moves_pat_from_bit_12_to_bit_7_and_drops_ps() {
        let leaf = 0xB000_0000u64 | pte::P | pte::RW | pte::PS | pte::LEAF_PAT | pte::NX;
        let e = split_2m_entry(leaf, 7);
        assert_eq!(e & pte::FRAME_4K, 0xB000_0000 + 7 * 4096, "bit 12 is now a FRAME bit of the page, not PAT");
        assert_eq!(e & pte::PS, pte::PS, "bit 7 is PAT in a PTE: set because the leaf had PAT");
        assert_eq!(e & pte::NX, pte::NX);
        let no_pat = split_2m_entry(0xB000_0000 | pte::P | pte::RW | pte::PS, 0);
        assert_eq!(no_pat & pte::PTE_PAT, 0, "no PAT in, no PAT out");
        assert_eq!(no_pat & pte::FRAME_4K, 0xB000_0000);
        // The 512 entries tile the 2 MiB exactly once.
        for i in 0..512u64 {
            assert_eq!(split_2m_entry(leaf, i) & pte::FRAME_4K, 0xB000_0000 + i * 4096, "page {i}");
        }
    }

    #[test]
    fn pat_entry_three_must_be_uncacheable_for_the_mapping_to_be_uncached() {
        // The architectural power-on PAT: WB, WT, UC-, UC, WB, WT, UC-, UC.
        let power_on = 0x0007_0406_0007_0406u64;
        assert!(mmio_pat_is_uc(power_on));
        // A firmware that made entry 3 write-back would turn the "uncached" mapping into cached MMIO.
        assert!(!mmio_pat_is_uc(0x0600_0000 | power_on & !0xFF00_0000));
        assert!(!mmio_pat_is_uc(0x0100_0000));
    }

    #[test]
    fn port_instruction_lengths_include_the_operand_size_prefix() {
        for (b0, b1, want) in [
            (0xEC, 0x00, Some(1)), // in al, dx
            (0xED, 0x00, Some(1)), // in eax, dx
            (0xEE, 0x90, Some(1)), // out dx, al
            (0xEF, 0x90, Some(1)), // out dx, eax
            (0x66, 0xED, Some(2)), // in ax, dx
            (0x66, 0xEF, Some(2)), // out dx, ax
            (0x66, 0x90, None),    // a prefix on something else
            (0x90, 0xED, None),    // nop then an `in`: the FIRST byte decides
            (0xE4, 0x60, None),    // in al, imm8 is not the register form
        ] {
            assert_eq!(port_insn_len(b0, b1), want, "{b0:#x} {b1:#x}");
        }
    }

    #[test]
    fn the_syscall_numbers_are_distinct_and_below_the_hook_base() {
        let mut v = RING3_HW_SYSCALLS.to_vec();
        v.sort_unstable();
        v.dedup();
        assert_eq!(v.len(), RING3_HW_SYSCALLS.len());
        assert!(v.iter().all(|&n| n < crate::SYS_HOOK_BASE));
        assert!(is_ring3_hw_syscall(SYS_MMIO_MAP) && !is_ring3_hw_syscall(crate::SYS_PORT_IN8));
    }
}

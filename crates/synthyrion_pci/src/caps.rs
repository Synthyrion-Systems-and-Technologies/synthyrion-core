// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! THE CAPABILITY LIST AND THE BAR EXTENT — the two places a PCI device hands software numbers
//! that become ADDRESSES, decided in a crate that cannot dereference one.
//!
//! # What was here before, and what it did with those numbers
//!
//! `synthyrion_hal::virtio_caps` walked the capability list and `synthyrion_hal::virtio_gpu_open` turned each
//! virtio capability into an `synthyrion_hal::MmioRegion` with
//!
//! ```ignore
//! MmioRegion::new((base + cap.offset as u64) as usize, cap.length as usize)
//! ```
//!
//! — an `unsafe fn` whose window is `base + offset .. base + offset + length`, where **`offset`
//! and `length` are two u32s the DEVICE reports about itself**. The `SAFETY` comment over that
//! call said, in as many words, *"an inflated length can therefore only widen the window the
//! device itself claimed, never escape the BAR it was read from."*
//!
//! **Nothing enforced that, and it is not true.** `MmioRegion`'s bounds check — `MmioWindow::at`,
//! which is genuinely airtight — compares an access offset against `self.len`, and `self.len` IS
//! the device's own `cap.length`. So the pair `(offset, length)` chooses both ends of the window:
//! a device answering `offset = 0x7F00_0000, length = 0xFFFF_FFFF` gets a bounds-checked window
//! covering four gigabytes of physical address space starting two gigabytes above its BAR, and
//! every `common.write8(...)` in the virtio handshake is then a volatile write to an address the
//! DEVICE picked. On the identity-mapped boot that is kernel text, the page tables, another
//! device's registers, or an MSI-X table — the exact thing
//! `synthyrion_hal`'s own DMA section says software cannot audit after the fact.
//!
//! A `SAFETY` comment is not a measurement. The bound it asserted needed a BAR LENGTH to be
//! checkable at all, and nothing in the tree read one: [`crate::probe`] records BAR *values* and
//! `synthyrion_hal::pci_memory_bar` decoded a *base*. This module reads the length, and every rule that
//! turns device-reported numbers into an address extent lives here, in `#![forbid(unsafe_code)]`,
//! where a host test can sweep it against a hostile device that no QEMU invocation can produce.
//!
//! # The second defect, in the walk itself
//!
//! The walk read its capability body with `pci.read32(bdf.config_address(ptr + 4))`, `ptr + 8`,
//! `ptr + 12` and `ptr + 16` — **`u8` additions on a pointer the device supplies**. `ptr` comes
//! from the previous capability's `cap_next` byte masked with `0xFC`, so a device can present
//! `0xFC`, and `0xFC + 16` does not fit in a `u8`: a debug build panics (on bare metal with
//! `panic = "abort"`, a dead machine, triggered by a device) and a release build wraps to `0x00`
//! and reads the vendor/device ID dword as a `notify_multiplier`. [`cap_field_offset`] is that
//! arithmetic with the header's own 256-byte size as its bound.
//!
//! # Provenance — facts, not expression
//!
//! Every offset, bit and mask below is from the published PCI configuration-header layout and the
//! virtio 1.0 specification's PCI capability structure, per the owner's ruling: *"device IDs,
//! register maps and datasheets — facts, not expression."* No driver source of any licence was
//! read to write it.

use crate::{Bdf, ConfigSpace};

// ── configuration-header facts ───────────────────────────────────────────────────────────────────

/// Dword offset of `status:command`. The status word is bits 31:16.
pub const OFF_STATUS_COMMAND: u8 = 0x04;
/// Bit 4 of the PCI status word: this function implements a capability list.
pub const STATUS_CAP_LIST: u16 = 0x10;
/// Offset of the capabilities pointer byte in a type-0 configuration header.
pub const OFF_CAP_PTR: u8 = 0x34;
/// Offset of BAR0. BARs are consecutive dwords from here.
pub const OFF_BAR0: u8 = 0x10;
/// The highest dword-aligned offset a 256-byte configuration header can hold: a dword read at `o`
/// covers `o..o + 4`, so `o` must not exceed `0x100 - 4`.
pub const LAST_CONFIG_DWORD: u8 = 0xFC;
/// The first offset a capability may begin at — everything below is the standard header.
pub const FIRST_CAP_OFFSET: u8 = 0x40;
/// Hops the capability walk will take before giving up. A `cap_next` chain is device-controlled and
/// can be a cycle; an unbounded walk is a hang the boot never recovers from. 48 is more than the
/// 0xC0 usable bytes divided by the 4-byte minimum capability can hold.
pub const MAX_CAP_HOPS: usize = 48;
/// PCI capability id for a vendor-specific capability — how virtio 1.0 advertises its registers.
pub const CAP_ID_VENDOR: u8 = 0x09;

// ── virtio 1.0 PCI capability facts (spec §4.1.4) ────────────────────────────────────────────────

/// `cfg_type` of the common configuration structure.
pub const VIRTIO_PCI_CAP_COMMON_CFG: u8 = 1;
/// `cfg_type` of the notification structure — the only one carrying a fifth dword.
pub const VIRTIO_PCI_CAP_NOTIFY_CFG: u8 = 2;
/// `cfg_type` of the ISR status structure.
pub const VIRTIO_PCI_CAP_ISR_CFG: u8 = 3;
/// How many `cfg_type` values this decoder keeps a slot for (0..=5).
pub const VIRTIO_CFG_TYPES: usize = 6;

/// Bytes in a `virtio_pci_cap` — `cap_vndr`, `cap_next`, `cap_len`, `cfg_type`, `bar`, three
/// padding/id bytes, `offset`, `length`. The device reports its own `cap_len`; a device that
/// reports FEWER bytes than it is about to be read for is describing a capability that overlaps
/// whatever follows it, and is refused rather than read past.
pub const VIRTIO_CAP_LEN: u8 = 16;
/// Bytes in a `virtio_pci_notify_cap` — [`VIRTIO_CAP_LEN`] plus `notify_off_multiplier`.
pub const VIRTIO_NOTIFY_CAP_LEN: u8 = 20;

/// Field offsets inside a virtio PCI capability, from its first byte.
mod field {
    /// `cap_vndr:cap_next:cap_len:cfg_type` — the four header bytes, low to high.
    pub const HEADER: u8 = 0;
    /// `bar` in bits 7:0; `id`/padding above it.
    pub const BAR: u8 = 4;
    /// `offset` — byte offset of the structure inside the BAR.
    pub const OFFSET: u8 = 8;
    /// `length` — byte length of the structure.
    pub const LENGTH: u8 = 12;
    /// `notify_off_multiplier`, present only on `VIRTIO_PCI_CAP_NOTIFY_CFG`.
    pub const NOTIFY_MULTIPLIER: u8 = 16;
}

// ── the pure decisions ───────────────────────────────────────────────────────────────────────────

/// The configuration-space offset of the dword `field` bytes into the capability whose header
/// begins at `ptr`, or `None` when that dword would leave the 256-byte configuration header.
///
/// This is the whole of the `ptr + 4` / `ptr + 8` / `ptr + 12` / `ptr + 16` arithmetic the walk
/// used to perform in `u8`. Two things it refuses that the old form did not:
///
/// * `ptr + field` above 255 — a `u8` overflow. `cap_next` is device-supplied and masked to `0xFC`,
///   so `0xFC` is reachable and `0xFC + 16` is not a `u8`.
/// * `ptr + field` in `0xFD..=0xFF` — representable, but a dword read there runs off the end of the
///   header. What a bridge returns for it is not specified, and `Bdf::config_address` masks the low
///   two bits, so `0xFD` would silently read the dword at `0xFC`.
pub const fn cap_field_offset(ptr: u8, field: u8) -> Option<u8> {
    match ptr.checked_add(field) {
        Some(o) if o <= LAST_CONFIG_DWORD => Some(o),
        _ => None,
    }
}

/// A memory BAR's physical extent: where it starts and how many bytes it decodes.
///
/// The LENGTH is the half nothing in this tree read before. Without it, "is this capability inside
/// its BAR" is not a question anyone can answer, which is why the answer used to be a comment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BarExtent {
    /// Physical base address the BAR decodes at, as firmware assigned it.
    pub base: u64,
    /// Bytes the BAR decodes. Always a power of two — a BAR's size is expressed by which low
    /// address bits it leaves hardwired to zero.
    pub len: u64,
}

/// Decode a BAR size probe: `readback` is what the BAR dword(s) read as after all-ones was written
/// to them. `None` when the BAR is unimplemented (every bit reads back zero).
///
/// A BAR reports its size by hardwiring its low address bits to zero: after writing all-ones, the
/// bits that stay set are the ones it decodes, so the length is the complement of the masked
/// readback plus one. `is_64bit` selects which width to complement in — getting that wrong turns a
/// 32-bit BAR's `0xFFFF_C000` into a length of `0xFFFF_FFFF_0000_4000`, which is the failure this
/// argument exists to prevent.
pub const fn bar_len_from_probe(readback: u64, is_64bit: bool) -> Option<u64> {
    let width_mask: u64 = if is_64bit { u64::MAX } else { 0xFFFF_FFFF };
    // The low four bits are the BAR's TYPE field, not address bits, and read back as written.
    let masked = readback & !0xF_u64 & width_mask;
    if masked == 0 {
        return None; // unimplemented BAR: nothing decodes, so there is no extent
    }
    Some(((!masked) & width_mask).wrapping_add(1))
}

/// Why a device-reported capability window was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WindowRefusal {
    /// `length` is zero: the structure admits no access at all, so naming an address for it is
    /// meaningless. Refused by name rather than handed on as an empty window, because an empty
    /// window and a refused one are different incidents.
    ZeroLength,
    /// `offset + length` overflowed, or ran past the end of the BAR. **This is the escape.**
    OutsideBar,
    /// `base + offset` overflowed the address space.
    AddressOverflow,
}

/// The physical window one virtio capability names, or why it is refused.
///
/// `offset` and `length` are the device's own two u32s. The rule is the virtio 1.0 specification's
/// own requirement on them — the structure lies wholly inside the BAR it named — and it is checked
/// here rather than asserted in a comment beside an `unsafe` constructor.
///
/// Returns `(base_address, length)`; the caller passes exactly those two to whatever wraps a
/// bounds-checked MMIO window around them, and a window built this way cannot name an address
/// outside a BAR firmware assigned to the function being driven.
pub const fn cap_window_in_bar(
    bar: BarExtent,
    offset: u32,
    length: u32,
) -> Result<(u64, u64), WindowRefusal> {
    if length == 0 {
        return Err(WindowRefusal::ZeroLength);
    }
    let off = offset as u64;
    let len = length as u64;
    // `off + len` cannot overflow u64 (two u32s), but say so with the checked form anyway so the
    // rule survives a widening of either field.
    let end = match off.checked_add(len) {
        Some(e) => e,
        None => return Err(WindowRefusal::OutsideBar),
    };
    if end > bar.len {
        return Err(WindowRefusal::OutsideBar);
    }
    match bar.base.checked_add(off) {
        Some(a) => Ok((a, len)),
        None => Err(WindowRefusal::AddressOverflow),
    }
}

/// How many bytes of a virtio capability must be present for `cfg_type` to be decodable.
///
/// The notification capability carries a fifth dword (`notify_off_multiplier`); every other type
/// stops at four. A device reporting a shorter `cap_len` than this is describing a structure that
/// does not contain the field about to be read out of it.
pub const fn virtio_cap_min_len(cfg_type: u8) -> u8 {
    if cfg_type == VIRTIO_PCI_CAP_NOTIFY_CFG {
        VIRTIO_NOTIFY_CAP_LEN
    } else {
        VIRTIO_CAP_LEN
    }
}

// ── the walk ─────────────────────────────────────────────────────────────────────────────────────

/// One virtio 1.0 PCI capability, as the device reported it. Every field is device-controlled; none
/// of them is an address until [`cap_window_in_bar`] has agreed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VirtioCap {
    /// Which BAR the structure lives in.
    pub bar: u8,
    /// Byte offset of the structure inside that BAR.
    pub offset: u32,
    /// Byte length of the structure.
    pub length: u32,
    /// `notify_off_multiplier`, zero for every `cfg_type` but the notification one.
    pub notify_multiplier: u32,
}

/// Walk the capability list collecting the virtio structure capabilities, indexed by `cfg_type`.
///
/// `None` when the function reports no capability list at all. Otherwise an array whose `i`th slot
/// holds the first capability with `cfg_type == i`, or `None` — first of each type wins, as the
/// spec permits duplicates naming different BARs.
///
/// Bounded three ways against a hostile or broken device: [`MAX_CAP_HOPS`] iterations, so a cyclic
/// `cap_next` chain terminates; [`cap_field_offset`], so no read leaves the configuration header;
/// and [`virtio_cap_min_len`], so a capability whose own reported `cap_len` is shorter than the
/// fields being read out of it is skipped rather than read past.
pub fn virtio_caps(
    cfg: &impl ConfigSpace,
    bdf: Bdf,
) -> Option<[Option<VirtioCap>; VIRTIO_CFG_TYPES]> {
    let status = (cfg.read32(bdf.config_address(OFF_STATUS_COMMAND)) >> 16) as u16;
    if status & STATUS_CAP_LIST == 0 {
        return None;
    }
    let mut caps: [Option<VirtioCap>; VIRTIO_CFG_TYPES] = [None; VIRTIO_CFG_TYPES];
    let mut ptr = (cfg.read32(bdf.config_address(OFF_CAP_PTR)) & 0xFC) as u8;
    for _ in 0..MAX_CAP_HOPS {
        if ptr < FIRST_CAP_OFFSET {
            break; // 0 terminates; anything below the standard header is not a capability
        }
        let Some(h_off) = cap_field_offset(ptr, field::HEADER) else { break };
        let d0 = cfg.read32(bdf.config_address(h_off));
        let id = (d0 & 0xFF) as u8;
        let next = ((d0 >> 8) & 0xFF) as u8;
        let cap_len = ((d0 >> 16) & 0xFF) as u8;
        let cfg_type = ((d0 >> 24) & 0xFF) as u8;

        if id == CAP_ID_VENDOR
            && (cfg_type as usize) < VIRTIO_CFG_TYPES
            && cap_len >= virtio_cap_min_len(cfg_type)
        {
            // Every read below is `Some(..)` or the whole capability is skipped: a field that does
            // not fit inside the configuration header is not a field this device has.
            if let (Some(bar_off), Some(off_off), Some(len_off)) = (
                cap_field_offset(ptr, field::BAR),
                cap_field_offset(ptr, field::OFFSET),
                cap_field_offset(ptr, field::LENGTH),
            ) {
                let notify_multiplier = if cfg_type == VIRTIO_PCI_CAP_NOTIFY_CFG {
                    match cap_field_offset(ptr, field::NOTIFY_MULTIPLIER) {
                        Some(m_off) => cfg.read32(bdf.config_address(m_off)),
                        None => {
                            ptr = next & 0xFC;
                            continue; // the multiplier is off the end of the header
                        }
                    }
                } else {
                    0
                };
                let cap = VirtioCap {
                    bar: (cfg.read32(bdf.config_address(bar_off)) & 0xFF) as u8,
                    offset: cfg.read32(bdf.config_address(off_off)),
                    length: cfg.read32(bdf.config_address(len_off)),
                    notify_multiplier,
                };
                if caps[cfg_type as usize].is_none() {
                    caps[cfg_type as usize] = Some(cap);
                }
            }
        }
        ptr = next & 0xFC;
    }
    Some(caps)
}

// ── the BAR extent, which needs a WRITE ──────────────────────────────────────────────────────────

/// A source of PCI configuration dwords that can also write one.
///
/// Split from [`ConfigSpace`] rather than folded into it: reading config space is what enumeration
/// needs and is harmless, while writing it reprograms a device. Only [`memory_bar_extent`] — which
/// writes all-ones to a BAR and puts the original back — needs the write half, and a caller that
/// only enumerates keeps a trait it cannot reprogram anything through.
///
/// `synthyrion_hal::PciConfigIo::write32(&self, config_address: u32, value: u32)` matches exactly.
pub trait ConfigWrite: ConfigSpace {
    /// Write the config dword selected by `config_address` (bit 31 set, register dword-aligned).
    fn write32(&self, config_address: u32, value: u32);
}

/// Read a memory BAR's base **and length**, following the 64-bit two-dword form.
///
/// `None` for an out-of-range index, an I/O BAR, an unassigned base (firmware enumerated nothing —
/// a real outcome, and one that must not be silently treated as "address 0"), a 64-bit BAR in the
/// last slot (its high half has nowhere to live), or a BAR that reports no size.
///
/// # The caller's obligation, and it is not a memory-safety one
///
/// Sizing a BAR means writing all-ones to it, reading back which bits stayed set, and writing the
/// original value again. **While all-ones is in the register the BAR decodes at a bogus address**,
/// so the caller must have cleared `COMMAND.MEMORY` for this function first and must not enable it
/// until this returns. Every value written is restored before return, including on every refusal
/// path, so a refused BAR is left exactly as firmware programmed it.
pub fn memory_bar_extent(cfg: &impl ConfigWrite, bdf: Bdf, index: u8) -> Option<BarExtent> {
    if index > 5 {
        return None;
    }
    let lo_addr = bdf.config_address(OFF_BAR0 + 4 * index);
    let lo = cfg.read32(lo_addr);
    if lo & 1 != 0 {
        return None; // I/O space BAR — virtio 1.0 structures live in memory BARs
    }
    let is_64bit = (lo >> 1) & 0x3 == 0x2;
    if is_64bit && index >= 5 {
        return None; // the high half would occupy index 6, which does not exist
    }
    let hi_addr = bdf.config_address(OFF_BAR0 + 4 * index + 4);
    let hi = if is_64bit { cfg.read32(hi_addr) } else { 0 };

    let base = (lo & 0xFFFF_FFF0) as u64 | ((hi as u64) << 32);

    // THE PROBE. All-ones in, read back, original out — in that order, with the restore before any
    // decision, so no refusal path can leave the BAR holding 0xFFFF_FFFF.
    cfg.write32(lo_addr, 0xFFFF_FFFF);
    if is_64bit {
        cfg.write32(hi_addr, 0xFFFF_FFFF);
    }
    let probe_lo = cfg.read32(lo_addr);
    let probe_hi = if is_64bit { cfg.read32(hi_addr) } else { 0 };
    cfg.write32(lo_addr, lo);
    if is_64bit {
        cfg.write32(hi_addr, hi);
    }

    if base == 0 {
        return None; // firmware left this BAR unassigned
    }
    let readback = (probe_lo as u64) | ((probe_hi as u64) << 32);
    let len = bar_len_from_probe(readback, is_64bit)?;
    Some(BarExtent { base, len })
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The MSI-X capability (PCI Local Bus 3.0 section 6.8.2; PCIe 6.1.4), decoded the way `caps` decodes virtio's: every number is the device's, and is checked before it becomes an address.**
//!
//! F28d (2026-10-31): the guest-side virtio-console takes its receive interrupt through ONE MSI-X table entry. This module is the pure half: find the capability (bounded walk), decode the
//! table's BAR / offset / size, say how many bytes the table occupies, build one table entry, and flip the enable / function-mask bits. The writes (config space, the table in a BAR) and the
//! IDT vector are the caller's; the BAR window is checked with [`crate::caps::cap_window_in_bar`] against a [`crate::caps::BarExtent`] before an MMIO window is built.
use crate::caps::{cap_field_offset, MAX_CAP_HOPS, OFF_CAP_PTR, OFF_STATUS_COMMAND, FIRST_CAP_OFFSET, STATUS_CAP_LIST};
use crate::{Bdf, ConfigSpace};

/// Capability id of MSI-X.
pub const CAP_ID_MSIX: u8 = 0x11;
/// Bytes of one MSI-X table entry (address low, address high, data, vector control).
pub const ENTRY_LEN: u32 = 16;
/// Message Control bit 15: MSI-X enable.
pub const CTRL_ENABLE: u16 = 1 << 15;
/// Message Control bit 14: function mask (every vector masked while set).
pub const CTRL_FUNCTION_MASK: u16 = 1 << 14;
/// Vector Control bit 0: this vector is masked.
pub const VECTOR_MASKED: u32 = 1;

/// A decoded MSI-X capability. `cap` is its config-space offset (Message Control is the high half of the dword at `cap`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MsixCap {
    pub cap: u8,
    /// Table size: the number of entries (the register holds N-1).
    pub entries: u16,
    /// BAR index (BIR) holding the table.
    pub table_bar: u8,
    /// Byte offset of the table inside that BAR (8-byte aligned; the low 3 bits are the BIR).
    pub table_offset: u32,
    pub pba_bar: u8,
    pub pba_offset: u32,
}

impl MsixCap {
    /// Bytes the table occupies (`entries * 16`).
    pub const fn table_bytes(&self) -> u32 {
        self.entries as u32 * ENTRY_LEN // entries <= 2048, so at most 32 KiB: no overflow
    }
}

/// Walk the capability list for MSI-X: bounded by [`MAX_CAP_HOPS`] and by the configuration header (a `cap_next` of `0xFF` cannot read past it). `None` when the function has no
/// capability list, no MSI-X capability, or the capability's own fields would lie off the end of the header. A BIR of 6 or 7 (reserved) is refused.
pub fn msix_cap(cfg: &impl ConfigSpace, bdf: Bdf) -> Option<MsixCap> {
    let status = (cfg.read32(bdf.config_address(OFF_STATUS_COMMAND)) >> 16) as u16;
    if status & STATUS_CAP_LIST == 0 {
        return None;
    }
    let mut ptr = (cfg.read32(bdf.config_address(OFF_CAP_PTR)) & 0xFC) as u8;
    for _ in 0..MAX_CAP_HOPS {
        if ptr < FIRST_CAP_OFFSET {
            return None;
        }
        let h = cfg.read32(bdf.config_address(cap_field_offset(ptr, 0)?));
        if (h & 0xFF) as u8 == CAP_ID_MSIX {
            let ctrl = (h >> 16) as u16;
            let table = cfg.read32(bdf.config_address(cap_field_offset(ptr, 4)?));
            let pba = cfg.read32(bdf.config_address(cap_field_offset(ptr, 8)?));
            let (table_bar, pba_bar) = ((table & 7) as u8, (pba & 7) as u8);
            if table_bar > 5 || pba_bar > 5 {
                return None;
            }
            return Some(MsixCap { cap: ptr, entries: (ctrl & 0x7FF) + 1, table_bar, table_offset: table & !7, pba_bar, pba_offset: pba & !7 });
        }
        ptr = ((h >> 8) & 0xFC) as u8;
    }
    None
}

/// The four dwords of a table entry: message address (low, 32-bit; the high dword is 0), message data, and Vector Control (masked or not). The address and data are the platform's MSI
/// message for the target (`synthyrion_apic::msi_address` / `msi_data`); this crate does not depend on the APIC layer.
pub const fn entry_dwords(addr_lo: u32, data: u32, masked: bool) -> [u32; 4] {
    [addr_lo, 0, data, if masked { VECTOR_MASKED } else { 0 }]
}

/// Message Control with MSI-X enabled and the function mask CLEAR (set the table up first, then this).
pub const fn ctrl_enabled(ctrl: u16) -> u16 {
    (ctrl | CTRL_ENABLE) & !CTRL_FUNCTION_MASK
}

/// Message Control with MSI-X disabled.
pub const fn ctrl_disabled(ctrl: u16) -> u16 {
    ctrl & !CTRL_ENABLE
}

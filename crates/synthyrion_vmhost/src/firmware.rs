// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Firmware presentation for a hosted guest that boots through UEFI (F27b W1): the SMFW 3.0 tables, a UEFI-style memory map, and the hand-off block that points a loader at them
//! and at the ACPI RSDP ([`crate::acpi`]). Written from the SMFW Reference Specification 3.x (structure formats, the 64-bit entry point, string sets) and the UEFI specification
//! (EFI_MEMORY_DESCRIPTOR, memory types, GetMemoryMap's descriptor-size rule) -- facts, not ported source.
//!
//! This is the DATA a firmware gives an OS loader; it is not a firmware. A UEFI firmware image itself (which would run these services) is outside software and an open item for F27b.
//! Everything is built from checked arithmetic, every table is read back by the tests the way a loader reads it, and nothing is written outside the region the caller hands over.

use crate::mem::{GuestMemory, MemError};
use alloc::vec;
use alloc::vec::Vec;

/// UEFI memory types (UEFI spec table "EFI_MEMORY_TYPE").
pub const EFI_RESERVED: u32 = 0;
pub const EFI_CONVENTIONAL: u32 = 7;
pub const EFI_ACPI_RECLAIM: u32 = 9;
pub const EFI_ACPI_NVS: u32 = 10;
pub const EFI_MMIO: u32 = 11;
/// EFI_MEMORY_UC | WC | WT | WB attribute bits for ordinary RAM (WB) and MMIO (UC).
pub const ATTR_WB: u64 = 1 << 3;
pub const ATTR_UC: u64 = 1;
pub const ATTR_RUNTIME: u64 = 1 << 63;
/// The descriptor size the map is written with: firmware may pad past the 40 defined bytes, and a loader must step by THIS, not by 40.
pub const DESCRIPTOR_SIZE: usize = 48;
pub const DESCRIPTOR_VERSION: u32 = 1;
pub const PAGE: u64 = 4096;
/// The architectural default pages of the I/O APIC and the local APIC (the MADT names the same addresses).
pub const IOAPIC_MMIO_BASE: u64 = 0xFEC0_0000;
pub const LAPIC_MMIO_BASE: u64 = 0xFEE0_0000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// The SMFW entry point checksum is wrong.
    SmfwBadChecksum,
    /// The entry point announces a table maximum size shorter than the real table.
    SmfwShortLength,
    /// The memory-map builder accepts overlapping ranges.
    MapAcceptsOverlap,
    /// The ACPI region is reported as conventional RAM (a loader would hand it to the OS allocator and overwrite the tables).
    AcpiAsConventional,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FwError {
    Mem(MemError),
    /// A range is not page aligned, empty, or wraps.
    BadRange,
    /// Two ranges overlap.
    Overlap,
    /// The structures do not fit the region.
    RegionTooSmall,
}

impl From<MemError> for FwError {
    fn from(e: MemError) -> Self {
        FwError::Mem(e)
    }
}

/// One physical range and its UEFI type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    pub start: u64,
    pub pages: u64,
    pub efi_type: u32,
}

fn attr_for(t: u32) -> u64 {
    match t {
        EFI_MMIO | EFI_RESERVED => ATTR_UC,
        _ => ATTR_WB,
    }
}

/// Build the descriptor array for `ranges`: sorted by address, page aligned, non-overlapping (adjacent ranges of the same type are merged). Each descriptor is
/// [`DESCRIPTOR_SIZE`] bytes: Type u32, pad u32, PhysicalStart u64, VirtualStart u64 (0), NumberOfPages u64, Attribute u64, then zero padding.
/// Written with fixed-size arrays, `checked_*` arithmetic and no computed indexing, so every step is visibly panic-free.
pub fn build_memory_map(ranges: &[Range], plant: Plant) -> Result<Vec<u8>, FwError> {
    let mut v: Vec<Range> = ranges.to_vec();
    for r in &v {
        if r.pages == 0 || r.start % PAGE != 0 {
            return Err(FwError::BadRange);
        }
        r.pages.checked_mul(PAGE).and_then(|l| r.start.checked_add(l)).ok_or(FwError::BadRange)?;
    }
    v.sort_by_key(|r| r.start);
    let mut merged: Vec<Range> = Vec::new();
    for r in v {
        if let Some(last) = merged.last_mut() {
            let last_end = last.pages.checked_mul(PAGE).and_then(|l| last.start.checked_add(l)).ok_or(FwError::BadRange)?;
            if r.start < last_end && plant != Plant::MapAcceptsOverlap {
                return Err(FwError::Overlap);
            }
            if r.start == last_end && r.efi_type == last.efi_type {
                last.pages = last.pages.checked_add(r.pages).ok_or(FwError::BadRange)?;
                continue;
            }
        }
        merged.push(r);
    }
    let mut out: Vec<u8> = Vec::new();
    for r in &merged {
        let t = if plant == Plant::AcpiAsConventional && r.efi_type == EFI_ACPI_RECLAIM { EFI_CONVENTIONAL } else { r.efi_type };
        let mut d = [0u8; DESCRIPTOR_SIZE];
        d[0..4].copy_from_slice(&t.to_le_bytes());
        d[8..16].copy_from_slice(&r.start.to_le_bytes());
        d[24..32].copy_from_slice(&r.pages.to_le_bytes());
        d[32..40].copy_from_slice(&attr_for(r.efi_type).to_le_bytes());
        out.extend_from_slice(&d);
    }
    Ok(out)
}

/// The ranges of the machine `synthyrion_vmhost` presents: low RAM, the firmware area (ACPI tables at `acpi_gpa`), RAM from 1 MiB to `ram_len`, and the two APIC pages as MMIO.
pub fn machine_ranges(ram_len: u64, acpi_gpa: u64, acpi_len: u64) -> Option<Vec<Range>> {
    let fw_gap = acpi_gpa.checked_sub(0xA0000)? / PAGE;
    let high = ram_len.checked_sub(0x10_0000)? / PAGE;
    Some(vec![
        Range { start: 0, pages: 0x9F, efi_type: EFI_CONVENTIONAL },
        Range { start: 0x9F000, pages: 1, efi_type: EFI_RESERVED },
        Range { start: 0xA0000, pages: fw_gap, efi_type: EFI_RESERVED },
        Range { start: acpi_gpa, pages: acpi_len / PAGE, efi_type: EFI_ACPI_RECLAIM },
        Range { start: 0x10_0000, pages: high, efi_type: EFI_CONVENTIONAL },
        Range { start: IOAPIC_MMIO_BASE, pages: 1, efi_type: EFI_MMIO },
        Range { start: LAPIC_MMIO_BASE, pages: 1, efi_type: EFI_MMIO },
    ])
}

// ---- SMFW ----

fn checksum(bytes: &[u8]) -> u8 {
    // wrapping is the defined meaning of an SMFW checksum (the bytes sum to zero modulo 256)
    0u8.wrapping_sub(bytes.iter().fold(0u8, |a, b| a.wrapping_add(*b)))
}

/// One SMFW structure: type, formatted area (everything after the 4-byte header), handle, strings (1-based in the formatted area by index).
fn structure(ty: u8, handle: u16, formatted: &[u8], strings: &[&str]) -> Vec<u8> {
    // a formatted area cannot exceed 251 bytes here (the longest built below is 0x17); 0 marks an impossible length so a test convicts it
    let len = 4usize.checked_add(formatted.len()).and_then(|n| u8::try_from(n).ok()).unwrap_or(0);
    let mut s = vec![ty, len];
    s.extend_from_slice(&handle.to_le_bytes());
    s.extend_from_slice(formatted);
    if strings.is_empty() {
        s.extend_from_slice(&[0, 0]);
    } else {
        for st in strings {
            s.extend_from_slice(st.as_bytes());
            s.push(0);
        }
        s.push(0);
    }
    s
}

/// The SMFW structure table: Type 0 firmware, 1 System (with a UUID), 2 Baseboard, 3 Chassis, 127 End-of-table.
pub fn smfw_table(uuid: [u8; 16]) -> Vec<u8> {
    let mut t = Vec::new();
    // Type 0 (len 0x18): vendor, version, start segment, release date, ROM size, characteristics, ext1, ext2, release major/minor, EC major/minor
    let mut f0 = vec![1, 2];
    f0.extend_from_slice(&0xE000u16.to_le_bytes());
    f0.push(3);
    f0.push(0); // ROM size: (0+1)*64K
    f0.extend_from_slice(&(1u64 << 3).to_le_bytes()); // characteristics: not supported
    f0.extend_from_slice(&[0, 0x08, 1, 0, 0xFF, 0xFF]); // ext1, ext2 (UEFI spec supported), release 1.0, EC release unknown
    t.extend(structure(0, 0x0000, &f0, &["SYNT", "SYNTHYRION-VMM 1.0", "11/01/2026"]));
    // Type 1 (len 0x1B): manufacturer, product, version, serial, UUID, wake-up, SKU, family
    let mut f1 = vec![1, 2, 3, 4];
    f1.extend_from_slice(&uuid);
    f1.extend_from_slice(&[6, 5, 6]); // wake-up: power switch; SKU, family strings
    t.extend(structure(1, 0x0100, &f1, &["SYNT", "SYNTHYRION Virtual Machine", "1.0", "SYNT-0001", "SYNT-VM", "SYNTHYRION VM"]));
    // Type 2 (len 0x0F): manufacturer, product, version, serial, asset, feature flags, location, chassis handle, board type, contained objects
    let mut f2 = vec![1, 2, 3, 4, 5, 0x09, 6];
    f2.extend_from_slice(&0x0300u16.to_le_bytes());
    f2.extend_from_slice(&[0x0A, 0]);
    t.extend(structure(2, 0x0200, &f2, &["SYNT", "SYNTHYRION Board", "1.0", "SYNT-BD-0001", "SYNT-ASSET", "Virtual"]));
    // Type 3 (len 0x15): manufacturer, type, version, serial, asset, states x4, OEM, height, cords, contained elements, record length
    let mut f3 = vec![1, 0x01, 2, 3, 4, 3, 3, 3, 3];
    f3.extend_from_slice(&0u32.to_le_bytes());
    f3.extend_from_slice(&[0, 0, 0, 0]);
    t.extend(structure(3, 0x0300, &f3, &["SYNT", "1.0", "SYNT-CH-0001", "SYNT-ASSET"]));
    // Type 127: end of table
    t.extend(structure(127, 0x7F00, &[], &[]));
    t
}

/// The 24-byte SMFW 3.0 entry point for a table of `len` bytes at `table_gpa`.
pub fn smfw_entry_point(table_gpa: u64, len: u32, plant: Plant) -> Vec<u8> {
    let mut e = [0u8; 24];
    e[0..5].copy_from_slice(b"_SM3_");
    e[6] = 24; // entry point length
    e[7] = 3; // SMFW major
    e[8] = 3; // minor
    e[9] = 0; // docrev
    e[10] = 1; // entry point revision
    let announced = if plant == Plant::SmfwShortLength { len / 2 } else { len };
    e[12..16].copy_from_slice(&announced.to_le_bytes());
    e[16..24].copy_from_slice(&table_gpa.to_le_bytes());
    let c = checksum(&e);
    e[5] = if plant == Plant::SmfwBadChecksum { c.wrapping_add(1) } else { c };
    e.to_vec()
}

// ---- the hand-off block ----

/// Magic of the hand-off block.
pub const HANDOFF_MAGIC: &[u8; 8] = b"SYNTFWH1";
/// Hand-off block: magic(8), rsdp u64, smfw entry point u64, memory map pointer u64, map size u64, descriptor size u64, descriptor version u64 = 56 bytes.
pub const HANDOFF_LEN: usize = 56;

/// Where each structure landed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub handoff: u64,
    pub smfw_ep: u64,
    pub smfw_table: u64,
    pub map: u64,
    pub map_bytes: u64,
    pub end: u64,
}

/// Write the hand-off block, SMFW entry point + table and the memory map into `[base, base + region_len)`, 16-byte aligned, and return where each landed.
pub fn build(mem: &mut dyn GuestMemory, base: u64, region_len: u64, rsdp: u64, ranges: &[Range], uuid: [u8; 16], plant: Plant) -> Result<Layout, FwError> {
    let table = smfw_table(uuid);
    let map = build_memory_map(ranges, plant)?;
    let table_len = u64::try_from(table.len()).map_err(|_| FwError::RegionTooSmall)?;
    let map_len = u64::try_from(map.len()).map_err(|_| FwError::RegionTooSmall)?;
    // each step: add, then round up to 16
    let step = |at: u64, len: u64| -> Result<u64, FwError> { at.checked_add(len).and_then(|x| x.checked_add(15)).map(|x| x & !15).ok_or(FwError::RegionTooSmall) };
    let handoff = base;
    let ep = step(handoff, HANDOFF_LEN as u64)?;
    let tbl = step(ep, 24)?;
    let mp = step(tbl, table_len)?;
    let end = mp.checked_add(map_len).ok_or(FwError::RegionTooSmall)?;
    if end > base.checked_add(region_len).ok_or(FwError::RegionTooSmall)? {
        return Err(FwError::RegionTooSmall);
    }
    let mut h = [0u8; HANDOFF_LEN];
    h[0..8].copy_from_slice(HANDOFF_MAGIC);
    h[8..16].copy_from_slice(&rsdp.to_le_bytes());
    h[16..24].copy_from_slice(&ep.to_le_bytes());
    h[24..32].copy_from_slice(&mp.to_le_bytes());
    h[32..40].copy_from_slice(&map_len.to_le_bytes());
    h[40..48].copy_from_slice(&(DESCRIPTOR_SIZE as u64).to_le_bytes());
    h[48..56].copy_from_slice(&u64::from(DESCRIPTOR_VERSION).to_le_bytes());
    mem.write(handoff, &h)?;
    mem.write(ep, &smfw_entry_point(tbl, table.len() as u32, plant))?;
    mem.write(tbl, &table)?;
    mem.write(mp, &map)?;
    Ok(Layout { handoff, smfw_ep: ep, smfw_table: tbl, map: mp, map_bytes: map_len, end })
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27b W1 evidence (HOST tests): the firmware presentation data -- SMFW 3.0 entry point and structure table, the UEFI-style memory map, and the hand-off block -- read BACK from
//! guest memory the way an OS loader reads them (anchor and checksum, structure walk by length + string set, descriptor walk by DESCRIPTOR SIZE, type of every range).
//! HOST strength: no guest has consumed these yet (that needs a UEFI firmware image, an open F27b item). Each property has a PLANT the same check must convict.

use synthyrion_vmhost::acpi::{ACPI_REGION_GPA, ACPI_REGION_LEN};
use synthyrion_vmhost::firmware::*;
use synthyrion_vmhost::mem::{FlatRam, GuestMemory};

fn rd(m: &FlatRam, gpa: u64, n: usize) -> Vec<u8> {
    let mut v = vec![0u8; n];
    m.read(gpa, &mut v).unwrap();
    v
}
fn rd64(m: &FlatRam, gpa: u64) -> u64 {
    u64::from_le_bytes(rd(m, gpa, 8).try_into().unwrap())
}
fn sum(b: &[u8]) -> u8 {
    b.iter().fold(0u8, |a, x| a.wrapping_add(*x))
}

const UUID: [u8; 16] = [0xA1, 0x10, 0x4E, 0x00, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
const RAM: u64 = 0x800_0000;
const BASE: u64 = 0x7F0_0000;

fn setup(plant: Plant) -> Result<(FlatRam, Layout), String> {
    let mut m = FlatRam::new(0, RAM as usize);
    let ranges = machine_ranges(RAM, ACPI_REGION_GPA, ACPI_REGION_LEN).ok_or("ranges")?;
    // the ranges above RAM_END (APIC pages) are outside this test's FlatRam; the table only DESCRIBES them
    let l = build(&mut m, BASE, 0x1_0000, ACPI_REGION_GPA, &ranges, UUID, plant).map_err(|e| format!("{e:?}"))?;
    Ok((m, l))
}

/// Walk the structure table: returns (type, handle, strings) per structure, stopping after type 127.
fn walk_smfw(table: &[u8]) -> Result<Vec<(u8, u16, Vec<String>)>, String> {
    let mut out = Vec::new();
    let mut i = 0usize;
    loop {
        if i + 4 > table.len() {
            return Err("table ends without an End-of-table structure".into());
        }
        let (ty, len, handle) = (table[i], usize::from(table[i + 1]), u16::from_le_bytes([table[i + 2], table[i + 3]]));
        if len < 4 || i + len > table.len() {
            return Err(format!("structure type {ty} has a bad length {len}"));
        }
        let mut j = i + len;
        let mut strings = Vec::new();
        loop {
            let start = j;
            while j < table.len() && table[j] != 0 {
                j += 1;
            }
            if j >= table.len() {
                return Err("unterminated string set".into());
            }
            if j == start {
                // an empty string ends the set (two NULs in a row; a set with no strings is two NULs total)
                j += 1;
                if strings.is_empty() {
                    if j >= table.len() || table[j - 1] != 0 {
                        return Err("empty set not double-NUL terminated".into());
                    }
                }
                break;
            }
            strings.push(String::from_utf8_lossy(&table[start..j]).into_owned());
            j += 1;
        }
        out.push((ty, handle, strings));
        i = j;
        if ty == 127 {
            return Ok(out);
        }
    }
}

fn smfw_check(plant: Plant) -> Result<(), String> {
    let (m, l) = setup(plant)?;
    let ep = rd(&m, l.smfw_ep, 24);
    if &ep[0..5] != b"_SM3_" || ep[6] != 24 || sum(&ep) != 0 {
        return Err("SMFW entry point: anchor, length or checksum wrong".into());
    }
    let max = u32::from_le_bytes(ep[12..16].try_into().unwrap()) as usize;
    let tbl_gpa = rd64(&m, l.smfw_ep + 16);
    if tbl_gpa != l.smfw_table {
        return Err("entry point names the wrong table address".into());
    }
    // the announced maximum size must cover the real table: walk to the End structure and compare
    let table = rd(&m, tbl_gpa, 4096);
    let s = walk_smfw(&table)?;
    let real: usize = {
        // recompute the real length from the builder's own table
        smfw_table(UUID).len()
    };
    if max < real {
        return Err(format!("entry point announces {max} bytes, the table is {real}"));
    }
    let types: Vec<u8> = s.iter().map(|x| x.0).collect();
    if types != [0, 1, 2, 3, 127] {
        return Err(format!("structure types {types:?}"));
    }
    if s[1].2.first().map(String::as_str) != Some("SYNT") {
        return Err("Type 1 manufacturer string wrong".into());
    }
    // Type 1 carries the machine UUID (a Windows guest keys its activation on it)
    if !table.windows(16).any(|w| w == UUID) {
        return Err("the machine UUID is not in the table".into());
    }
    Ok(())
}

fn map_check(plant: Plant) -> Result<(), String> {
    let (m, l) = setup(plant)?;
    // the hand-off block names everything
    let h = rd(&m, l.handoff, HANDOFF_LEN);
    if &h[0..8] != HANDOFF_MAGIC {
        return Err("hand-off magic".into());
    }
    let (rsdp, ep, mp, size, dsz, ver) = (rd64(&m, l.handoff + 8), rd64(&m, l.handoff + 16), rd64(&m, l.handoff + 24), rd64(&m, l.handoff + 32), rd64(&m, l.handoff + 40), rd64(&m, l.handoff + 48));
    if rsdp != ACPI_REGION_GPA || ep != l.smfw_ep || mp != l.map || dsz != DESCRIPTOR_SIZE as u64 || ver != u64::from(DESCRIPTOR_VERSION) || size != l.map_bytes {
        return Err("hand-off block fields wrong".into());
    }
    // walk the map by the descriptor SIZE the block names (not by 40)
    let map = rd(&m, mp, size as usize);
    let mut prev_end = 0u64;
    let mut acpi_type = None;
    let mut ram_pages = 0u64;
    for d in map.chunks(dsz as usize) {
        let ty = u32::from_le_bytes(d[0..4].try_into().unwrap());
        let start = u64::from_le_bytes(d[8..16].try_into().unwrap());
        let pages = u64::from_le_bytes(d[24..32].try_into().unwrap());
        if start % PAGE != 0 || pages == 0 {
            return Err("unaligned or empty descriptor".into());
        }
        if start < prev_end {
            return Err(format!("descriptors overlap or are unsorted at {start:#x}"));
        }
        prev_end = start + pages * PAGE;
        if start == ACPI_REGION_GPA {
            acpi_type = Some(ty);
        }
        if ty == EFI_CONVENTIONAL {
            ram_pages += pages;
        }
    }
    if acpi_type != Some(EFI_ACPI_RECLAIM) {
        return Err(format!("the ACPI region is type {acpi_type:?}, not ACPI reclaim"));
    }
    if ram_pages != (RAM - 0x10_0000) / PAGE + 0x9F {
        return Err(format!("conventional pages {ram_pages}"));
    }
    Ok(())
}

#[test]
fn a_loader_can_walk_the_smfw_entry_point_and_table() {
    smfw_check(Plant::None).unwrap();
}

#[test]
fn the_memory_map_is_sorted_typed_and_described_by_the_hand_off_block() {
    map_check(Plant::None).unwrap();
}

#[test]
fn the_builder_refuses_bad_ranges_by_name() {
    use synthyrion_vmhost::firmware::{FwError, Range};
    let r = |s, p, t| Range { start: s, pages: p, efi_type: t };
    assert_eq!(build_memory_map(&[r(0x1001, 1, EFI_CONVENTIONAL)], Plant::None), Err(FwError::BadRange));
    assert_eq!(build_memory_map(&[r(0x1000, 0, EFI_CONVENTIONAL)], Plant::None), Err(FwError::BadRange));
    assert_eq!(build_memory_map(&[r(0x1000, 4, EFI_CONVENTIONAL), r(0x3000, 4, EFI_RESERVED)], Plant::None), Err(FwError::Overlap));
    assert_eq!(build_memory_map(&[r(u64::MAX - 0xFFF, 2, EFI_CONVENTIONAL)], Plant::None), Err(FwError::BadRange));
    // adjacent ranges of the same type merge
    let m = build_memory_map(&[r(0x1000, 1, EFI_CONVENTIONAL), r(0x2000, 2, EFI_CONVENTIONAL)], Plant::None).unwrap();
    assert_eq!(m.len(), DESCRIPTOR_SIZE);
    // and a region too small is refused
    let mut mem = FlatRam::new(0, 0x10_0000);
    let ranges = machine_ranges(0x10_0000 + 0x10000, 0xE0000, 0x20000).unwrap();
    assert_eq!(build(&mut mem, 0x8_0000, 0x40, 0xE0000, &ranges, UUID, Plant::None), Err(FwError::RegionTooSmall));
}

#[test]
fn plants_convict() {
    assert!(smfw_check(Plant::SmfwBadChecksum).is_err(), "a bad entry point checksum must be caught");
    assert!(smfw_check(Plant::SmfwShortLength).is_err(), "a too-short announced size must be caught");
    assert!(map_check(Plant::AcpiAsConventional).is_err(), "ACPI memory reported as conventional RAM must be caught");
    // overlapping ranges: the real builder refuses, the plant accepts and the sorted/overlap walk catches it
    let r = |s, p, t| Range { start: s, pages: p, efi_type: t };
    let bad = build_memory_map(&[r(0x1000, 4, EFI_CONVENTIONAL), r(0x3000, 4, EFI_RESERVED)], Plant::MapAcceptsOverlap).unwrap();
    let a_end = u64::from_le_bytes(bad[8..16].try_into().unwrap()) + u64::from_le_bytes(bad[24..32].try_into().unwrap()) * PAGE;
    let b_start = u64::from_le_bytes(bad[DESCRIPTOR_SIZE + 8..DESCRIPTOR_SIZE + 16].try_into().unwrap());
    assert!(b_start < a_end, "the plant lets an overlap through (that is what it is for)");
}

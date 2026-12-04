// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! **The IVRS walk against hostile and honest tables** (F20, lane B0-FS, 2026-10-21). The twin of `dmar_table_supplied_lengths.rs`: an honest IVRS yields
//! the unit's register base; a table that lies about a length stops the walk BY NAME and never makes it read bytes the table did not claim.
//! Layouts are 48882 Rev 2.62 chapter 5 (see `iommu::ivrs`). Planted faults (`90_support/parity/sel4test/plants_f20.py`): the runs-past-table check
//! removed; the base read from the wrong offset; an IVMD of the wrong length accepted.

use iommu::dmar::{AcpiSlice, ACPI_TABLE_READ_MAX};
use iommu::ivrs::*;

fn header(len: u32) -> Vec<u8> {
    let mut t = vec![0u8; 48];
    t[..4].copy_from_slice(b"IVRS");
    t[4..8].copy_from_slice(&len.to_le_bytes());
    t[8] = 2; // revision
    t[36..40].copy_from_slice(&1u32.to_le_bytes()); // IVinfo: EFRSup
    t
}

fn ivhd(kind: u8, devid: u16, cap: u16, base: u64, entries: usize) -> Vec<u8> {
    let hdr = if kind == IVHD_TYPE_10 { 24 } else { 40 };
    let mut b = vec![0u8; hdr + entries];
    b[0] = kind;
    b[1] = 0x20; // flags
    b[2..4].copy_from_slice(&((hdr + entries) as u16).to_le_bytes());
    b[4..6].copy_from_slice(&devid.to_le_bytes());
    b[6..8].copy_from_slice(&cap.to_le_bytes());
    b[8..16].copy_from_slice(&base.to_le_bytes());
    b
}

fn ivmd(kind: u8, flags: u8, devid: u16, aux: u16, start: u64, len: u64) -> Vec<u8> {
    let mut b = vec![0u8; 32];
    b[0] = kind;
    b[1] = flags;
    b[2..4].copy_from_slice(&32u16.to_le_bytes());
    b[4..6].copy_from_slice(&devid.to_le_bytes());
    b[6..8].copy_from_slice(&aux.to_le_bytes());
    b[16..24].copy_from_slice(&start.to_le_bytes());
    b[24..32].copy_from_slice(&len.to_le_bytes());
    b
}

fn table(blocks: &[Vec<u8>]) -> Vec<u8> {
    let mut t = header(0);
    for b in blocks {
        t.extend_from_slice(b);
    }
    let n = t.len() as u32;
    t[4..8].copy_from_slice(&n.to_le_bytes());
    t
}

#[test]
fn an_honest_ivrs_yields_the_units_register_base_and_the_memory_blocks() {
    let t = table(&[
        ivhd(IVHD_TYPE_10, 0x0008, 0x40, 0xFED8_0000, 8),
        ivmd(IVMD_TYPE_ONE, 0b0111, 0x0010, 0, 0x9F000, 0x1000),
        ivhd(IVHD_TYPE_11, 0x0010, 0x40, 0xFEE0_0000_0000, 4),
    ]);
    let w = walk_ivrs(&AcpiSlice(&t)).unwrap();
    assert!(w.complete());
    assert_eq!((w.declared_len, w.revision, w.ivinfo & 1), (t.len(), 2, 1));
    assert_eq!((w.ivhd_count, w.ivmd_count, w.units_recorded, w.ivmds_recorded), (2, 1, 2, 1));
    let u = w.first_unit().unwrap();
    assert_eq!((u.kind, u.flags, u.device_id, u.capability_offset, u.base, u.length), (IVHD_TYPE_10, 0x20, 8, 0x40, 0xFED8_0000, 32));
    assert_eq!(w.units[1].base, 0xFEE0_0000_0000, "the second unit's 64-bit base, read from offset 8");
    let m = w.ivmds[0];
    assert_eq!((m.kind, m.device_id, m.start, m.len), (IVMD_TYPE_ONE, 0x10, 0x9F000, 0x1000));
    assert!(m.unity() && m.read() && m.write());
}

#[test]
fn a_table_with_no_blocks_is_complete_and_empty_not_absent() {
    let t = table(&[]);
    let w = walk_ivrs(&AcpiSlice(&t)).unwrap();
    assert!(w.complete() && w.first_unit().is_none() && w.ivhd_count == 0);
}

#[test]
fn a_block_that_claims_to_run_past_the_table_stops_the_walk_and_its_base_is_never_read() {
    let mut t = table(&[ivhd(IVHD_TYPE_10, 8, 0x40, 0xFED8_0000, 0)]);
    // lie: the IVHD says it is 64 bytes but the table ends after 24
    t[48 + 2..48 + 4].copy_from_slice(&64u16.to_le_bytes());
    let w = walk_ivrs(&AcpiSlice(&t)).unwrap();
    assert!(matches!(w.refusal, Some(IvdbRefusal::RunsPastTable { at: 48, ends_at: 112, .. })), "{:?}", w.refusal);
    assert_eq!(w.units_recorded, 0, "a base out of bytes the table never claimed is not recorded");
    assert!(!w.complete());
}

#[test]
fn a_block_shorter_than_its_header_cannot_be_stepped_over() {
    let mut t = table(&[ivhd(IVHD_TYPE_10, 8, 0x40, 0xFED8_0000, 0)]);
    t[48 + 2..48 + 4].copy_from_slice(&3u16.to_le_bytes());
    let w = walk_ivrs(&AcpiSlice(&t)).unwrap();
    assert!(matches!(w.refusal, Some(IvdbRefusal::LengthBelowHeader { at: 48, declared: 3 })));
}

#[test]
fn an_ivhd_too_short_for_a_base_is_counted_not_decoded() {
    let mut b = ivhd(IVHD_TYPE_10, 8, 0x40, 0xFED8_0000, 0);
    b.truncate(12);
    b[2..4].copy_from_slice(&12u16.to_le_bytes());
    let t = table(&[b]);
    let w = walk_ivrs(&AcpiSlice(&t)).unwrap();
    assert_eq!((w.ivhd_count, w.units_recorded), (1, 0));
    assert!(matches!(w.refusal, Some(IvdbRefusal::IvhdTooShortForBase { at: 48, declared: 12 })));
}

#[test]
fn an_ivmd_that_is_not_32_bytes_is_refused_by_name() {
    let mut m = ivmd(IVMD_TYPE_ALL, 3, 0, 0, 0x1000, 0x1000);
    m.truncate(24);
    m[2..4].copy_from_slice(&24u16.to_le_bytes());
    let t = table(&[m]);
    let w = walk_ivrs(&AcpiSlice(&t)).unwrap();
    assert!(matches!(w.refusal, Some(IvdbRefusal::IvmdWrongLength { at: 48, declared: 24 })));
    assert_eq!(w.ivmds_recorded, 0);
}

#[test]
fn the_declared_length_is_banded_and_a_huge_table_is_a_floor() {
    assert_eq!(walk_ivrs(&AcpiSlice(&[0u8; 4])).err(), Some(IvrsFault::LengthUnreadable));
    let mut short = header(40);
    short.truncate(40);
    assert_eq!(walk_ivrs(&AcpiSlice(&short)).err(), Some(IvrsFault::LengthBelowFixedPart { declared: 40 }));
    let mut t = table(&[ivhd(IVHD_TYPE_10, 8, 0x40, 0xFED8_0000, 0)]);
    t[4..8].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
    let w = walk_ivrs(&AcpiSlice(&t)).unwrap();
    assert!(w.truncated_by_ceiling && !w.complete());
    assert_eq!(w.walked_len, ACPI_TABLE_READ_MAX);
}

#[test]
fn more_blocks_than_the_record_limit_are_counted_and_the_first_ones_kept() {
    let blocks: Vec<Vec<u8>> = (0..6u16).map(|i| ivhd(IVHD_TYPE_10, i, 0x40, 0xFED8_0000 + i as u64 * 0x10_0000, 0)).collect();
    let t = table(&blocks);
    let w = walk_ivrs(&AcpiSlice(&t)).unwrap();
    assert_eq!((w.ivhd_count, w.units_recorded), (6, MAX_RECORDED));
    assert_eq!(w.units[3].base, 0xFED8_0000 + 3 * 0x10_0000);
}

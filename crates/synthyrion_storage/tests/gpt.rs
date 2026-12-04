// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DOM-STORAGE: the GPT reader that decides which sectors of a disk are SYNTHYRION's, driven both ways (every refusal named; a table that verifies yields exactly the two
//! SYNTHYRION partitions and nothing of Windows).
#![forbid(unsafe_code)]
use synthyrion_storage::gpt::*;
use synthyrion_storage::partition::Region;

const DISK: u64 = 500_000;

fn name16(s: &str) -> [u8; 72] {
    let mut b = [0u8; 72];
    for (i, u) in s.encode_utf16().enumerate() {
        b[2 * i..2 * i + 2].copy_from_slice(&u.to_le_bytes());
    }
    b
}

fn entry(start: u64, end: u64, name: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[0] = 0xA2; // a non-zero type GUID
    e[16] = 1; // a unique GUID
    e[32..40].copy_from_slice(&start.to_le_bytes());
    e[40..48].copy_from_slice(&end.to_le_bytes());
    e[56..128].copy_from_slice(&name16(name));
    e
}

/// A laptop-shaped table: p1..p5 Windows (named like Windows names them), p6 SYNTHYRIONBOOT, p7 SYNTHYRIONOS.
fn laptop_entries() -> Vec<u8> {
    let layout: [(u64, u64, &str); 7] = [
        (2048, 10_000, "EFI system partition"),
        (10_001, 20_000, "Microsoft reserved partition"),
        (20_001, 200_000, "Basic data partition"),
        (200_001, 300_000, "Basic data partition"),
        (300_001, 360_000, "Basic data partition"),
        (360_001, 362_048, "SYNTHYRIONBOOT"),
        (362_049, 499_000, "SYNTHYRIONOS"),
    ];
    let mut v = vec![0u8; 128 * 128];
    for (i, (s, e, n)) in layout.iter().enumerate() {
        v[i * 128..(i + 1) * 128].copy_from_slice(&entry(*s, *e, n));
    }
    v
}

fn header_for(entries: &[u8]) -> [u8; 512] {
    let mut h = [0u8; 512];
    h[0..8].copy_from_slice(b"EFI PART");
    h[8..12].copy_from_slice(&0x0001_0000u32.to_le_bytes());
    h[12..16].copy_from_slice(&92u32.to_le_bytes());
    h[24..32].copy_from_slice(&1u64.to_le_bytes());
    h[32..40].copy_from_slice(&(DISK - 1).to_le_bytes());
    h[40..48].copy_from_slice(&2048u64.to_le_bytes());
    h[48..56].copy_from_slice(&(DISK - 34).to_le_bytes());
    h[72..80].copy_from_slice(&2u64.to_le_bytes());
    h[80..84].copy_from_slice(&128u32.to_le_bytes());
    h[84..88].copy_from_slice(&128u32.to_le_bytes());
    h[88..92].copy_from_slice(&crc32(entries).to_le_bytes());
    let c = crc32(&h[..92]);
    h[16..20].copy_from_slice(&c.to_le_bytes());
    h
}

#[test]
fn crc32_is_the_standard_one() {
    assert_eq!(crc32(b"123456789"), 0xCBF4_3926);
    assert_eq!(crc32(b""), 0);
}

#[test]
fn a_verified_table_yields_exactly_the_two_synthyrion_partitions() {
    let e = laptop_entries();
    let h = parse_header(&header_for(&e), DISK).unwrap();
    assert_eq!(h.entries_bytes(), 128 * 128);
    let p = find_synthyrion(&h, &e, DISK).unwrap();
    assert_eq!(p.boot, Region { start: 360_001, count: 2048 });
    assert_eq!(p.os, Region { start: 362_049, count: 499_000 - 362_049 + 1 });
    // the policy question: SYNTHYRION's sectors are inside, Windows's are not
    let regions = [p.boot, p.os];
    assert!(inside_any(&regions, 362_049, 8));
    assert!(inside_any(&regions, 360_001, 2048));
    assert!(!inside_any(&regions, 20_001, 1), "a Windows partition's first sector");
    assert!(!inside_any(&regions, 200_000, 1), "the sector before SYNTHYRIONBOOT");
    assert!(!inside_any(&regions, 359_999, 4), "straddling into SYNTHYRIONBOOT from Windows");
    assert!(!inside_any(&regions, 360_001, 2049), "past the end of SYNTHYRIONBOOT");
    assert!(!inside_any(&regions, 0, 1), "the MBR");
    assert!(!inside_any(&regions, 362_049, 0), "an empty range is not an access");
    assert!(!inside_any(&regions, u64::MAX - 2, 8), "wrap");
}

#[test]
fn the_header_is_refused_by_name() {
    let e = laptop_entries();
    let good = header_for(&e);
    let mut h = good;
    h[0] = b'X';
    assert_eq!(parse_header(&h, DISK), Err(GptErr::NoSignature));
    let mut h = good;
    h[12..16].copy_from_slice(&40u32.to_le_bytes());
    assert_eq!(parse_header(&h, DISK), Err(GptErr::BadHeaderSize));
    let mut h = good;
    h[40] ^= 1; // first usable moved: the header CRC no longer verifies
    assert_eq!(parse_header(&h, DISK), Err(GptErr::BadHeaderCrc));
    let mut h = good;
    h[84..88].copy_from_slice(&256u32.to_le_bytes());
    let c = {
        let mut t = h;
        t[16..20].fill(0);
        crc32(&t[..92])
    };
    h[16..20].copy_from_slice(&c.to_le_bytes());
    assert_eq!(parse_header(&h, DISK), Err(GptErr::BadEntrySize));
    let mut h = good;
    h[80..84].copy_from_slice(&100_000u32.to_le_bytes());
    let c = {
        let mut t = h;
        t[16..20].fill(0);
        crc32(&t[..92])
    };
    h[16..20].copy_from_slice(&c.to_le_bytes());
    assert_eq!(parse_header(&h, DISK), Err(GptErr::TooManyEntries));
    assert_eq!(parse_header(&good, 1000), Err(GptErr::BadGeometry), "the declared usable range lies past a smaller disk");
    assert_eq!(parse_header(&good[..100], DISK), Err(GptErr::ShortBuffer));
}

#[test]
fn a_table_whose_entries_do_not_verify_is_not_read() {
    let mut e = laptop_entries();
    let h = parse_header(&header_for(&e), DISK).unwrap();
    e[5 * 128 + 33] ^= 0x40; // one bit inside SYNTHYRIONBOOT's start
    assert_eq!(find_synthyrion(&h, &e, DISK), Err(GptErr::BadEntriesCrc));
    assert_eq!(find_synthyrion(&h, &e[..1000], DISK), Err(GptErr::ShortBuffer));
}

fn table_with(mut e: Vec<u8>, edit: impl Fn(&mut Vec<u8>)) -> Result<SynthyrionParts, GptErr> {
    edit(&mut e);
    let h = parse_header(&header_for(&e), DISK).unwrap();
    find_synthyrion(&h, &e, DISK)
}

#[test]
fn the_names_are_exact_and_unique() {
    assert_eq!(table_with(laptop_entries(), |e| e[6 * 128..7 * 128].copy_from_slice(&entry(362_049, 499_000, "synthyrionos"))), Err(GptErr::NoSynthyrionOs), "case matters");
    assert_eq!(table_with(laptop_entries(), |e| e[6 * 128..7 * 128].copy_from_slice(&entry(362_049, 499_000, "SYNTHYRIONOS2"))), Err(GptErr::NoSynthyrionOs), "a longer name is not the name");
    assert_eq!(table_with(laptop_entries(), |e| e[6 * 128..7 * 128].copy_from_slice(&entry(362_049, 499_000, "SYNT"))), Err(GptErr::NoSynthyrionOs), "a prefix is not the name");
    assert_eq!(table_with(laptop_entries(), |e| e[5 * 128..6 * 128].copy_from_slice(&[0u8; 128])), Err(GptErr::NoSynthyrionBoot));
    // a second SYNTHYRIONOS (an attacker's or a mistake's) is ambiguous, never "the first one"
    assert_eq!(table_with(laptop_entries(), |e| e[7 * 128..8 * 128].copy_from_slice(&entry(499_001, 499_500, "SYNTHYRIONOS"))), Err(GptErr::Ambiguous));
}

#[test]
fn an_synthyrion_partition_may_not_overlap_anything_or_leave_the_usable_range() {
    // SYNTHYRIONOS stretched over the last Windows partition
    assert_eq!(table_with(laptop_entries(), |e| e[6 * 128..7 * 128].copy_from_slice(&entry(299_000, 499_000, "SYNTHYRIONOS"))), Err(GptErr::Overlap));
    // a Windows partition planted inside SYNTHYRIONOS
    assert_eq!(table_with(laptop_entries(), |e| e[7 * 128..8 * 128].copy_from_slice(&entry(400_000, 400_100, "Basic data partition"))), Err(GptErr::Overlap));
    // SYNTHYRIONBOOT overlapping SYNTHYRIONOS
    assert_eq!(table_with(laptop_entries(), |e| e[5 * 128..6 * 128].copy_from_slice(&entry(361_000, 363_000, "SYNTHYRIONBOOT"))), Err(GptErr::Overlap));
    // before the first usable sector, past the last, past the disk, backwards
    assert_eq!(table_with(laptop_entries(), |e| e[5 * 128..6 * 128].copy_from_slice(&entry(100, 2000, "SYNTHYRIONBOOT"))), Err(GptErr::OutOfRange));
    assert_eq!(table_with(laptop_entries(), |e| e[6 * 128..7 * 128].copy_from_slice(&entry(362_049, DISK - 10, "SYNTHYRIONOS"))), Err(GptErr::OutOfRange));
    assert_eq!(table_with(laptop_entries(), |e| e[6 * 128..7 * 128].copy_from_slice(&entry(499_000, 362_049, "SYNTHYRIONOS"))), Err(GptErr::OutOfRange));
}

#[test]
fn the_labels_are_stable() {
    assert_eq!(GptErr::BadEntriesCrc.label(), "gpt-bad-entries-crc");
    assert_eq!(GptErr::Overlap.label(), "gpt-synt-partition-overlaps-another");
    assert_eq!(GptErr::Ambiguous.label(), "gpt-ambiguous-synt-partition");
}

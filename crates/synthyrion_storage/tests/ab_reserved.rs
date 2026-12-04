// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The A/B reserved region in the MBR (`synthyrion_storage::partition::{is_ab_image, reserve_ab_region}`): an installed A/B disk must never
//! have slot B (LBA 8192..16383) or the boot flag (16384) inside the data partition. Found on the old desktop, whose data partition
//! starts exactly at 8192.
#![forbid(unsafe_code)]
use synthyrion_storage::partition::*;

const DISK: u64 = 100_000;

fn mbr(ab: bool) -> [u8; SECTOR] {
    let mut s = [0u8; SECTOR];
    s[3..7].copy_from_slice(b"SYNT");
    if ab {
        s[20..24].copy_from_slice(b"ABV1"); // stage-1's validity dword, inside the boot code
    }
    let e = 446;
    s[e] = 0x80;
    s[e + 4] = 0x0C;
    s[e + 8..e + 12].copy_from_slice(&1u32.to_le_bytes());
    s[e + 12..e + 16].copy_from_slice(&8191u32.to_le_bytes());
    s[510] = 0x55;
    s[511] = 0xAA;
    s
}

#[test]
fn only_an_ab_stage1_is_recognised_as_an_ab_image() {
    assert!(is_ab_image(&mbr(true)));
    assert!(!is_ab_image(&mbr(false)));
    // the marker in the PARTITION TABLE area or after it must not count (only boot code does)
    let mut s = mbr(false);
    s[450..454].copy_from_slice(b"ABV1");
    assert!(!is_ab_image(&s));
}

#[test]
fn an_ab_disk_gets_its_data_partition_after_slot_b_and_the_flag() {
    let mut s = mbr(true);
    reserve_ab_region(&mut s).unwrap();
    let r = plan_data_partition(&mut s, DISK, 2048, 4096).unwrap();
    assert!(r.start >= 18432, "data starts at {} -- inside slot B or the flag sector (16384)", r.start);
    let es = entries(&s).unwrap();
    assert_eq!(es[1].ptype, AB_RESERVED_TYPE);
    assert_eq!((es[1].start, es[1].count), (8192, 10240));
    assert_eq!(es[2].ptype, SYNTHYRION_DATA_TYPE);
    assert!(u64::from(es[1].start) + u64::from(es[1].count) <= u64::from(es[2].start));
}

#[test]
fn negative_control_a_classic_image_still_puts_data_at_8192() {
    // If this stopped holding, classic installs would silently change layout.
    let mut s = mbr(false);
    let r = plan_data_partition(&mut s, DISK, 2048, 4096).unwrap();
    assert_eq!(r.start, 8192);
}

#[test]
fn reserving_twice_is_idempotent_and_an_overlap_is_refused() {
    let mut s = mbr(true);
    reserve_ab_region(&mut s).unwrap();
    let once = s;
    reserve_ab_region(&mut s).unwrap();
    assert_eq!(s, once);
    // an existing entry that already covers the region cannot be reserved over
    let mut t = mbr(true);
    t[446 + 16 + 4] = 0x83;
    t[446 + 16 + 8..446 + 16 + 12].copy_from_slice(&9000u32.to_le_bytes());
    t[446 + 16 + 12..446 + 16 + 16].copy_from_slice(&100u32.to_le_bytes());
    let before = t;
    assert_eq!(reserve_ab_region(&mut t), Err(PartError::Overlap));
    assert_eq!(t, before, "a refused reservation changes nothing");
}

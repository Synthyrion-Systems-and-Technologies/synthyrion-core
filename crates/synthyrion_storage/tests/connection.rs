// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_storage` (block device + FAT reader) wired to `synthyrion_fs_fat` (on-disk format).
//! A RamDisk holds a real FAT32 image; synthyrion_fs_fat parses its boot sector (BPB) directly off the device,
//! and synthyrion_storage reads the file back — proving the device layer and the format parser agree on the bytes.

use synthyrion_fs_fat::Bpb;
use synthyrion_storage::{read_file, BlockDevice, RamDisk};

#[test]
fn a_ramdisk_fat_image_parses_and_reads() {
    let content = b"hello from a real FAT32 volume";
    let disk = RamDisk::new(synthyrion_storage::fat32_demo_image(b"HELLO   TXT", content), 512);

    // synthyrion_fs_fat parses the boot sector read off the device.
    let mut boot = [0u8; 512];
    assert!(disk.read_sector(0, &mut boot));
    let bpb = Bpb::parse(&boot).expect("a valid BPB");
    assert_eq!(bpb.bytes_per_sector, 512, "the format parser agrees with the device sector size");

    // synthyrion_storage reads the file through the FAT.
    assert_eq!(read_file(&disk, b"HELLO   TXT").unwrap(), content);
    // A name that isn't present is a clean error, not a panic.
    assert!(read_file(&disk, b"NOPE    TXT").is_err());
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_fs_fat` (read-only FAT parser) wired to `synthyrion_storage` (which builds a real
//! FAT32 image + serves it). Proves the parser reads the format synthyrion_storage writes: the BPB geometry, the
//! directory entry, and the file bytes all round-trip from a device image the storage layer produced.

use synthyrion_fs_fat::{read_file, Bpb};
use synthyrion_storage::{BlockDevice, RamDisk};

#[test]
fn the_parser_reads_the_image_the_storage_layer_builds() {
    let content = b"parsed by synt_fs_fat from a storage-built image";
    let image = synthyrion_storage::fat32_demo_image(b"FILE    DAT", content);
    let disk = RamDisk::new(image.clone(), 512);

    // BPB geometry off the device.
    let mut boot = [0u8; 512];
    disk.read_sector(0, &mut boot);
    let bpb = Bpb::parse(&boot).expect("valid BPB");
    assert_eq!(bpb.bytes_per_sector, 512);
    assert!(bpb.sectors_per_cluster >= 1);

    // synthyrion_fs_fat reads the file straight out of the raw image bytes.
    assert_eq!(read_file(&image, b"FILE    DAT"), Some(content.to_vec()));
    assert_eq!(read_file(&image, b"ABSENT  DAT"), None, "a missing file is None, not a panic");
}

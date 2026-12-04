// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_fs_fat` as the format layer in the mount subsystem — `synthyrion_storage` (device) +
//! `synthyrion_vfs` (namespace). The parser is what makes a raw device image become a mountable file; this drives
//! the full path (image → FAT parse → VFS) and confirms the bytes the parser recovers are what land in the
//! namespace.

use synthyrion_fs_fat::read_file;
use synthyrion_storage::{mount_file, RamDisk};
use synthyrion_vfs::Vfs;

#[test]
fn fat_parsing_is_what_makes_the_mount_work() {
    let content = b"the FAT parser bridges the device and the namespace";
    let image = synthyrion_storage::fat32_demo_image(b"BRIDGE  TXT", content);

    // The parser alone recovers the file from the raw image...
    assert_eq!(read_file(&image, b"BRIDGE  TXT"), Some(content.to_vec()));

    // ...and the same parse, driven through mount_file, populates the VFS with identical bytes.
    let disk = RamDisk::new(image, 512);
    let mut vfs = Vfs::new();
    let mounted = mount_file(&disk, b"BRIDGE  TXT", &mut vfs, "/bridge.txt").expect("mounts");
    assert_eq!(mounted, content);
    assert_eq!(vfs.read("/bridge.txt").unwrap(), content, "parser output == namespace contents");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_storage` composing the whole mount path — `synthyrion_fs_fat` (parse) + `synthyrion_vfs`
//! (namespace). `mount_file` reads a FAT file off the block device and installs it into the VFS at a path;
//! this proves the three-layer bring-up the kernel performs at boot: device → FAT → mounted, readable path.

use synthyrion_storage::{mount_file, RamDisk};
use synthyrion_vfs::Vfs;

#[test]
fn a_fat_file_mounts_into_the_vfs_and_is_readable_by_path() {
    let content = b"mounted into the SYNT virtual filesystem";
    let disk = RamDisk::new(synthyrion_storage::fat32_demo_image(b"README  TXT", content), 512);
    let mut vfs = Vfs::new();

    let returned = mount_file(&disk, b"README  TXT", &mut vfs, "/readme.txt").expect("mounts");
    assert_eq!(returned, content, "mount returns the file bytes");

    // The file is now reachable through the VFS by path.
    assert_eq!(vfs.read("/readme.txt").unwrap(), content);
    assert!(vfs.list("/").unwrap().iter().any(|n| n == "readme.txt"), "listed in the root directory");
}

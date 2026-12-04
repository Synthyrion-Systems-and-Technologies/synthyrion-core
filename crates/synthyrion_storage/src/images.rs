// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **FAT32 volume images** for bring-up and tests -- [`fat32_demo_image`] and [`fat32_blank_image`].
//!
//! MOVED VERBATIM out of `lib.rs` 2026-09-13 (lane KERNEL5), with no change to any line of code, for the
//! same R2 file-size reason as `reclaim.rs`. The crate root re-exports both.

use super::*;

/// Build a VALID FAT32 volume image whose one root file `name_8_3` holds `content`, spanning as many
/// 512-byte, 1-sector clusters as `content` needs (so a >512-byte file genuinely exercises the FAT cluster
/// chain). This is a *bring-up / demo* helper — the read path above is what production drives; this exists so
/// the kernel boot proof and this crate's tests share one FAT-layout source of truth instead of each
/// hand-rolling a BPB.
///
/// Layout: sector 0 = BPB, sector 1 = FAT (1 sector), sector 2 = root dir (cluster 2), sectors 3.. = file
/// data (clusters 3, 4, …). `reserved=1, num_fats=1, fat_size=1` gives `first_data_sector = 2`, so
/// `cluster n → sector n`.
pub fn fat32_demo_image(name_8_3: &[u8; 11], content: &[u8]) -> Vec<u8> {
    const BPS: usize = 512;
    let file_clusters = content.len().div_ceil(BPS).max(1);
    // sectors: BPB(1) + FAT(1) + root(1) + data(file_clusters)
    let total_sectors = 3 + file_clusters;
    let mut img = vec![0u8; BPS * total_sectors];

    // --- BPB (sector 0) ---
    img[0x0B..0x0D].copy_from_slice(&(BPS as u16).to_le_bytes()); // bytes_per_sector
    img[0x0D] = 1; // sectors_per_cluster
    img[0x0E..0x10].copy_from_slice(&1u16.to_le_bytes()); // reserved_sector_count
    img[0x10] = 1; // num_fats
    img[0x20..0x24].copy_from_slice(&(total_sectors as u32).to_le_bytes()); // total_sectors_32
    img[0x24..0x28].copy_from_slice(&1u32.to_le_bytes()); // fat_size_32
    img[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes()); // root_cluster = 2

    // --- FAT (sector 1 @ 0x200): entries are 4 bytes each ---
    let fat = BPS;
    let eoc = 0x0FFF_FFFFu32;
    img[fat..fat + 4].copy_from_slice(&0x0FFF_FFF8u32.to_le_bytes()); // [0] media
    img[fat + 4..fat + 8].copy_from_slice(&eoc.to_le_bytes()); // [1] reserved / eoc
    img[fat + 8..fat + 12].copy_from_slice(&eoc.to_le_bytes()); // [2] root = one cluster, eoc
    // File clusters 3..3+file_clusters chain: each -> next, last -> eoc.
    for k in 0..file_clusters {
        let cluster = 3 + k;
        let off = fat + cluster * 4;
        let val = if k + 1 < file_clusters {
            (cluster + 1) as u32 // Next
        } else {
            eoc // last cluster
        };
        img[off..off + 4].copy_from_slice(&val.to_le_bytes());
    }

    // --- root directory (sector 2 @ 0x400): one 32-byte entry ---
    let root = BPS * 2;
    img[root..root + 11].copy_from_slice(name_8_3);
    img[root + 0x0B] = synthyrion_fs_fat::ATTR_ARCHIVE;
    img[root + 0x14..root + 0x16].copy_from_slice(&0u16.to_le_bytes()); // first_cluster high
    img[root + 0x1A..root + 0x1C].copy_from_slice(&3u16.to_le_bytes()); // first_cluster low = 3
    img[root + 0x1C..root + 0x20].copy_from_slice(&(content.len() as u32).to_le_bytes()); // size

    // --- file data (sectors 3..) ---
    let data = BPS * 3;
    img[data..data + content.len()].copy_from_slice(content);

    img
}

/// Build an EMPTY, spec-compliant FAT32 volume — `num_fats` identical FAT copies, an empty (all-zero, one
/// cluster) root directory, and `data_clusters` free 1-sector (512 B) allocation clusters ready for
/// [`write_file`] to claim. Unlike [`fat32_demo_image`] (a minimal fixture this crate's own two readers
/// agree on), this fills EVERY field a real FAT32 boot sector carries — jump instruction, OEM name, media
/// descriptor, boot signature `0x29`, the `"FAT32   "` filesystem-type label, and the `0x55AA` sector
/// signature — so the volume this produces is recognized by tooling that never saw this codebase: verified
/// against 7-Zip's independent FAT reader (`7z l -tfat`, `7z x -tfat`), which lists and correctly extracts a
/// file [`write_file`] placed on the image this function returns.
///
/// Layout: reserved sectors `0..32` (boot sector at 0, rest padding), then `num_fats` FAT copies of
/// `fat_size` sectors each, then the root directory (cluster 2, one sector), then `data_clusters` free
/// clusters (3, 4, …). `sectors_per_cluster = 1` keeps the arithmetic (and any test image built from this)
/// small; nothing here assumes it.
pub fn fat32_blank_image(num_fats: u8, data_clusters: u32) -> Vec<u8> {
    const BPS: usize = 512;
    const RESERVED: u16 = 32;
    assert!(num_fats >= 1, "a FAT32 volume needs at least one FAT copy");

    // Entries 0 and 1 are reserved, 2 is the root, 3.. are the free data clusters this volume offers.
    let total_entries: u64 = 3 + data_clusters as u64;
    let fat_size_sectors = ((total_entries * 4).div_ceil(BPS as u64)).max(1) as u32;

    let first_data_sector = RESERVED as u64 + num_fats as u64 * fat_size_sectors as u64;
    let total_sectors = first_data_sector + 1 /* root cluster */ + data_clusters as u64;
    let mut img = alloc::vec![0u8; BPS * total_sectors as usize];

    // --- boot sector (sector 0), every field a real FAT32 driver checks or reports ---
    img[0x00..0x03].copy_from_slice(&[0xEB, 0x58, 0x90]); // BS_jmpBoot
    img[0x03..0x0B].copy_from_slice(b"MSWIN4.1"); // BS_OEMName
    img[0x0B..0x0D].copy_from_slice(&(BPS as u16).to_le_bytes()); // BPB_BytsPerSec
    img[0x0D] = 1; // BPB_SecPerClus
    img[0x0E..0x10].copy_from_slice(&RESERVED.to_le_bytes()); // BPB_RsvdSecCnt
    img[0x10] = num_fats; // BPB_NumFATs
    img[0x11..0x13].copy_from_slice(&0u16.to_le_bytes()); // BPB_RootEntCnt (0: FAT32 root is a cluster chain)
    img[0x13..0x15].copy_from_slice(&0u16.to_le_bytes()); // BPB_TotSec16 (0: this volume uses TotSec32)
    img[0x15] = 0xF8; // BPB_Media (fixed disk)
    img[0x16..0x18].copy_from_slice(&0u16.to_le_bytes()); // BPB_FATSz16 (0: this volume uses FATSz32)
    img[0x18..0x1A].copy_from_slice(&63u16.to_le_bytes()); // BPB_SecPerTrk
    img[0x1A..0x1C].copy_from_slice(&255u16.to_le_bytes()); // BPB_NumHeads
    img[0x1C..0x20].copy_from_slice(&0u32.to_le_bytes()); // BPB_HiddSec
    img[0x20..0x24].copy_from_slice(&(total_sectors as u32).to_le_bytes()); // BPB_TotSec32
    img[0x24..0x28].copy_from_slice(&fat_size_sectors.to_le_bytes()); // BPB_FATSz32
    img[0x28..0x2A].copy_from_slice(&0u16.to_le_bytes()); // BPB_ExtFlags (mirrored, FAT copy 0 active)
    img[0x2A..0x2C].copy_from_slice(&0u16.to_le_bytes()); // BPB_FSVer
    img[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes()); // BPB_RootClus
    img[0x30..0x32].copy_from_slice(&1u16.to_le_bytes()); // BPB_FSInfo
    img[0x32..0x34].copy_from_slice(&0u16.to_le_bytes()); // BPB_BkBootSec (none)
    img[0x40] = 0x80; // BS_DrvNum
    img[0x42] = 0x29; // BS_BootSig
    img[0x43..0x47].copy_from_slice(&0x5359_4E54u32.to_le_bytes()); // BS_VolID
    img[0x47..0x52].copy_from_slice(b"NO NAME    "); // BS_VolLab
    img[0x52..0x5A].copy_from_slice(b"FAT32   "); // BS_FilSysType
    img[510] = 0x55;
    img[511] = 0xAA;

    // --- every FAT copy, identically: [0]=media, [1]=eoc, [2]=root (eoc, one-cluster dir), 3.. = free ---
    let eoc = 0x0FFF_FFFFu32;
    for copy in 0..num_fats as u64 {
        let base = (RESERVED as u64 + copy * fat_size_sectors as u64) as usize * BPS;
        img[base..base + 4].copy_from_slice(&0x0FFF_FFF8u32.to_le_bytes());
        img[base + 4..base + 8].copy_from_slice(&eoc.to_le_bytes());
        img[base + 8..base + 12].copy_from_slice(&eoc.to_le_bytes());
        // entries 3.. are already 0 (Free) from the zero-initialized image.
    }

    // Root directory (cluster 2, one sector): all-zero is a valid empty directory (first entry 0x00).

    img
}

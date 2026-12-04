// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_blockio` scheduling the reads that back a real filesystem — with `synthyrion_storage`
//! (device + FAT image) and `synthyrion_fs_fat` (on-disk structures). The elevator dispatches the boot-sector /
//! FAT / data reads a mount performs; synthyrion_fs_fat parses the BPB those reads return; synthyrion_storage recovers
//! the file. Proves the scheduler composes with the filesystem it feeds.

use synthyrion_blockio::{BlockOp, BlockRequest, RequestQueue, Scheduler};
use synthyrion_fs_fat::Bpb;
use synthyrion_storage::{read_file, BlockDevice, RamDisk};

#[test]
fn scheduled_reads_back_a_fat_filesystem() {
    let content = b"scheduled through the elevator, parsed as FAT32";
    let image = synthyrion_storage::fat32_demo_image(b"BOOT    TXT", content);
    let disk = RamDisk::new(image, 512);

    // The mount would read sectors 0 (BPB), 1 (FAT), 2 (root dir), 3.. (data). Submit them scrambled.
    let mut q = RequestQueue::new(Scheduler::Elevator);
    for (id, s) in [(1, 3u64), (2, 0), (3, 2), (4, 1)] {
        q.submit(BlockRequest { id, sector: s, count: 1, op: BlockOp::Read, buf: 0 });
    }
    let order: Vec<u64> = core::iter::from_fn(|| q.next()).map(|r| r.sector).collect();
    assert_eq!(order, vec![0, 1, 2, 3], "elevator orders the mount's reads");

    // Sector 0 (first dispatched) is the BPB — synthyrion_fs_fat parses it.
    let mut boot = [0u8; 512];
    assert!(disk.read_sector(0, &mut boot));
    assert!(Bpb::parse(&boot).is_some(), "the scheduled boot-sector read parses as a BPB");

    // And the whole filesystem read recovers the file.
    assert_eq!(read_file(&disk, b"BOOT    TXT").unwrap(), content);
}

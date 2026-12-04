// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Two files on ONE FAT32 volume, written by two independent callers — the exact shape T29 and T37
//! produce on the shared `--ahci-fat` disk, reproduced on the host with no AHCI and no QEMU.
//!
//! WHY THIS TEST EXISTS. On the second boot of that pair, T37 read ITS file back perfectly while T29
//! failed to read the one written before it, and an outside FAT reader (7-Zip) listed BOTH files at
//! the right sizes on the same image. So the volume was intact and one of the two reads was wrong —
//! a question about `read_file`/`write_file` that has nothing to do with the disk driver, and that
//! `RamDisk` can answer in milliseconds instead of two QEMU boots.
//!
//! Every existing test in this crate writes ONE file. That is the gap: a second `write_file` into a
//! volume that already has a live entry is a code path the suite never drove.

// `rootguard` reports every crate root that is not sealed against `unsafe`, and a test root is a
// crate root: without this line an `unsafe` block can be added to this file and the build stays
// green. Added 2026-09-09 by the token-binding lane, which found all three named by
// `rootguard::the_real_tree_is_guarded_end_to_end`; none of the three contains `unsafe` today.
#![forbid(unsafe_code)]

use synthyrion_storage::{fat32_blank_image, read_file, write_file, FatError, RamDisk};

const A: &[u8; 11] = b"PERSIST TXT";
const B: &[u8; 11] = b"IDENTITYKEY";

fn vol(data_clusters: u32) -> RamDisk {
    RamDisk::new(fat32_blank_image(2, data_clusters), 512)
}

/// The baseline the QEMU pair actually runs: T29's volume geometry, T29's payload, then T37's.
#[test]
fn a_second_file_does_not_disturb_the_first() {
    let mut d = vol(8);
    write_file(&mut d, A, b"SYNT-AHCI-FAT-PERSIST-PROOF-2026-08-30").expect("first write");
    assert_eq!(read_file(&d, A).as_deref(), Ok(&b"SYNT-AHCI-FAT-PERSIST-PROOF-2026-08-30"[..]));

    write_file(&mut d, B, &[0xA5u8; 160]).expect("second write");

    // The one that regressed in QEMU. Read the FIRST file back AFTER the second was written.
    assert_eq!(
        read_file(&d, A).as_deref(),
        Ok(&b"SYNT-AHCI-FAT-PERSIST-PROOF-2026-08-30"[..]),
        "writing a second file must not damage the first file's chain or directory entry"
    );
    assert_eq!(read_file(&d, B).as_deref(), Ok(&[0xA5u8; 160][..]));
}

/// Order must not matter. If it does, the two scenes have an ordering dependency nobody declared.
#[test]
fn the_order_the_two_files_are_written_in_does_not_matter() {
    let mut d = vol(8);
    write_file(&mut d, B, &[0xA5u8; 160]).expect("B first");
    write_file(&mut d, A, b"hello").expect("A second");
    assert_eq!(read_file(&d, B).as_deref(), Ok(&[0xA5u8; 160][..]));
    assert_eq!(read_file(&d, A).as_deref(), Ok(&b"hello"[..]));
}

/// Beyond two: a volume with room for several files must hold all of them, and every earlier file
/// must still read after every later one. Catches a defect that only shows at the Nth entry.
#[test]
fn every_earlier_file_survives_every_later_one() {
    let mut d = vol(8);
    let names: [&[u8; 11]; 4] = [b"FILE0000TXT", b"FILE0001TXT", b"FILE0002TXT", b"FILE0003TXT"];
    for (i, n) in names.iter().enumerate() {
        write_file(&mut d, n, &[i as u8 + 1; 64]).unwrap_or_else(|e| panic!("write {i} failed: {e:?}"));
        for (j, m) in names.iter().enumerate().take(i + 1) {
            assert_eq!(
                read_file(&d, m).as_deref(), Ok(&[j as u8 + 1; 64][..]),
                "file {j} stopped reading after file {i} was written"
            );
        }
    }
}

/// A full volume must REFUSE, not corrupt. The negative control for the tests above: without it they
/// would be satisfied by an implementation that simply never ran out of room because it was writing
/// outside the volume — the exact defect this crate's own `write_file` note records as measured.
#[test]
fn a_volume_with_no_room_refuses_and_leaves_the_existing_files_readable() {
    let mut d = vol(4);
    write_file(&mut d, A, b"first").expect("first write must fit");
    let huge = alloc_vec(4 * 512 + 1);
    assert_eq!(write_file(&mut d, B, &huge), Err(FatError::NoSpace), "an over-large file must be refused");
    assert_eq!(read_file(&d, A).as_deref(), Ok(&b"first"[..]), "a refused write must not damage what is there");
}

fn alloc_vec(n: usize) -> Vec<u8> {
    vec![0x5Au8; n]
}

/// Re-writing a name that is live must refuse rather than shadow it — and must leave BOTH files
/// intact when it does.
#[test]
fn rewriting_a_live_name_refuses_without_damaging_either_file() {
    let mut d = vol(8);
    write_file(&mut d, A, b"original").unwrap();
    write_file(&mut d, B, &[7u8; 32]).unwrap();
    assert_eq!(write_file(&mut d, A, b"replacement"), Err(FatError::AlreadyExists));
    assert_eq!(read_file(&d, A).as_deref(), Ok(&b"original"[..]));
    assert_eq!(read_file(&d, B).as_deref(), Ok(&[7u8; 32][..]));
}

/// The device is LARGER than the volume — which is the real disk's shape (a 1 MiB image carrying a
/// few-KiB volume) and the condition under which this crate's own note records that the device bound
/// silently did the volume bound's job. Every test above uses a RamDisk sized exactly to the volume,
/// so none of them can see a difference between the two bounds.
#[test]
fn two_files_still_behave_when_the_device_is_much_larger_than_the_volume() {
    let mut img = fat32_blank_image(2, 8);
    img.resize(1024 * 1024, 0); // a 1 MiB disk carrying a small volume, exactly like ahci_fat_test_disk.img
    let mut d = RamDisk::new(img, 512);
    write_file(&mut d, A, b"SYNT-AHCI-FAT-PERSIST-PROOF-2026-08-30").expect("first write");
    write_file(&mut d, B, &[0xA5u8; 160]).expect("second write");
    assert_eq!(read_file(&d, A).as_deref(), Ok(&b"SYNT-AHCI-FAT-PERSIST-PROOF-2026-08-30"[..]));
    assert_eq!(read_file(&d, B).as_deref(), Ok(&[0xA5u8; 160][..]));
}

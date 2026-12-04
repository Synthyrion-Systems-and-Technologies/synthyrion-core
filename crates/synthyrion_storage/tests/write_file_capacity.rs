// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-09-08, lane RC.
#![forbid(unsafe_code)]

//! **A write that does not fit must be REFUSED, not reported OK** — `synthyrion_storage::write_file`.
//!
//! # How this was found, because it was not found by reading the code
//!
//! 2026-09-08, lane OS-FOUNDATION. The kernel's T32 app-store scene wrote a 4,627-byte ML-DSA-87
//! signature into a FAT32 volume whose data area is 8 clusters of 512 bytes — 4,096 bytes — and
//! `write_file` returned `Ok(())`. The scene reported `T32-APPSTORE-INSTALL-OK sig=0x1213`, the
//! directory entry claimed 4,627 bytes, and 7-Zip — a FAT reader nobody in this tree wrote — listed
//! the file at 4,627 bytes and then **extracted zero bytes from it**, with `Free Space = 0`.
//!
//! So the failure was invisible from inside: this crate's own `read_file` would have followed the same
//! chain this crate's own `write_file` laid down, and only an outside reader disagreed. That is exactly
//! why the QEMU harness runs 7-Zip against the backing image rather than asking the guest.
//!
//! These tests ask the question directly on the host, where it can be a `cargo test` instead of a
//! two-boot emulator run.

use synthyrion_storage::{fat32_blank_image, list_dir, read_file, write_file, BlockDevice, FatError, RamDisk};

fn name(base: &str, ext: &str) -> [u8; 11] {
    let mut n = [b' '; 11];
    n[..base.len()].copy_from_slice(base.as_bytes());
    n[8..8 + ext.len()].copy_from_slice(ext.as_bytes());
    n
}

/// Eight 512-byte clusters is 4,096 bytes of data area. A 4,627-byte file does not fit in it, and
/// **the exact numbers are the ones the kernel hit** rather than a convenient pair.
#[test]
fn a_file_larger_than_the_data_area_is_refused_rather_than_written() {
    let mut disk = RamDisk::new(fat32_blank_image(2, 8), 512);
    let payload = vec![0x5Au8; 4627];
    let verdict = write_file(&mut disk, &name("BIG", "SIG"), &payload);
    assert_eq!(
        verdict,
        Err(FatError::NoSpace),
        "a 4,627-byte file was accepted into a 4,096-byte data area"
    );
    // And nothing was left behind: a refusal that still created a directory entry would leave a
    // volume claiming a file that cannot be read, which is worse than either outcome on its own.
    assert!(
        list_dir(&disk).expect("list").is_empty(),
        "the refused write left an entry on the volume: {:?}",
        list_dir(&disk).unwrap().iter().map(|e| e.name).collect::<Vec<_>>()
    );
}

/// The boundary from the other side, so the test above is not satisfied by a `write_file` that refuses
/// everything: a file that fits EXACTLY must be written and read back byte for byte.
#[test]
fn a_file_that_fits_exactly_is_written_and_reads_back_identical() {
    let mut disk = RamDisk::new(fat32_blank_image(2, 8), 512);
    let payload = vec![0xA5u8; 8 * 512];
    write_file(&mut disk, &name("EXACT", "BIN"), &payload).expect("a file that exactly fits must fit");
    assert_eq!(read_file(&disk, &name("EXACT", "BIN")).expect("read back"), payload);
}

/// One byte over the exact fit is refused. This is the assertion that distinguishes a real capacity
/// check from an off-by-one that happens to be generous.
#[test]
fn one_byte_past_the_exact_fit_is_refused() {
    let mut disk = RamDisk::new(fat32_blank_image(2, 8), 512);
    let payload = vec![0xA5u8; 8 * 512 + 1];
    assert_eq!(write_file(&mut disk, &name("OVER", "BIN"), &payload), Err(FatError::NoSpace));
}

/// Capacity is about what is FREE, not about what the volume once held. A second file that would fit
/// on an empty volume must be refused once the first has taken the clusters.
#[test]
fn the_second_file_is_refused_when_the_first_took_the_space() {
    let mut disk = RamDisk::new(fat32_blank_image(2, 8), 512);
    let half = vec![0x11u8; 5 * 512];
    write_file(&mut disk, &name("FIRST", "BIN"), &half).expect("the first file fits");
    assert_eq!(
        write_file(&mut disk, &name("SECOND", "BIN"), &half),
        Err(FatError::NoSpace),
        "the second file was accepted into space the first already holds"
    );
    // The first file must be INTACT — a refused second write that corrupted the first would be the
    // worst of the three possible outcomes and is the one nothing else here would notice.
    assert_eq!(read_file(&disk, &name("FIRST", "BIN")).expect("first survives"), half);
}

/// The exact scenario the kernel hit, end to end: a small file, then one that does not fit. The small
/// one must survive and the large one must be refused — and `list_dir` must agree with both.
#[test]
fn the_kernels_own_case_a_14_byte_app_then_a_4627_byte_signature_into_8_clusters() {
    let mut disk = RamDisk::new(fat32_blank_image(2, 8), 512);
    let app = [0xB8u8, 0x2A, 0, 0, 0, 0xCD, 0x80, 0xB8, 0, 0, 0, 0, 0xCD, 0x80];
    let sig = vec![0x77u8; 4627];
    write_file(&mut disk, &name("HELLO", "APP"), &app).expect("the app fits");
    assert_eq!(
        write_file(&mut disk, &name("HELLO", "SIG"), &sig),
        Err(FatError::NoSpace),
        "the signature was accepted into a volume that cannot hold it — the defect this file exists for"
    );
    let listed = list_dir(&disk).expect("list");
    assert_eq!(listed.len(), 1, "the refused signature is listed: {listed:?}");
    assert_eq!(listed[0].name, name("HELLO", "APP"));
    assert_eq!(read_file(&disk, &name("HELLO", "APP")).expect("app survives"), app);
    assert_eq!(read_file(&disk, &name("HELLO", "SIG")).unwrap_err(), FatError::NotFound);
}

/// And the volume the kernel formats for the app store DOES hold both, which is what makes the fix a
/// capacity check rather than a refusal to store signatures at all.
#[test]
fn the_app_stores_own_64_cluster_volume_holds_an_app_and_its_signature() {
    let mut disk = RamDisk::new(fat32_blank_image(2, 64), 512);
    let app = [0xB8u8, 0x2A, 0, 0, 0, 0xCD, 0x80, 0xB8, 0, 0, 0, 0, 0xCD, 0x80];
    let sig = vec![0x77u8; 4627];
    write_file(&mut disk, &name("HELLO", "APP"), &app).expect("app");
    write_file(&mut disk, &name("HELLO", "SIG"), &sig).expect("signature");
    assert_eq!(read_file(&disk, &name("HELLO", "APP")).expect("read app"), app);
    assert_eq!(read_file(&disk, &name("HELLO", "SIG")).expect("read sig"), sig);
    assert_eq!(list_dir(&disk).expect("list").len(), 2);
}

// ═══ THE DEFECT ITSELF: A DEVICE BIGGER THAN THE VOLUME IT CARRIES ════════════════════════════════
//
// Everything above uses a `RamDisk` built straight from `fat32_blank_image`, i.e. a device whose sector
// count is EXACTLY the volume's — and that is precisely why every one of them passed against the
// BROKEN allocator. The device bound was doing the volume bound's job, and the two were
// indistinguishable because the test supplied a device that made them equal.
//
// A real disk is not like that. A 1 MiB SATA disk carrying a small volume is the ordinary case, and it
// is the case the kernel hit.

/// Put the volume on a device far larger than itself — the shape of every real disk — and the volume's
/// OWN declared capacity must still be what bounds the write.
///
/// **This is the test that fails without the volume bound.** Measured: with only the FAT and device
/// bounds, `write_file` returns `Ok(())` here, allocating clusters past the volume's data area; 7-Zip
/// then reports the file at its full size and extracts zero bytes from it.
#[test]
fn a_volume_on_a_much_larger_device_is_still_bounded_by_the_volume() {
    // 8 data clusters = 4,096 bytes of volume, sitting on a 1 MiB device.
    let mut img = fat32_blank_image(2, 8);
    let volume_len = img.len();
    img.resize(1024 * 1024, 0);
    let mut disk = RamDisk::new(img, 512);
    assert!(
        disk.sector_count() > (volume_len / 512) as u64,
        "this test is only meaningful if the device is larger than the volume"
    );

    let sig = vec![0x77u8; 4627];
    assert_eq!(
        write_file(&mut disk, &name("HELLO", "SIG"), &sig),
        Err(FatError::NoSpace),
        "the allocator used the DEVICE's capacity instead of the VOLUME's: 4,627 bytes were accepted \
         into a volume declaring 4,096 bytes of data area, on a device that merely happens to be big"
    );
    assert!(list_dir(&disk).expect("list").is_empty(), "the refused write left an entry behind");
}

/// The positive twin on the same oversized device, so the test above cannot be satisfied by an
/// allocator that refuses everything once the device and the volume differ in size.
#[test]
fn a_file_that_fits_the_volume_still_writes_on_a_much_larger_device() {
    let mut img = fat32_blank_image(2, 64);
    img.resize(1024 * 1024, 0);
    let mut disk = RamDisk::new(img, 512);
    let app = [0xB8u8, 0x2A, 0, 0, 0, 0xCD, 0x80, 0xB8, 0, 0, 0, 0, 0xCD, 0x80];
    let sig = vec![0x77u8; 4627];
    write_file(&mut disk, &name("HELLO", "APP"), &app).expect("app must fit a 64-cluster volume");
    write_file(&mut disk, &name("HELLO", "SIG"), &sig).expect("signature must fit a 64-cluster volume");
    assert_eq!(read_file(&disk, &name("HELLO", "APP")).expect("read app"), app);
    assert_eq!(read_file(&disk, &name("HELLO", "SIG")).expect("read sig"), sig);
}

// ═══ THE MIRROR IMAGE, AND THE ONE THE FIXTURES ABOVE STILL COULD NOT SEE ═════════════════════════
//
// MEASURED, 2026-09-08, lane MUTATION-TESTING. With every test above green, deleting the line
// `.min(device_cluster_ceiling)` from `write_file` left this crate's whole suite at **64 passed /
// 0 failed**. Deleting `.min(volume_cluster_ceiling)` on the same run went RED. So the volume bound
// was falsifiable and the device bound was NOT: it was a check no input in this crate could put in
// front of a violation — the precise state that let the original defect survive 56 passing tests.
//
// WHY, AND IT IS THE SAME MECHANISM WITH THE SUBJECTS SWAPPED. Every fixture above supplies either a
// device sized exactly to its volume (`RamDisk::new(fat32_blank_image(..), 512)`) or a device LARGER
// than its volume (`img.resize(1024 * 1024, 0)`). In both shapes `device_cluster_ceiling` is greater
// than or equal to `volume_cluster_ceiling`, so `min` never selects it and the volume bound does the
// device bound's job. Interchangeable subjects again — only the direction of the inequality changed.
//
// THE CASE THAT SELECTS THE DEVICE BOUND IS A VOLUME THAT DECLARES ITSELF BIGGER THAN THE DEVICE IT
// SITS ON, and that is not a contrived shape: `BPB_TotSec32` is four bytes read off sector 0 of the
// disk. It is UNTRUSTED INPUT. A truncated image, a volume restored onto a smaller partition, or a
// hostile boot sector all say the same thing — "I am 2,048 sectors" — to a device that has 43. The
// device bound is the only line between that declaration and an allocator handing out cluster
// numbers whose sectors do not exist.
//
// WHAT THE MUTANT ACTUALLY DOES HERE, measured rather than reasoned: with the device bound deleted,
// `write_file` allocates ten clusters, WRITES EIGHT OF THEM (they are inside the device), and only
// then fails with `DeviceRead` on the ninth. The volume is left holding 4,096 bytes of a file that
// does not exist in any directory. The bound's own doc comment says it must say so "up front, before
// any byte is written" — so both halves are asserted below, the error AND the untouched device.

/// Read every sector of a device back, so a test can assert that a refused write touched nothing.
/// Goes through `BlockDevice`, not through a field, because that is the interface `write_file` uses.
fn snapshot(dev: &dyn BlockDevice) -> Vec<u8> {
    let bps = dev.sector_size();
    let mut out = vec![0u8; bps * dev.sector_count() as usize];
    for lba in 0..dev.sector_count() {
        let at = lba as usize * bps;
        assert!(dev.read_sector(lba, &mut out[at..at + bps]), "sector {lba} unreadable");
    }
    out
}

/// A volume whose BPB declares 2,048 sectors on a device that has 43. `BPB_TotSec32` lives at offset
/// 0x20 of the boot sector and is read straight off the disk, so this is what a truncated or hostile
/// image looks like to the allocator — nothing else about the volume is changed.
fn volume_lying_about_its_size() -> RamDisk {
    let mut img = fat32_blank_image(2, 8);
    assert_eq!(img.len(), 43 * 512, "the fixture's arithmetic below is pinned to this layout");
    img[0x20..0x24].copy_from_slice(&2048u32.to_le_bytes()); // BPB_TotSec32: the lie
    RamDisk::new(img, 512)
}

/// **THE FALSIFIER FOR `.min(device_cluster_ceiling)`.** Deleting that call makes this test RED;
/// with it, green. Verified both ways rather than assumed.
///
/// The device has 43 sectors and `first_data_sector` is 34, so it can address clusters 2..=10 — eight
/// free ones, 4,096 bytes. The FAT is one sector, so `fat_entry_count` is 128 and stops nothing; the
/// forged `BPB_TotSec32` puts `volume_cluster_ceiling` at 2,016 and it stops nothing either. The
/// device bound is the ONLY one of the three that can refuse this write.
#[test]
fn a_volume_declaring_more_sectors_than_the_device_has_is_bounded_by_the_device() {
    let mut disk = volume_lying_about_its_size();
    let before = snapshot(&disk);
    let sig = vec![0x77u8; 4627]; // ten 512-byte clusters; the device can reach eight

    assert_eq!(
        write_file(&mut disk, &name("HELLO", "SIG"), &sig),
        Err(FatError::NoSpace),
        "the allocator handed out cluster numbers the DEVICE cannot reach because the volume's own \
         boot sector claimed to be bigger than the disk under it"
    );
    assert_eq!(
        snapshot(&disk),
        before,
        "the refusal came AFTER bytes were written: a bound that only surfaces as a DeviceRead from \
         write_run has already put content on the volume, which is what `device_cluster_ceiling` \
         exists to prevent"
    );
    assert!(list_dir(&disk).expect("list").is_empty(), "the refused write left an entry behind");
}

/// The positive control on the SAME lying volume, so the test above cannot be satisfied by an
/// allocator that refuses everything once the BPB and the device disagree. Eight clusters is exactly
/// what the device can reach, and it must be written and read back byte for byte.
#[test]
fn a_file_that_fits_the_device_still_writes_on_a_volume_that_lies_about_its_size() {
    let mut disk = volume_lying_about_its_size();
    let payload = vec![0x5Au8; 8 * 512];
    write_file(&mut disk, &name("FITS", "BIN"), &payload)
        .expect("eight clusters is exactly what this device can address");
    assert_eq!(read_file(&disk, &name("FITS", "BIN")).expect("read back"), payload);
    assert_eq!(list_dir(&disk).expect("list").len(), 1);
}

/// One cluster past what the device can reach is refused. Without this, the pair above is satisfied
/// by an off-by-one that is merely generous — the same assertion `one_byte_past_the_exact_fit_is_refused`
/// makes for the volume bound, made here for the device bound.
#[test]
fn one_byte_past_what_the_device_can_reach_is_refused() {
    let mut disk = volume_lying_about_its_size();
    let payload = vec![0x5Au8; 8 * 512 + 1];
    assert_eq!(write_file(&mut disk, &name("OVER", "BIN"), &payload), Err(FatError::NoSpace));
}

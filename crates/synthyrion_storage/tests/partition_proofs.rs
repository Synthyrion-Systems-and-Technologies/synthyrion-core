// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root: `src/lib.rs`'s inner `forbid` does not reach it.
#![forbid(unsafe_code)]

//! **H3 on the disk that boots: a data partition after the image, and a window that cannot leave it.**
//!
//! The installed node has one disk and it carries the OS image. These proofs build that disk exactly as
//! `build_image.py` lays it out (an `0x55AA` MBR with ONE active type-`0x0C` entry at LBA 1 spanning the
//! image) and then ask the only questions that matter for writing to it:
//!
//! * does every malformed table get refused BY NAME, and does a refused plan leave sector 0 untouched;
//! * can the window address ANY sector outside its region — the boundary, one past it, an overflowing
//!   LBA — and after a window full of writes is every image sector still byte-identical;
//! * does a real FAT32 volume format, take a file, survive a "reboot", REPLACE the file and survive
//!   another, all inside the window, with the OS image unchanged throughout.

use synthyrion_storage::partition::{
    classify_volume, entries, find_data_region, plan_data_partition, PartError, PartitionView, Region, VolumeState,
    SYNTHYRION_DATA_TYPE, SECTOR,
};
use synthyrion_storage::{fat32_blank_image, read_file, replace_file, write_file, BlockDevice, RamDisk};

const IMAGE: u64 = 8192; // boot.img is padded to 4 MiB
const DISK: u64 = 32768; // a 16 MiB installed disk
const ALIGN: u64 = 2048;

/// Sector 0 as `build_image.py` writes it, plus the "SYNTHYRION" fingerprint `lba0_is_synthyrion` keys on.
fn synthyrion_mbr(image_sectors: u64) -> [u8; SECTOR] {
    let mut s = [0u8; SECTOR];
    s[3..7].copy_from_slice(b"SYNT");
    let e = 446;
    s[e] = 0x80;
    s[e + 1..e + 4].copy_from_slice(&[0x01, 0x01, 0x00]);
    s[e + 4] = 0x0C;
    s[e + 5..e + 8].copy_from_slice(&[0xFE, 0xFF, 0xFF]);
    s[e + 8..e + 12].copy_from_slice(&1u32.to_le_bytes());
    s[e + 12..e + 16].copy_from_slice(&((image_sectors - 1) as u32).to_le_bytes());
    s[510] = 0x55;
    s[511] = 0xAA;
    s
}

fn set_entry(s: &mut [u8; SECTOR], slot: usize, status: u8, ptype: u8, start: u32, count: u32) {
    let e = 446 + slot * 16;
    s[e] = status;
    s[e + 4] = ptype;
    s[e + 8..e + 12].copy_from_slice(&start.to_le_bytes());
    s[e + 12..e + 16].copy_from_slice(&count.to_le_bytes());
}

/// An installed disk: sector 0 is `mbr`, every image sector carries a distinct non-zero pattern, and the
/// space after the image is zero (the install writes nothing there).
fn installed_disk(mbr: &[u8; SECTOR]) -> RamDisk {
    let mut bytes = vec![0u8; SECTOR * DISK as usize];
    for lba in 1..IMAGE as usize {
        let fill = (lba % 251) as u8 + 1;
        bytes[lba * SECTOR..(lba + 1) * SECTOR].fill(fill);
    }
    bytes[..SECTOR].copy_from_slice(mbr);
    RamDisk::new(bytes, SECTOR)
}

fn name(base: &str, ext: &str) -> [u8; 11] {
    let mut n = [b' '; 11];
    n[..base.len()].copy_from_slice(base.as_bytes());
    n[8..8 + ext.len()].copy_from_slice(ext.as_bytes());
    n
}

fn planned_mbr() -> ([u8; SECTOR], Region) {
    let mut mbr = synthyrion_mbr(IMAGE);
    let r = plan_data_partition(&mut mbr, DISK, ALIGN, 64).expect("a 16 MiB disk has room after a 4 MiB image");
    (mbr, r)
}

// ── THE PLANNER ─────────────────────────────────────────────────────────────────────────────────────

#[test]
fn the_planned_entry_sits_after_the_image_in_slot_1_and_parses_back_exactly() {
    let (mbr, r) = planned_mbr();
    assert_eq!(r, Region { start: IMAGE, count: DISK - IMAGE }, "image ends at 8192, already 2048-aligned");
    assert_eq!(find_data_region(&mbr, DISK), Ok(r));
    let es = entries(&mbr).unwrap();
    assert_eq!(es[1].ptype, SYNTHYRION_DATA_TYPE);
    assert_eq!(es[1].status, 0x00, "the data entry must not be a second bootable entry");
    assert_eq!((es[0].status, es[0].ptype, es[0].start), (0x80, 0x0C, 1), "the image entry is untouched");
    // Every byte outside slot 1's 16 bytes is exactly what build_image.py wrote.
    let orig = synthyrion_mbr(IMAGE);
    for (i, (a, b)) in mbr.iter().zip(orig.iter()).enumerate() {
        if !(462..478).contains(&i) {
            assert_eq!(a, b, "sector 0 byte {i} changed outside the planned entry");
        }
    }
}

#[test]
fn an_unaligned_image_end_is_rounded_up_never_down() {
    let mut mbr = synthyrion_mbr(5000); // image occupies [1, 5000)
    let r = plan_data_partition(&mut mbr, DISK, ALIGN, 64).unwrap();
    assert_eq!(r.start, 6144, "5000 rounds UP to the next 2048 boundary");
    assert!(r.start >= 5000);
}

#[test]
fn the_planner_starts_after_every_entry_not_just_the_image() {
    let mut mbr = synthyrion_mbr(IMAGE);
    set_entry(&mut mbr, 2, 0x00, 0x83, 10000, 2000); // something else ends at 12000
    let r = plan_data_partition(&mut mbr, DISK, ALIGN, 64).unwrap();
    assert_eq!(r.start, 12288, "after 12000, aligned");
    assert_eq!(entries(&mbr).unwrap()[1].ptype, SYNTHYRION_DATA_TYPE, "first FREE slot");
}

/// One planner refusal: what it is, the sector 0 it starts from, `disk_sectors`, `align`, `min_count`, and
/// the error it must produce.
type PlanRefusal = (&'static str, [u8; SECTOR], u64, u64, u64, PartError);

#[test]
fn every_planner_refusal_is_named_and_leaves_sector_0_byte_identical() {
    let cases: Vec<PlanRefusal> = vec![
        ("no signature", { let mut s = synthyrion_mbr(IMAGE); s[510] = 0; s }, DISK, ALIGN, 64, PartError::NoSignature),
        ("bad status byte", { let mut s = synthyrion_mbr(IMAGE); s[446 + 32] = 0x7F; s }, DISK, ALIGN, 64, PartError::BadStatus),
        ("no image entry", { let mut s = synthyrion_mbr(IMAGE); s[446 + 4] = 0; s }, DISK, ALIGN, 64, PartError::ImageEntryMissing),
        ("zero-length image entry", { let mut s = synthyrion_mbr(IMAGE); s[446 + 12..446 + 16].fill(0); s }, DISK, ALIGN, 64, PartError::ImageEntryMissing),
        ("already has data", planned_mbr().0, DISK, ALIGN, 64, PartError::AlreadyHasData),
        ("disk is only the image", synthyrion_mbr(IMAGE), IMAGE, ALIGN, 64, PartError::TooSmall),
        ("room, but under the minimum", synthyrion_mbr(IMAGE), IMAGE + 63, 1, 64, PartError::TooSmall),
        ("alignment pushes past the disk", synthyrion_mbr(IMAGE + 1), IMAGE + 1000, ALIGN, 1, PartError::TooSmall),
        ("zero alignment", synthyrion_mbr(IMAGE), DISK, 0, 64, PartError::BadAlign),
        ("non-power-of-two alignment", synthyrion_mbr(IMAGE), DISK, 3000, 64, PartError::BadAlign),
        (
            "no free slot",
            {
                let mut s = synthyrion_mbr(IMAGE);
                set_entry(&mut s, 1, 0, 0x83, 9000, 10);
                set_entry(&mut s, 2, 0, 0x83, 9100, 10);
                set_entry(&mut s, 3, 0, 0x83, 9200, 10);
                s
            },
            DISK,
            ALIGN,
            64,
            PartError::NoFreeSlot,
        ),
    ];
    for (what, mut mbr, disk, align, min, want) in cases {
        let before = mbr;
        assert_eq!(plan_data_partition(&mut mbr, disk, align, min), Err(want), "{what}");
        assert_eq!(mbr, before, "{what}: a refused plan wrote to sector 0");
    }
    // A short sector is refused before anything is read.
    assert_eq!(plan_data_partition(&mut [0u8; 511], DISK, ALIGN, 64), Err(PartError::ShortSector));
}

#[test]
fn the_region_is_clamped_to_the_32_bit_mbr_limit_on_a_huge_disk() {
    let mut mbr = synthyrion_mbr(IMAGE);
    let huge = 1u64 << 40; // far past 2 TiB
    let r = plan_data_partition(&mut mbr, huge, ALIGN, 64).unwrap();
    assert_eq!(r.end(), Some(u64::from(u32::MAX)), "MBR fields are 32-bit; the rest is not offered");
    assert_eq!(find_data_region(&mbr, huge), Ok(r));
}

// ── THE PARSER ──────────────────────────────────────────────────────────────────────────────────────

#[test]
fn every_parser_refusal_is_named() {
    let with_data = |status: u8, start: u32, count: u32| {
        let mut s = synthyrion_mbr(IMAGE);
        set_entry(&mut s, 1, status, SYNTHYRION_DATA_TYPE, start, count);
        s
    };
    let img = IMAGE as u32;
    let disk = DISK as u32;
    let cases: Vec<(&str, [u8; SECTOR], PartError)> = vec![
        ("no data entry", synthyrion_mbr(IMAGE), PartError::NoDataEntry),
        ("GPT protective MBR", { let mut s = [0u8; SECTOR]; s[510] = 0x55; s[511] = 0xAA; set_entry(&mut s, 0, 0, 0xEE, 1, u32::MAX); s }, PartError::NoDataEntry),
        ("no signature", { let mut s = with_data(0, img, 100); s[511] = 0; s }, PartError::NoSignature),
        ("duplicate data entries", { let mut s = with_data(0, img, 100); set_entry(&mut s, 2, 0, SYNTHYRION_DATA_TYPE, img + 200, 100); s }, PartError::DuplicateDataEntry),
        ("active data entry", with_data(0x80, img, 100), PartError::ActiveDataEntry),
        ("empty data entry", with_data(0, img, 0), PartError::EmptyDataEntry),
        ("data at LBA 0", { let mut s = [0u8; SECTOR]; s[510] = 0x55; s[511] = 0xAA; set_entry(&mut s, 1, 0, SYNTHYRION_DATA_TYPE, 0, 100); s }, PartError::StartsAtZero),
        ("one sector past the disk", with_data(0, img, disk - img + 1), PartError::BeyondDisk),
        ("starts inside the image", with_data(0, img - 1, 100), PartError::Overlap),
        ("covers the whole image", with_data(0, 1, 100), PartError::Overlap),
        ("bad status in another slot", { let mut s = with_data(0, img, 100); s[446 + 48] = 0x01; s }, PartError::BadStatus),
    ];
    for (what, s, want) in cases {
        assert_eq!(find_data_region(&s, DISK), Err(want), "{what}");
    }
    assert_eq!(find_data_region(&[0u8; 100], DISK), Err(PartError::ShortSector));
}

#[test]
fn the_exact_boundaries_are_accepted() {
    // Starting exactly where the image ends and ending exactly at the last disk sector are both legal.
    let mut s = synthyrion_mbr(IMAGE);
    set_entry(&mut s, 3, 0, SYNTHYRION_DATA_TYPE, IMAGE as u32, (DISK - IMAGE) as u32);
    assert_eq!(find_data_region(&s, DISK), Ok(Region { start: IMAGE, count: DISK - IMAGE }));
    // A typed entry of zero length that sits BEFORE the data region touches nothing and is accepted...
    let mut before = s;
    set_entry(&mut before, 2, 0, 0x83, 4, 0);
    assert!(find_data_region(&before, DISK).is_ok());
    // ...but one that POINTS INTO the data region is refused even at zero length: it names a sector the
    // window owns, and another tool growing that entry would hand the same sectors to two owners.
    set_entry(&mut s, 2, 0, 0x83, (IMAGE + 5) as u32, 0);
    assert_eq!(find_data_region(&s, DISK), Err(PartError::Overlap));
}

// ── THE WINDOW ──────────────────────────────────────────────────────────────────────────────────────

#[test]
fn the_window_cannot_address_a_single_sector_outside_its_region() {
    // ⚠ THE REGION MUST NOT REACH THE END OF THE DEVICE. The first version used the planned region, which
    // runs to the last disk sector -- so "one past the window" was also "one past the disk", the RamDisk
    // refused it on its own, and deleting the window's bounds check left this test GREEN (measured: the
    // `window-bounds-removed` probe survived). A window with real device sectors after it is the only
    // fixture in which a missing bound actually writes somewhere.
    let (mbr, planned) = planned_mbr();
    let r = Region { start: planned.start, count: 1024 };
    assert!(r.end().unwrap() + 64 <= DISK, "fixture: at least 64 device sectors must follow the window");
    let mut disk = installed_disk(&mbr);
    let before = disk.image().to_vec();
    {
        let mut view = PartitionView::new(&mut disk, r).unwrap();
        assert_eq!(view.sector_count(), r.count);
        let mark = [0xA5u8; SECTOR];
        for lba in 0..r.count {
            assert!(view.write_sector(lba, &mark), "in-window lba {lba} must be writable");
        }
        for lba in [r.count, r.count + 1, u64::MAX - r.start, u64::MAX] {
            assert!(!view.write_sector(lba, &[0xEE; SECTOR]), "out-of-window write at lba {lba} was accepted");
            let mut buf = [0u8; SECTOR];
            assert!(!view.read_sector(lba, &mut buf), "out-of-window read at lba {lba} was accepted");
        }
        assert!(view.flush());
    }
    let after = disk.image();
    let (s, e) = (r.start as usize * SECTOR, r.end().unwrap() as usize * SECTOR);
    assert_eq!(&after[..s], &before[..s], "a sector BEFORE the window changed -- the OS image");
    assert_eq!(&after[e..], &before[e..], "a sector AFTER the window changed");
    assert!(after[s..e].iter().all(|&b| b == 0xA5), "every in-window sector took the write");
}

#[test]
fn the_window_is_refused_when_it_does_not_fit_the_device() {
    let (mbr, _) = planned_mbr();
    let mut disk = installed_disk(&mbr);
    let refuse = |d: &mut RamDisk, r: Region| PartitionView::new(d, r).err();
    assert_eq!(refuse(&mut disk, Region { start: IMAGE, count: DISK - IMAGE + 1 }), Some(PartError::BeyondDisk));
    assert_eq!(refuse(&mut disk, Region { start: u64::MAX - 1, count: 10 }), Some(PartError::BeyondDisk), "end overflows u64");
    assert_eq!(refuse(&mut disk, Region { start: 0, count: 10 }), Some(PartError::StartsAtZero));
    assert_eq!(refuse(&mut disk, Region { start: IMAGE, count: 0 }), Some(PartError::EmptyDataEntry));
    let mut fourkn = RamDisk::new(vec![0u8; 4096 * 16], 4096);
    assert_eq!(refuse(&mut fourkn, Region { start: 1, count: 2 }), Some(PartError::DeviceSectorSize));
}

// ── WHAT MAY BE FORMATTED ───────────────────────────────────────────────────────────────────────────

#[test]
fn only_an_all_zero_partition_is_blank_and_an_synthyrion_mbr_is_foreign() {
    assert_eq!(classify_volume(&[0u8; SECTOR]), VolumeState::Blank);
    assert_eq!(classify_volume(&fat32_blank_image(2, 64)[..SECTOR]), VolumeState::Volume);
    // The exact shape T29 once parsed as a BPB and would have formatted over.
    assert_eq!(classify_volume(&synthyrion_mbr(IMAGE)), VolumeState::Foreign);
    let mut odd_sectors = fat32_blank_image(2, 64)[..SECTOR].to_vec();
    odd_sectors[0x0B..0x0D].copy_from_slice(&16u16.to_le_bytes());
    assert_eq!(classify_volume(&odd_sectors), VolumeState::Foreign, "a FAT32 label with 16-byte sectors");
    let mut no_label = fat32_blank_image(2, 64)[..SECTOR].to_vec();
    no_label[0x52..0x5A].copy_from_slice(b"FAT16   ");
    assert_eq!(classify_volume(&no_label), VolumeState::Foreign);
    let mut one_bit = [0u8; SECTOR];
    one_bit[300] = 1;
    assert_eq!(classify_volume(&one_bit), VolumeState::Foreign, "one non-zero byte is not blank");
    assert_eq!(classify_volume(&[0u8; 100]), VolumeState::Foreign, "a short read is not blank");
}

// ── END TO END ──────────────────────────────────────────────────────────────────────────────────────

/// Open the data partition of `disk` the way a booting kernel must: from sector 0 alone.
fn boot_view(disk: &mut RamDisk) -> PartitionView<'_> {
    let mut s0 = [0u8; SECTOR];
    assert!(disk.read_sector(0, &mut s0));
    let r = find_data_region(&s0, disk.sector_count()).expect("the installed table declares a data partition");
    PartitionView::new(disk, r).expect("the region fits the disk")
}

#[test]
fn h3_format_create_reboot_replace_reboot_inside_the_window_and_the_image_never_changes() {
    let (mbr, r) = planned_mbr();
    let mut disk = installed_disk(&mbr);
    let image_before = disk.image()[..r.start as usize * SECTOR].to_vec();
    let file = name("BOOTLOG", "BIN");

    // Boot 1: blank partition -> format a small volume at its start, create the record.
    {
        let mut view = boot_view(&mut disk);
        let mut first = [0u8; SECTOR];
        assert!(view.read_sector(0, &mut first));
        assert_eq!(classify_volume(&first), VolumeState::Blank);
        let vol = fat32_blank_image(2, 64);
        for (i, chunk) in vol.chunks(SECTOR).enumerate() {
            assert!(view.write_sector(i as u64, chunk));
        }
        assert!(view.flush());
        assert!(view.read_sector(0, &mut first));
        assert_eq!(classify_volume(&first), VolumeState::Volume);
        write_file(&mut view, &file, b"count=1").expect("create inside the window");
    }

    // Power off. Boot 2 rebuilds the disk from its bytes alone and re-derives the window from sector 0.
    let mut disk = RamDisk::new(disk.image().to_vec(), SECTOR);
    {
        let mut view = boot_view(&mut disk);
        assert_eq!(read_file(&view, &file).as_deref(), Ok(&b"count=1"[..]));
        let rep = replace_file(&mut view, &file, b"count=2, longer than the first so the chain changes").expect("replace inside the window");
        assert_eq!(rep.leaked, 0);
    }

    // Boot 3.
    let mut disk = RamDisk::new(disk.image().to_vec(), SECTOR);
    {
        let view = boot_view(&mut disk);
        assert_eq!(read_file(&view, &file).as_deref(), Ok(&b"count=2, longer than the first so the chain changes"[..]));
    }

    // Sector 0 is the planned MBR and sectors 1..image-end are byte-identical to the image as installed.
    assert_eq!(&disk.image()[..r.start as usize * SECTOR], &image_before[..], "the OS image changed");
}

#[test]
fn a_volume_on_the_raw_disk_is_not_the_volume_in_the_window() {
    // The filesystem inside the window must be invisible to a reader handed the whole disk: sector 0 of the
    // disk is the MBR, and reading it as FAT32 must fail rather than find the window's file.
    let (mbr, _) = planned_mbr();
    let mut disk = installed_disk(&mbr);
    {
        let mut view = boot_view(&mut disk);
        for (i, chunk) in fat32_blank_image(2, 64).chunks(SECTOR).enumerate() {
            assert!(view.write_sector(i as u64, chunk));
        }
        write_file(&mut view, &name("BOOTLOG", "BIN"), b"x").unwrap();
    }
    assert!(read_file(&disk, &name("BOOTLOG", "BIN")).is_err(), "the whole disk read as the window's volume");
    assert_eq!(classify_volume(&disk.image()[..SECTOR]), VolumeState::Foreign);
}

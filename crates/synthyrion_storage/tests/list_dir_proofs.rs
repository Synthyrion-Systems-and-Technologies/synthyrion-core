// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-09-08, lane RC.
#![forbid(unsafe_code)]

//! **`synthyrion_storage::list_dir`** — "what is installed on this volume?", which this crate could not
//! answer until 2026-09-08.
//!
//! Every test drives `list_dir` against a volume built by this crate's OWN formatter and writer, so
//! what is asserted is that the enumerator and the writer agree about a disk — not that a parser agrees
//! with a fixture somebody typed.
//!
//! The one thing these deliberately do NOT do is compare `list_dir`'s output against `read_file`'s
//! opinion of the same names and stop there: two readers agreeing proves they share a bug just as
//! easily as it proves they are right. So the sizes and the CONTENT are checked too, and the negative
//! cases (a blank volume, a volume with no boot sector at all, a cyclic chain) are checked against the
//! errors a caller has to act on differently.

use synthyrion_storage::{fat32_blank_image, list_dir, read_file, write_file, BlockDevice, FatError, RamDisk};

fn name(base: &str, ext: &str) -> [u8; 11] {
    let mut n = [b' '; 11];
    n[..base.len()].copy_from_slice(base.as_bytes());
    n[8..8 + ext.len()].copy_from_slice(ext.as_bytes());
    n
}

fn blank(clusters: u32) -> RamDisk {
    RamDisk::new(fat32_blank_image(2, clusters), 512)
}

fn names_of(d: &dyn BlockDevice) -> Vec<[u8; 11]> {
    list_dir(d).expect("list_dir").iter().map(|e| e.name).collect()
}

// ── THE POSITIVE CONTROL ──────────────────────────────────────────────────────────────────────────

#[test]
fn every_file_written_to_a_volume_is_listed_with_its_real_size() {
    let mut disk = blank(64);
    let payloads: [(&str, &str, &[u8]); 3] = [
        ("HELLO", "APP", &[0xB8, 0x2A, 0, 0, 0, 0xCD, 0x80]),
        ("HELLO", "SIG", [0x5Au8; 4627][..].as_ref()),
        ("README", "TXT", b"SYNT lists its own volume."),
    ];
    for (b, e, bytes) in payloads.iter() {
        write_file(&mut disk, &name(b, e), bytes).expect("write");
    }

    let listed = list_dir(&disk).expect("list_dir");
    assert_eq!(listed.len(), 3, "expected 3 entries, got {:?}", names_of(&disk));
    for (b, e, bytes) in payloads.iter() {
        let want = name(b, e);
        let found = listed
            .iter()
            .find(|d| d.name == want)
            .unwrap_or_else(|| panic!("{b}.{e} was written but is not listed"));
        // The SIZE is the assertion that makes this more than a name check: a directory walk that
        // returned the right names with a wrong size field would pass a names-only test and would send
        // an operator's `apps` listing to the wrong number.
        assert_eq!(found.size as usize, bytes.len(), "{b}.{e} listed at the wrong size");
        // And the bytes really are retrievable under that name.
        assert_eq!(&read_file(&disk, &want).expect("read back")[..], *bytes);
    }
}

// ── THE NEGATIVE THAT MATTERS MOST: a blank volume lists NOTHING, and is not an error ─────────────

#[test]
fn a_freshly_formatted_volume_lists_nothing_and_does_not_error() {
    let disk = blank(16);
    let listed = list_dir(&disk).expect("a blank volume is empty, not broken");
    assert!(listed.is_empty(), "a blank volume listed {listed:?}");
}

/// A device with no FAT32 boot sector at all is `BadBpb` — told apart from "the volume is empty",
/// because the operator responses are opposite (format it, versus there is nothing installed).
#[test]
fn a_device_with_no_volume_is_bad_bpb_and_not_an_empty_listing() {
    let disk = RamDisk::new(vec![0u8; 512 * 64], 512);
    assert_eq!(list_dir(&disk).unwrap_err(), FatError::BadBpb);
}

// ── WHAT MUST NOT BE LISTED ───────────────────────────────────────────────────────────────────────

/// A deleted entry (`0xE5`) must not appear. Built by hand on top of a real volume: write two files,
/// then stamp the first record's leading byte to the deletion marker, exactly as a delete would.
#[test]
fn a_deleted_entry_is_not_listed_but_its_neighbour_still_is() {
    let mut disk = blank(64);
    write_file(&mut disk, &name("GONE", "APP"), b"deleted later").expect("write");
    write_file(&mut disk, &name("STAYS", "APP"), b"still here").expect("write");
    assert_eq!(list_dir(&disk).expect("before").len(), 2);

    // Find the 32-byte record whose first 11 bytes are GONE.APP and mark it deleted in place.
    let mut img = disk.image().to_vec();
    let target = name("GONE", "APP");
    let pos = img
        .chunks_exact(32)
        .position(|r| r[..11] == target)
        .expect("the entry we just wrote must be findable in the image");
    img[pos * 32] = 0xE5;
    let disk = RamDisk::new(img, 512);

    let listed = list_dir(&disk).expect("after");
    assert_eq!(listed.len(), 1, "the deleted entry is still listed: {:?}", names_of(&disk));
    assert_eq!(listed[0].name, name("STAYS", "APP"));
    // And the reader agrees it is gone, which is the behaviour the listing is claiming.
    assert_eq!(read_file(&disk, &target).unwrap_err(), FatError::NotFound);
}

/// A long-file-name fragment (`attr == 0x0F`) is not a name and must not be listed as one. Its raw
/// bytes are UTF-16 name characters, so listing it produces a garbage 8.3 entry an operator would read
/// as a real file.
#[test]
fn a_long_name_fragment_is_not_listed_as_a_file() {
    let mut disk = blank(64);
    write_file(&mut disk, &name("REAL", "APP"), b"x").expect("write");
    let mut img = disk.image().to_vec();
    let real = name("REAL", "APP");
    let pos = img.chunks_exact(32).position(|r| r[..11] == real).expect("findable");
    // Overwrite the record AFTER the real one (a never-used slot) with an LFN fragment, then a 0x00
    // terminator is no longer immediately after it — so the walk must skip the fragment on its merits.
    let lfn = (pos + 1) * 32;
    img[lfn..lfn + 32].copy_from_slice(&[0x41u8; 32]);
    img[lfn + 0x0B] = 0x0F; // ATTR_LONG_NAME
    let disk = RamDisk::new(img, 512);

    let listed = list_dir(&disk).expect("list");
    assert_eq!(listed.len(), 1, "the LFN fragment was listed: {:?}", names_of(&disk));
    assert_eq!(listed[0].name, real);
}

/// The volume label (`attr & 0x08`) is not a file. An operator asking what is installed is not asking
/// what the disk is called.
#[test]
fn the_volume_label_is_not_listed_as_a_file() {
    let mut disk = blank(64);
    write_file(&mut disk, &name("REAL", "APP"), b"x").expect("write");
    let mut img = disk.image().to_vec();
    let real = name("REAL", "APP");
    let pos = img.chunks_exact(32).position(|r| r[..11] == real).expect("findable");
    let lbl = (pos + 1) * 32;
    img[lbl..lbl + 11].copy_from_slice(b"SYNTVOL    ");
    img[lbl + 0x0B] = 0x08; // ATTR_VOLUME_ID
    let disk = RamDisk::new(img, 512);

    let listed = list_dir(&disk).expect("list");
    assert_eq!(listed.len(), 1, "the volume label was listed: {:?}", names_of(&disk));
    assert_eq!(listed[0].name, real);
}

// ── A MALFORMED VOLUME MUST NOT HANG OR ALLOCATE WITHOUT BOUND ────────────────────────────────────

/// A root directory whose cluster chain points at itself. The walk is bounded by `fat_entry_count`, so
/// this must come back as `BadChain` rather than spinning — the same hazard `read_file` documents for
/// its own chain walk, asserted here for this one instead of assumed to be inherited.
#[test]
fn a_cyclic_root_chain_is_refused_rather_than_walked_forever() {
    let mut disk = blank(64);
    write_file(&mut disk, &name("REAL", "APP"), b"x").expect("write");
    let mut img = disk.image().to_vec();

    // The root directory starts at cluster 2 in every image this crate formats. Point FAT[2] -> 2 in
    // BOTH copies, so the chain from the root leads back to the root forever. The directory's first
    // cluster is still full of live entries and has no 0x00 terminator only if it is full; to be sure
    // the walk REACHES the chain step, fill the rest of that cluster's records with live-looking
    // entries so no never-used slot ends the scan early.
    let bpb_reserved = u16::from_le_bytes([img[14], img[15]]) as usize;
    let sectors_per_fat = u32::from_le_bytes([img[36], img[37], img[38], img[39]]) as usize;
    let spc = img[13] as usize;
    for copy in 0..2usize {
        let fat_start = (bpb_reserved + copy * sectors_per_fat) * 512;
        img[fat_start + 8..fat_start + 12].copy_from_slice(&2u32.to_le_bytes()); // FAT[2] = 2
    }
    let root_lba = bpb_reserved + 2 * sectors_per_fat;
    let root_off = root_lba * 512;
    let root_bytes = spc * 512;
    for rec in 0..(root_bytes / 32) {
        let o = root_off + rec * 32;
        if img[o] == 0x00 {
            img[o..o + 11].copy_from_slice(b"FILLER  BIN");
            img[o + 0x0B] = 0x20; // ATTR_ARCHIVE
        }
    }
    let disk = RamDisk::new(img, 512);

    assert_eq!(
        list_dir(&disk).unwrap_err(),
        FatError::BadChain,
        "a self-referential root chain must be refused, not walked"
    );
}

// ── THE LISTING AND THE READER MUST AGREE, AND THE READER IS THE INDEPENDENT WITNESS ─────────────

/// Everything `list_dir` reports is retrievable by name, and nothing it omits is. The second half is
/// the one that matters: a listing that omitted a real file would pass every test above.
#[test]
fn a_name_is_listed_if_and_only_if_read_file_can_fetch_it() {
    let mut disk = blank(64);
    let present = [name("ONE", "APP"), name("TWO", "APP"), name("THREE", "DAT")];
    for n in present.iter() {
        write_file(&mut disk, n, b"payload").expect("write");
    }
    let listed = names_of(&disk);
    for n in present.iter() {
        assert!(listed.contains(n), "{n:?} was written but not listed");
        assert!(read_file(&disk, n).is_ok());
    }
    for absent in [name("NOPE", "APP"), name("ONE", "SIG")] {
        assert!(!listed.contains(&absent), "{absent:?} is listed but was never written");
        assert_eq!(read_file(&disk, &absent).unwrap_err(), FatError::NotFound);
    }
    assert_eq!(listed.len(), present.len());
}

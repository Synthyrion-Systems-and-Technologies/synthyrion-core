// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **The §16.11 sweep survivor in this crate, killed** — `src/lib.rs:282`,
//! `if de.is_free() || de.is_lfn() { continue; }` inside the root-directory walk.
//!
//! # What the site actually does, versus its label
//!
//! Labelled `disjunction-strengthened`; the census confirms exactly ONE operator the driver can
//! reach on the line. It is the filter that decides which 32-byte directory records are *names* at
//! all. Strengthened to `&&`, a record is skipped only when it is BOTH a deleted slot AND a
//! long-filename fragment — which no real record ever is — so **every** deleted entry and **every**
//! LFN fragment is offered to the name comparison two lines below.
//!
//! # A DUPLICATION, reported not fixed
//!
//! `synthyrion_fs_fat/src/lib.rs:234` is the SAME SOURCE LINE in a second crate, and is a second §16.11
//! survivor. That crate is under another agent's live claim and is untouched here. One defect,
//! two directories: named for whoever owns the FAT consolidation.
//!
//! # The counted fixture gap
//!
//! Across the crate's 38 tests — including the 1,000-volume differential sweep in
//! `tests/fat_proofs.rs` — **every root directory contains exactly one real entry followed by the
//! `0x00` end marker.** The sweep varies the FAT WIRING (which cluster links where), never the
//! DIRECTORY CONTENTS. So no fixture has ever contained an LFN fragment or a deleted slot, and the
//! filter that exists to remove them has never had one to remove.
//!
//! # Why an unfiltered LFN fragment is an impersonation, not an untidiness
//!
//! A long-filename fragment carries `attr == 0x0F` and its first 11 bytes are **UTF-16 name data**,
//! not a short name — the field is only a "name" because the struct says so. A file whose long name
//! happens to encode the right bytes there is then compared, byte for byte, against the short name a
//! caller asked for, and can MATCH. The walk returns the fragment as if it were a directory entry,
//! and reads `first_cluster` out of two fields that in an LFN hold a checksum and a reserved zero.
//! **A file the caller never asked for answers to the name of one that exists** — and, because the
//! decoy sorts first, it answers INSTEAD of it.

use synthyrion_fs_fat::ATTR_ARCHIVE;
use synthyrion_storage::{fat32_demo_image, read_file, BlockDevice, RamDisk};

const BPS: usize = 512;
const ROOT: usize = BPS * 2;
const NAME: &[u8; 11] = b"HELLO   TXT";
const CONTENT: &[u8] = b"the real file";

/// The genuine volume, plus a decoy record placed FIRST in the root directory.
///
/// `attr` selects which kind of decoy: `0x0F` is a long-filename fragment, `0xE5` in byte 0 (passed
/// via `first_byte`) makes it a deleted slot. Both carry the SAME 11 name bytes as the real file, so
/// the only thing standing between the decoy and a match is the filter under test.
fn volume_with_decoy(attr: u8, first_byte: Option<u8>) -> RamDisk {
    let mut img = fat32_demo_image(NAME, CONTENT);
    // The real entry, as the builder wrote it at root offset 0.
    let real: [u8; 32] = img[ROOT..ROOT + 32].try_into().expect("a 32-byte directory record");

    // Decoy at slot 0: same name bytes, chosen attribute, and a first_cluster of 0 — so a walk that
    // accepts it returns an EMPTY file rather than the real one, which is unmistakable.
    let mut decoy = [0u8; 32];
    decoy[0..11].copy_from_slice(NAME);
    if let Some(b) = first_byte {
        decoy[0] = b;
    }
    decoy[0x0B] = attr;

    img[ROOT..ROOT + 32].copy_from_slice(&decoy);
    img[ROOT + 32..ROOT + 64].copy_from_slice(&real);
    img[ROOT + 64] = 0x00; // end of directory
    RamDisk::new(img, BPS)
}

/// **The kill.** A long-filename fragment must never be read as a short name.
///
/// Under `||` -> `&&` the fragment is not skipped, its 11 bytes equal the requested name, and the
/// walk returns it. Its `first_cluster` is 0, so `read_file` takes the zero-length branch and hands
/// back an EMPTY vector — the real file's bytes silently replaced by nothing.
#[test]
fn a_long_filename_fragment_cannot_impersonate_the_short_name_it_encodes() {
    let dev = volume_with_decoy(0x0F, None);
    let got = read_file(&dev, NAME).expect("the real HELLO.TXT is still in the directory");
    assert_eq!(
        got, CONTENT,
        "an LFN fragment carrying the same 11 bytes was returned instead of the real file"
    );
}

/// **The kill, second shape.** A DELETED slot must never be read as a live name.
///
/// A deleted record keeps every byte of the original entry except the first, which becomes `0xE5`.
/// This decoy is therefore given a first byte of `0xE5` and the remaining ten bytes of the real
/// name — the exact on-disk residue of `HELLO.TXT` having once been erased — and it is asked for by
/// that residue. Under `&&` it is not skipped and answers the lookup.
#[test]
fn a_deleted_slot_cannot_answer_for_the_name_it_used_to_hold() {
    let dev = volume_with_decoy(ATTR_ARCHIVE, Some(0xE5));
    // Ask for the deleted residue itself: a caller must not be able to reach an erased file at all.
    let mut erased = *NAME;
    erased[0] = 0xE5;
    assert!(
        read_file(&dev, &erased).is_err(),
        "a deleted directory slot was resurrected by asking for its residual name"
    );
    // ...and the live file beside it is untouched.
    let got = read_file(&dev, NAME).expect("the real file is unaffected by the deleted slot");
    assert_eq!(got, CONTENT);
}

/// **Aliveness.** The plain volume — no decoy at all — must still read, or every assertion above is
/// satisfied by a `read_file` that never finds anything.
#[test]
fn the_undecorated_volume_still_reads_its_one_file() {
    let dev = RamDisk::new(fat32_demo_image(NAME, CONTENT), BPS);
    assert_eq!(read_file(&dev, NAME).expect("a valid volume reads"), CONTENT);
    assert!(dev.sector_count() >= 4, "the demo volume has a boot sector, a FAT, a root and data");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **THE SECOND READER PAYS THE SAME PRICE, SO IT NEEDS THE SAME PROOF.**
//!
//! `synthyrion_fs_fat::read_file` and `synthyrion_storage::read_file` are a deliberate pair — "two readers, one
//! truth" — and a differential proof already pins that they AGREE on what a given image means. What
//! that proof cannot see is what an answer COSTS: both readers returned the correct refusal for a
//! cyclic cluster chain while allocating up to 1,289x the size of the image, and a differential test
//! comparing two return values is blind to a resource cost the two share.
//!
//! That is the sharp edge here. When both halves of a differential pair have the same defect, the
//! differential agrees perfectly and reports nothing — the same shape as a hash weakened at equal
//! width on both sides of a comparison. Agreement between two implementations is only evidence when
//! the thing being compared is not the thing that is wrong.
//!
//! So the cost is measured against THIS reader directly, on its own `BlockDevice` path, rather than
//! inferred from the sibling. Sibling measurements, before the output bound (its own file records
//! them): 33,280 B image -> 12,582,912 B peak; 156,160 B image -> 201,326,592 B peak; correct
//! refusal every time.

use synthyrion_storage::{FatError, RamDisk};

// Per-thread counters, for the reason the sibling file records at length: `#[test]` functions run
// concurrently, and a process-global high-water mark measures whatever the other thread happened to
// be allocating.
//
// **MIGRATED TO THE ONE DECLARED SHIM, Q13, 2026-08-17.** The 50 lines that used to sit here — a
// hand-rolled `unsafe impl GlobalAlloc` and its thread-local counters — were five `unsafe` sites in
// a crate that is not on `UNSAFE_ALLOWED`, and this file was one of three carrying a copy. The shim
// now lives once, in `synthyrion_testalloc`, which IS declared, and this line installs it without holding
// any `unsafe` here. Per-thread isolation is unchanged and is now PROVEN against this exact shim in
// `synthyrion_testalloc/tests/shim_installed.rs`, where a neighbour thread allocating on the real heap is
// held not to disturb 200 assertions on the measuring thread — a stronger experiment than any of the
// three copies ever ran on itself.
//
// This crate matters most for that property: THREE tests run concurrently in this binary, and the
// third one measures both readers in sequence.
//
// The peaks are UNCHANGED by the migration: 9,472 bytes at all three fixture sizes, before and
// after, measured on 2026-08-17.
#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const BPS: usize = 512;
const SPC: usize = 8;
const CLUSTER_BYTES: usize = BPS * SPC;
const RESERVED: usize = 1;
const DECLARED_SIZE: u32 = 64;
const NAME: &[u8; 11] = b"CYCLE   BIN";
/// FAT sizes spanning 16x in cycle bound while the image spans only ~4.7x.
const FAT_SECTORS: [usize; 3] = [16, 64, 256];

/// The same FAT32 image the sibling proof builds, so the two readers are measured on identical bytes.
fn image(fat_sectors: usize, cyclic: bool) -> Vec<u8> {
    image_declaring(fat_sectors, cyclic, DECLARED_SIZE)
}

/// The same image with the directory entry's SIZE FIELD under the caller's control.
///
/// `entry.size` is four bytes read off the volume. It is UNTRUSTED INPUT, and every fixture above
/// sets it to 64 — smaller than any of these images — which is why `read_file`'s output bound
/// `(entry.size as u64).min(volume_bytes)` never selects `volume_bytes` and could not be falsified.
fn image_declaring(fat_sectors: usize, cyclic: bool, declared: u32) -> Vec<u8> {
    let first_data_sector = RESERVED + fat_sectors;
    let sectors = first_data_sector + SPC * 6;
    let mut img = vec![0u8; sectors * BPS];

    img[0x0B..0x0D].copy_from_slice(&(BPS as u16).to_le_bytes());
    img[0x0D] = SPC as u8;
    img[0x0E..0x10].copy_from_slice(&(RESERVED as u16).to_le_bytes());
    img[0x10] = 1;
    img[0x20..0x24].copy_from_slice(&(sectors as u32).to_le_bytes());
    img[0x24..0x28].copy_from_slice(&(fat_sectors as u32).to_le_bytes());
    img[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes());

    let fat_off = RESERVED * BPS;
    let put = |img: &mut Vec<u8>, cluster: usize, value: u32| {
        let o = fat_off + cluster * 4;
        img[o..o + 4].copy_from_slice(&value.to_le_bytes());
    };
    put(&mut img, 2, 0x0FFF_FFFF); // root: one cluster, ends
    if cyclic {
        put(&mut img, 3, 4);
        put(&mut img, 4, 3); // THE CYCLE
    } else {
        put(&mut img, 3, 0x0FFF_FFFF);
    }

    let root_off = first_data_sector * BPS;
    img[root_off..root_off + 11].copy_from_slice(NAME);
    img[root_off + 11] = 0x20;
    img[root_off + 20..root_off + 22].copy_from_slice(&0u16.to_le_bytes());
    img[root_off + 26..root_off + 28].copy_from_slice(&3u16.to_le_bytes());
    img[root_off + 28..root_off + 32].copy_from_slice(&declared.to_le_bytes());

    let data_off = (first_data_sector + SPC) * BPS;
    for (i, b) in img[data_off..data_off + DECLARED_SIZE as usize].iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(7).wrapping_add(1);
    }
    img
}

/// Build the device OUTSIDE the measured scope, so the image's own bytes are not counted as a cost of
/// reading it.
///
/// `synthyrion_testalloc::measure` rebases its high-water mark on the live figure at scope entry, so the
/// number returned is the peak ABOVE what the fixture already held — which is what the hand-rolled
/// `LIVE.set(0); PEAK.set(0)` pair it replaces computed, and why the measured peaks did not move.
fn measure(fat_sectors: usize, cyclic: bool) -> (usize, usize, Result<Vec<u8>, FatError>) {
    let img = image(fat_sectors, cyclic);
    let len = img.len();
    let dev = RamDisk::new(img, BPS);
    let (got, counts) = synthyrion_testalloc::measure(|| synthyrion_storage::read_file(&dev, NAME));
    (len, counts.peak_live_bytes as usize, got)
}

#[test]
fn refusing_a_cyclic_chain_costs_the_same_no_matter_how_large_the_attacker_makes_the_fat() {
    let mut peaks = Vec::new();
    let mut images = Vec::new();
    for fs in FAT_SECTORS {
        let (len, peak, got) = measure(fs, true);
        // CLAIM ONE — IT REFUSES, and with the error that names what is actually wrong. Without this
        // the cost measurement below could be measuring a successful read.
        assert_eq!(
            got,
            Err(FatError::BadChain),
            "a cyclic cluster chain is a malformed chain, not a device fault (fat_sectors {fs})"
        );
        peaks.push(peak);
        images.push(len);
    }

    assert!(images[2] > images[0] * 4, "the images span only ~4.7x: {images:?}");

    // CLAIM TWO — IT IS SAFE, and it is a SEPARATE claim. Equality rather than a ceiling: a
    // threshold would pass at the small fixture and fail at the large one, describing the fixture
    // instead of the code.
    assert_eq!(
        peaks[0], peaks[1],
        "the cost of refusing must not grow with the FAT: peaks {peaks:?} for images {images:?}"
    );
    assert_eq!(
        peaks[1], peaks[2],
        "the cost of refusing must not grow with the FAT: peaks {peaks:?} for images {images:?}"
    );
    // ...and the constant is the working set the walk genuinely needs. This reader allocates a fresh
    // buffer per cluster read, so its floor is a cluster or two, not zero.
    assert!(
        peaks[0] <= 4 * CLUSTER_BYTES,
        "refusing must cost a small multiple of one cluster, not the whole chain: {} bytes",
        peaks[0]
    );
}

#[test]
fn the_output_bound_does_not_cost_a_well_formed_read_a_single_byte() {
    // A bound that made refusals cheap by breaking legitimate reads would satisfy the test above
    // perfectly, so every fixture size is also read for real and checked byte for byte.
    let want: Vec<u8> = (0..DECLARED_SIZE as usize)
        .map(|i| (i as u8).wrapping_mul(7).wrapping_add(1))
        .collect();

    for fs in FAT_SECTORS {
        let (_, peak, got) = measure(fs, false);
        let got = got.unwrap_or_else(|e| panic!("a well-formed image must READ (fat_sectors {fs}): {e:?}"));
        assert_eq!(got.len(), DECLARED_SIZE as usize, "the declared size is honoured (fat_sectors {fs})");
        assert_eq!(got, want, "the bytes are the file's own, unchanged (fat_sectors {fs})");
        assert!(peak <= 4 * CLUSTER_BYTES, "a legitimate read stays near one cluster: {peak} bytes");
    }
}

#[test]
fn both_readers_refuse_the_same_image_and_neither_pays_for_it() {
    // THE PAIRING, stated where it can fail. The differential proof elsewhere compares the two
    // readers' ANSWERS; this compares the fact that both bound their cost. Run on the identical
    // bytes, largest fixture, where the old behaviour was worst.
    let img = image(FAT_SECTORS[2], true);
    let bytes = img.clone();

    // Two scopes, each measured on its own. Nesting would compose correctly — `synthyrion_testalloc`'s
    // scopes snapshot and subtract rather than zeroing — but two flat scopes say what is meant.
    let (fat_answer, fat_counts) = synthyrion_testalloc::measure(|| synthyrion_fs_fat::read_file(&bytes, NAME));
    let fat_peak = fat_counts.peak_live_bytes as usize;

    let dev = RamDisk::new(img, BPS);
    let (storage_answer, storage_counts) = synthyrion_testalloc::measure(|| synthyrion_storage::read_file(&dev, NAME));
    let storage_peak = storage_counts.peak_live_bytes as usize;

    // Same verdict, each in its own vocabulary — the property the pair exists to hold.
    assert!(fat_answer.is_none(), "synthyrion_fs_fat refuses the cyclic chain");
    assert_eq!(storage_answer, Err(FatError::BadChain), "synthyrion_storage refuses it too");

    // And NEITHER pays the chain's price for saying so. Asserted per reader rather than on their
    // difference: when both halves of a pair share a defect, the difference is zero and reports
    // nothing at all.
    assert!(fat_peak <= 4 * CLUSTER_BYTES, "synthyrion_fs_fat refused within one cluster: {fat_peak} bytes");
    assert!(
        storage_peak <= 4 * CLUSTER_BYTES,
        "synthyrion_storage refused within one cluster: {storage_peak} bytes"
    );
}

// ═══ THE HALF OF THE OUTPUT BOUND NO FIXTURE ABOVE COULD SELECT ═══════════════════════════════════
//
// MEASURED, 2026-09-08, lane MUTATION-TESTING, with all three tests above green. Deleting
// `.min(volume_bytes)` from `read_file`'s output bound left this crate's whole suite at 64 passed /
// 0 failed. The bound was UNFALSIFIABLE — no input any test here supplies could put it in front of a
// violation.
//
// WHY. `cap` is `(entry.size as u64).min(volume_bytes)`, and `DECLARED_SIZE` is 64 in every fixture
// above while the smallest image is 33,280 bytes. `min` therefore always picks `entry.size`, and
// deleting the other half changes nothing. Exactly the shape of the `write_file` device/volume
// finding on the same day: two interchangeable subjects, and every fixture made them
// indistinguishable by keeping one of them permanently smaller.
//
// AND `entry.size` IS THE ATTACKER'S FIELD. It is four bytes at offset 0x1C of a directory entry,
// read off the volume. A malformed or hostile image declares 4 GiB for a file on a 33 KB disk; the
// walk then appends a cluster per step until the step budget runs out. `volume_bytes` is the fact
// that makes that impossible to believe — a file cannot hold more bytes than the volume it lives on
// — and it is the only one of the two halves an attacker does not control.

/// Measure `read_file` on an image whose directory entry LIES about the file's size.
fn measure_declaring(fat_sectors: usize, declared: u32) -> (usize, usize, Result<Vec<u8>, FatError>) {
    let img = image_declaring(fat_sectors, true, declared);
    let len = img.len();
    let dev = RamDisk::new(img, BPS);
    let (got, counts) = synthyrion_testalloc::measure(|| synthyrion_storage::read_file(&dev, NAME));
    (len, counts.peak_live_bytes as usize, got)
}

/// **THE FALSIFIER FOR `.min(volume_bytes)`.** A directory entry declaring `u32::MAX` bytes for a
/// file on a 33 KB volume, on a cyclic chain — so the walk keeps stepping and the only thing
/// deciding how much it KEEPS is `cap`.
///
/// MEASURED BOTH WAYS, 2026-09-08, on the identical 33,280-byte image:
///
/// ```text
///   with    .min(volume_bytes)   peak     102,912 B   =    3.09x the volume   -> PASSES
///   without .min(volume_bytes)   peak  25,170,432 B   =  756.32x the volume   -> FAILS
/// ```
///
/// The ceiling below sits at 4x — 244 times under the mutant and 30% over the real figure — so it is
/// not a threshold tuned until the test went green in one direction.
#[test]
fn a_directory_entry_declaring_more_bytes_than_the_volume_holds_cannot_buy_that_much_memory() {
    let (len, peak, got) = measure_declaring(FAT_SECTORS[0], u32::MAX);

    // CLAIM ONE — it still REFUSES, and names the malformed chain rather than blaming the device.
    // Without this, the cost assertion below could be measuring a successful read.
    assert_eq!(got, Err(FatError::BadChain), "a cyclic chain is still a malformed chain");

    // CLAIM TWO, and it is a SEPARATE one — it did not pay the lie's price to say so. The ceiling is
    // stated in terms of the VOLUME, because the volume is what the bound claims: a file cannot hold
    // more bytes than the volume it lives on. A fixed byte count here would describe this fixture
    // instead of the code.
    // WHY FOUR AND NOT A TUNED NUMBER. `out` is a `Vec` that grows by doubling, so keeping `cap`
    // bytes costs up to 2x `cap` in capacity, plus the old allocation still live during the
    // reallocation, plus one 4,096-byte cluster buffer. MEASURED: 102,912 bytes with the bound
    // (3.09x) against 33,280 bytes of volume. The mutant's figure is on the other side of the same
    // arithmetic and is recorded above -- this ceiling is not near either number by accident.
    assert!(
        peak <= 4 * len,
        "a directory entry that declares {} bytes on a {len}-byte volume bought {peak} bytes of \
         memory: the output bound is using only the size the ATTACKER declared, not the volume's \
         own capacity",
        u32::MAX
    );
}

/// The positive control, so the test above is not satisfied by a reader that has stopped keeping
/// bytes at all: the SAME oversized declaration on a WELL-FORMED one-cluster chain must still return
/// the file's real bytes — every byte the volume actually holds for it, and no error.
#[test]
fn an_oversized_declaration_on_a_sound_chain_still_returns_the_bytes_that_are_there() {
    let img = image_declaring(FAT_SECTORS[0], false, u32::MAX);
    let dev = RamDisk::new(img, BPS);
    let got = synthyrion_storage::read_file(&dev, NAME).expect("a sound chain must still read");
    // One cluster of data was laid down; the first 64 bytes are the fixture's pattern and the rest of
    // that cluster is zero. The reader must hand back what is THERE — truncated to the volume, never
    // to nothing, and never padded out to the 4 GiB the entry claimed.
    assert!(!got.is_empty(), "the oversized declaration silenced a sound read");
    assert!(got.len() <= dev_bytes(FAT_SECTORS[0]), "more bytes came back than the volume holds");
    let want: Vec<u8> = (0..DECLARED_SIZE as usize)
        .map(|i| (i as u8).wrapping_mul(7).wrapping_add(1))
        .collect();
    assert_eq!(&got[..DECLARED_SIZE as usize], &want[..], "the file's own bytes came back changed");
}

/// The volume's byte capacity for a given FAT size — the same arithmetic `image_declaring` uses, so
/// the assertion above is pinned to the fixture rather than to a copied constant.
fn dev_bytes(fat_sectors: usize) -> usize {
    (RESERVED + fat_sectors + SPC * 6) * BPS
}

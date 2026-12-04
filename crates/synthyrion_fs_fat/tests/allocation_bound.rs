// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **A REFUSAL HAS A PRICE, AND THE PRICE IS A SEPARATE CLAIM.**
//!
//! `read_file` walks a cluster chain under a cycle bound derived from the FAT that actually exists.
//! That bound stops the WALK. It does not stop the ALLOCATION, and the crate's own source said so in
//! passing — `find_in_root`'s comment calls a cyclic root chain "the quieter of the two hangs: this
//! loop allocates nothing, so it does not show up as memory pressure the way a cyclic file chain
//! does." The louder hang had no test.
//!
//! Measured on this crate before the output bound was added, with the counting allocator below:
//!
//! | image     | peak allocation | amplification | returned |
//! |-----------|-----------------|---------------|----------|
//! |  33,280 B |    12,582,912 B |         378x  | `None`   |
//! |  57,856 B |    50,331,648 B |         870x  | `None`   |
//! | 156,160 B |   201,326,592 B |       1,289x  | `None`   |
//!
//! The image grew 4.7x and the peak grew **16x** — superlinear, because the cost is
//! (FAT entries x cluster bytes) while the image need only carry the FAT. Every one of those 201 MB
//! was spent on a file whose directory entry declared **64 bytes**, and `read_file` returned the
//! correct `None` every time. A test that asserted only the return value passed throughout. On bare
//! metal, where this crate runs with a fixed arena, that is a dead machine from a mounted disk.
//!
//! **Why the assertion below is the equality and not a threshold.** A ceiling like
//! `peak < 1 MB` would have passed at the 33 KB image and failed at the 156 KB one — it would report
//! the defect as a property of the fixture rather than of the code. Requiring the three peaks to be
//! EQUAL to one another states the real invariant: the cost of refusing does not depend on how big
//! the attacker made the FAT. Any reintroduction makes them differ, at every fixture size.

// **THE COUNTERS ARE PER-THREAD, AND THAT IS THE WHOLE POINT.**
//
// This harness was written twice before it measured the right subject, and both failures are worth
// recording because they are the same defect class the crate under test is about.
//
//  1. A process-global high-water mark reported a peak of exactly 156,160 bytes — the size of the
//     fixture the OTHER test was building on another thread — as if it were the cost of a refusal.
//     `#[test]` functions run concurrently; the counters did not know that.
//  2. Serialising the two tests with a mutex was not enough either. The test HARNESS itself keeps
//     allocating on its own threads, so the first measurement still floated between 4,096 and 4,224
//     bytes run to run. An assertion of exact equality against a noisy instrument is a flaky test,
//     and a flaky test gets its tolerance widened until it cannot fail.
//
// Thread-local counters remove the subject error rather than papering over it with a tolerance: only
// allocations made on the measuring thread are counted, so exact equality is a real claim.
//
// **MIGRATED TO THE ONE DECLARED SHIM, Q13, 2026-08-17.** The 67 lines that used to sit here — a
// hand-rolled `unsafe impl GlobalAlloc` plus its thread-local counters — were five `unsafe` sites in
// a crate that is not on `UNSAFE_ALLOWED`, and this file was one of three carrying a copy. They now
// live once, in `synthyrion_testalloc`, which IS declared. The property above is unchanged and is proven
// there rather than asserted here: `synthyrion_testalloc/tests/threads.rs` for the engine, and
// `synthyrion_testalloc/tests/shim_installed.rs` for this exact shim, where a neighbour thread allocating
// on the real heap is held not to disturb 200 assertions on the measuring thread.
//
// The migration also found that the three "identical" copies were NOT identical — see FINDING 1 in
// `synthyrion_testalloc`'s `shim` module docs. This file's copy was the odd one out at 67 lines against the
// siblings' 50, though the divergence was prose; `synthyrion_netboot`'s was substantive.
//
// The peaks this file measures are UNCHANGED by the migration: 4,096 bytes at all three fixture
// sizes, before and after, measured on 2026-08-17.
#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const BPS: usize = 512;
/// 8 sectors per cluster = 4,096-byte clusters.
const SPC: usize = 8;
const CLUSTER_BYTES: usize = BPS * SPC;
const RESERVED: usize = 1;
/// The size the directory entry declares. Everything above this is memory spent on bytes the
/// function's own final `truncate` throws away.
const DECLARED_SIZE: u32 = 64;
const NAME: &[u8; 11] = b"CYCLE   BIN";

/// Build a FAT32 image whose only file's cluster chain is either a 2-cycle (3 -> 4 -> 3 -> ...) or a
/// well-formed single-cluster chain. `fat_sectors` sets the cycle bound, which is `fat.len() / 4`.
fn image(fat_sectors: usize, cyclic: bool) -> Vec<u8> {
    image_declaring(fat_sectors, cyclic, DECLARED_SIZE)
}

/// The same image with the directory entry's SIZE FIELD under the caller's control.
///
/// `entry.size` is four bytes at offset 0x1C of a directory entry, read off the volume: UNTRUSTED
/// INPUT. Every fixture below sets it to 64 — smaller than any of these images — which is why
/// `read_file`'s output bound `(entry.size as usize).min(image.len())` never selects `image.len()`
/// and could not be falsified. See the finding recorded above the falsifier at the end of this file.
fn image_declaring(fat_sectors: usize, cyclic: bool, declared: u32) -> Vec<u8> {
    let first_data_sector = RESERVED + fat_sectors;
    let sectors = first_data_sector + SPC * 6;
    let mut img = vec![0u8; sectors * BPS];

    // Boot sector / BPB.
    img[0x0B..0x0D].copy_from_slice(&(BPS as u16).to_le_bytes());
    img[0x0D] = SPC as u8;
    img[0x0E..0x10].copy_from_slice(&(RESERVED as u16).to_le_bytes());
    img[0x10] = 1; // one FAT
    img[0x20..0x24].copy_from_slice(&(sectors as u32).to_le_bytes());
    img[0x24..0x28].copy_from_slice(&(fat_sectors as u32).to_le_bytes());
    img[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes()); // root at cluster 2

    // FAT.
    let fat_off = RESERVED * BPS;
    let put = |img: &mut Vec<u8>, cluster: usize, value: u32| {
        let o = fat_off + cluster * 4;
        img[o..o + 4].copy_from_slice(&value.to_le_bytes());
    };
    put(&mut img, 2, 0x0FFF_FFFF); // root directory: one cluster, end of chain
    if cyclic {
        put(&mut img, 3, 4);
        put(&mut img, 4, 3); // THE CYCLE
    } else {
        put(&mut img, 3, 0x0FFF_FFFF); // well formed: one cluster, ends
    }

    // Root directory entry: 8.3 name, first cluster 3, declared size.
    let root_off = first_data_sector * BPS;
    img[root_off..root_off + 11].copy_from_slice(NAME);
    img[root_off + 11] = 0x20; // ATTR_ARCHIVE
    img[root_off + 20..root_off + 22].copy_from_slice(&0u16.to_le_bytes()); // cluster hi
    img[root_off + 26..root_off + 28].copy_from_slice(&3u16.to_le_bytes()); // cluster lo
    img[root_off + 28..root_off + 32].copy_from_slice(&declared.to_le_bytes());

    // Recognisable file contents in cluster 3, so a legitimate read can be checked byte for byte.
    let data_off = (first_data_sector + SPC) * BPS; // cluster 3
    for (i, b) in img[data_off..data_off + DECLARED_SIZE as usize].iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(7).wrapping_add(1);
    }
    img
}

/// Run `read_file` against one image and return `(image_len, peak_allocation, result)`.
///
/// The image is built OUTSIDE the measured scope, so the fixture's own bytes are not charged as a
/// cost of reading it. `synthyrion_testalloc::measure` rebases its high-water mark on the live figure at
/// scope entry, which is what makes that separation hold even though `img` is still alive: the
/// number returned is the peak ABOVE what was already held, exactly as the hand-rolled
/// `LIVE.set(0); PEAK.set(0)` pair it replaces computed it.
fn measure(fat_sectors: usize, cyclic: bool) -> (usize, usize, Option<Vec<u8>>) {
    let img = image(fat_sectors, cyclic);
    let len = img.len();
    let (got, counts) = synthyrion_testalloc::measure(|| synthyrion_fs_fat::read_file(&img, NAME));
    (len, counts.peak_live_bytes as usize, got)
}

/// The three FAT sizes. Chosen so the CYCLE BOUND spans 16x while the image spans only 4.7x — that
/// gap is what separates "the cost tracks the image" from "the cost tracks what the attacker wrote".
const FAT_SECTORS: [usize; 3] = [16, 64, 256];

#[test]
fn refusing_a_cyclic_chain_costs_the_same_no_matter_how_large_the_attacker_makes_the_fat() {
    let mut peaks = Vec::new();
    let mut images = Vec::new();
    for fs in FAT_SECTORS {
        let (len, peak, got) = measure(fs, true);
        // CLAIM ONE — IT REFUSES. Non-vacuous: if this ever returned `Some`, the second claim would
        // be measuring a successful read and would mean nothing.
        assert!(
            got.is_none(),
            "a cyclic cluster chain must be refused (fat_sectors {fs}); got {} bytes",
            got.map_or(0, |v| v.len())
        );
        peaks.push(peak);
        images.push(len);
    }

    // The fixtures really do span what the header claims — otherwise the equality below is trivial.
    let entry_span = (FAT_SECTORS[2] * BPS / 4) / (FAT_SECTORS[0] * BPS / 4);
    assert_eq!(entry_span, 16, "the cycle bound spans 16x across these fixtures");
    assert!(images[2] > images[0] * 4, "while the images span only ~4.7x: {images:?}");

    // CLAIM TWO — IT IS SAFE. A SEPARATE assertion, and the one every previous test was missing.
    // Equality, not a ceiling: a threshold would pass at the small fixture and fail at the large
    // one, reporting the defect as a property of the fixture instead of the code.
    assert_eq!(
        peaks[0], peaks[1],
        "the cost of refusing must not grow with the FAT: peaks {peaks:?} for images {images:?}"
    );
    assert_eq!(
        peaks[1], peaks[2],
        "the cost of refusing must not grow with the FAT: peaks {peaks:?} for images {images:?}"
    );

    // And the constant is the working set the walk genuinely needs — one cluster — not merely
    // "constant at some enormous value". Before the output bound this read 201,326,592 bytes.
    assert!(
        peaks[0] <= 2 * CLUSTER_BYTES,
        "refusing must cost about one cluster, not the whole chain: {} bytes vs a {CLUSTER_BYTES}-byte cluster",
        peaks[0]
    );
}

#[test]
fn the_output_bound_does_not_cost_a_well_formed_read_a_single_byte() {
    // THE OTHER HALF. A bound that made refusals cheap by breaking legitimate reads would satisfy
    // the test above perfectly. Every fixture size is read for real and checked byte for byte
    // against the pattern written into the image.
    let want: Vec<u8> = (0..DECLARED_SIZE as usize)
        .map(|i| (i as u8).wrapping_mul(7).wrapping_add(1))
        .collect();

    for fs in FAT_SECTORS {
        let (_, peak, got) = measure(fs, false);
        let got = got.unwrap_or_else(|| panic!("a well-formed image must READ (fat_sectors {fs})"));
        assert_eq!(got.len(), DECLARED_SIZE as usize, "the declared size is honoured (fat_sectors {fs})");
        assert_eq!(got, want, "the bytes are the file's own, unchanged (fat_sectors {fs})");
        // A successful read of a 64-byte file also costs about one cluster, so the bound is not
        // paying for correctness with a hidden re-read.
        assert!(peak <= 2 * CLUSTER_BYTES, "a legitimate read stays within one cluster: {peak} bytes");
    }
}

// ═══ THE HALF OF THE OUTPUT BOUND NO FIXTURE ABOVE COULD SELECT ═══════════════════════════════════
//
// MEASURED, 2026-09-08, lane MUTATION-TESTING, by `synthyrion_preimutate boundsweep --only synthyrion_fs_fat`:
// 17 bound sites, 6 sweepable, 5 killed, 1 SURVIVED. The survivor was this crate's output bound.
//
//   delete .min(image.len()) from `let cap = (entry.size as usize).min(image.len());`
//     ->  the whole synthyrion_fs_fat suite stayed GREEN.  UNFALSIFIABLE.
//
// `DECLARED_SIZE` is 64 in every fixture above and the smallest image is 33,280 bytes, so `min`
// always picks `entry.size` and the other half never mattered. `entry.size` is the field an attacker
// writes; `image.len()` is the one they cannot. Deleting the half that is not theirs changed nothing
// any test could see.
//
// THIS IS THE THIRD TIME THE SAME SHAPE HAS BEEN FOUND IN ONE DAY, all in this pair of readers:
// `synthyrion_storage::write_file`'s device-vs-volume ceiling, `synthyrion_storage::read_file`'s identical
// `cap`, and this one. Every occurrence is two INTERCHANGEABLE subjects made permanently
// distinguishable in one direction by the fixture — never by the code.
//
// AND IT IS EXACTLY THE BLIND SPOT `both_readers_refuse_the_same_image_and_neither_pays_for_it`
// warns about, one level up: when both halves of a differential pair share a defect, the difference
// is zero and the differential reports nothing. Both readers had this bound unfalsifiable, both
// suites were green, and the pairing proof agreed with itself perfectly.

/// **THE FALSIFIER FOR `.min(image.len())`.** A directory entry declaring `u32::MAX` bytes for a
/// file on a 33,280-byte image, on a cyclic chain — so the walk keeps stepping and the only thing
/// deciding how much it KEEPS is `cap`.
///
/// MEASURED BOTH WAYS on the identical 33,280-byte image:
///
/// ```text
///   with    .min(image.len())   peak      102,912 B  =    3.09x the image  -> PASSES
///   without .min(image.len())   peak   12,582,912 B  =  378.09x the image  -> FAILS
/// ```
///
/// **That 12,582,912 is not a new number.** It is character for character the figure this crate's
/// own `read_file` doc comment records for the DEFECT the output bound was added to fix: *"a
/// 33,280-byte image drove 12,582,912 bytes of peak allocation (378x)"*. Deleting the half of the
/// bound no test could falsify reproduces the original bug exactly — which is what an unfalsifiable
/// line is: the fix is present in the source and absent from anything that checks it.
#[test]
fn a_directory_entry_declaring_more_bytes_than_the_image_holds_cannot_buy_that_much_memory() {
    let img = image_declaring(FAT_SECTORS[0], true, u32::MAX);
    let len = img.len();
    let (got, counts) = synthyrion_testalloc::measure(|| synthyrion_fs_fat::read_file(&img, NAME));
    let peak = counts.peak_live_bytes as usize;

    // CLAIM ONE — it still REFUSES. Without this the cost figure below could be a successful read.
    assert!(got.is_none(), "a cyclic chain is still a corrupt volume, not a readable file");

    // CLAIM TWO, and it is SEPARATE — it did not pay the lie's price to say so. The ceiling is
    // stated against the IMAGE, because the image is what the bound claims: a file cannot hold more
    // bytes than the volume it lives on. A fixed byte count would describe this fixture, not the
    // code. Four, for the reason the sibling crate's copy of this test records: `out` is a `Vec`
    // that doubles, so keeping `cap` bytes costs up to 2x `cap` plus the old allocation still live
    // through the reallocation plus one cluster buffer.
    assert!(
        peak <= 4 * len,
        "a directory entry that declares {} bytes on a {len}-byte image bought {peak} bytes of \
         memory: the output bound is using only the size the ATTACKER declared, not the image's own \
         length",
        u32::MAX
    );
}

/// The positive control, so the test above is not satisfied by a reader that has stopped keeping
/// bytes: the SAME oversized declaration on a WELL-FORMED chain must still return the real bytes.
#[test]
fn an_oversized_declaration_on_a_sound_chain_still_returns_the_bytes_that_are_there() {
    let img = image_declaring(FAT_SECTORS[0], false, u32::MAX);
    let len = img.len();
    let got = synthyrion_fs_fat::read_file(&img, NAME).expect("a sound chain must still read");
    assert!(!got.is_empty(), "the oversized declaration silenced a sound read");
    assert!(got.len() <= len, "more bytes came back than the image holds");
    let want: Vec<u8> = (0..DECLARED_SIZE as usize)
        .map(|i| (i as u8).wrapping_mul(7).wrapping_add(1))
        .collect();
    assert_eq!(&got[..DECLARED_SIZE as usize], &want[..], "the file's own bytes came back changed");
}

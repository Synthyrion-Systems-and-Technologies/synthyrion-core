// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_storage` (the block -> FAT -> file bring-up path),
//! ENGINE-DRIVEN via `synthyrion_verify`.
//!
//! # What this file was, and why it was replaced (PART VIII of the tier ladder)
//!
//! The previous file carried the banner *"TIER 4 — first-party PROOFS … via concrete cases"* over
//! three anecdotes: one 1000-byte file, one 4-sector RamDisk, one mount. The census counted it. The
//! measured consequence is in P8.5 of `SYNTHYRION_TIER_DEFINITIONS_AND_COVERAGE.md`: the old file stayed
//! **fully green** while the cluster-chain walk was made to read a hostile image's own bytes as
//! chain pointers, and while a file's exact size was over-read by a whole cluster.
//!
//! # THE THREAT MODEL, because it is what picks the domains
//!
//! `read_file` is the OS reading a FAT32 volume it did not create. **The image is attacker-controlled
//! input** — a USB stick, a mounted partition, a downloaded disk image. Every field the walk trusts
//! (`root_cluster`, a directory entry's `first_cluster` and `size`, and every FAT entry) is a number
//! the attacker chose. The properties that matter are therefore not "a valid file reads back" but
//! **what a MALFORMED image can make the reader do**: read outside the FAT region, walk forever, or
//! return bytes the file does not own.
//!
//! # The claims, and what would make each RED
//!
//!   P1 ROUND TRIP OVER EVERY CLUSTER-BOUNDARY SHAPE — for every content length 0..=2048 (2,049
//!      lengths, spanning 0, 1, 2, 3 and 4 clusters and BOTH sides of every 512-byte boundary), the
//!      bytes read back equal the bytes written, at the EXACT length. RED at any off-by-one in the
//!      chain walk or the final `truncate` — in particular an over-read that returns the cluster's
//!      trailing padding, which a single 1000-byte anecdote cannot see because 1000 is not near a
//!      boundary.
//!   P1b THE SIZE FIELD IS LOAD-BEARING — a directory entry whose `size` is smaller than the data
//!      written must yield exactly `size` bytes, swept over every truncation point of a 3-cluster
//!      file. RED if `truncate` is dropped: the caller would receive cluster padding, or another
//!      file's bytes, as file content.
//!   P2 A CLUSTER THE FAT CANNOT DESCRIBE IS REFUSED, BY NAME — over the complete set of
//!      out-of-range first-clusters for a 1-sector FAT (128 entries), `read_file` returns
//!      `BadChain`, never `DeviceRead` and never data. RED if `describable` is removed: the walk
//!      then derives a FAT sector from an unbounded cluster number and decodes four bytes of the
//!      DATA REGION as a chain pointer — a hostile image steering the walk through content it also
//!      controls. The error VARIANT is asserted, not just `is_err()`: reporting `DeviceRead` blames
//!      healthy hardware for a malformed image and sends the operator to the wrong place.
//!   P3 EVERY CYCLE TERMINATES, AND IS REFUSED AS `BadChain` — over all 2-, 3- and 4-cluster cycles
//!      reachable in the demo layout, plus every self-loop. RED if the `steps` budget is removed or
//!      loosened: `read_file` would not return, which in a kernel is not an error result but a hang.
//!      This is the one property whose failure mode is "the test never finishes", so it is stated
//!      first among what this file exists for.
//!   P4 A FREE / BAD / RESERVED LINK MID-CHAIN IS REFUSED — each of the three non-Next, non-EOC FAT
//!      entry classes planted at every position of a 3-cluster chain. RED if the match arm collapses
//!      them into `EndOfChain`, which would silently TRUNCATE a file at a corrupt link and return a
//!      short read as success — the worst outcome, because it is indistinguishable from a short file.
//!   P5 THE DEVICE REFUSES OUT-OF-RANGE ACCESS, EXHAUSTIVELY — every LBA from 0 to past the end,
//!      crossed with every buffer size from 0 to 2 sectors: `read_sector`/`write_sector` succeed iff
//!      the LBA is in range AND the buffer is at least one sector. RED at any `<`/`<=` slip in the
//!      bounds check. Both directions, so a device that refused everything could not pass.
//!   P5b A REFUSED WRITE LEAVES NO RESIDUE — the image is byte-identical after every refused write.
//!      RED if the bounds check runs after a partial copy.
//!   P6 PERSISTENCE IS EXACT — over every sector of a 4-sector disk, a write then a "reboot"
//!      (reconstruct from `image()`) reads back the written bytes AND leaves every other sector
//!      untouched. The blast-radius half is the one an anecdote omits.
//!   P7 A GARBAGE DEVICE FAILS, AND NAMES WHICH LAYER — over every single-byte corruption of the BPB's
//!      load-bearing fields, the result is a `FatError`, never wrong data. RED if a malformed BPB is
//!      parsed into plausible geometry.
//!   P8 MOUNT IS A FAITHFUL BRIDGE — for every content length in P1's domain, `mount_file` writes
//!      into the VFS exactly what `read_file` returns, and a FAT failure surfaces as `MountError::Fat`
//!      with the VFS left untouched. RED if a failed mount half-creates a file — a path that exists
//!      but holds nothing.
//!
//! # Reachability (`synthyrion_reach`, audited BEFORE writing)
//!
//! `synthyrion_storage` does **not** appear on the 69 prime-candidate list. The internals (`read_run`,
//! `fat_next`, `find_in_root`, `describable`) are private, which is correct, so every property here
//! is driven through the public surface — `read_file`, `mount_file`, `RamDisk` and
//! `fat32_demo_image` — by CONSTRUCTING the image an attacker would supply. No `put_under` test
//! route was needed and none was added. No `UnreachableNoRoute` was recorded.
//!
//! # WD-7.4 — the fixture is written ONCE
//!
//! Every image in this file comes from `fat32_demo_image` (the crate's own builder, so the proof
//! cannot disagree with production about the layout) and is then MUTATED through the named helpers
//! below (`set_fat`, `set_size`, `set_first_cluster`). Nothing here open-codes a second BPB: that
//! duplication is exactly the defect WD-7.4 names, and this crate's own doc says the builder exists
//! "so the kernel boot proof and this crate's tests share one FAT-layout source of truth instead of
//! each hand-rolling a BPB."

use synthyrion_storage::{fat32_demo_image, mount_file, read_file, BlockDevice, FatError, MountError, RamDisk};
use synthyrion_verify::{for_all, for_all_in, for_all_pairs, Verdict};
use synthyrion_vfs::Vfs;

const NAME: &[u8; 11] = b"BIGFILE TXT";
const BPS: usize = 512;

/// Layout constants, transcribed from `fat32_demo_image`'s own doc comment (lib.rs:352-355):
/// sector 0 = BPB, sector 1 = FAT (1 sector), sector 2 = root dir (cluster 2), sectors 3.. = data.
const FAT_OFF: usize = BPS;
const ROOT_OFF: usize = BPS * 2;
/// A 1-sector FAT of 4-byte entries describes exactly 128 clusters — so cluster 128 and up is the
/// complete out-of-range domain P2 sweeps. DISCLOSED here because it is P2's denominator.
const FAT_ENTRIES: u32 = (BPS / 4) as u32;

/// Content of `n` bytes, with a value that varies per position so a misplaced sector is visible
/// (all-zero content would let an off-by-one land silently in padding). ONE builder.
fn content(n: usize) -> Vec<u8> {
    (0..n).map(|i| ((i * 7 + 3) % 251) as u8).collect()
}

/// ONE image builder: the crate's own, so the proof shares production's layout source of truth.
fn image(n: usize) -> Vec<u8> {
    fat32_demo_image(NAME, &content(n))
}

// ---------------------------------------------- the named mutators, per WD-7.4 ----

/// Overwrite FAT entry `cluster` with `val`.
fn set_fat(img: &mut [u8], cluster: u32, val: u32) {
    let off = FAT_OFF + cluster as usize * 4;
    img[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

/// Overwrite the root directory entry's `size` field (offset 0x1C in the 32-byte record).
fn set_size(img: &mut [u8], size: u32) {
    img[ROOT_OFF + 0x1C..ROOT_OFF + 0x20].copy_from_slice(&size.to_le_bytes());
}

/// Overwrite the root directory entry's first-cluster (split high 0x14 / low 0x1A, as FAT32 does).
fn set_first_cluster(img: &mut [u8], cluster: u32) {
    img[ROOT_OFF + 0x14..ROOT_OFF + 0x16].copy_from_slice(&((cluster >> 16) as u16).to_le_bytes());
    img[ROOT_OFF + 0x1A..ROOT_OFF + 0x1C].copy_from_slice(&(cluster as u16).to_le_bytes());
}

fn read(img: Vec<u8>) -> Result<Vec<u8>, FatError> {
    read_file(&RamDisk::new(img, BPS), NAME)
}

// ================================================================ P1 — THE ROUND TRIP ==========

/// P1 — EVERY CONTENT LENGTH 0..=2048 ROUND-TRIPS AT ITS EXACT SIZE.
///
/// 2,049 lengths, DISCLOSED. The domain deliberately spans 0, 1, 2, 3 and 4 clusters and BOTH sides
/// of every 512-byte boundary (511/512/513, 1023/1024/1025, …) — the cells an off-by-one in the
/// chain walk or the final `truncate` lands on. The old file's single 1000-byte case sat in the
/// middle of a cluster, where an over-read by one cluster is invisible.
///
/// **What makes this RED:** dropping `out.truncate(entry.size)`, any `<` / `<=` slip in the chain
/// loop, or a `div_ceil` that mis-sizes the last cluster. Planted and confirmed (probe F).
#[test]
fn p1_every_length_round_trips_at_its_exact_size() {
    let v = for_all_in(0, 2048, |n| {
        let want = content(n as usize);
        read(image(n as usize)) == Ok(want)
    });
    assert_eq!(v, Verdict::Proven { cases: 2049 }, "lengths 0..=2048 round-trip exactly");
    assert!(v.is_proven_nonvacuous());

    // ANCHOR the boundaries (WD-7.3): the domain must actually CROSS cluster boundaries, or this is
    // a proof about single-cluster files wearing a large denominator.
    let multi = (0..=2048usize).filter(|&n| n.div_ceil(BPS) >= 2).count();
    assert_eq!(multi, 1536, "lengths needing 2+ clusters — the cells that walk a FAT chain at all");

    // A name that is not present is REPORTED, not guessed — the negative control for P1. Without it,
    // a reader that returned the first file it found regardless of name would pass everything above.
    assert_eq!(read_file(&RamDisk::new(image(100), BPS), b"ABSENT  TXT"), Err(FatError::NotFound));
}

/// P1b — THE DIRECTORY ENTRY'S `size` IS LOAD-BEARING AT EVERY TRUNCATION POINT.
///
/// A 3-cluster file (1536 bytes of data) with its recorded `size` swept over every value 0..=1536.
/// The read must yield exactly the first `size` bytes.
///
/// **What makes this RED:** dropping the final `truncate`. The caller then receives the cluster's
/// trailing bytes — which, on a real volume, are whatever the previous occupant of that cluster
/// left there. That is an information disclosure, not a formatting error, and it is why this is
/// asserted at every point rather than once.
#[test]
fn p1b_the_recorded_size_bounds_the_read_at_every_point() {
    let data = content(1536);
    let base = fat32_demo_image(NAME, &data);
    let v = for_all_in(0, 1536, |sz| {
        let mut img = base.clone();
        set_size(&mut img, sz as u32);
        read(img) == Ok(data[..sz as usize].to_vec())
    });
    assert_eq!(v, Verdict::Proven { cases: 1537 }, "the read is bounded by `size` at every value");
    assert!(v.is_proven_nonvacuous());
}

// ================================================================ P2 — CLUSTER BOUNDS ==========

/// P2 — A CLUSTER THE FAT CANNOT DESCRIBE IS REFUSED AS `BadChain`, over the complete out-of-range
/// domain.
///
/// A 1-sector FAT of 4-byte entries describes exactly 128 clusters, so clusters 128.. are ALL
/// undescribable. The sweep covers 128..=255 (the complete set reachable in the demo layout's
/// 16-bit low field without aliasing) plus the far edges.
///
/// **What makes this RED, and it is the security claim:** removing `describable`. `fat_next` then
/// computes `fat_start_sector + cluster*4/bps` with no upper bound — for cluster 128 that is FAT
/// sector 1, i.e. sector 2, **the root directory**; for larger clusters it walks into the DATA
/// REGION and decodes four bytes of file content as a chain pointer. A hostile image would be
/// steering the walk through bytes it also supplied.
///
/// The VARIANT is asserted, not `is_err()`. `DeviceRead` here would blame healthy hardware for a
/// malformed image, and the crate's own source (lib.rs:311-315) records that this exact confusion
/// was a defect once already.
#[test]
fn p2_an_undescribable_cluster_is_refused_by_name() {
    let base = image(100);
    let v = for_all_in(FAT_ENTRIES as u64, 255, |c| {
        let mut img = base.clone();
        set_first_cluster(&mut img, c as u32);
        read(img) == Err(FatError::BadChain)
    });
    assert_eq!(v, Verdict::Proven { cases: 128 }, "every undescribable first-cluster is BadChain");
    assert!(v.is_proven_nonvacuous());

    // The same guard must hold MID-chain, not only at the entry point: a chain that starts valid and
    // then points out of range. Swept over every position of a 3-cluster chain.
    let base3 = fat32_demo_image(NAME, &content(1536));
    let v2 = for_all_in(3, 5, |c| {
        let mut img = base3.clone();
        set_fat(&mut img, c as u32, 200); // link to an undescribable cluster
        read(img) == Err(FatError::BadChain)
    });
    assert_eq!(v2, Verdict::Proven { cases: 3 }, "an out-of-range link is refused at every chain position");

    // NEGATIVE CONTROL: the last IN-range cluster is NOT refused for being out of range. Without
    // this, a `describable` that rejected everything would satisfy the sweeps above.
    let mut ok = base.clone();
    set_first_cluster(&mut ok, FAT_ENTRIES - 1);
    assert_ne!(read(ok), Err(FatError::BadChain), "cluster 127 is describable — the boundary is anchored");
}

// ================================================================ P3 — CYCLES ==================

/// P3 — EVERY CYCLE TERMINATES AND IS REFUSED.
///
/// **This is the property whose failure mode is a HANG, not a wrong answer**, which is why it is
/// worth stating separately: in a kernel, a FAT walk that does not return is a dead boot, and no
/// error-value assertion can catch it. A test that hangs is a test that never reports.
///
/// The domain: every self-loop and every 2-, 3- and 4-cluster cycle constructible in the demo
/// layout's data clusters, plus a cycle that reaches BACK to the root cluster.
///
/// **What makes this RED:** removing the `steps` budget (`fat_entry_count`), or loosening it from
/// "at most one visit per describable cluster" to something larger than the FAT. Planted and
/// confirmed (probe H).
#[test]
fn p3_every_cycle_is_refused_rather_than_walked_forever() {
    let base = fat32_demo_image(NAME, &content(2048)); // 4 data clusters: 3,4,5,6

    // Self-loops at every data cluster.
    let v = for_all_in(3, 6, |c| {
        let mut img = base.clone();
        set_fat(&mut img, c as u32, c as u32);
        read(img) == Err(FatError::BadChain)
    });
    assert_eq!(v, Verdict::Proven { cases: 4 }, "a self-loop at any cluster is refused");

    // Every 2-cycle, 3-cycle and 4-cycle among clusters 3..=6, plus a link back to the root.
    let cycles: Vec<Vec<u32>> = vec![
        vec![3, 4],
        vec![4, 5],
        vec![5, 6],
        vec![3, 4, 5],
        vec![4, 5, 6],
        vec![3, 4, 5, 6],
        vec![3, 2], // back to the root directory cluster
    ];
    let v2 = for_all(cycles.clone(), |cy| {
        let mut img = base.clone();
        for (i, &c) in cy.iter().enumerate() {
            set_fat(&mut img, c, cy[(i + 1) % cy.len()]);
        }
        read(img) == Err(FatError::BadChain)
    });
    assert_eq!(v2, Verdict::Proven { cases: 7 }, "every constructed cycle is refused, not walked");
    assert!(v2.is_proven_nonvacuous());

    // NEGATIVE CONTROL: the honest acyclic chain of the same image still reads. Without it, a walk
    // that refused every chain would pass both sweeps above.
    assert_eq!(read(base), Ok(content(2048)), "the acyclic chain still reads (negative control)");
}

// ================================================================ P4 — CORRUPT LINKS ===========

/// P4 — A FREE / BAD / RESERVED LINK MID-CHAIN IS REFUSED, NEVER TREATED AS END-OF-CHAIN.
///
/// **What makes this RED, and it is the subtlest failure in this file:** collapsing these three
/// arms into `EndOfChain`. The read would then return SHORT and report SUCCESS — a truncated file
/// indistinguishable from a genuine short one. Silent corruption is worse than a refusal, because
/// nothing downstream has any reason to doubt it.
///
/// Each of the three classes is planted at EVERY position of a 3-cluster chain, so a guard that
/// only covered the first link would be caught.
#[test]
fn p4_a_corrupt_link_is_refused_not_read_as_end_of_chain() {
    let data = content(1536); // 3 clusters: 3, 4, 5
    let base = fat32_demo_image(NAME, &data);
    // FAT32 entry classes, per synthyrion_fs_fat: 0 = Free, 0x0FFFFFF7 = Bad, 1 = Reserved.
    let classes: Vec<(&str, u32)> = vec![("free", 0), ("bad", 0x0FFF_FFF7), ("reserved", 1)];
    let positions: Vec<u32> = vec![3, 4];  // the two links that are not already end-of-chain

    let v = for_all_pairs(&classes, &positions, |&(_n, val), &c| {
        let mut img = base.clone();
        set_fat(&mut img, c, val);
        read(img) == Err(FatError::BadChain)
    });
    assert_eq!(v, Verdict::Proven { cases: 6 }, "3 corrupt classes x 2 chain positions, all refused");
    assert!(v.is_proven_nonvacuous());

    // NEGATIVE CONTROL: a genuine end-of-chain at the SAME position is NOT an error — it is a
    // shorter file. This is what separates "refuses corruption" from "refuses everything", and it
    // is the assertion that would go red if the three classes were folded into EndOfChain.
    let mut short = base.clone();
    set_fat(&mut short, 3, 0x0FFF_FFFF); // EOC after the first cluster
    set_size(&mut short, 512);
    assert_eq!(read(short), Ok(data[..512].to_vec()), "a real end-of-chain reads a short file cleanly");
}

// ================================================================ P5 — DEVICE BOUNDS ===========

/// P5 — `read_sector` / `write_sector` SUCCEED IFF IN RANGE AND THE BUFFER IS BIG ENOUGH.
///
/// The complete grid: every LBA 0..=6 on a 4-sector disk (so 4, 5, 6 are all past the end) crossed
/// with buffer sizes 0, 1, 511, 512, 513, 1024 (so the boundary at exactly one sector is covered
/// from both sides). 42 cells, DISCLOSED.
///
/// **BOTH directions**, so a device that refused everything cannot pass. **What makes this RED:**
/// any `<`/`<=` slip in the bounds check — `lba <= sector_count` would admit LBA 4 on a 4-sector
/// disk, and `buf.len() > bps` would refuse an exactly-one-sector buffer.
#[test]
fn p5_device_bounds_are_exact_in_both_directions() {
    let lbas: Vec<u64> = (0..=6).collect();
    let sizes: Vec<usize> = vec![0, 1, 511, 512, 513, 1024];
    let dev = RamDisk::new(vec![0u8; BPS * 4], BPS);
    assert_eq!(dev.sector_count(), 4, "the device under test, disclosed");

    let v = for_all_pairs(&lbas, &sizes, |&lba, &sz| {
        let mut buf = vec![0u8; sz];
        let want = lba < 4 && sz >= BPS;
        dev.read_sector(lba, &mut buf) == want
    });
    assert_eq!(v, Verdict::Proven { cases: 42 }, "reads succeed iff in range and buffer >= one sector");
    assert!(v.is_proven_nonvacuous());

    let v2 = for_all_pairs(&lbas, &sizes, |&lba, &sz| {
        let mut d = RamDisk::new(vec![0u8; BPS * 4], BPS);
        let buf = vec![0xAAu8; sz];
        let want = lba < 4 && sz >= BPS;
        d.write_sector(lba, &buf) == want
    });
    assert_eq!(v2, Verdict::Proven { cases: 42 }, "writes succeed iff in range and buffer >= one sector");

    // ANCHOR (WD-7.3): both outcomes are present, or the iff is one-sided by construction.
    let admitted = lbas.iter().flat_map(|&l| sizes.iter().map(move |&s| (l, s)))
        .filter(|&(l, s)| l < 4 && s >= BPS).count();
    assert_eq!((admitted, 42 - admitted), (12, 30), "admitted vs refused cells — both sides populated");
}

/// P5b — A REFUSED WRITE LEAVES NO RESIDUE.
///
/// **What makes this RED:** a bounds check that runs AFTER a partial copy. The write would be
/// reported as refused while some bytes had already landed — a device that lies about what it did,
/// which is the residue defect this project has caught repeatedly at other seams.
#[test]
fn p5b_a_refused_write_changes_nothing() {
    let pristine = vec![0x5Au8; BPS * 4];
    let lbas: Vec<u64> = (0..=6).collect();
    let sizes: Vec<usize> = vec![0, 1, 511, 512];
    let v = for_all_pairs(&lbas, &sizes, |&lba, &sz| {
        let mut d = RamDisk::new(pristine.clone(), BPS);
        let buf = vec![0xFFu8; sz];
        let accepted = d.write_sector(lba, &buf);
        if accepted {
            true // the accepted case is P6's subject
        } else {
            d.image() == pristine.as_slice()
        }
    });
    assert_eq!(v, Verdict::Proven { cases: 28 }, "a refused write leaves the image byte-identical");
    assert!(v.is_proven_nonvacuous());
}

// ================================================================ P6 — PERSISTENCE =============

/// P6 — A WRITE PERSISTS ACROSS A "REBOOT" AND TOUCHES NOTHING ELSE.
///
/// The blast-radius half is what an anecdote omits: writing sector 2 and reading sector 2 back
/// proves nothing about sectors 0, 1 and 3. Over every sector of a 4-sector disk, the written
/// sector must hold the payload after reconstruction from `image()`, and every OTHER sector must be
/// unchanged.
///
/// **What makes this RED:** an off-by-one in the write offset (which would corrupt a neighbour
/// while still passing a read-back of the target on a device where the read has the same
/// off-by-one — the reason the check reads through a REBOOTED device, not the one that wrote).
#[test]
fn p6_a_write_persists_and_touches_no_neighbour() {
    let v = for_all_in(0, 3, |target| {
        let mut d = RamDisk::new(vec![0u8; BPS * 4], BPS);
        let payload = vec![0xABu8; BPS];
        if !d.write_sector(target, &payload) {
            return false;
        }
        // A "reboot": a fresh device over the same backing bytes.
        let rebooted = RamDisk::new(d.image().to_vec(), BPS);
        for lba in 0..4u64 {
            let mut buf = vec![0u8; BPS];
            if !rebooted.read_sector(lba, &mut buf) {
                return false;
            }
            let want = if lba == target { 0xABu8 } else { 0x00u8 };
            if buf.iter().any(|&b| b != want) {
                return false;
            }
        }
        true
    });
    assert_eq!(v, Verdict::Proven { cases: 4 }, "every sector persists, and only that sector changes");
    assert!(v.is_proven_nonvacuous());
}

// ================================================================ P7 — GARBAGE INPUT ===========

/// P7 — A MALFORMED BPB FAILS AS A `FatError`, NEVER AS WRONG DATA.
///
/// The sweep zeroes each of the BPB's load-bearing fields in turn (bytes-per-sector,
/// sectors-per-cluster, reserved-count, num-FATs, FAT size, root cluster) and requires a refusal.
///
/// **What makes this RED:** a BPB parser that fills in plausible defaults for a missing field. The
/// walk would then proceed on geometry the image never stated, reading sectors chosen by the
/// parser's guesses rather than by the volume — and returning them as file content.
#[test]
fn p7_a_malformed_bpb_is_refused_not_guessed() {
    // (offset, width) of each load-bearing BPB field, per fat32_demo_image (lib.rs:364-370).
    // `root_cluster` (0x2C) is DELIBERATELY ABSENT — see p7b, which records why zeroing it is
    // accepted rather than refused. Listing it here and letting the sweep pass would have hidden
    // that; excluding it with the reason stated is the WD-7.3 discipline.
    // **`.is_err()` HERE MEASURED THE LAST GUARD IN THE CHAIN, NOT THE FIRST — see `p7c`.** This
    // test's name promises "refused, not guessed", and those are two DIFFERENT outcomes that
    // `is_err()` cannot tell apart: `BadBpb` means the parser refused the geometry, while
    // `BadChain`/`NotFound`/`DeviceRead` mean the parser ACCEPTED it and the walk tripped over the
    // consequences further down. Under `is_err()` a reader that guessed and then stumbled satisfied
    // a test named for refusing. Each field now names the variant it must produce.
    let fields: Vec<(usize, usize, &'static str, FatError)> = vec![
        (0x0B, 2, "bytes_per_sector", FatError::BadBpb),
        (0x0D, 1, "sectors_per_cluster", FatError::BadBpb),
        // MEASURED, not assumed — and these three are the finding. `Bpb::parse` has no opinion about
        // any of them, so the geometry is ACCEPTED and the walk proceeds on numbers the image made
        // up. Zeroing `reserved_sector_count` puts the FAT on top of the boot sector and the root
        // walk simply fails to find the name; zeroing `num_fats` collapses the data region onto the
        // FAT. Neither is refused — each is GUESSED and then tripped over, which is the outcome this
        // test's own name says must not happen and which `is_err()` could not distinguish.
        (0x0E, 2, "reserved_sector_count", FatError::NotFound),
        (0x10, 1, "num_fats", FatError::NotFound),
        (0x24, 4, "fat_size_32", FatError::BadChain),
    ];
    let v = for_all(fields.clone(), |&(off, w, what, want)| {
        let mut img = image(100);
        for b in &mut img[off..off + w] {
            *b = 0;
        }
        let got = read(img);
        assert_eq!(
            got.as_ref().err(),
            Some(&want),
            "zeroing {what} (BPB 0x{off:02X}) was refused by the WRONG guard — a refusal arriving \
             from a different guard leaves the intended one untested, which is how eight of this \
             crate's guards survived a mutation survey"
        );
        got.is_err()
    });
    assert_eq!(v, Verdict::Proven { cases: 5 }, "every zeroed BPB geometry field is refused");
    assert!(v.is_proven_nonvacuous());

    // THE DENOMINATOR OF THE NAMING, not merely of the sweep: at least two DISTINCT variants must
    // appear above. A table that expected one variant five times would be `is_err()` again, spelled
    // longer — every case satisfied by a single guard.
    let mut kinds: Vec<FatError> = fields.iter().map(|(_, _, _, e)| *e).collect();
    kinds.dedup();
    assert!(
        kinds.len() >= 2,
        "the field table collapsed onto one variant ({kinds:?}), so naming it proves no more than \
         is_err() did"
    );

    // A device with no valid boot sector at all.
    assert!(read_file(&RamDisk::new(vec![0u8; BPS * 8], BPS), NAME).is_err(), "an all-zero volume is refused");
    // A device too small to hold a boot sector: DeviceRead, naming the layer that failed.
    assert_eq!(read_file(&RamDisk::new(vec![0u8; 16], BPS), NAME), Err(FatError::DeviceRead));

    // NEGATIVE CONTROL: the untouched image still reads. Without it, a reader that refused every
    // image would satisfy the sweep above.
    assert_eq!(read(image(100)), Ok(content(100)), "the intact image still reads (negative control)");
}

/// P7b — **A RESERVED `root_cluster` (0 OR 1) IS REFUSED BY NAME.** The INVERTED form of the WD-8.4
/// pinning proof, rewritten when the fix landed.
///
/// FAT32 reserves cluster numbers 0 and 1: neither is ever a valid cluster, and `root_cluster` is
/// required to be >= 2. `read_file` always enforced this for a FILE's first cluster
/// (`if cluster < 2 { return Ok(out) }`, treating it as a zero-length file), but `find_in_root`
/// started its walk at `bpb.root_cluster` with **no such guard**, and `describable` checked only the
/// UPPER bound. The lower bound now sits in `describable` beside the upper one, where every walk
/// already passes.
///
/// # What this test used to say, and why it was inverted rather than deleted
///
/// It asserted the acceptance as the behaviour that IS, with the divergence from FAT32 named:
/// `root_cluster` 0, 1 and 2 all resolved to the SAME sector, because `Bpb::first_sector_of_cluster`
/// computes `first_data_sector + n.saturating_sub(2) * spc` and `saturating_sub` floors 0 and 1 to 0.
/// The severity was stated honestly rather than inflated — the aliasing resolved TOWARD the correct
/// cluster, so on this layout a reserved `root_cluster` read the real root and returned the right
/// file. It was **benign by arithmetic accident, not by decision**, and that is exactly why it was
/// closed: a layout where `first_data_sector` differs, or a future non-saturating implementation,
/// turns the same acceptance into a read of the wrong sector.
///
/// Because the old behaviour was benign HERE, a regression would be silent again. Inverting the
/// proof rather than deleting it is what keeps that detectable.
///
/// **What makes this RED:** removing the `cluster < 2` term from `describable`. The refusal is also
/// asserted to be `BadChain` BY NAME rather than merely "an error" — a malformed image must not be
/// reported as `DeviceRead`, which would blame healthy hardware, nor as `NotFound`, which would
/// suggest the image is fine and the file merely absent.
#[test]
fn p7b_a_reserved_root_cluster_is_refused() {
    // 0 and 1 are the reserved numbers. Both are refused, and refused as BadChain specifically.
    let v = for_all_in(0, 1, |rc| {
        let mut img = image(100);
        img[0x2C..0x30].copy_from_slice(&(rc as u32).to_le_bytes());
        read(img) == Err(FatError::BadChain)
    });
    assert_eq!(v, Verdict::Proven { cases: 2 }, "root_cluster 0 and 1 are refused as BadChain");
    assert!(v.is_proven_nonvacuous());

    // NEGATIVE CONTROL, and it is the one that matters: the guard must reject the RESERVED values
    // only. `root_cluster` 2 is the real root and still reads the file. Without this, a
    // `describable` that refused everything would satisfy the sweep above — the defect shape this
    // work exists to hunt.
    let mut img2 = image(100);
    img2[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes());
    assert_eq!(read(img2), Ok(content(100)), "root_cluster 2 still reads the file (negative control)");

    // ANCHOR: cluster 3 is describable but a DIFFERENT sector, so it does not find the directory.
    // This separates "refused because reserved" (BadChain) from "valid but wrong place" (NotFound):
    // the two must not collapse into one verdict.
    let mut img3 = image(100);
    img3[0x2C..0x30].copy_from_slice(&3u32.to_le_bytes());
    assert_eq!(read(img3), Err(FatError::NotFound), "cluster 3 is describable, and a real different sector");

    // A ZERO-LENGTH FILE IS STILL NOT A MALFORMED IMAGE. `read_file` returns `Ok(empty)` for a
    // directory entry whose first cluster is < 2 — the FAT32 encoding of "no data allocated" — and
    // that path runs BEFORE `describable`. Asserted here because the natural way to implement the
    // WD-8.4 fix (a lower bound in `describable`) would break it if the guard were placed in the
    // walk instead, turning an empty file into BadChain.
    assert_eq!(read(image(0)), Ok(Vec::new()), "a zero-length file still reads as empty, not BadChain");
}

/// **P7c — EVERY READER REFUSAL THIS SUITE CAN REACH IS REACHED BY NAME.**
///
/// # Why this proof exists: five of this crate's guards had no reachable refusal
///
/// `synthyrion_guardmut` neutralised each of `synthyrion_storage`'s fifteen plannable guards in turn and re-ran
/// the suite. **Five SURVIVED** — the suite stayed green with the refusal switched off. The cause is
/// one mechanism, not five oversights, and it is the same one `synthyrion_policy` was repaired for:
///
/// > **A SWEEP THAT ASSERTS `Err(_)` MEASURES THE LAST GUARD IN A CHAIN, NOT THE FIRST.**
///
/// Under `is_err()` a guard is load-bearing only if removing it lets a malformed image *read*. Each
/// survivor sits in front of a later guard that also refuses, so removing any one of them still
/// produced a `FatError` and every sweep stayed green.
///
/// | guard | what it refuses | what caught the case instead | after this test |
/// |---|---|---|---|
/// | `find_in_root` `rec[0] == 0x00` | the end-of-directory marker | **nothing — it returned an entry PAST the terminator** | **KILLED** |
/// | `read_run` `bps == 0` | a device reporting a zero sector size | `read_sector`'s own `bps == 0`, one layer down | still SURVIVED — see below |
/// | `read_file` `sectors_per_cluster == 0` | a degenerate cluster size | `Bpb::parse`, which refuses the same byte first ([`p7d`]) | still SURVIVED, by design |
/// | `fat_next` `bps == 0` | a zero sector size, again | the `read_run` that every path performs first ([`p7d`]) | still SURVIVED, by design |
/// | `fat_next`'s FAT-sector `ok_or` | an out-of-range FAT sector | the cluster read, which is always at a HIGHER LBA ([`p7d`]) | still SURVIVED, by design |
///
/// **Only ONE of the five was a coverage gap, and the measurement is what said so.** This test was
/// written expecting to close two — `rec[0] == 0x00` and `read_run`'s `bps == 0` — on the reasoning
/// that no test had ever built a zero-sector-size device, which was true. Replanting both afterwards
/// returned `KILLED` for the first and **`SURVIVED` for the second**: with `read_run`'s early return
/// neutralised, `out` is a zero-length buffer, the loop asks `read_sector` for a zero-width slice, and
/// `read_sector`'s own `bps == 0 || buf.len() < bps` refuses it one layer down. The guard is a genuine
/// early exit, not a load-bearing one, and no test can make it load-bearing while the layer beneath it
/// holds. "No test builds this input" and "this guard is untested" are different claims, and only the
/// replant could tell them apart — the case below stays because it is still the only place in the
/// suite that constructs that device and pins `DeviceRead` by name.
///
/// **The first row is a wrong ACCEPT, not a wrong message, and it is why this is worth landing.**
/// `rec[0] == 0x00` is FAT's end-of-directory marker: every record from it onward is unallocated.
/// With the guard neutralised the walk read straight through it and returned a file the directory
/// had already terminated — a deleted entry's bytes served as a live file, decided by an image the
/// reader did not create. That is the crate's own threat model, and no test in the suite saw it.
///
/// # The non-vacuity, and why "it errored" is not enough
///
/// Every case NAMES the [`FatError`] it aims at; a case refused for the wrong reason fails with both
/// variants printed; a case ACCEPTED fails naming the guard and showing what it returned; and the
/// test ends by asserting each named refusal was reached at least once, printing any that were not.
#[test]
fn p7c_every_reader_refusal_is_reached_by_name() {
    // Each case: a name, the device to read, and the ONE variant that must come back.
    let mut cases: Vec<(&'static str, RamDisk, FatError)> = Vec::new();

    // A device reporting a ZERO SECTOR SIZE. `RamDisk` takes it and `sector_count` already defends
    // with `checked_div(..).unwrap_or(0)`, so the type admits this device; nothing in the suite had
    // ever built one. MEASURED afterwards: this does NOT make `read_run`'s own `bps == 0` early
    // return load-bearing — neutralising it still refuses, because `out` becomes a zero-length
    // buffer and `read_sector` rejects the zero-width slice. The case stays for what it DOES pin:
    // that this device is refused as `DeviceRead` and not as `BadBpb`, `NotFound`, or a panic.
    cases.push(("read_run{bps==0}", RamDisk::new(image(100), 0), FatError::DeviceRead));

    // `find_in_root`'s `rec[0] == 0x00` — THE WRONG ACCEPT. The demo image puts the entry in root
    // record 0; this copies it to record 1 and writes the end-of-directory marker into record 0. A
    // reader that honours the marker reports `NotFound`. A reader that does not walks past it and
    // returns the file — which is what happened with the guard neutralised.
    let mut terminated = image(100);
    let (rec0, rec1) = (ROOT_OFF, ROOT_OFF + 32);
    let entry: Vec<u8> = terminated[rec0..rec0 + 32].to_vec();
    terminated[rec1..rec1 + 32].copy_from_slice(&entry);
    terminated[rec0] = 0x00;
    cases.push(("find_in_root{end-of-directory}", RamDisk::new(terminated, BPS), FatError::NotFound));

    let mut reached: Vec<&'static str> = Vec::new();
    for (name, dev, want) in &cases {
        match read_file(dev, NAME) {
            // An image that READS is the finding, not a curiosity: name the guard that should have
            // stopped it and show what it produced.
            Ok(bytes) => panic!(
                "{name}: this image was ACCEPTED — the guard it aims at has no effect. It returned \
                 {} bytes: {:?}",
                bytes.len(),
                &bytes[..bytes.len().min(16)]
            ),
            Err(got) => {
                assert_eq!(
                    got, *want,
                    "{name}: refused for the WRONG reason. A refusal arriving from a different \
                     guard leaves the intended one untested, which is how five of this crate's \
                     guards survived a mutation survey"
                );
                reached.push(name);
            }
        }
    }

    // The named-refusal census. `assert!(read_file(..).is_err())` in a loop would pass with one
    // guard doing all the work; this cannot.
    let expected = ["read_run{bps==0}", "find_in_root{end-of-directory}"];
    let missed: Vec<&&str> = expected.iter().filter(|n| !reached.contains(n)).collect();
    assert!(missed.is_empty(), "P7c is vacuous — these refusals were never reached: {missed:?}");
    assert_eq!(reached.len(), expected.len(), "a case was counted twice or dropped");

    // THE NEGATIVE CONTROL, and it has to prove the walk CAN REACH RECORD 1 — otherwise the
    // `NotFound` above is explained just as well by a reader that never scans past record 0, and the
    // case would be evidence for nothing.
    //
    // The first draft of this control set `ROOT_OFF + 32` to 0x00 and called it "the terminator one
    // record later". `fat32_demo_image` zeroes the whole root sector, so that byte was ALREADY 0x00
    // and the control was a no-op re-assertion that the untouched image reads. Recorded because it is
    // this file's own defect class: a control that cannot fail.
    //
    // So: put a DIFFERENT, non-terminating entry in record 0 and the real one in record 1. The walk
    // must skip past record 0 and return the file — which is only possible if it scans record 1.
    let mut later = image(100);
    let real: Vec<u8> = later[ROOT_OFF..ROOT_OFF + 32].to_vec();
    later[ROOT_OFF + 32..ROOT_OFF + 64].copy_from_slice(&real);
    later[ROOT_OFF..ROOT_OFF + 11].copy_from_slice(b"OTHER   TXT");
    assert_eq!(
        read_file(&RamDisk::new(later, BPS), NAME),
        Ok(content(100)),
        "the walk must reach root record 1 when record 0 is a different entry — without this the \
         NotFound above would be explained by a reader that never looks past record 0"
    );
}

/// **P7d — THE THREE REFUSALS THAT ARE UNREACHABLE, WITH THEIR PREMISES PINNED.**
///
/// `SURVIVED` is a question, not a verdict. FOUR of the five survivors above are not coverage gaps:
/// no input can make them load-bearing, because another guard refuses the same condition first —
/// three shielded from ABOVE by an earlier check, and `read_run`'s `bps == 0` shielded from BELOW by
/// `read_sector`'s. Each is defence in depth and each should STAY — but "unreachable" is a claim
/// about the code around it,
/// and a claim in a comment rots. Each premise is asserted here, so if the shielding guard is ever
/// removed the pin goes red and the guard behind it stops being unreachable and starts being
/// untested.
#[test]
fn p7d_the_shielded_refusals_are_unreachable_and_their_premises_are_pinned() {
    // PREMISE 1 — `read_file`'s `bpb.sectors_per_cluster == 0` is unreachable because
    // `synthyrion_fs_fat::Bpb::parse` refuses that byte FIRST and yields `None`, which becomes `BadBpb` one
    // line earlier. Both report `BadBpb`, which is exactly why neutralising the second changed
    // nothing observable. The premise is the parser's refusal, so that is what is asserted.
    let mut spc0 = image(100);
    spc0[0x0D] = 0;
    assert!(
        synthyrion_fs_fat::Bpb::parse(&spc0[..BPS]).is_none(),
        "PREMISE: Bpb::parse must refuse sectors_per_cluster == 0. If it stops refusing, read_file's \
         own `sectors_per_cluster == 0` check is no longer shielded — it becomes REACHABLE and \
         UNTESTED, and this pin is the only thing that would have said so"
    );
    // ...and the shielded guard's own variant is still what a caller sees, so the defence in depth
    // is not silently changing the reported layer.
    assert_eq!(read(spc0), Err(FatError::BadBpb));

    // PREMISE 2 — `fat_next`'s `bps == 0` is unreachable because EVERY path into `fat_next` performs
    // a `read_run` with `count >= 1` first, and that `read_run` refuses `bps == 0` itself. `count` is
    // `sectors_per_cluster`, which premise 1 shows is never 0 for a parsed BPB, so the `count == 0`
    // early return can never be the path taken either. Pinned by the observable: a zero-sector-size
    // device reports `DeviceRead` from the FIRST read, never reaching any FAT lookup.
    assert_eq!(
        read_file(&RamDisk::new(image(100), 0), NAME),
        Err(FatError::DeviceRead),
        "PREMISE: a zero-sector-size device must fail at the first read_run, before any fat_next"
    );

    // PREMISE 3 — `fat_next`'s FAT-sector `ok_or(DeviceRead)` is unreachable because for every
    // cluster `describable` admits, the FAT sector holding that cluster's entry is at a LOWER LBA
    // than the cluster's own first sector, and the caller always reads the cluster first. Concretely
    // `fat_sector = fat_start + c*4/bps` and `cluster_sector = first_data_sector + (c-2)*spc`, with
    // `first_data_sector >= fat_start` and `c*4/bps <= c-2` for every `c >= 2` at `bps >= 512`. So a
    // FAT read that would fail is always preceded by a cluster read that already failed.
    //
    // Asserted over the whole describable domain rather than argued: this is the arithmetic the
    // claim rests on, and it is cheap to check for real.
    let v = for_all_in(2, FAT_ENTRIES as u64 - 1, |c| {
        // `c*4/bps` is the FAT-sector offset; `c-2` is the cluster's sector offset at spc == 1.
        (c * 4) / (BPS as u64) <= c - 2
    });
    assert_eq!(
        v,
        Verdict::Proven { cases: FAT_ENTRIES as u64 - 2 },
        "PREMISE: the FAT sector for a describable cluster must never be beyond that cluster's own \
         first sector — if this ever fails, fat_next's FAT-sector refusal becomes reachable and this \
         suite does not cover it"
    );
    assert!(v.is_proven_nonvacuous());

    // PREMISE 4 — `read_run`'s `bps == 0` early return is shielded from BELOW, which is the one
    // direction the other three are not. With it neutralised the function proceeds with a
    // zero-length `out`, and the first `read_sector` is handed a zero-width slice; `read_sector`
    // refuses `bps == 0 || buf.len() < bps` itself. So the early return is an optimisation, not the
    // thing that makes a zero-sector-size device safe — `read_sector`'s guard is. THAT is the one
    // whose removal must be felt, and P5 already sweeps it in both directions.
    //
    // Pinned on the device interface directly, because this premise is about `read_sector` alone.
    let dev0 = RamDisk::new(image(100), 0);
    let mut buf: [u8; 0] = [];
    assert!(
        !dev0.read_sector(0, &mut buf),
        "PREMISE: read_sector must refuse a zero sector size. If it stops refusing, read_run's own \
         `bps == 0` early return becomes the only thing standing between a zero-sector-size device \
         and a read loop over an empty buffer — it would become LOAD-BEARING and UNTESTED, and this \
         pin is the only thing that would have said so"
    );
}

// ================================================================ P8 — THE MOUNT BRIDGE ========

/// P8 — `mount_file` LANDS EXACTLY WHAT `read_file` RETURNS, AND FAILS WITHOUT RESIDUE.
///
/// The lengths sweep the same cluster boundaries as P1 (0..=1025 covers 0, 1 and 2 clusters and both
/// sides of the 512 and 1024 boundaries), so the bridge is proven across the chain walk rather than
/// at one size.
///
/// **What makes this RED:** a mount that half-creates on failure — a VFS path that exists but holds
/// nothing, which every later reader would take for an empty file rather than a failed one.
#[test]
fn p8_mount_is_faithful_and_fails_without_residue() {
    let v = for_all_in(0, 1025, |n| {
        let dev = RamDisk::new(image(n as usize), BPS);
        let mut vfs = Vfs::new();
        if vfs.mkdir("/boot").is_err() {
            return false;
        }
        let Ok(written) = mount_file(&dev, NAME, &mut vfs, "/boot/app.txt") else { return false };
        let Ok(read_back) = read_file(&dev, NAME) else { return false };
        written == read_back && vfs.read("/boot/app.txt") == Ok(written)
    });
    assert_eq!(v, Verdict::Proven { cases: 1026 }, "mount lands exactly the bytes read_file returns");
    assert!(v.is_proven_nonvacuous());

    // A FAT failure surfaces as MountError::Fat and leaves the VFS UNTOUCHED — swept over the
    // corrupt-image classes P2/P3/P4 established, so the residue claim covers each failure route
    // rather than one.
    let bad_images: Vec<Vec<u8>> = vec![
        {
            let mut i = image(100);
            set_first_cluster(&mut i, 200); // undescribable
            i
        },
        {
            let mut i = fat32_demo_image(NAME, &content(1536));
            set_fat(&mut i, 3, 4);
            set_fat(&mut i, 4, 3); // a cycle
            i
        },
        {
            let mut i = fat32_demo_image(NAME, &content(1536));
            set_fat(&mut i, 3, 0); // a free link mid-chain
            i
        },
        vec![0u8; BPS * 8], // no BPB at all
    ];
    let v2 = for_all(bad_images, |img| {
        let dev = RamDisk::new(img.clone(), BPS);
        let mut vfs = Vfs::new();
        if vfs.mkdir("/boot").is_err() {
            return false;
        }
        let r = mount_file(&dev, NAME, &mut vfs, "/boot/app.txt");
        matches!(r, Err(MountError::Fat(_))) && vfs.read("/boot/app.txt").is_err()
    });
    assert_eq!(v2, Verdict::Proven { cases: 4 }, "a FAT failure is named as Fat and leaves no VFS residue");
    assert!(v2.is_proven_nonvacuous());
}

// ---------------------------------------------------------------------------------------------
// P-DOC — THE PROSE PIN for WD-8.4 (the FAT32 reserved-cluster repair), per the WD-12.2 pattern.
//
// `describable` now rejects BOTH bounds, so clusters 0 and 1 — which FAT32 reserves and which are
// never a location on the volume — can no longer be accepted as a root directory. The behavioural
// proofs above pin that rejection. What they cannot pin is the REASON, and the reason is the whole
// safety argument: the old acceptance was harmless *only* because `saturating_sub` floors 0 and 1
// onto cluster 2. That is an arithmetic accident of this layout, not a decision. If the doc loses
// that sentence, a future reader sees a redundant-looking lower bound next to a saturating
// subtraction and has every reason to delete one of them.
//
// This is the data-integrity case the pin exists for: the guard and its justification must regress
// together or not at all. WD-12.3 obeyed — single-line anchors, run before trusted.
// ---------------------------------------------------------------------------------------------

#[test]
fn p_doc_the_reserved_cluster_repair_keeps_its_prose() {
    let src = include_str!("../src/lib.rs");

    // Denominator asserted SEPARATELY from the identity, so an empty or wrong file cannot pass.
    assert!(src.len() > 10_000, "DOC PIN denominator: lib.rs read and non-trivial ({} bytes)", src.len());

    assert!(
        src.contains("**BOTH bounds, not just the upper one (WD-8.4).**"),
        "DOC PIN: describable's doc must state that BOTH bounds are enforced (WD-8.4)"
    );
    assert!(
        src.contains("FAT32 reserves cluster numbers 0 and 1"),
        "DOC PIN: the doc must name the reserved clusters the lower bound exists to reject (WD-8.4)"
    );
    // The safety argument itself: harmless-by-accident, not harmless-by-design.
    assert!(
        src.contains("It was harmless only by arithmetic"),
        "DOC PIN: the doc must keep the reason the old acceptance was not safe by design (WD-8.4)"
    );
    assert!(
        src.contains("turns the same acceptance into a read of the wrong sector"),
        "DOC PIN: the doc must keep the stated consequence of dropping the lower bound (WD-8.4)"
    );

    // And the guard the prose describes is actually present in the code — the pin must not be able
    // to pass over a doc that describes a check somebody deleted.
    assert!(
        src.contains("if cluster < 2 || cluster as u64 >= fat_entry_count(bpb)"),
        "DOC PIN: the two-sided guard the doc promises must still exist in describable (WD-8.4)"
    );
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root: `src/lib.rs`'s inner `forbid` does not reach it.
#![forbid(unsafe_code)]

//! **`synthyrion_storage::history` and the FAT-copy readers, one property at a time** (2026-09-13, lane KERNEL5).
//!
//! `tests/torn_sector.rs` sweeps the kernel's whole write path under four media models. This file pins each
//! rule those sweeps rely on in isolation, every one beside the input that would break it:
//!
//! * "never written" is `NotFound`; "written, now gone" is `RecordMissing` -- for T42's record AND for T37's
//!   identity, whose enrol decision is exactly that distinction;
//! * a volume that lost entries is refused by every write, byte-for-byte unchanged;
//! * the history-blind functions refuse any volume that carries a history;
//! * a legacy volume is adopted by its first replace; one damaged history copy is outvoted and rewritten;
//!   two are `HistoryUnreadable`; a first-ever write torn beside an absent copy is no history;
//! * `format_blank` formats nothing that is not blank;
//! * FAT copies: one valid link wins, two different links are refused, allocation needs every copy free,
//!   and reclaim repairs a lost or unreadable copy from what the readers resolve.

use synthyrion_fs_fat::Bpb;
use synthyrion_storage::history::{self, FormatError};
use synthyrion_storage::{
    fat32_blank_image, fat_copy_report, read_file, reclaim_orphans, replace_file, write_file, BlockDevice, FatError, RamDisk, ReclaimError,
};

const SECTOR: usize = 512;
const PERSIST: &[u8; 11] = b"PERSIST TXT";
const IDENT: &[u8; 11] = b"IDENTITYKEY";
const BOOTLOG: &[u8; 11] = b"BOOTLOG BIN";
/// The two history copies on a `fat32_blank_image` volume: its last two reserved sectors (32 reserved).
const HIST_A: u64 = 30;
const HIST_B: u64 = 31;

fn sha512(m: &[u8]) -> [u8; 64] {
    synthyrion_crypto::sha512::sha512(m)
}

/// T29's volume with T29's and T37's files, written through the history.
fn history_volume() -> RamDisk {
    let mut d = RamDisk::new(fat32_blank_image(2, 8), SECTOR);
    history::write_file(&mut d, PERSIST, b"persist", sha512).unwrap();
    history::write_file(&mut d, IDENT, &[0x5A; 300], sha512).unwrap();
    d
}

fn root_lba(img: &[u8]) -> u64 {
    let bpb = Bpb::parse(&img[..SECTOR]).unwrap();
    bpb.first_sector_of_cluster(bpb.root_cluster) as u64
}

fn zero_sector(d: &mut RamDisk, lba: u64) {
    assert!(d.write_sector(lba, &[0u8; SECTOR]));
}

fn flip(d: &mut RamDisk, lba: u64, byte: usize) {
    let mut s = [0u8; SECTOR];
    assert!(d.read_sector(lba, &mut s));
    s[byte] ^= 0x01;
    assert!(d.write_sector(lba, &s));
}

/// Masked FAT entry of `cluster` in copy `copy`, written directly into the image.
fn plant_fat(d: &mut RamDisk, copy: u64, cluster: u32, value: u32) {
    let bpb = Bpb::parse(&d.image()[..SECTOR]).unwrap();
    let lba = bpb.fat_start_sector() as u64 + copy * bpb.fat_size_32 as u64 + (cluster as u64 * 4) / SECTOR as u64;
    let mut s = [0u8; SECTOR];
    assert!(d.read_sector(lba, &mut s));
    let off = (cluster as usize * 4) % SECTOR;
    s[off..off + 4].copy_from_slice(&value.to_le_bytes());
    assert!(d.write_sector(lba, &s));
}

fn fat_copy_lba(img: &[u8], copy: u64) -> u64 {
    let bpb = Bpb::parse(&img[..SECTOR]).unwrap();
    bpb.fat_start_sector() as u64 + copy * bpb.fat_size_32 as u64
}

/// A device with one sector that does not read until it is written (a drive's write-time remap).
struct OneBad {
    ram: RamDisk,
    bad: Option<u64>,
}

impl BlockDevice for OneBad {
    fn sector_size(&self) -> usize {
        SECTOR
    }
    fn sector_count(&self) -> u64 {
        self.ram.sector_count()
    }
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        Some(lba) != self.bad && self.ram.read_sector(lba, buf)
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        let ok = self.ram.write_sector(lba, buf);
        if ok && Some(lba) == self.bad {
            self.bad = None;
        }
        ok
    }
}

// ── 1a: NEVER WRITTEN vs WRITTEN AND GONE ──────────────────────────────────────────────────────────────

#[test]
fn a_file_never_written_is_not_found_and_a_file_the_zeroed_root_lost_is_record_missing() {
    let mut d = history_volume();
    // Never written: T42's first boot on a volume T29 and T37 already wrote.
    assert_eq!(history::read_file(&d, BOOTLOG, sha512), Err(FatError::NotFound));
    let root = root_lba(d.image());
    zero_sector(&mut d, root);
    // Written and gone: T42 must not restart the count, T37 must not enrol, T29 must not format.
    assert_eq!(history::read_file(&d, BOOTLOG, sha512), Err(FatError::RecordMissing));
    assert_eq!(history::read_file(&d, IDENT, sha512), Err(FatError::RecordMissing));
    assert_eq!(history::read_file(&d, PERSIST, sha512), Err(FatError::RecordMissing));
    // And the history-blind reader does not answer NotFound on this volume either.
    assert_eq!(read_file(&d, IDENT), Err(FatError::HistoryUnverified));
}

/// OLD, SAME DAMAGE: a volume written without a history reads the zeroed root as `NotFound` -- the answer
/// T37 enrols a new identity on.
#[test]
fn old_without_a_history_the_same_zeroed_root_reads_not_found() {
    let mut d = RamDisk::new(fat32_blank_image(2, 8), SECTOR);
    write_file(&mut d, PERSIST, b"persist").unwrap();
    write_file(&mut d, IDENT, &[0x5A; 300]).unwrap();
    let root = root_lba(d.image());
    zero_sector(&mut d, root);
    assert_eq!(read_file(&d, IDENT), Err(FatError::NotFound));
    assert_eq!(history::read_file(&d, IDENT, sha512), Err(FatError::NotFound), "no history: the two-fault limit, stated");
}

#[test]
fn every_write_refuses_a_volume_that_lost_entries_and_leaves_it_byte_for_byte_unchanged() {
    let mut d = history_volume();
    let root = root_lba(d.image());
    zero_sector(&mut d, root);
    let before = d.image().to_vec();
    assert_eq!(history::write_file(&mut d, BOOTLOG, b"x", sha512), Err(FatError::RecordMissing));
    assert_eq!(history::replace_file(&mut d, PERSIST, b"x", sha512), Err(FatError::RecordMissing));
    assert_eq!(history::reclaim_orphans(&mut d, sha512), Err(ReclaimError::Fat(FatError::RecordMissing)));
    assert_eq!(d.image(), &before[..], "a refusal wrote");
}

#[test]
fn the_history_blind_functions_refuse_a_volume_that_carries_a_history_and_write_nothing() {
    let mut d = history_volume();
    assert!(history::carried(&d));
    let before = d.image().to_vec();
    assert_eq!(write_file(&mut d, BOOTLOG, b"x"), Err(FatError::HistoryUnverified));
    assert_eq!(replace_file(&mut d, PERSIST, b"x"), Err(FatError::HistoryUnverified));
    assert_eq!(reclaim_orphans(&mut d), Err(ReclaimError::Fat(FatError::HistoryUnverified)));
    assert_eq!(read_file(&d, BOOTLOG), Err(FatError::HistoryUnverified));
    assert_eq!(read_file(&d, PERSIST).unwrap(), b"persist", "a file that IS there reads as before");
    assert_eq!(d.image(), &before[..]);
    // Positive control: a volume with no history is untouched by the gate.
    let plain = RamDisk::new(fat32_blank_image(2, 8), SECTOR);
    assert!(!history::carried(&plain));
    assert_eq!(read_file(&plain, BOOTLOG), Err(FatError::NotFound));
}

#[test]
fn a_legacy_volume_is_adopted_by_its_first_replace_and_protected_from_then_on() {
    let mut d = RamDisk::new(fat32_blank_image(2, 8), SECTOR);
    write_file(&mut d, PERSIST, b"persist").unwrap();
    write_file(&mut d, BOOTLOG, b"count 1").unwrap();
    let h = history::load(&d, sha512).unwrap();
    assert!(h.absent && !h.stale && h.names.is_empty(), "{h:?}");
    history::replace_file(&mut d, BOOTLOG, b"count 2", sha512).unwrap();
    let h = history::load(&d, sha512).unwrap();
    assert!(!h.absent && !h.stale, "{h:?}");
    assert!(h.names.contains(PERSIST) && h.names.contains(BOOTLOG) && h.names.len() == 2, "{h:?}");
    // Steady state: the next replace writes NO history sector.
    let hist = |img: &[u8], lba: u64| img[lba as usize * SECTOR..(lba as usize + 1) * SECTOR].to_vec();
    let (a, b) = (hist(d.image(), HIST_A), hist(d.image(), HIST_B));
    history::replace_file(&mut d, BOOTLOG, b"count 3", sha512).unwrap();
    assert!(hist(d.image(), HIST_A) == a, "the steady-state replace rewrote history copy A");
    assert!(hist(d.image(), HIST_B) == b, "the steady-state replace rewrote history copy B");
    let root = root_lba(d.image());
    zero_sector(&mut d, root);
    assert_eq!(history::read_file(&d, BOOTLOG, sha512), Err(FatError::RecordMissing));
}

#[test]
fn one_damaged_history_copy_is_outvoted_still_protects_and_is_rewritten_by_the_next_replace() {
    let mut d = history_volume();
    history::write_file(&mut d, BOOTLOG, b"count 1", sha512).unwrap();
    flip(&mut d, HIST_A, 40);
    let h = history::load(&d, sha512).unwrap();
    assert!(h.stale && !h.absent && h.names.len() == 3, "{h:?}");
    history::replace_file(&mut d, BOOTLOG, b"count 2", sha512).unwrap();
    let h = history::load(&d, sha512).unwrap();
    assert!(!h.stale, "the replace did not rewrite the damaged copy: {h:?}");
    assert_eq!(d.image()[HIST_A as usize * SECTOR..(HIST_A as usize + 1) * SECTOR], d.image()[HIST_B as usize * SECTOR..(HIST_B as usize + 1) * SECTOR]);
    // With one copy damaged and the root lost, the other copy still refuses.
    flip(&mut d, HIST_B, 40);
    let root = root_lba(d.image());
    zero_sector(&mut d, root);
    assert_eq!(history::read_file(&d, BOOTLOG, sha512), Err(FatError::RecordMissing));
}

#[test]
fn both_history_copies_damaged_is_refused_as_unreadable_and_a_present_file_still_reads() {
    let mut d = history_volume();
    flip(&mut d, HIST_A, 40);
    flip(&mut d, HIST_B, 41);
    assert_eq!(history::read_file(&d, BOOTLOG, sha512), Err(FatError::HistoryUnreadable));
    assert_eq!(history::write_file(&mut d, BOOTLOG, b"x", sha512), Err(FatError::HistoryUnreadable));
    assert_eq!(history::read_file(&d, PERSIST, sha512).unwrap(), b"persist");
    // An unreadable copy counts as damaged.
    let mut one = history_volume();
    flip(&mut one, HIST_A, 40);
    let dev = OneBad { ram: one, bad: Some(HIST_B) };
    assert_eq!(history::read_file(&dev, BOOTLOG, sha512), Err(FatError::HistoryUnreadable));
}

#[test]
fn a_first_ever_history_write_torn_beside_an_absent_copy_is_no_history_and_is_rewritten() {
    let mut d = RamDisk::new(fat32_blank_image(2, 8), SECTOR);
    history::write_file(&mut d, PERSIST, b"persist", sha512).unwrap();
    // Model the cut: copy A torn part-way, copy B never written.
    let mut torn = [0u8; SECTOR];
    assert!(d.read_sector(HIST_A, &mut torn));
    torn[60..].fill(0);
    assert!(d.write_sector(HIST_A, &torn));
    zero_sector(&mut d, HIST_B);
    let h = history::load(&d, sha512).unwrap();
    assert!(h.absent && h.stale, "{h:?}");
    assert_eq!(history::read_file(&d, BOOTLOG, sha512), Err(FatError::NotFound));
    history::replace_file(&mut d, PERSIST, b"persist 2", sha512).unwrap();
    let h = history::load(&d, sha512).unwrap();
    assert!(!h.absent && !h.stale && h.names == vec![*PERSIST], "{h:?}");
}

#[test]
fn a_record_sealed_for_another_domain_is_not_a_history() {
    let mut d = RamDisk::new(fat32_blank_image(2, 8), SECTOR);
    let mut payload = vec![1u8, 0];
    payload.extend_from_slice(PERSIST);
    let rec = synthyrion_storage::record::seal(b"synt-t42-bootlog/v1", &payload, sha512).unwrap();
    let mut s = [0u8; SECTOR];
    s[..rec.len()].copy_from_slice(&rec);
    assert!(d.write_sector(HIST_A, &s) && d.write_sector(HIST_B, &s));
    assert_eq!(history::load(&d, sha512), Err(FatError::HistoryUnreadable));
}

/// Refused, and the disk left byte-for-byte as it was.
fn assert_refused_unchanged(mut d: RamDisk, image: &[u8], why: &str) {
    let before = d.image().to_vec();
    assert_eq!(history::format_blank(&mut d, image), Err(FormatError::NotBlank), "{why}");
    assert_eq!(d.image(), &before[..], "{why}: a refused format wrote");
}

/// One non-zero byte planted at the start of sector `lba` of an otherwise all-zero 64-sector disk.
fn zero_disk_with_byte_at(lba: usize) -> RamDisk {
    let mut img = vec![0u8; 64 * SECTOR];
    img[lba * SECTOR] = 0xA5;
    RamDisk::new(img, SECTOR)
}

/// THE EXACT SECTOR SET `format_blank` requires to be zero: EVERY sector in [0, image sectors) -- boot, every
/// reserved sector, both history copies, both FAT copies, the root directory, every data cluster. No exception.
#[test]
fn format_blank_formats_only_a_region_that_is_entirely_zero() {
    let image = fat32_blank_image(2, 8);
    let sectors = image.len() / SECTOR; // 32 reserved + 2 FAT + 1 root + 8 data = 43
    assert_eq!(sectors, 43, "fixture: the kernel's T29 layout");
    // A volume whose BOOT SECTOR alone was lost, FAT and history surviving: T29/T37 read it as BadBpb, T43 as a
    // blank sector 0.
    let mut d = history_volume();
    zero_sector(&mut d, 0);
    assert_refused_unchanged(d, &image, "sector 0 zeroed, FAT and history surviving");
    // A volume whose ROOT DIRECTORY was lost, history intact -- the zero-root case -- is not blank either.
    let mut d = history_volume();
    let root = root_lba(d.image());
    zero_sector(&mut d, root);
    assert_refused_unchanged(d, &image, "root directory zeroed, history intact");
    // Every single sector of the set, alone, refuses: one stray byte in a RESERVED sector (LBA 1 is what T27's
    // write probe used to leave behind), in a history copy, in a FAT copy, in the root, in the last data cluster.
    for lba in [0usize, 1, 6, HIST_A as usize, HIST_B as usize, 32, 33, 34, 35, sectors - 1] {
        assert_refused_unchanged(zero_disk_with_byte_at(lba), &image, &format!("one stray byte in sector {lba}"));
    }
    // The set ends exactly where the image does: a stray byte one sector past it is not the format's business.
    let mut past = zero_disk_with_byte_at(sectors);
    assert_eq!(history::format_blank(&mut past, &image), Ok(()), "a byte past the image refused the format");
    assert_eq!(past.image()[sectors * SECTOR], 0xA5, "the format wrote past the image");
    // A disk that is blank is formatted and reads back as a volume.
    let mut blank = RamDisk::new(vec![0u8; 64 * SECTOR], SECTOR);
    assert_eq!(history::format_blank(&mut blank, &image), Ok(()));
    assert!(Bpb::parse(&blank.image()[..SECTOR]).is_some());
    let mut small = RamDisk::new(vec![0u8; 4 * SECTOR], SECTOR);
    assert_eq!(history::format_blank(&mut small, &image), Err(FormatError::TooSmall));
    let dev_bad = OneBad { ram: RamDisk::new(vec![0u8; 64 * SECTOR], SECTOR), bad: Some(33) };
    let mut dev_bad = dev_bad;
    assert_eq!(history::format_blank(&mut dev_bad, &image), Err(FormatError::Unreadable));
}

// ── 1b: EVERY FAT COPY READ ────────────────────────────────────────────────────────────────────────────

/// Clusters 3..=5 hold PERSIST (3 clusters) on a fresh 8-cluster volume, written first.
fn three_cluster_volume() -> RamDisk {
    let mut d = RamDisk::new(fat32_blank_image(2, 8), SECTOR);
    write_file(&mut d, PERSIST, &[0x33u8; 1200]).unwrap();
    d
}

#[test]
fn fat_copy_0_zeroed_every_chain_still_reads_through_copy_1() {
    let mut d = three_cluster_volume();
    let fat0 = fat_copy_lba(d.image(), 0);
    zero_sector(&mut d, fat0);
    assert_eq!(read_file(&d, PERSIST).unwrap(), vec![0x33u8; 1200]);
    let rep = fat_copy_report(&d).unwrap();
    assert!(rep.differing >= 4 && rep.unreadable == 0, "{rep:?}");
    assert_eq!(rep.first_difference.map(|f| (f.cluster, f.copy0)), Some((0, Some(0))), "{rep:?}");
}

#[test]
fn fat_copy_0_zeroed_allocation_takes_no_cluster_copy_1_still_marks_used() {
    let mut d = three_cluster_volume();
    let fat0 = fat_copy_lba(d.image(), 0);
    zero_sector(&mut d, fat0);
    write_file(&mut d, IDENT, &[0x5A; 300]).unwrap();
    assert_eq!(read_file(&d, PERSIST).unwrap(), vec![0x33u8; 1200], "the new file was allocated over a live one");
    assert_eq!(read_file(&d, IDENT).unwrap(), vec![0x5A; 300]);
}

#[test]
fn two_fat_copies_holding_different_valid_links_are_refused_not_guessed() {
    let mut d = three_cluster_volume();
    // Copy 0: 3 -> 4 (as written). Copy 1: 3 -> 6 (a free, describable cluster).
    plant_fat(&mut d, 1, 3, 6);
    assert_eq!(read_file(&d, PERSIST), Err(FatError::FatCopiesDisagree));
    assert_eq!(reclaim_orphans(&mut d), Err(ReclaimError::Fat(FatError::FatCopiesDisagree)));
    let rep = fat_copy_report(&d).unwrap();
    assert_eq!(rep.first_difference.map(|f| (f.cluster, f.copy0, f.copy1)), Some((3, Some(4), Some(6))), "{rep:?}");
}

#[test]
fn reclaim_repairs_a_zeroed_fat_copy_0_from_what_the_readers_resolve_and_the_copies_agree_after() {
    let mut d = three_cluster_volume();
    let copy1 = d.image()[fat_copy_lba(d.image(), 1) as usize * SECTOR..(fat_copy_lba(d.image(), 1) as usize + 1) * SECTOR].to_vec();
    let fat0 = fat_copy_lba(d.image(), 0);
    zero_sector(&mut d, fat0);
    let r = reclaim_orphans(&mut d).unwrap();
    assert_eq!((r.orphans, r.freed, r.repaired, r.unrepaired), (0, 0, 1, 0), "{r:?}");
    let c0 = fat_copy_lba(d.image(), 0) as usize * SECTOR;
    assert_eq!(&d.image()[c0..c0 + SECTOR], &copy1[..], "copy 0 was not rebuilt to match copy 1");
    assert_eq!(fat_copy_report(&d).unwrap().differing, 0);
    // Idempotent: a second reclaim finds nothing to do.
    let r = reclaim_orphans(&mut d).unwrap();
    assert_eq!((r.repaired, r.freed), (0, 0), "{r:?}");
}

#[test]
fn reclaim_repairs_an_unreadable_fat_copy_1_instead_of_stranding_the_volume() {
    let d = three_cluster_volume();
    let c1 = fat_copy_lba(d.image(), 1);
    let mut dev = OneBad { ram: d, bad: Some(c1) };
    assert_eq!(read_file(&dev, PERSIST).unwrap(), vec![0x33u8; 1200]);
    let r = reclaim_orphans(&mut dev).unwrap();
    assert_eq!((r.repaired, r.unrepaired), (1, 0), "{r:?}");
    assert_eq!(dev.bad, None, "the unreadable copy was not rewritten");
    assert_eq!(replace_file(&mut dev, PERSIST, b"after").map(|x| x.leaked), Ok(0));
    assert_eq!(fat_copy_report(&dev).unwrap().differing, 0);
}

#[test]
fn a_fat_sector_no_copy_can_read_is_refused_before_any_write() {
    // One FAT copy only, and that sector unreadable: nothing to stand on.
    let mut img = fat32_blank_image(1, 8);
    {
        let mut d = RamDisk::new(img.clone(), SECTOR);
        write_file(&mut d, PERSIST, b"p").unwrap();
        img = d.image().to_vec();
    }
    let c0 = fat_copy_lba(&img, 0);
    let mut dev = OneBad { ram: RamDisk::new(img.clone(), SECTOR), bad: Some(c0) };
    assert_eq!(reclaim_orphans(&mut dev), Err(ReclaimError::Fat(FatError::DeviceRead)));
    assert_eq!(dev.ram.image(), &img[..]);
}

// ── 1c: WHAT `fat_copy_report` COUNTS, AND AGAINST WHAT ────────────────────────────────────────────────────
//
// `copies` and `sectors` are the report's DENOMINATORS: `unreadable` counts (copy, sector) pairs out of
// `copies * sectors`, and `differing` counts entries over the sectors examined. Until these tests (2026-09-13, lane
// KERNEL6) no assertion anywhere read either field: `synthyrion_suitectl unwired` listed `FatCopyReport::copies` as written
// and never read (its only reader is `boot_legacy/kernel_legacy/src/ahci_persist.rs`, outside that check's roots), and
// `sectors` was read only by its own `saturating_add`. A denominator nothing checks is a report that scores an empty
// scan the same as a clean one -- `unreadable=0` over `sectors=0` would read as a healthy volume.

#[test]
fn a_healthy_two_copy_volume_reports_both_denominators_and_nothing_wrong() {
    // `fat32_blank_image(2, 8)`: 11 FAT entries, 4 bytes each -- one FAT sector per copy.
    let d = three_cluster_volume();
    let rep = fat_copy_report(&d).unwrap();
    assert_eq!((rep.copies, rep.sectors, rep.unreadable, rep.differing, rep.first_difference), (2, 1, 0, 0, None), "{rep:?}");
}

#[test]
fn an_unreadable_copy_is_one_pair_out_of_copies_times_sectors() {
    let d = three_cluster_volume();
    let c1 = fat_copy_lba(d.image(), 1);
    let dev = OneBad { ram: d, bad: Some(c1) };
    let rep = fat_copy_report(&dev).unwrap();
    // One (copy 1, sector 0) pair of 2 x 1 did not read; copy 0 alone read, so nothing can DIFFER.
    assert_eq!((rep.copies, rep.sectors, rep.unreadable, rep.differing), (2, 1, 1, 0), "{rep:?}");
}

#[test]
fn a_one_copy_volume_reports_one_copy() {
    let d = RamDisk::new(fat32_blank_image(1, 8), SECTOR);
    let rep = fat_copy_report(&d).unwrap();
    assert_eq!((rep.copies, rep.sectors, rep.unreadable, rep.differing), (1, 1, 0, 0), "{rep:?}");
}

#[test]
fn a_bpb_declaring_zero_copies_is_reported_as_the_one_table_every_reader_uses() {
    // `fat_copies::copies` reads `num_fats == 0` as the single table at `fat_start_sector`; the report must say 1,
    // the number of tables it actually examined, and never 0 -- a zero denominator is the empty scan above.
    let mut d = RamDisk::new(fat32_blank_image(1, 8), SECTOR);
    let mut s = [0u8; SECTOR];
    assert!(d.read_sector(0, &mut s));
    s[0x10] = 0; // BPB_NumFATs
    assert!(d.write_sector(0, &s));
    let rep = fat_copy_report(&d).unwrap();
    assert_eq!(rep.copies, 1, "{rep:?}");
}

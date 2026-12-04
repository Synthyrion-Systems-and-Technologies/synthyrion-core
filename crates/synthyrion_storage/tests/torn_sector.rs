// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root: `src/lib.rs`'s inner `forbid` does not reach it.
#![forbid(unsafe_code)]

//! **A sector torn in the middle of its write, a write cache that loses what it acknowledged, and a sector
//! that comes back ZEROED or UNREADABLE -- what T42's boot record reads back after each.**
//!
//! # The gap this closes (2026-09-13, lane KERNEL)
//!
//! `tests/replace_file_atomic.rs` cuts the power BETWEEN operations, and `proofs/h3_crash_sweep.sh` kills
//! QEMU between AHCI commands. Neither can produce a sector that is HALF written: a QEMU kill lands between
//! completed commands, and `CutDisk` writes whole sectors. `replace_file`'s own doc says so -- "Sector-write
//! atomicity is ASSUMED" -- and nothing tested what happens when the assumption is false. This file does.
//!
//! # The media models, each applied at EVERY operation boundary of one kernel boot's write path
//!
//! The write path is exactly the kernel's (`ahci.rs`, `persist_record_on` step 1b and 2): reclaim orphans,
//! then replace the next sealed record. At each cut, the writes the drive had ACKNOWLEDGED but not yet
//! flushed, plus the ONE write it was executing when the power went (the "in-flight" write), are resolved
//! onto the media under one of four models:
//!
//! * `CacheSubset` -- every subset of the acknowledged-unflushed writes reached the media, and no other.
//! * `TornWrite` -- one victim is TORN: its first `k` bytes are new and the rest are whatever the media held,
//!   for EVERY `k` in 1..512; the other unflushed writes all landed, or none did.
//! * `ZeroedSector` -- the victim sector reads back as zeros (an FTL that lost its mapping).
//! * `UnreadableSector` -- the victim sector fails to read (a torn write whose sector ECC no longer matches).
//!
//! # Two APIs over the same cuts -- the paired OLD / NEW proof
//!
//! * `Api::Raw` -- the history-blind functions in the crate root, on a volume built without a history: the
//!   path the kernel took before 2026-09-13 (lane KERNEL5).
//! * `Api::History` -- `synthyrion_storage::history`, on a volume built through it: the path the kernel takes now.
//!
//! # What is asserted about the NEXT boot, which reads the record exactly as the kernel does
//!
//! A record that opens is the count it carries; a record that does not open, or a volume that does not read,
//! is REFUSED and left as found; and `NotFound` is FRESH -- the kernel starts again at count 1, T37 enrols a
//! new identity. So after any cut the next boot must read the OLD count, the NEW count, or REFUSE. `Fresh` or
//! any other count is a SILENTLY WRONG record.
//!
//! # The measurement this file pinned first (f51e8ca16, HEAD before lane KERNEL5)
//!
//! `(settled, old, new, refused, wrong, acked_but_old, collateral, stuck)`, with collateral then meaning "does
//! not read back as written" (refusals included):
//!
//! * ZeroedSector `(32, 12, 4, 12, 4, 0, 16, 0)` -- FAT copy 0 zeroed broke every chain (copy 1 intact, never
//!   read); the root directory zeroed read `NotFound` -> count 1 (4 WRONG).
//! * UnreadableSector `(32, 12, 4, 16, 0, 0, 16, 8)` -- the same, plus FAT copy 1 unreadable stranded the
//!   volume: the record read and the boot after could never commit (8 STUCK).

use synthyrion_storage::{fat32_blank_image, history, read_file, reclaim_orphans, record, replace_file, write_file, BlockDevice, FatError, RamDisk};

const SECTOR: usize = 512;
/// The kernel's names and domain, verbatim from `boot_legacy/kernel_legacy/src/ahci.rs`.
const BOOTLOG: &[u8; 11] = b"BOOTLOG BIN";
const DOMAIN: &[u8] = b"synt-t42-bootlog/v1";
const PERSIST: &[u8; 11] = b"PERSIST TXT";
const PERSIST_BYTES: &[u8] = b"SYNT-AHCI-FAT-PERSIST-PROOF-2026-08-30";
const IDENT: &[u8; 11] = b"IDENTITYKEY";
const IDENT_BYTES: [u8; 300] = [0x5A; 300];
/// The boot count the volume holds before the cut boot runs.
const N: u64 = 5;

fn sha512(m: &[u8]) -> [u8; 64] {
    synthyrion_crypto::sha512::sha512(m)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Api {
    Raw,
    History,
}

fn api_read(api: Api, dev: &dyn BlockDevice, name: &[u8; 11]) -> Result<Vec<u8>, FatError> {
    match api {
        Api::Raw => read_file(dev, name),
        Api::History => history::read_file(dev, name, sha512),
    }
}

fn api_write(api: Api, dev: &mut dyn BlockDevice, name: &[u8; 11], content: &[u8]) -> Result<(), FatError> {
    match api {
        Api::Raw => write_file(dev, name, content),
        Api::History => history::write_file(dev, name, content, sha512),
    }
}

fn api_replace(api: Api, dev: &mut dyn BlockDevice, content: &[u8]) -> bool {
    match api {
        Api::Raw => replace_file(dev, BOOTLOG, content).is_ok(),
        Api::History => history::replace_file(dev, BOOTLOG, content, sha512).is_ok(),
    }
}

fn api_reclaim(api: Api, dev: &mut dyn BlockDevice) -> bool {
    match api {
        Api::Raw => reclaim_orphans(dev).is_ok(),
        Api::History => history::reclaim_orphans(dev, sha512).is_ok(),
    }
}

/// The kernel's payload: count (u64 LE) then the digest of the record it replaced.
fn bootlog(count: u64, prev: &[u8; 64]) -> Vec<u8> {
    let mut p = [0u8; 72];
    p[..8].copy_from_slice(&count.to_le_bytes());
    p[8..].copy_from_slice(prev);
    record::seal(DOMAIN, &p, sha512).expect("a 72-byte payload seals")
}

fn digest_of(rec: &[u8]) -> [u8; 64] {
    let mut d = [0u8; 64];
    d.copy_from_slice(&rec[rec.len() - 64..]);
    d
}

/// T29's 8-cluster volume with T29's file, a one-cluster stand-in for T37's identity record, and the boot
/// record advanced to count `N` by the same calls the kernel makes, through `api`.
fn volume_at_count_n(api: Api) -> (Vec<u8>, Vec<u8>) {
    let mut d = RamDisk::new(fat32_blank_image(2, 8), SECTOR);
    api_write(api, &mut d, PERSIST, PERSIST_BYTES).unwrap();
    api_write(api, &mut d, IDENT, &IDENT_BYTES).unwrap();
    let mut rec = bootlog(1, &[0u8; 64]);
    api_write(api, &mut d, BOOTLOG, &rec).unwrap();
    for c in 2..=N {
        rec = bootlog(c, &digest_of(&rec));
        assert!(api_replace(api, &mut d, &rec), "{api:?}: fixture replace to count {c}");
    }
    assert_eq!(history::carried(&d), api == Api::History, "{api:?}: the fixture's history is not what the arm claims");
    (d.image().to_vec(), rec)
}

// ── THE DEVICE UNDER THE CUT ───────────────────────────────────────────────────────────────────────────

struct CutDisk {
    durable: Vec<u8>,
    pending: Vec<(u64, Vec<u8>)>,
    inflight: Option<(u64, Vec<u8>)>,
    budget: usize,
    ops: usize,
    cut: bool,
}

impl CutDisk {
    fn new(image: Vec<u8>, budget: usize) -> Self {
        CutDisk { durable: image, pending: Vec::new(), inflight: None, budget, ops: 0, cut: false }
    }
    fn spend(&mut self) -> bool {
        if self.cut {
            return false;
        }
        if self.ops >= self.budget {
            self.cut = true;
            return false;
        }
        self.ops += 1;
        true
    }
}

impl BlockDevice for CutDisk {
    fn sector_size(&self) -> usize {
        SECTOR
    }
    fn sector_count(&self) -> u64 {
        (self.durable.len() / SECTOR) as u64
    }
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        if self.cut || lba >= self.sector_count() || buf.len() < SECTOR {
            return false; // the power is out: nothing reads either
        }
        if let Some((_, d)) = self.pending.iter().rev().find(|(l, _)| *l == lba) {
            buf[..SECTOR].copy_from_slice(d);
            return true;
        }
        let o = lba as usize * SECTOR;
        buf[..SECTOR].copy_from_slice(&self.durable[o..o + SECTOR]);
        true
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        if lba >= self.sector_count() || buf.len() < SECTOR {
            return false;
        }
        let was_cut = self.cut;
        if !self.spend() {
            if !was_cut {
                // The power went DURING this write: it is the one the drive was executing.
                self.inflight = Some((lba, buf[..SECTOR].to_vec()));
            }
            return false;
        }
        self.pending.push((lba, buf[..SECTOR].to_vec()));
        true
    }
    fn flush(&mut self) -> bool {
        if !self.spend() {
            return false;
        }
        for (lba, d) in core::mem::take(&mut self.pending) {
            let o = lba as usize * SECTOR;
            self.durable[o..o + SECTOR].copy_from_slice(&d);
        }
        true
    }
}

// ── WHAT THE MEDIA HOLDS AFTER THE CUT ─────────────────────────────────────────────────────────────────

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Model {
    CacheSubset,
    TornWrite,
    ZeroedSector,
    UnreadableSector,
}

/// The media on the next power-on: its bytes, and the one sector (if any) that no longer reads. A write to
/// that sector succeeds and makes it readable again, as a drive's write-time remap does.
struct Settled {
    img: Vec<u8>,
    unreadable: Option<u64>,
}

impl BlockDevice for Settled {
    fn sector_size(&self) -> usize {
        SECTOR
    }
    fn sector_count(&self) -> u64 {
        (self.img.len() / SECTOR) as u64
    }
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        if Some(lba) == self.unreadable || lba >= self.sector_count() || buf.len() < SECTOR {
            return false;
        }
        let o = lba as usize * SECTOR;
        buf[..SECTOR].copy_from_slice(&self.img[o..o + SECTOR]);
        true
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        if lba >= self.sector_count() || buf.len() < SECTOR {
            return false;
        }
        if Some(lba) == self.unreadable {
            self.unreadable = None;
        }
        let o = lba as usize * SECTOR;
        self.img[o..o + SECTOR].copy_from_slice(&buf[..SECTOR]);
        true
    }
}

fn put(img: &mut [u8], lba: u64, data: &[u8]) {
    let o = lba as usize * SECTOR;
    img[o..o + SECTOR].copy_from_slice(&data[..SECTOR]);
}

/// Every settled media the cut `disk` can leave under `model`, each with a label naming how it was made.
fn settle(disk: &CutDisk, model: Model) -> Vec<(String, Settled)> {
    let p = &disk.pending;
    let mut out = Vec::new();
    if model == Model::CacheSubset {
        for mask in 0u32..(1u32 << p.len()) {
            let mut img = disk.durable.clone();
            for (i, (lba, d)) in p.iter().enumerate() {
                if (mask >> i) & 1 == 1 {
                    put(&mut img, *lba, d);
                }
            }
            out.push((format!("{} of {} unflushed writes landed (mask {mask:#b})", mask.count_ones(), p.len()), Settled { img, unreadable: None }));
        }
        return out;
    }
    // Victims: the in-flight write (index None), and every acknowledged-unflushed write (a drive can be part
    // way through writing any of them out of its cache when the power goes).
    let mut victims: Vec<(Option<usize>, u64, Vec<u8>)> = p.iter().enumerate().map(|(i, (l, d))| (Some(i), *l, d.clone())).collect();
    if let Some((l, d)) = &disk.inflight {
        victims.push((None, *l, d.clone()));
    }
    for (vi, lba, data) in victims {
        for others in [false, true] {
            let mut base = disk.durable.clone();
            if others {
                for (i, (l, d)) in p.iter().enumerate() {
                    if Some(i) != vi {
                        put(&mut base, *l, d);
                    }
                }
            }
            let who = match vi {
                Some(i) => format!("unflushed write #{i} (lba {lba})"),
                None => format!("in-flight write (lba {lba})"),
            };
            let rest = if others { "other unflushed writes landed" } else { "no other unflushed write landed" };
            let o = lba as usize * SECTOR;
            match model {
                Model::TornWrite => {
                    for k in 1..SECTOR {
                        let mut img = base.clone();
                        img[o..o + k].copy_from_slice(&data[..k]);
                        out.push((format!("{who} torn at byte {k}, {rest}"), Settled { img, unreadable: None }));
                    }
                }
                Model::ZeroedSector => {
                    let mut img = base.clone();
                    img[o..o + SECTOR].fill(0);
                    out.push((format!("{who} zeroed, {rest}"), Settled { img, unreadable: None }));
                }
                Model::UnreadableSector => out.push((format!("{who} unreadable, {rest}"), Settled { img: base, unreadable: Some(lba) })),
                Model::CacheSubset => unreachable!(),
            }
        }
    }
    out
}

// ── WHAT THE NEXT BOOT DOES WITH IT ────────────────────────────────────────────────────────────────────

/// The kernel's step-1 decision, verbatim in effect (`ahci.rs` `persist_record_on`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reads {
    Count(u64, [u8; 64]),
    Fresh,
    Refused,
}

fn next_boot_reads(api: Api, dev: &dyn BlockDevice) -> Reads {
    match api_read(api, dev, BOOTLOG) {
        Ok(bytes) => match record::open(DOMAIN, &bytes, sha512) {
            Ok(o) if o.payload.len() == 72 => {
                let mut c = [0u8; 8];
                c.copy_from_slice(&o.payload[..8]);
                match u64::from_le_bytes(c) {
                    0 => Reads::Refused,
                    n => Reads::Count(n, o.digest),
                }
            }
            _ => Reads::Refused,
        },
        Err(FatError::NotFound) => Reads::Fresh,
        Err(_) => Reads::Refused,
    }
}

#[derive(Default, Debug)]
struct Tally {
    settled: usize,
    old: usize,
    new: usize,
    refused: usize,
    /// Violations: `Fresh`, or a count that is neither old nor new.
    wrong: usize,
    /// The replace returned `Ok` and the next boot read the OLD count -- an acknowledged commit lost.
    acked_but_old: usize,
    /// Another file on the volume reads back WRONG, or reads `NotFound` (a file silently gone).
    collateral: usize,
    /// Another file on the volume is REFUSED by name (never silently gone) -- disclosed, not a violation.
    collateral_refused: usize,
    /// T37's decision on this media: `IDENTITY.KEY` reads `NotFound`, so T37 would ENROL A NEW IDENTITY.
    ident_fresh: usize,
    /// The record read old or new, and the boot AFTER could not advance it (the volume is stuck).
    stuck: usize,
    examples: Vec<String>,
}

impl Tally {
    /// Keep at most three examples of each KIND (the text before the first ':').
    fn example(&mut self, s: String) {
        let kind = s.split(':').next().unwrap_or("").to_string();
        if self.examples.iter().filter(|e| e.split(':').next() == Some(kind.as_str())).count() < 3 {
            self.examples.push(s);
        }
    }
    fn pinned(&self) -> (usize, usize, usize, usize, usize, usize, usize, usize) {
        (self.settled, self.old, self.new, self.refused, self.wrong, self.acked_but_old, self.collateral, self.stuck)
    }
}

/// Classify one settled media. Returns `true` for a violation.
fn judge(api: Api, t: &mut Tally, label: &str, s: &mut Settled, verdict_ok: bool, old: u64) -> bool {
    t.settled += 1;
    let reads = next_boot_reads(api, &*s);
    for (name, want) in [(PERSIST, PERSIST_BYTES), (IDENT, &IDENT_BYTES[..])] {
        match api_read(api, &*s, name) {
            Ok(b) if b == want => {}
            Ok(_) => {
                t.collateral += 1;
                t.example(format!("COLLATERAL-WRONG: {label}: {} reads back different bytes", String::from_utf8_lossy(name)));
            }
            Err(FatError::NotFound) => {
                t.collateral += 1;
                if name == IDENT {
                    t.ident_fresh += 1;
                    t.example(format!("T37-WOULD-ENROL: {label}: IDENTITY.KEY reads NotFound"));
                }
                t.example(format!("COLLATERAL-GONE: {label}: {} reads NotFound", String::from_utf8_lossy(name)));
            }
            Err(_) => t.collateral_refused += 1,
        }
    }
    let mut violation = false;
    match reads {
        Reads::Count(c, d) if c == old || c == old + 1 => {
            if c == old {
                t.old += 1;
                if verdict_ok {
                    t.acked_but_old += 1;
                    t.example(format!("ACKED-BUT-OLD: {label}"));
                }
            } else {
                t.new += 1;
            }
            // The boot after: reclaim, then advance.
            let next = bootlog(c + 1, &d);
            let advanced = api_reclaim(api, s) && api_replace(api, s, &next) && next_boot_reads(api, &*s) == Reads::Count(c + 1, digest_of(&next));
            if !advanced {
                t.stuck += 1;
                t.example(format!("STUCK: {label}: read count {c} and the next boot could not commit {}", c + 1));
            }
        }
        Reads::Count(c, _) => {
            t.wrong += 1;
            violation = true;
            t.example(format!("WRONG COUNT {c}: {label}"));
        }
        Reads::Fresh => {
            t.wrong += 1;
            violation = true;
            t.example(format!("FRESH (the kernel restarts at count 1): {label}"));
        }
        Reads::Refused => t.refused += 1,
    }
    violation
}

/// One kernel boot's write path, cut at every operation boundary, settled under `model`, through `api`.
fn sweep(model: Model, api: Api) -> Tally {
    let (base, cur) = volume_at_count_n(api);
    let next = bootlog(N + 1, &digest_of(&cur));
    let mut whole = CutDisk::new(base.clone(), usize::MAX);
    assert!(api_reclaim(api, &mut whole) && api_replace(api, &mut whole, &next), "{api:?}: the uncut boot failed");
    let total = whole.ops;
    assert!(total >= 8, "an uninterrupted boot took only {total} operations -- the sweep would prove little");

    let mut t = Tally::default();
    for budget in 0..=total {
        let mut disk = CutDisk::new(base.clone(), budget);
        let verdict_ok = api_reclaim(api, &mut disk) && api_replace(api, &mut disk, &next);
        for (label, mut s) in settle(&disk, model) {
            judge(api, &mut t, &format!("cut after {budget} of {total} ops, {label}"), &mut s, verdict_ok, N);
        }
    }
    println!("{model:?} {api:?}: {t:#?}");
    t
}

/// A torn sector at every byte, and a volatile cache losing any subset, at every cut -- on BOTH APIs. The
/// next boot reads old or new; never a wrong record, never damage to another file, never stuck.
#[test]
fn a_torn_sector_or_a_lost_write_cache_at_every_cut_never_yields_a_wrong_boot_record() {
    for api in [Api::Raw, Api::History] {
        for model in [Model::CacheSubset, Model::TornWrite] {
            let t = sweep(model, api);
            assert!(t.settled > 0 && t.old > 0 && t.new > 0, "{model:?} {api:?}: the sweep must land on both sides of the commit: {t:#?}");
            assert_eq!(t.wrong, 0, "{model:?} {api:?}: a WRONG record -- {:#?}", t.examples);
            // REFUSED would be acceptable (never silently wrong) and is asserted ZERO because zero is what
            // these models measure. A change that makes one refuse has to change this line and say why.
            assert_eq!(t.refused, 0, "{model:?} {api:?}: the record was refused -- {:#?}", t.examples);
            assert_eq!(t.acked_but_old, 0, "{model:?} {api:?}: an acknowledged commit was lost -- {:#?}", t.examples);
            assert_eq!((t.collateral, t.collateral_refused), (0, 0), "{model:?} {api:?}: another file was damaged -- {:#?}", t.examples);
            assert_eq!(t.stuck, 0, "{model:?} {api:?}: a readable record could not be advanced -- {:#?}", t.examples);
        }
    }
}

/// **NEW: THE KERNEL'S PATH SURVIVES A ZEROED OR UNREADABLE SECTOR ANYWHERE ON THE WRITE PATH.**
///
/// FAT copy 0 lost: every chain resolves through copy 1, the boot after repairs copy 0 and commits. The root
/// directory lost: the history names files the directory no longer has, so the record, `PERSIST.TXT` and
/// `IDENTITY.KEY` are all REFUSED by name -- never `NotFound`, so the kernel never restarts the count and T37
/// never enrols. Nothing wrong, nothing silently gone, nothing stuck. The refusals are exactly the root cases
/// (2 root victims x 2 settle variants).
#[test]
fn on_the_history_path_a_zeroed_or_unreadable_sector_is_never_read_as_fresh_and_never_strands_the_volume() {
    for model in [Model::ZeroedSector, Model::UnreadableSector] {
        let t = sweep(model, Api::History);
        assert_eq!(t.wrong, 0, "{model:?}: a WRONG record on the history path -- {:#?}", t.examples);
        assert_eq!(t.ident_fresh, 0, "{model:?}: T37 would enrol a new identity -- {:#?}", t.examples);
        assert_eq!(t.collateral, 0, "{model:?}: a file silently gone or wrong -- {:#?}", t.examples);
        assert_eq!(t.stuck, 0, "{model:?}: a readable record could not be advanced -- {:#?}", t.examples);
        assert_eq!(t.acked_but_old, 0, "{model:?}: an acknowledged commit lost -- {:#?}", t.examples);
        assert_eq!(t.refused, 4, "{model:?}: the refusals are not exactly the root-directory cases -- {t:#?}");
        assert_eq!(t.collateral_refused, 8, "{model:?}: both other files must be refused on exactly those 4 media -- {t:#?}");
        assert_eq!(t.pinned(), (32, 18, 10, 4, 0, 0, 0, 0), "{model:?} History moved: {t:#?}");
    }
}

/// **OLD, ON THE SAME CUTS: the history-blind API still reads a zeroed root directory as a fresh volume.**
///
/// Its FAT-copy cases are survived (the copy fallback is in the shared read layer), so what is left is
/// precisely the defect the history exists for: 4 media read `Fresh` (count restarts at 1) and T37 would
/// enrol a new identity on the same 4. Pinned exactly, so the pair stays a pair.
#[test]
fn on_the_history_blind_path_a_zeroed_root_directory_still_reads_fresh_and_t37_would_enrol() {
    let z = sweep(Model::ZeroedSector, Api::Raw);
    // collateral 8 = both other files, each gone `NotFound`, on the same 4 media (counted per FILE since
    // lane KERNEL5; f51e8ca16 counted per medium).
    assert_eq!(z.pinned(), (32, 18, 10, 0, 4, 0, 8, 0), "ZeroedSector Raw moved: {z:#?}");
    assert_eq!(z.ident_fresh, 4, "ZeroedSector Raw: {z:#?}");
    let u = sweep(Model::UnreadableSector, Api::Raw);
    assert_eq!(u.pinned(), (32, 18, 10, 4, 0, 0, 0, 0), "UnreadableSector Raw moved: {u:#?}");
    assert_eq!(u.ident_fresh, 0, "UnreadableSector Raw: {u:#?}");
}

// ── NEGATIVE CONTROLS: THE JUDGE CAN CONVICT ───────────────────────────────────────────────────────────

/// A directory whose BOOTLOG entry is gone reads `Fresh` on the history-blind path, and the judge calls
/// that a violation.
#[test]
fn the_judge_convicts_a_vanished_entry_as_a_restarted_count() {
    let (img, _) = volume_at_count_n(Api::Raw);
    let mut ram = RamDisk::new(img, SECTOR);
    let bpb = synthyrion_fs_fat::Bpb::parse(&ram.image()[..SECTOR]).unwrap();
    let root = bpb.first_sector_of_cluster(bpb.root_cluster) as usize * SECTOR;
    let at = (0..16).map(|i| root + i * 32).find(|&o| &ram.image()[o..o + 11] == BOOTLOG).expect("fixture: BOOTLOG is in the first root sector");
    let mut sector = ram.image()[root..root + SECTOR].to_vec();
    sector[at - root] = 0xE5;
    assert!(ram.write_sector((root / SECTOR) as u64, &sector));
    let mut s = Settled { img: ram.image().to_vec(), unreadable: None };
    let mut t = Tally::default();
    assert!(judge(Api::Raw, &mut t, "planted: deleted entry", &mut s, false, N), "the judge let a vanished record pass");
    assert_eq!(t.wrong, 1);
}

/// A valid record of a count that is neither old nor new (a rollback two generations) is convicted.
#[test]
fn the_judge_convicts_a_valid_record_of_the_wrong_count() {
    let (img, _) = volume_at_count_n(Api::Raw);
    let mut s = Settled { img, unreadable: None };
    assert!(replace_file(&mut s, BOOTLOG, &bootlog(N - 2, &[7u8; 64])).is_ok());
    let mut t = Tally::default();
    assert!(judge(Api::Raw, &mut t, "planted: rollback", &mut s, false, N), "the judge let a wrong count pass");
    assert_eq!(t.wrong, 1);
}

/// The collateral judge convicts a file gone `NotFound`, and counts T37's enrol decision.
#[test]
fn the_judge_convicts_an_identity_record_gone_not_found_as_a_would_enrol() {
    let (img, _) = volume_at_count_n(Api::Raw);
    let mut ram = RamDisk::new(img, SECTOR);
    let bpb = synthyrion_fs_fat::Bpb::parse(&ram.image()[..SECTOR]).unwrap();
    let root = bpb.first_sector_of_cluster(bpb.root_cluster) as usize * SECTOR;
    let at = (0..16).map(|i| root + i * 32).find(|&o| &ram.image()[o..o + 11] == IDENT).expect("fixture: IDENTITYKEY is in the first root sector");
    let mut sector = ram.image()[root..root + SECTOR].to_vec();
    sector[at - root] = 0xE5;
    assert!(ram.write_sector((root / SECTOR) as u64, &sector));
    let mut s = Settled { img: ram.image().to_vec(), unreadable: None };
    let mut t = Tally::default();
    judge(Api::Raw, &mut t, "planted: identity entry deleted", &mut s, false, N);
    assert_eq!((t.collateral, t.ident_fresh), (1, 1), "{t:#?}");
}

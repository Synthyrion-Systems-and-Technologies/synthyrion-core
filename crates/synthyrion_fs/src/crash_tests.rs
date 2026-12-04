// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Crash-safety enumeration for SYNTHYRIONFS.
//!
//! A workload runs against a device that LOGS every sector write and every flush. The log is then replayed
//! into a fresh image under three fault models and the image is mounted:
//!
//! * **A, power cut**: the first `c` writes land, the rest never happen. Every `c` from 0 to N.
//! * **B, torn sector**: the first `c` writes land and write `c` lands only partially (a prefix of its
//!   bytes), at several lengths, for every write.
//! * **C, lost cache**: everything before the last flush at or before the cut is durable; of the writes after
//!   it, an arbitrary SUBSET reached the media (the drive reordered / dropped them).
//!
//! The claim checked at every point: the image mounts, to a state that is one of the committed states, never
//! older than the newest commit whose flushes had completed and never newer than the commit in progress; its
//! files read back whole and verified, the scrub is clean, no referenced block is marked free, and (no
//! snapshots) no block is leaked. Recovery is also exercised: for a sample of cuts the recovered volume takes
//! a new write and commit and remounts.
//!
//! Each planted defect (a missing barrier, an in-place superblock overwrite) must be CONVICTED by this
//! harness, otherwise the harness could not fail.

use alloc::vec;
use alloc::vec::Vec;

use synthyrion_storage::BlockDevice;

use crate::format::*;
use crate::store::*;
use crate::store_tests::*;

// A test-only log of disk events: the 512-byte write variant is the point, boxing it would only obscure the log.
#[allow(clippy::large_enum_variant)]
#[derive(Clone)]
enum Ev {
    W(u64, [u8; 512]),
    F,
}

/// A RAM disk that logs every write and flush.
struct LogDisk {
    img: Vec<u8>,
    log: Vec<Ev>,
}

impl LogDisk {
    fn new(blocks: usize) -> Self {
        LogDisk { img: vec![0u8; blocks * BLOCK_SIZE], log: Vec::new() }
    }
}

impl BlockDevice for LogDisk {
    fn sector_size(&self) -> usize {
        512
    }
    fn sector_count(&self) -> u64 {
        (self.img.len() / 512) as u64
    }
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        let s = lba as usize * 512;
        match self.img.get(s..s + 512) {
            Some(src) => {
                buf[..512].copy_from_slice(src);
                true
            }
            None => false,
        }
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        let s = lba as usize * 512;
        if s + 512 > self.img.len() {
            return false;
        }
        self.img[s..s + 512].copy_from_slice(&buf[..512]);
        let mut a = [0u8; 512];
        a.copy_from_slice(&buf[..512]);
        self.log.push(Ev::W(lba, a));
        true
    }
    fn flush(&mut self) -> bool {
        self.log.push(Ev::F);
        true
    }
}

/// What the mounted image holds: `None` = no filesystem (mount refused), else (generation, contents).
type Observed = Option<(u64, Dump)>;

struct Trace {
    events: Vec<Ev>,
    blocks: usize,
    /// For each committed generation: (events logged before the op that committed it began, events logged
    /// when it returned, the files at that generation).
    gens: Vec<(u64, usize, usize, Dump)>,
}

fn pat(seed: u8, n: usize) -> Vec<u8> {
    (0..n).map(|i| (i as u8).wrapping_mul(31).wrapping_add(seed) | 1).collect()
}

/// The workload: every step is one durable commit. It exercises create, multi-block write, overwrite in the
/// middle, tree splits (45 more objects), truncate, snapshot create, overwrite under a snapshot, remove,
/// snapshot delete (mark and sweep), and a volume rollback.
fn run_workload(defect: Defect, blocks: usize) -> Trace {
    let mut s = Store::format(LogDisk::new(blocks)).unwrap();
    s.defect = defect;
    let mut gens: Vec<(u64, usize, usize, Dump)> = Vec::new();
    // generation 1 = the format; its op began at event 0.
    {
        let end = s.device().log.len();
        gens.push((1, 0, end, dump_ld(&s)));
    }
    macro_rules! step {
        ($body:expr) => {{
            let g0 = s.generation();
            let start = s.device().log.len();
            $body;
            s.commit().unwrap();
            let end = s.device().log.len();
            let g1 = s.generation();
            assert!(g1 == g0 || g1 == g0 + 1, "a step must commit at most one generation");
            if g1 != g0 {
                gens.push((g1, start, end, dump_ld(&s)));
            }
        }};
    }
    let a = s.create_obj(KIND_FILE).unwrap();
    let b;
    step!({ s.write_at(a, 0, &pat(1, 9000)).unwrap(); });
    step!({
        b = s.create_obj(KIND_FILE).unwrap();
        s.write_at(b, 0, &pat(2, 3 * BLOCK_SIZE)).unwrap();
    });
    step!({ s.write_at(a, 3000, &pat(3, 2500)).unwrap(); });
    step!({
        for _ in 0..45 {
            let o = s.create_obj(KIND_FILE).unwrap();
            s.write_at(o, 0, b"x").unwrap();
        }
    });
    step!({ s.truncate(a, 5000).unwrap(); });
    let snap = {
        let g0 = s.generation();
        let start = s.device().log.len();
        let id = s.snapshot_create(b"m").unwrap();
        let end = s.device().log.len();
        assert_eq!(s.generation(), g0 + 1);
        gens.push((s.generation(), start, end, dump_ld(&s)));
        id
    };
    step!({ s.write_at(b, 0, &pat(4, 3 * BLOCK_SIZE)).unwrap(); });
    step!({ s.remove_obj(a).unwrap(); });
    {
        let g0 = s.generation();
        let start = s.device().log.len();
        s.snapshot_rollback(snap).unwrap();
        let end = s.device().log.len();
        assert_eq!(s.generation(), g0 + 1);
        gens.push((s.generation(), start, end, dump_ld(&s)));
    }
    {
        let g0 = s.generation();
        let start = s.device().log.len();
        s.snapshot_delete(snap).unwrap();
        let end = s.device().log.len();
        assert_eq!(s.generation(), g0 + 1);
        gens.push((s.generation(), start, end, dump_ld(&s)));
    }
    step!({ s.write_at(b, 100, &pat(5, 200)).unwrap(); });
    let events = s.device().log.clone();
    Trace { events, blocks, gens }
}

fn dump_ld(s: &Store<LogDisk>) -> Dump {
    let mut m = Dump::new();
    for (id, kind, _) in s.list_objects(&s.root_ptr()).unwrap() {
        m.insert(id, (kind, s.read_all(id).unwrap()));
    }
    m
}

fn apply(img: &mut [u8], e: &Ev) {
    if let Ev::W(lba, d) = e {
        let s = *lba as usize * 512;
        img[s..s + 512].copy_from_slice(d);
    }
}

/// Mount `img`; verify what comes back is internally sound; report what it holds.
fn observe(img: Vec<u8>, recover: bool) -> Result<Observed, alloc::string::String> {
    let dev = LogDisk { img, log: Vec::new() };
    let mut s = match Store::mount(dev) {
        Ok(s) => s,
        Err(FsErr::NoSuperblock) => return Ok(None),
        Err(e) => return Err(alloc::format!("mount failed with {e:?} (must be NoSuperblock or success)")),
    };
    let d = {
        let mut m = Dump::new();
        let objs = s.list_objects(&s.root_ptr()).map_err(|e| alloc::format!("list {e:?}"))?;
        for (id, kind, _) in objs {
            m.insert(id, (kind, s.read_all(id).map_err(|e| alloc::format!("read {id} {e:?}"))?));
        }
        m
    };
    let rep = s.scrub().map_err(|e| alloc::format!("scrub {e:?}"))?;
    if !rep.bad.is_empty() {
        return Err(alloc::format!("scrub found bad blocks {:?}", rep.bad));
    }
    if s.unaccounted_blocks().map_err(|e| alloc::format!("{e:?}"))? != 0 {
        return Err("a referenced block is marked free".into());
    }
    if s.snapshots().is_empty() && s.leaked_blocks().map_err(|e| alloc::format!("{e:?}"))? != 0 {
        return Err("blocks leaked with no snapshot to explain them".into());
    }
    let g = s.generation();
    if recover {
        let f = s.create_obj(KIND_FILE).map_err(|e| alloc::format!("post-crash create {e:?}"))?;
        s.write_at(f, 0, b"after the crash").map_err(|e| alloc::format!("post-crash write {e:?}"))?;
        s.commit().map_err(|e| alloc::format!("post-crash commit {e:?}"))?;
        let dev = s.unmount().map_err(|e| alloc::format!("{e:?}"))?;
        let s2 = Store::mount(dev).map_err(|e| alloc::format!("post-crash remount {e:?}"))?;
        if s2.read_all(f).map_err(|e| alloc::format!("{e:?}"))? != b"after the crash" {
            return Err("post-crash write did not survive".into());
        }
    }
    Ok(Some((g, d)))
}

/// Check `obs` against the trace for a cut that applied `c` events (`c_flush` = events up to the last flush
/// at or before the cut). Returns a violation description.
fn judge(t: &Trace, c: usize, obs: &Observed) -> Option<alloc::string::String> {
    // newest generation whose commit had fully returned by the cut: must not be lost
    let durable = t.gens.iter().filter(|g| g.2 <= c).map(|g| g.0).max();
    // newest generation whose commit had begun: nothing newer can be visible
    let begun = t.gens.iter().filter(|g| g.1 < c).map(|g| g.0).max();
    match obs {
        None => {
            if durable.is_some() {
                return Some(alloc::format!("cut {c}: mount refused but generation {durable:?} was durable"));
            }
            None
        }
        Some((g, d)) => {
            if let Some(dm) = durable {
                if *g < dm {
                    return Some(alloc::format!("cut {c}: mounted generation {g}, older than durable {dm}"));
                }
            }
            match begun {
                Some(bm) if *g > bm => {
                    return Some(alloc::format!("cut {c}: mounted generation {g}, newer than anything begun ({bm})"));
                }
                None => return Some(alloc::format!("cut {c}: mounted generation {g} before anything began")),
                _ => {}
            }
            match t.gens.iter().find(|x| x.0 == *g) {
                None => Some(alloc::format!("cut {c}: mounted generation {g} that no step ever committed")),
                Some(x) if &x.3 != d => Some(alloc::format!("cut {c}: generation {g} mounted with contents that differ from what was committed")),
                _ => None,
            }
        }
    }
}

/// Model A: a power cut after every single write.
fn explore_cut(t: &Trace, recover_every: usize) -> (Vec<alloc::string::String>, usize) {
    let mut bad = Vec::new();
    let mut cases = 0usize;
    let mut img = vec![0u8; t.blocks * BLOCK_SIZE];
    for c in 0..=t.events.len() {
        if c > 0 {
            apply(&mut img, &t.events[c - 1]);
        }
        let rec = recover_every != 0 && c % recover_every == 0;
        cases += 1;
        match observe(img.clone(), rec) {
            Err(e) => bad.push(alloc::format!("cut {c}: {e}")),
            Ok(o) => {
                if let Some(v) = judge(t, c, &o) {
                    bad.push(v);
                }
            }
        }
    }
    (bad, cases)
}

/// Model B: write `c` lands only as a prefix of `n` bytes.
fn explore_torn(t: &Trace, stride: usize) -> (Vec<alloc::string::String>, usize) {
    let mut bad = Vec::new();
    let mut cases = 0usize;
    let mut img = vec![0u8; t.blocks * BLOCK_SIZE];
    for c in 0..t.events.len() {
        if let Ev::W(lba, d) = &t.events[c] {
            let is_sb = *lba < 2 * 8 && lba % 8 == 0;
            let lens: &[usize] = if is_sb { &[1, 8, 56, 100, 216, 280, 447, 448, 449, 500, 511] } else { &[1, 100, 511] };
            if is_sb || c % stride == 0 {
                for &n in lens {
                    let mut t_img = img.clone();
                    let s = *lba as usize * 512;
                    t_img[s..s + n].copy_from_slice(&d[..n]);
                    cases += 1;
                    match observe(t_img, false) {
                        Err(e) => bad.push(alloc::format!("torn write {c} ({n} bytes): {e}")),
                        Ok(o) => {
                            if let Some(v) = judge(t, c + 1, &o) {
                                bad.push(alloc::format!("torn write {c} ({n} bytes): {v}"));
                            }
                        }
                    }
                }
            }
        }
        apply(&mut img, &t.events[c]);
    }
    (bad, cases)
}

/// Model C: at a cut, only a SUBSET of the writes since the last flush reached the media.
fn explore_lost_cache(t: &Trace, cut_stride: usize, subsets: usize) -> (Vec<alloc::string::String>, usize) {
    let mut bad = Vec::new();
    let mut cases = 0usize;
    let mut durable_img = vec![0u8; t.blocks * BLOCK_SIZE];
    let mut unflushed: Vec<(u64, [u8; 512])> = Vec::new();
    let mut rng = Lcg(0xC0FFEE);
    for c in 0..=t.events.len() {
        if c > 0 {
            match &t.events[c - 1] {
                Ev::F => {
                    for (lba, d) in unflushed.drain(..) {
                        apply(&mut durable_img, &Ev::W(lba, d));
                    }
                }
                Ev::W(lba, d) => unflushed.push((*lba, *d)),
            }
        }
        // interesting cuts: every cut inside the tail of a commit (a flush is near), else strided
        let near_flush = t.events[c.saturating_sub(1)..(c + 14).min(t.events.len())].iter().any(|e| matches!(e, Ev::F));
        if !(near_flush || c % cut_stride == 0) || unflushed.is_empty() {
            continue;
        }
        let n = unflushed.len();
        let mut masks: Vec<Vec<bool>> = Vec::new();
        masks.push(vec![false; n]); // nothing unflushed survived
        for i in 0..n.min(24) {
            // everything survived except one write
            let mut m = vec![true; n];
            m[n - 1 - i] = false;
            masks.push(m);
            // only that one write survived
            let mut m = vec![false; n];
            m[n - 1 - i] = true;
            masks.push(m);
        }
        for _ in 0..subsets {
            masks.push((0..n).map(|_| rng.below(2) == 1).collect());
        }
        for m in masks {
            let mut img = durable_img.clone();
            for (k, (lba, d)) in unflushed.iter().enumerate() {
                if m[k] {
                    apply(&mut img, &Ev::W(*lba, *d));
                }
            }
            cases += 1;
            match observe(img, false) {
                Err(e) => bad.push(alloc::format!("lost-cache cut {c}: {e}")),
                Ok(o) => {
                    if let Some(v) = judge(t, c, &o) {
                        bad.push(alloc::format!("lost-cache {v}"));
                    }
                }
            }
        }
    }
    (bad, cases)
}

const BLOCKS: usize = 640;

#[test]
fn the_workload_itself_ends_in_the_expected_final_state() {
    let t = run_workload(Defect::None, BLOCKS);
    assert!(t.gens.len() >= 12, "gens {}", t.gens.len());
    assert!(t.events.len() > 500, "events {}", t.events.len());
    let img = {
        let mut img = vec![0u8; t.blocks * BLOCK_SIZE];
        for e in &t.events {
            apply(&mut img, e);
        }
        img
    };
    let last = t.gens.last().unwrap();
    let o = observe(img, true).unwrap().unwrap();
    assert_eq!(o.0, last.0);
    assert_eq!(o.1, last.3);
}

#[test]
fn every_power_cut_mounts_to_a_committed_state() {
    let t = run_workload(Defect::None, BLOCKS);
    let (bad, cases) = explore_cut(&t, 13);
    std::eprintln!("CRASH-PROOF model A (power cut): {} writes+flushes logged, {} images mounted, {} violations", t.events.len(), cases, bad.len());
    assert!(bad.is_empty(), "{} violations, first: {:?}", bad.len(), bad.iter().take(3).collect::<Vec<_>>());
}

#[test]
fn every_torn_sector_mounts_to_a_committed_state() {
    let t = run_workload(Defect::None, BLOCKS);
    let (bad, cases) = explore_torn(&t, 3);
    std::eprintln!("CRASH-PROOF model B (torn sector): {} images mounted, {} violations", cases, bad.len());
    assert!(bad.is_empty(), "{} violations, first: {:?}", bad.len(), bad.iter().take(3).collect::<Vec<_>>());
}

#[test]
fn losing_any_subset_of_unflushed_writes_mounts_to_a_committed_state() {
    let t = run_workload(Defect::None, BLOCKS);
    let (bad, cases) = explore_lost_cache(&t, 7, 6);
    std::eprintln!("CRASH-PROOF model C (lost cache subsets): {} images mounted, {} violations", cases, bad.len());
    assert!(bad.is_empty(), "{} violations, first: {:?}", bad.len(), bad.iter().take(3).collect::<Vec<_>>());
}

/// The harness must be able to FAIL. A missing barrier lets the superblock reach the media before the blocks
/// it names. Writes-in-order (model A) cannot see that; the lost-cache model must.
#[test]
fn planted_defect_missing_barrier_is_convicted_by_the_lost_cache_model() {
    let t = run_workload(Defect::NoBarrier, BLOCKS);
    assert!(explore_cut(&t, 0).0.is_empty(), "model A is blind to a missing barrier, as expected");
    let (bad, cases) = explore_lost_cache(&t, 7, 6);
    std::eprintln!("PLANTED NoBarrier: {} of {} images convicted; first: {}", bad.len(), cases, bad[0]);
    assert!(!bad.is_empty(), "the harness failed to convict a commit with no barrier before the superblock");
}

/// Overwriting the active superblock in place tears the last good commit. Only the torn-sector model sees it.
#[test]
fn planted_defect_superblock_in_place_is_convicted_by_the_torn_sector_model() {
    let t = run_workload(Defect::SbInPlace, BLOCKS);
    let (bad, cases) = explore_torn(&t, 3);
    std::eprintln!("PLANTED SbInPlace: {} of {} images convicted; first: {}", bad.len(), cases, bad[0]);
    assert!(!bad.is_empty(), "the harness failed to convict an in-place superblock overwrite");
}

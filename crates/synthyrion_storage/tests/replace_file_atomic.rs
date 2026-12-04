// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root: `src/lib.rs`'s inner `forbid` does not reach it.
#![forbid(unsafe_code)]

//! **`replace_file` — a power cut at ANY point leaves the old content or the new, never anything else.**
//!
//! # Why this file exists
//!
//! Until 2026-09-11 this crate could create a file and read it, and could not change one (`write_file`
//! refuses `AlreadyExists`; there was no replace and no delete). "A writable filesystem that survives a
//! reboot" therefore did not exist. `replace_file` is that operation, and for a replace there is exactly
//! one property worth testing: what is on the media after the power goes out part-way through.
//!
//! # The device model, because a `RamDisk` cannot fail the way disks fail
//!
//! [`CutDisk`] has a VOLATILE WRITE CACHE: a write lands in `pending` and only a `flush` makes it
//! durable. Every `write_sector` and every `flush` is one OPERATION, and the disk loses power when its
//! operation budget runs out — so sweeping the budget from 0 to the full count puts a cut between every
//! pair of adjacent operations, including between a write and the flush that would have saved it.
//!
//! At the cut, the writes still in the cache are resolved three ways, because a real cache persists
//! them in an order the host does not choose: none reached the media, all of them did, or ONLY THE LAST
//! ONE did. That last model is the one that convicts a replace missing its pre-commit flush — the commit
//! sector is always the newest write, so "only the last" is the entry pointing at data that never landed.
//!
//! Every resolved image is read by TWO readers — this crate's `read_file` and `synthyrion_fs_fat::read_file`,
//! the whole-image parser nobody here changed — and a neighbour file on the same volume must be
//! untouched in every one of them.

use synthyrion_fs_fat::Bpb;
use synthyrion_storage::{
    fat32_blank_image, list_dir, read_file, reclaim_orphans, replace_file, write_file, BlockDevice, FatError, RamDisk,
    ReclaimError, ReclaimReport, ReplaceReport,
};

const SECTOR: usize = 512;

fn name(base: &str, ext: &str) -> [u8; 11] {
    let mut n = [b' '; 11];
    n[..base.len()].copy_from_slice(base.as_bytes());
    n[8..8 + ext.len()].copy_from_slice(ext.as_bytes());
    n
}

fn subject() -> [u8; 11] {
    name("BOOTLOG", "BIN")
}
fn neighbour() -> [u8; 11] {
    name("PERSIST", "TXT")
}
const NEIGHBOUR: &[u8] = b"SYNT-AHCI-FAT-PERSIST-PROOF-2026-08-30";

#[derive(Clone, Copy, Debug)]
enum Persist {
    Nothing,
    Everything,
    OnlyTheLast,
}

struct CutDisk {
    durable: Vec<u8>,
    pending: Vec<(u64, Vec<u8>)>,
    budget: usize,
    ops: usize,
    cut: bool,
}

impl CutDisk {
    fn new(image: Vec<u8>, budget: usize) -> Self {
        CutDisk { durable: image, pending: Vec::new(), budget, ops: 0, cut: false }
    }

    /// Spend one operation; `false` means the power just went out (and stays out).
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

    fn after_cut(&self, p: Persist) -> Vec<u8> {
        let mut img = self.durable.clone();
        let mut apply = |(lba, data): &(u64, Vec<u8>)| {
            let o = *lba as usize * SECTOR;
            img[o..o + SECTOR].copy_from_slice(data);
        };
        match p {
            Persist::Nothing => {}
            Persist::Everything => self.pending.iter().for_each(&mut apply),
            Persist::OnlyTheLast => {
                if let Some(w) = self.pending.last() {
                    apply(w);
                }
            }
        }
        img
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
        if lba >= self.sector_count() || buf.len() < SECTOR {
            return false;
        }
        // A drive's cache is coherent for reads: the newest pending write of a sector is what reads back.
        if let Some((_, d)) = self.pending.iter().rev().find(|(l, _)| *l == lba) {
            buf[..SECTOR].copy_from_slice(d);
            return true;
        }
        let o = lba as usize * SECTOR;
        buf[..SECTOR].copy_from_slice(&self.durable[o..o + SECTOR]);
        true
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        if lba >= self.sector_count() || buf.len() < SECTOR || !self.spend() {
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

/// A 16-cluster volume holding the neighbour file and `content` under [`subject`] — the shape of the
/// kernel's disk, where T29, T37 and T42 share one volume.
fn volume_with(content: &[u8]) -> Vec<u8> {
    let mut d = RamDisk::new(fat32_blank_image(2, 16), SECTOR);
    write_file(&mut d, &neighbour(), NEIGHBOUR).unwrap();
    write_file(&mut d, &subject(), content).unwrap();
    d.image().to_vec()
}

fn free_clusters(img: &[u8]) -> u32 {
    let bpb = Bpb::parse(&img[..SECTOR]).unwrap();
    let first_data = bpb.first_data_sector();
    let clusters = (bpb.total_sectors_32 - first_data) / bpb.sectors_per_cluster as u32;
    let fat = bpb.fat_start_sector() as usize * SECTOR;
    (2..2 + clusters)
        .filter(|c| {
            let o = fat + *c as usize * 4;
            u32::from_le_bytes([img[o], img[o + 1], img[o + 2], img[o + 3]]) & 0x0FFF_FFFF == 0
        })
        .count() as u32
}

fn fat_copies_agree(img: &[u8]) -> bool {
    let bpb = Bpb::parse(&img[..SECTOR]).unwrap();
    let len = bpb.fat_size_32 as usize * SECTOR;
    let a = bpb.fat_start_sector() as usize * SECTOR;
    (1..bpb.num_fats as usize).all(|k| img[a..a + len] == img[a + k * len..a + (k + 1) * len])
}

/// The sweep. OLD is two clusters and NEW is three, so the new chain cannot reuse the old one's shape.
#[test]
fn a_power_cut_at_every_operation_leaves_the_old_content_or_the_new_and_nothing_else() {
    let old = vec![0x11u8; 700];
    let new = vec![0x22u8; 1300];
    let base = volume_with(&old);

    let mut whole = CutDisk::new(base.clone(), usize::MAX);
    assert_eq!(replace_file(&mut whole, &subject(), &new), Ok(ReplaceReport { freed: 2, leaked: 0 }));
    let total = whole.ops;
    assert!(total >= 8, "an uninterrupted replace took only {total} operations -- the sweep would prove little");

    let (mut saw_old, mut saw_new) = (0, 0);
    for budget in 0..=total {
        let mut disk = CutDisk::new(base.clone(), budget);
        let verdict = replace_file(&mut disk, &subject(), &new);
        for p in [Persist::Nothing, Persist::Everything, Persist::OnlyTheLast] {
            let img = disk.after_cut(p);
            let ram = RamDisk::new(img.clone(), SECTOR);
            let got = read_file(&ram, &subject())
                .unwrap_or_else(|e| panic!("cut after {budget} of {total} ops, {p:?}: the file does not read at all: {e:?}"));
            assert_eq!(
                synthyrion_fs_fat::read_file(&img, &subject()).as_deref(),
                Some(&got[..]),
                "cut after {budget} ops, {p:?}: the two readers disagree about the file"
            );
            assert_eq!(read_file(&ram, &neighbour()).unwrap(), NEIGHBOUR, "cut after {budget} ops, {p:?}: the NEIGHBOUR changed");
            assert!(list_dir(&ram).is_ok(), "cut after {budget} ops, {p:?}: the directory no longer lists");
            if got == old {
                saw_old += 1;
                assert!(verdict.is_err(), "cut after {budget} ops, {p:?}: replace_file said Ok and the media holds the OLD content");
            } else if got == new {
                saw_new += 1;
            } else {
                panic!("cut after {budget} of {total} ops, {p:?}: the file is NEITHER old nor new ({} bytes)", got.len());
            }
        }
    }
    assert!(saw_old > 0 && saw_new > 0, "the sweep must land on both sides of the commit (old {saw_old}, new {saw_new})");
}

#[test]
fn an_uninterrupted_replace_returns_every_old_cluster_and_keeps_the_fat_copies_identical() {
    let base = volume_with(&vec![0x11u8; 700]);
    let free_before = free_clusters(&base);
    let mut disk = RamDisk::new(base, SECTOR);

    // Same size: the free count must come back EXACTLY -- a leak of even one cluster per boot is a disk
    // that fills up by itself.
    assert_eq!(replace_file(&mut disk, &subject(), &vec![0x33u8; 900]), Ok(ReplaceReport { freed: 2, leaked: 0 }));
    assert_eq!(free_clusters(disk.image()), free_before);
    assert!(fat_copies_agree(disk.image()), "FAT copy 1 no longer matches copy 0");

    // Smaller: one cluster comes back.
    assert_eq!(replace_file(&mut disk, &subject(), b"short"), Ok(ReplaceReport { freed: 2, leaked: 0 }));
    assert_eq!(free_clusters(disk.image()), free_before + 1);
    assert_eq!(read_file(&disk, &subject()).unwrap(), b"short");
    assert!(fat_copies_agree(disk.image()));
}

/// The boot-counter shape the kernel's T42 uses: the same file rewritten many times. A replace that
/// leaked, or cross-wired a chain, compounds here where one call would hide it.
#[test]
fn a_hundred_replaces_in_a_row_neither_leak_nor_disturb_the_neighbour() {
    let mut disk = RamDisk::new(volume_with(b"count=0"), SECTOR);
    let free_start = free_clusters(disk.image());
    for i in 1..=100u32 {
        let body: Vec<u8> = (0..(i % 3 + 1) * 400).map(|k| (k ^ i) as u8).collect();
        let r = replace_file(&mut disk, &subject(), &body).unwrap();
        assert_eq!(r.leaked, 0, "replace #{i} leaked");
        assert_eq!(read_file(&disk, &subject()).unwrap(), body, "replace #{i} did not read back");
        assert_eq!(read_file(&disk, &neighbour()).unwrap(), NEIGHBOUR, "replace #{i} touched the neighbour");
    }
    let last: Vec<u8> = (0..(100u32 % 3 + 1) * 400).map(|k| (k ^ 100) as u8).collect();
    let last_clusters = last.len().div_ceil(SECTOR) as u32;
    assert_eq!(free_clusters(disk.image()), free_start + 1 - last_clusters, "clusters leaked across 100 replaces");
    assert!(fat_copies_agree(disk.image()));
}

#[test]
fn empty_to_content_and_back_again() {
    let mut disk = RamDisk::new(volume_with(b""), SECTOR);
    assert_eq!(replace_file(&mut disk, &subject(), b"now it has bytes"), Ok(ReplaceReport { freed: 0, leaked: 0 }));
    assert_eq!(read_file(&disk, &subject()).unwrap(), b"now it has bytes");
    assert_eq!(replace_file(&mut disk, &subject(), b""), Ok(ReplaceReport { freed: 1, leaked: 0 }));
    assert_eq!(read_file(&disk, &subject()).unwrap(), b"");
}

/// Every refusal must write NOTHING -- checked as the whole image being byte-identical, not as "the
/// file still reads", which a partial write can also satisfy.
#[test]
fn every_refusal_leaves_the_volume_byte_for_byte_unchanged() {
    let base = volume_with(&vec![0x11u8; 700]);

    let mut d = RamDisk::new(base.clone(), SECTOR);
    assert_eq!(replace_file(&mut d, &name("ABSENT", "BIN"), b"x"), Err(FatError::NotFound), "replace must never CREATE");
    assert_eq!(d.image(), &base[..]);

    let mut d = RamDisk::new(base.clone(), SECTOR);
    assert_eq!(replace_file(&mut d, &subject(), &vec![0u8; 16 * SECTOR]), Err(FatError::NoSpace));
    assert_eq!(d.image(), &base[..]);

    // A BPB that disagrees with its device about the sector size: the commit would not be ONE write.
    let mut odd = base.clone();
    odd[0x0B..0x0D].copy_from_slice(&1024u16.to_le_bytes());
    let mut d = RamDisk::new(odd.clone(), SECTOR);
    assert_eq!(replace_file(&mut d, &subject(), b"x"), Err(FatError::BadBpb));
    assert_eq!(d.image(), &odd[..]);
}

/// A stranger's volume where the NEIGHBOUR's entry points into the subject's chain. Replacing the
/// subject would free a cluster the neighbour still reads. It must be refused, before any write.
#[test]
fn a_cross_linked_chain_is_refused_rather_than_freed_out_from_under_another_file() {
    let base = volume_with(&vec![0x11u8; 700]);
    let bpb = Bpb::parse(&base[..SECTOR]).unwrap();
    let root = bpb.first_sector_of_cluster(bpb.root_cluster) as usize * SECTOR;
    // Entry 0 is the neighbour (written first), entry 1 the subject. Point the neighbour at the
    // subject's SECOND cluster.
    let subj_first = u16::from_le_bytes([base[root + 32 + 0x1A], base[root + 32 + 0x1B]]) as u32;
    let fat = bpb.fat_start_sector() as usize * SECTOR + subj_first as usize * 4;
    let subj_second = u32::from_le_bytes([base[fat], base[fat + 1], base[fat + 2], base[fat + 3]]) & 0x0FFF_FFFF;
    let mut linked = base.clone();
    linked[root + 0x1A..root + 0x1C].copy_from_slice(&(subj_second as u16).to_le_bytes());

    let mut d = RamDisk::new(linked.clone(), SECTOR);
    assert_eq!(replace_file(&mut d, &subject(), b"x"), Err(FatError::BadChain));
    assert_eq!(d.image(), &linked[..], "a refused replace wrote to the disk");
}

// ═══ ORPHAN RECLAIM — the weakness crash consistency alone could not see (2026-09-13, lane KERNEL) ═══
//
// Every test above proves ONE cut leaves the old content or the new. None of them boots again and cuts
// again. The kernel does exactly that: T42 replaces BOOTLOG.BIN on every boot, on the 8-cluster volume
// T29 formats. A cut after the new chain is flushed and before the commit lands leaves the file intact
// AND one cluster allocated to nothing -- and nothing in this crate ever gave it back.

/// The kernel's real volume: `fat32_blank_image(2, 8)` holding T29's PERSIST.TXT, a one-cluster stand-in
/// for T37's IDENTITY.KEY, and T42's 148-byte BOOTLOG.BIN. Five of eight data clusters free.
fn kernel_volume() -> Vec<u8> {
    let mut d = RamDisk::new(fat32_blank_image(2, 8), SECTOR);
    write_file(&mut d, &neighbour(), NEIGHBOUR).unwrap();
    write_file(&mut d, &name("IDENTITY", "KEY"), &[0x5Au8; 300]).unwrap();
    write_file(&mut d, &subject(), &[0x01u8; 148]).unwrap();
    d.image().to_vec()
}

/// A replace of a one-cluster file on a two-FAT volume is: data write, FAT copy 0, FAT copy 1, FLUSH,
/// commit, flush, reclaim. A budget of 4 lets the barrier flush land and cuts the commit.
const CUT_BEFORE_COMMIT: usize = 4;

/// Write `value` into cluster `c`'s entry of FAT copy `copy` directly -- the state a crash leaves.
fn plant_fat(img: &mut [u8], copy: usize, c: usize, value: u32) {
    let bpb = Bpb::parse(&img[..SECTOR]).unwrap();
    let o = (bpb.fat_start_sector() as usize + copy * bpb.fat_size_32 as usize) * SECTOR + c * 4;
    img[o..o + 4].copy_from_slice(&value.to_le_bytes());
}

/// POSITIVE CONTROL: the hazard is real on the kernel's volume, measured, not argued. Without reclaim, each
/// cut before the commit leaks exactly one cluster while leaving the file intact, and after the fifth cut
/// an UNINTERRUPTED replace fails with NoSpace -- which it will do on every boot from then on.
#[test]
fn without_reclaim_five_cuts_before_the_commit_end_every_replace_on_the_kernels_volume() {
    let mut img = kernel_volume();
    assert_eq!(free_clusters(&img), 5, "fixture: the kernel's volume starts with five free clusters");
    let mut cuts = 0u32;
    loop {
        let mut uncut = RamDisk::new(img.clone(), SECTOR);
        match replace_file(&mut uncut, &subject(), &[0x02u8; 148]) {
            Ok(_) => {}
            Err(FatError::NoSpace) => break,
            Err(e) => panic!("after {cuts} cuts an uncut replace failed for another reason: {e:?}"),
        }
        let mut disk = CutDisk::new(img.clone(), CUT_BEFORE_COMMIT);
        assert!(replace_file(&mut disk, &subject(), &[0x02u8; 148]).is_err(), "the cut did not interrupt the replace");
        let after = disk.after_cut(Persist::Nothing);
        assert_eq!(
            read_file(&RamDisk::new(after.clone(), SECTOR), &subject()).unwrap(),
            vec![0x01u8; 148],
            "cut #{cuts}: the file must still read as its OLD content -- that is what crash consistency promises"
        );
        assert_eq!(free_clusters(&after), free_clusters(&img) - 1, "cut #{cuts} did not leak exactly one cluster");
        img = after;
        cuts += 1;
        assert!(cuts <= 16, "the volume never filled -- the fixture is not the hazard it claims to be");
    }
    assert_eq!(cuts, 5, "five leaked clusters is what fills the kernel's volume");
}

/// THE FIX, SAME INPUT: reclaim at the start of every boot, cut before every commit, forty times. The free
/// count is restored exactly each boot, the FAT copies agree, and the forty-first boot commits.
#[test]
fn reclaiming_at_every_boot_survives_forty_cuts_and_returns_every_leaked_cluster() {
    let mut img = kernel_volume();
    let free0 = free_clusters(&img);
    for boot in 0..40u32 {
        let mut d = RamDisk::new(img.clone(), SECTOR);
        let r = reclaim_orphans(&mut d).unwrap_or_else(|e| panic!("boot {boot}: reclaim refused: {e:?}"));
        let expect = u32::from(boot > 0);
        assert_eq!(r, ReclaimReport { orphans: expect, freed: expect, leaked: 0, repaired: 0, unrepaired: 0 }, "boot {boot}");
        assert_eq!(free_clusters(d.image()), free0, "boot {boot}: reclaim did not restore the free count");
        assert!(fat_copies_agree(d.image()), "boot {boot}: the FAT copies disagree after reclaim");
        let mut disk = CutDisk::new(d.image().to_vec(), CUT_BEFORE_COMMIT);
        assert!(replace_file(&mut disk, &subject(), &[0x02u8; 148]).is_err());
        img = disk.after_cut(Persist::Nothing);
    }
    let mut d = RamDisk::new(img, SECTOR);
    assert_eq!(reclaim_orphans(&mut d), Ok(ReclaimReport { orphans: 1, freed: 1, leaked: 0, repaired: 0, unrepaired: 0 }));
    assert_eq!(replace_file(&mut d, &subject(), &[0x02u8; 148]), Ok(ReplaceReport { freed: 1, leaked: 0 }));
    assert_eq!(read_file(&d, &subject()).unwrap(), vec![0x02u8; 148]);
    assert_eq!(read_file(&d, &neighbour()).unwrap(), NEIGHBOUR);
    assert_eq!(free_clusters(d.image()), free0);
}

/// Every cut point, every cache model, then reclaim: the file is old or new, the neighbour is untouched,
/// the FAT copies agree, the free count is EXACTLY what it was before the replace began (old and new are
/// the same size), and the volume accepts the next replace without leaking.
#[test]
fn a_cut_at_every_operation_then_reclaim_restores_exactly_the_free_space_and_touches_no_data() {
    let old = vec![0x11u8; 700];
    let new = vec![0x22u8; 700];
    let base = volume_with(&old);
    let free0 = free_clusters(&base);
    let mut whole = CutDisk::new(base.clone(), usize::MAX);
    replace_file(&mut whole, &subject(), &new).unwrap();
    let total = whole.ops;
    let mut freed_somewhere = 0u32;
    for budget in 0..=total {
        for p in [Persist::Nothing, Persist::Everything, Persist::OnlyTheLast] {
            let mut disk = CutDisk::new(base.clone(), budget);
            let _ = replace_file(&mut disk, &subject(), &new);
            let mut d = RamDisk::new(disk.after_cut(p), SECTOR);
            let r = reclaim_orphans(&mut d).unwrap_or_else(|e| panic!("cut after {budget} ops, {p:?}: reclaim refused: {e:?}"));
            assert_eq!(r.leaked, 0);
            freed_somewhere += r.freed;
            let got = read_file(&d, &subject()).unwrap();
            assert!(got == old || got == new, "cut after {budget} ops, {p:?}: neither old nor new after reclaim");
            assert_eq!(read_file(&d, &neighbour()).unwrap(), NEIGHBOUR, "cut after {budget} ops, {p:?}: reclaim touched the neighbour");
            assert_eq!(free_clusters(d.image()), free0, "cut after {budget} ops, {p:?}: free space not restored exactly");
            assert!(fat_copies_agree(d.image()), "cut after {budget} ops, {p:?}: FAT copies still disagree");
            assert_eq!(replace_file(&mut d, &subject(), &old).map(|r| r.leaked), Ok(0), "cut after {budget} ops, {p:?}");
        }
    }
    assert!(freed_somewhere > 0, "no cut point produced an orphan -- the sweep did not exercise reclaim");
}

/// A clean volume: nothing to reclaim, and NOT ONE operation -- driven on a device whose power is already
/// out, so any write at all would surface as `leaked`.
#[test]
fn reclaim_on_a_clean_volume_performs_no_operation_at_all() {
    let base = volume_with(&vec![0x11u8; 700]);
    let mut disk = CutDisk::new(base.clone(), 0);
    assert_eq!(reclaim_orphans(&mut disk), Ok(ReclaimReport { orphans: 0, freed: 0, leaked: 0, repaired: 0, unrepaired: 0 }));
    assert_eq!(disk.ops, 0);
    assert_eq!(disk.after_cut(Persist::Everything), base);
}

/// What reclaim frees must be DURABLE: on a device with a volatile cache, a reclaim that reported
/// `freed` without flushing would lose it at the next power cut, and every RamDisk test above would still
/// pass. Read back only what the durable store holds.
#[test]
fn what_reclaim_frees_survives_a_power_cut_straight_after_it_returns() {
    let mut base = volume_with(&vec![0x11u8; 700]);
    let free0 = free_clusters(&base);
    plant_fat(&mut base, 0, 13, 0x0FFF_FFFF);
    plant_fat(&mut base, 1, 13, 0x0FFF_FFFF);
    let mut disk = CutDisk::new(base, usize::MAX);
    assert_eq!(reclaim_orphans(&mut disk), Ok(ReclaimReport { orphans: 1, freed: 1, leaked: 0, repaired: 0, unrepaired: 0 }));
    let durable = disk.after_cut(Persist::Nothing);
    assert_eq!(free_clusters(&durable), free0, "the freed cluster was never flushed -- the next cut takes it back");
    assert!(fat_copies_agree(&durable));
}

/// A cut between the two FAT copies' writes: copy 1 says a cluster is in use, copy 0 says free. Reclaim
/// makes them agree -- by freeing it, since nothing reaches it.
#[test]
fn reclaim_heals_fat_copies_that_disagree_about_an_unreachable_cluster() {
    let mut img = volume_with(&vec![0x11u8; 700]);
    let free0 = free_clusters(&img);
    plant_fat(&mut img, 1, 12, 0x0FFF_FFFF);
    assert!(!fat_copies_agree(&img), "fixture: the copies must disagree before reclaim");
    let mut d = RamDisk::new(img, SECTOR);
    assert_eq!(reclaim_orphans(&mut d), Ok(ReclaimReport { orphans: 1, freed: 1, leaked: 0, repaired: 0, unrepaired: 0 }));
    assert!(fat_copies_agree(d.image()));
    assert_eq!(free_clusters(d.image()), free0);
}

/// Every refusal, with a real orphan planted first, so a refusal that did not happen WOULD write -- the
/// image being byte-identical is then evidence of the refusal, not of there being nothing to do.
#[test]
fn every_reclaim_refusal_leaves_the_volume_byte_for_byte_unchanged_even_with_an_orphan_to_free() {
    let mut base = volume_with(&vec![0x11u8; 700]);
    plant_fat(&mut base, 0, 13, 0x0FFF_FFFF);
    plant_fat(&mut base, 1, 13, 0x0FFF_FFFF);
    {
        let mut control = RamDisk::new(base.clone(), SECTOR);
        assert_eq!(reclaim_orphans(&mut control), Ok(ReclaimReport { orphans: 1, freed: 1, leaked: 0, repaired: 0, unrepaired: 0 }), "positive control");
    }
    let bpb = Bpb::parse(&base[..SECTOR]).unwrap();
    let root = bpb.first_sector_of_cluster(bpb.root_cluster) as usize * SECTOR;

    // A subdirectory: its children are invisible to a root-only crate.
    let mut sub = base.clone();
    sub[root + 0x0B] = synthyrion_fs_fat::ATTR_DIRECTORY;
    let mut d = RamDisk::new(sub.clone(), SECTOR);
    assert_eq!(reclaim_orphans(&mut d), Err(ReclaimError::Subdirectory));
    assert_eq!(d.image(), &sub[..]);

    // A cross-link: the neighbour's entry points at the subject's first cluster.
    let mut linked = base.clone();
    let subject_first = [linked[root + 32 + 0x1A], linked[root + 32 + 0x1B]];
    linked[root + 0x1A..root + 0x1C].copy_from_slice(&subject_first);
    let mut d = RamDisk::new(linked.clone(), SECTOR);
    assert_eq!(reclaim_orphans(&mut d), Err(ReclaimError::Fat(FatError::BadChain)));
    assert_eq!(d.image(), &linked[..]);

    // A chain that leaves the volume: cluster 100 is inside the FAT's padding (describable) but past the
    // volume's 16 data clusters.
    let mut outside = base.clone();
    outside[root + 0x1A..root + 0x1C].copy_from_slice(&100u16.to_le_bytes());
    plant_fat(&mut outside, 0, 100, 0x0FFF_FFFF);
    let mut d = RamDisk::new(outside.clone(), SECTOR);
    assert_eq!(reclaim_orphans(&mut d), Err(ReclaimError::Fat(FatError::BadChain)));
    assert_eq!(d.image(), &outside[..]);

    // A root directory whose own chain runs into a free entry -- in EVERY FAT copy. (Until 2026-09-13 this
    // planted copy 0 alone, because the readers consulted copy 0 alone. Copy 1 then still held the chain, and
    // the readers now resolve through it: that single-copy case is the REPAIR below, not a refusal.)
    let mut rootbad = base.clone();
    plant_fat(&mut rootbad, 0, bpb.root_cluster as usize, 0);
    plant_fat(&mut rootbad, 1, bpb.root_cluster as usize, 0);
    let mut d = RamDisk::new(rootbad.clone(), SECTOR);
    assert_eq!(reclaim_orphans(&mut d), Err(ReclaimError::Fat(FatError::BadChain)));
    assert_eq!(d.image(), &rootbad[..]);

    // The same break in copy 0 ONLY is survived: resolved through copy 1, copy 0 rewritten from it, and the
    // orphan freed in both. Not a refusal -- copy 1 is intact evidence of the chain.
    let mut one_copy = base.clone();
    plant_fat(&mut one_copy, 0, bpb.root_cluster as usize, 0);
    let mut d = RamDisk::new(one_copy, SECTOR);
    assert_eq!(reclaim_orphans(&mut d), Ok(ReclaimReport { orphans: 1, freed: 1, leaked: 0, repaired: 1, unrepaired: 0 }));
    assert!(fat_copies_agree(d.image()), "the repair left the copies disagreeing");
    assert_eq!(read_file(&d, &subject()).unwrap(), vec![0x11u8; 700]);
}

/// A hostile BPB claiming 2^27 FAT entries on a device that really has 2^32 sectors: refused before any
/// map is allocated, rather than allocating one or truncating it.
#[test]
fn a_volume_past_the_reclaim_map_bound_is_refused_before_anything_is_allocated() {
    struct Huge {
        boot: Vec<u8>,
    }
    impl BlockDevice for Huge {
        fn sector_size(&self) -> usize {
            SECTOR
        }
        fn sector_count(&self) -> u64 {
            1 << 32
        }
        fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
            if buf.len() < SECTOR {
                return false;
            }
            buf[..SECTOR].fill(0);
            if lba == 0 {
                buf[..SECTOR].copy_from_slice(&self.boot);
            }
            true
        }
        fn write_sector(&mut self, _: u64, _: &[u8]) -> bool {
            panic!("a refused reclaim wrote");
        }
    }
    let mut boot = fat32_blank_image(2, 8)[..SECTOR].to_vec();
    boot[0x20..0x24].copy_from_slice(&u32::MAX.to_le_bytes()); // total sectors
    boot[0x24..0x28].copy_from_slice(&(1u32 << 20).to_le_bytes()); // fat size: 2^20 sectors = 2^27 entries
    let mut dev = Huge { boot };
    assert_eq!(reclaim_orphans(&mut dev), Err(ReclaimError::VolumeTooLarge));
}

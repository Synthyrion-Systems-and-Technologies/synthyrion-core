// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Host tests for the SYNTHYRIONFS store (format, mount, tree, accounting, snapshots, integrity).
//! Crash-safety enumeration is in `crash_tests.rs`.

use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

use synthyrion_storage::RamDisk;

use crate::format::*;
use crate::store::*;

pub(crate) const IMG_BLOCKS: usize = 1024;

pub(crate) fn blank(blocks: usize) -> RamDisk {
    RamDisk::new(vec![0u8; blocks * BLOCK_SIZE], 512)
}

/// Deterministic generator: the tree's one copy, in `synthyrion_rng` (first-party, `no_std`, no dependencies of its own).
pub(crate) use synthyrion_rng::Lcg64 as Lcg;

pub(crate) type Dump = BTreeMap<u64, (u8, Vec<u8>)>;

pub(crate) fn dump(s: &Store<RamDisk>) -> Dump {
    let mut m = BTreeMap::new();
    for (id, kind, _) in s.list_objects(&s.root_ptr()).unwrap() {
        m.insert(id, (kind, s.read_all(id).unwrap()));
    }
    m
}

/// The accounting invariant: with no snapshots, the free-space map equals exactly what is reachable.
pub(crate) fn assert_exact_accounting(s: &Store<RamDisk>) {
    assert_eq!(s.leaked_blocks().unwrap(), 0, "blocks marked used that nothing references");
    assert_eq!(s.unaccounted_blocks().unwrap(), 0, "blocks referenced but marked free");
}

#[test]
fn format_then_mount_roundtrips_an_empty_volume() {
    let s = Store::format(blank(IMG_BLOCKS)).unwrap();
    assert_eq!(s.generation(), 1);
    let dev = s.unmount().unwrap();
    let s = Store::mount(dev).unwrap();
    assert_eq!(s.generation(), 1);
    assert_eq!(s.stat(OBJ_ROOT_DIR).unwrap(), (KIND_DIR, 0));
    assert_eq!(s.stat(OBJ_BADBLOCKS).unwrap(), (KIND_FILE, 0));
    assert_exact_accounting(&s);
}

#[test]
fn mounting_a_blank_or_foreign_disk_is_refused() {
    assert_eq!(Store::mount(blank(IMG_BLOCKS)).err(), Some(FsErr::NoSuperblock));
    let mut d = blank(IMG_BLOCKS);
    use synthyrion_storage::BlockDevice;
    d.write_sector(0, &[0xAA; 512]);
    d.write_sector(8, &[0x55; 512]);
    assert_eq!(Store::mount(d).err(), Some(FsErr::NoSuperblock));
}

#[test]
fn too_small_a_device_is_refused_at_format() {
    assert_eq!(Store::format(blank(8)).err(), Some(FsErr::BadGeometry));
    assert_eq!(Store::format(RamDisk::new(vec![0u8; 1 << 20], 520)).err(), Some(FsErr::BadGeometry));
}

#[test]
fn file_data_survives_unmount_and_remount() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    let data: Vec<u8> = (0..10_000u32).map(|i| (i * 7 + 3) as u8).collect();
    s.write_at(f, 0, &data).unwrap();
    let dev = s.unmount().unwrap();
    let s = Store::mount(dev).unwrap();
    assert_eq!(s.read_all(f).unwrap(), data);
    assert_eq!(s.stat(f).unwrap(), (KIND_FILE, 10_000));
    assert_exact_accounting(&s);
}

#[test]
fn uncommitted_work_is_not_durable() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, b"committed").unwrap();
    s.commit().unwrap();
    s.write_at(f, 0, b"LOST-WRITE").unwrap(); // never committed
    let s = Store::mount(s.dev).unwrap(); // power cut: device dropped without commit
    assert_eq!(s.read_all(f).unwrap(), b"committed");
}

#[test]
fn sparse_partial_and_overwrite_semantics() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 10_000, b"tail").unwrap();
    assert_eq!(s.stat(f).unwrap().1, 10_004);
    let all = s.read_all(f).unwrap();
    assert!(all[..10_000].iter().all(|&b| b == 0), "holes read as zeros");
    assert_eq!(&all[10_000..], b"tail");
    // straddle a block boundary
    s.write_at(f, 4090, b"0123456789").unwrap();
    let all = s.read_all(f).unwrap();
    assert_eq!(&all[4090..4100], b"0123456789");
    assert_eq!(&all[10_000..], b"tail");
    // read past end is empty, clamped reads work
    assert_eq!(s.read_range(&s.root_ptr(), f, 20_000, 10).unwrap(), Vec::<u8>::new());
    assert_eq!(s.read_range(&s.root_ptr(), f, 10_002, 100).unwrap(), b"il");
    assert_exact_accounting(&s);
}

#[test]
fn truncate_shrinks_zeroes_the_tail_and_regrows_as_zeros() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, &vec![0xEE; 9000]).unwrap();
    s.truncate(f, 5000).unwrap();
    assert_eq!(s.stat(f).unwrap().1, 5000);
    s.truncate(f, 9000).unwrap();
    let all = s.read_all(f).unwrap();
    assert!(all[..5000].iter().all(|&b| b == 0xEE));
    assert!(all[5000..].iter().all(|&b| b == 0), "the dropped tail must not reappear");
    s.truncate(f, 0).unwrap();
    assert_exact_accounting(&s);
}

#[test]
fn removing_an_object_returns_every_block() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    s.commit().unwrap();
    let free0 = s.free_blocks();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, &vec![1u8; 60_000]).unwrap();
    s.commit().unwrap();
    assert!(s.free_blocks() < free0);
    s.remove_obj(f).unwrap();
    s.commit().unwrap();
    assert_eq!(s.stat(f).err(), Some(FsErr::NotFound));
    assert_exact_accounting(&s);
    assert_eq!(s.free_blocks(), free0, "no snapshot: every block comes straight back");
}

/// B-tree property test: thousands of random operations against a plain `BTreeMap` model, with the tree
/// forced past one level, commits at random points, and remounts. State and accounting are checked.
#[test]
fn random_operations_match_a_model_across_commits_and_remounts() {
    let mut s = Store::format(blank(4096)).unwrap();
    let mut model: Dump = BTreeMap::new();
    model.insert(OBJ_ROOT_DIR, (KIND_DIR, vec![]));
    model.insert(OBJ_BADBLOCKS, (KIND_FILE, vec![]));
    let mut rng = Lcg(0xA10F5);
    let mut ids: Vec<u64> = Vec::new();
    let mut max_height = 0;
    for step in 0..1500 {
        match rng.below(10) {
            0..=2 => {
                let id = s.create_obj(KIND_FILE).unwrap();
                model.insert(id, (KIND_FILE, vec![]));
                ids.push(id);
            }
            3..=6 if !ids.is_empty() => {
                let id = ids[rng.below(ids.len() as u64) as usize];
                let off = rng.below(20_000) as usize;
                let len = 1 + rng.below(9_000) as usize;
                let byte = (rng.below(255) + 1) as u8;
                let data = vec![byte; len];
                s.write_at(id, off as u64, &data).unwrap();
                let m = &mut model.get_mut(&id).unwrap().1;
                if m.len() < off + len {
                    m.resize(off + len, 0);
                }
                m[off..off + len].copy_from_slice(&data);
            }
            7 if !ids.is_empty() => {
                let id = ids[rng.below(ids.len() as u64) as usize];
                let ns = rng.below(25_000);
                s.truncate(id, ns).unwrap();
                model.get_mut(&id).unwrap().1.resize(ns as usize, 0);
            }
            8 if ids.len() > 3 => {
                let i = rng.below(ids.len() as u64) as usize;
                let id = ids.swap_remove(i);
                s.remove_obj(id).unwrap();
                model.remove(&id);
            }
            _ => {}
        }
        max_height = max_height.max(s.tree_height().unwrap());
        if step % 97 == 0 {
            s.commit().unwrap();
            assert_eq!(dump(&s), model, "step {step} after commit");
            assert_exact_accounting(&s);
        }
        if step % 389 == 0 {
            let dev = s.unmount().unwrap();
            s = Store::mount(dev).unwrap();
            assert_eq!(dump(&s), model, "step {step} after remount");
        }
    }
    s.commit().unwrap();
    assert_eq!(dump(&s), model);
    assert!(max_height >= 2, "the property test never grew the tree past a single leaf ({max_height})");
    assert_exact_accounting(&s);
    assert!(s.scrub().unwrap().bad.is_empty());
}

#[test]
fn many_objects_force_splits_and_deletions_collapse_the_tree() {
    let mut s = Store::format(blank(4096)).unwrap();
    let ids: Vec<u64> = (0..400).map(|_| s.create_obj(KIND_FILE).unwrap()).collect();
    s.commit().unwrap();
    assert!(s.tree_height().unwrap() >= 2);
    for &id in &ids {
        s.remove_obj(id).unwrap();
    }
    s.commit().unwrap();
    assert_eq!(s.tree_height().unwrap(), 1, "back to a single leaf");
    assert_eq!(s.list_objects(&s.root_ptr()).unwrap().len(), 2);
    assert_exact_accounting(&s);
}

#[test]
fn a_flipped_data_byte_is_detected_by_read_and_scrub() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, &vec![7u8; 3 * BLOCK_SIZE]).unwrap();
    s.commit().unwrap();
    let victim = match s.get_at(&s.root_ptr(), (f, 1)).unwrap() {
        Some(Val::Data(p)) => p.lba,
        _ => panic!(),
    };
    let mut raw = s.raw_unverified(victim).unwrap();
    raw[100] ^= 1;
    s.rewrite_block_raw(victim, &raw).unwrap();
    assert_eq!(s.read_all(f).err(), Some(FsErr::Corrupt(victim)));
    let rep = s.scrub().unwrap();
    assert_eq!(rep.bad, vec![victim]);
}

#[test]
fn a_corrupt_newest_superblock_falls_back_to_the_previous_commit() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, b"one").unwrap();
    s.commit().unwrap();
    let g1 = s.generation();
    s.write_at(f, 0, b"TWO").unwrap();
    s.commit().unwrap();
    let g2 = s.generation();
    assert_eq!(g2, g1 + 1);
    use synthyrion_storage::BlockDevice;
    let mut dev = s.unmount().unwrap();
    let mut sec = vec![0u8; 512];
    dev.read_sector((g2 % 2) * 8, &mut sec);
    sec[40] ^= 0xFF;
    dev.write_sector((g2 % 2) * 8, &sec);
    let s = Store::mount(dev).unwrap();
    assert_eq!(s.generation(), g1);
    assert_eq!(s.read_all(f).unwrap(), b"one");
}

#[test]
fn a_damaged_free_space_map_is_rebuilt_not_trusted() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, &vec![9u8; 20_000]).unwrap();
    s.commit().unwrap();
    let g = s.generation();
    use synthyrion_storage::BlockDevice;
    let mut dev = s.unmount().unwrap();
    // the map region for this generation: block 2 (+ nbm if odd)
    let region = 2 + (g % 2) * bitmap_blocks_for(IMG_BLOCKS as u64);
    let mut sec = vec![0u8; 512];
    dev.read_sector(region * 8, &mut sec);
    sec[3] ^= 0xFF;
    dev.write_sector(region * 8, &sec);
    let s = Store::mount(dev).unwrap();
    assert_eq!(s.read_all(f).unwrap(), vec![9u8; 20_000]);
    assert_exact_accounting(&s);
}

#[test]
fn snapshot_isolates_later_writes_and_costs_only_the_changed_blocks() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, &vec![b'A'; 8 * BLOCK_SIZE]).unwrap();
    s.commit().unwrap();
    let snap = s.snapshot_create(b"master").unwrap();
    let free_after_snap = s.free_blocks();
    s.write_at(f, 0, &vec![b'B'; BLOCK_SIZE]).unwrap(); // change ONE block
    s.commit().unwrap();
    let used_by_change = free_after_snap - s.free_blocks();
    assert!(used_by_change <= 6, "one changed block cost {used_by_change} blocks (data + path nodes)");
    let live = s.read_all(f).unwrap();
    assert_eq!(live[0], b'B');
    let old = s.read_range(&s.snap_root(snap).unwrap(), f, 0, u64::MAX).unwrap();
    assert!(old.iter().all(|&b| b == b'A'), "the snapshot still reads the old bytes");
    // survives remount
    let dev = s.unmount().unwrap();
    let s = Store::mount(dev).unwrap();
    assert_eq!(s.snapshots().len(), 1);
    assert_eq!(&s.snapshots()[0].label[..6], b"master");
    assert!(s.read_range(&s.snap_root(snap).unwrap(), f, 0, 1).unwrap() == b"A");
    assert!(s.scrub().unwrap().bad.is_empty());
}

#[test]
fn snapshot_restore_of_one_file_and_whole_volume_rollback() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, b"pristine master copy").unwrap();
    let snap = s.snapshot_create(b"master").unwrap();
    // the file is damaged / tampered
    s.write_at(f, 0, b"TAMPERED-BY-MALWARE!").unwrap();
    s.commit().unwrap();
    assert_eq!(s.read_all(f).unwrap(), b"TAMPERED-BY-MALWARE!");
    s.snapshot_restore_obj(snap, f).unwrap();
    s.commit().unwrap();
    assert_eq!(s.read_all(f).unwrap(), b"pristine master copy");
    // whole-volume: a new file and a deleted file are both undone
    let g = s.create_obj(KIND_FILE).unwrap();
    s.write_at(g, 0, b"new").unwrap();
    s.remove_obj(f).unwrap();
    s.commit().unwrap();
    s.snapshot_rollback(snap).unwrap();
    assert_eq!(s.read_all(f).unwrap(), b"pristine master copy");
    assert_eq!(s.stat(g).err(), Some(FsErr::NotFound));
    let dev = s.unmount().unwrap();
    let s = Store::mount(dev).unwrap();
    assert_eq!(s.read_all(f).unwrap(), b"pristine master copy");
    assert!(s.scrub().unwrap().bad.is_empty());
}

#[test]
fn deleting_the_snapshot_returns_the_space_it_alone_held() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, &vec![b'A'; 40 * BLOCK_SIZE]).unwrap();
    s.commit().unwrap();
    let snap = s.snapshot_create(b"s").unwrap();
    s.write_at(f, 0, &vec![b'B'; 40 * BLOCK_SIZE]).unwrap(); // every block replaced
    s.commit().unwrap();
    let held = s.free_blocks();
    s.snapshot_delete(snap).unwrap();
    assert!(s.free_blocks() >= held + 40, "freed {} of at least 40", s.free_blocks() - held);
    assert_exact_accounting(&s);
    assert_eq!(s.read_all(f).unwrap(), vec![b'B'; 40 * BLOCK_SIZE]);
    assert!(s.scrub().unwrap().bad.is_empty());
}

#[test]
fn the_snapshot_limit_is_enforced() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    for i in 0..MAX_SNAPSHOTS {
        s.snapshot_create(&[b'a' + (i % 26) as u8]).unwrap();
    }
    assert_eq!(s.snapshot_create(b"x").err(), Some(FsErr::TooManySnapshots));
}

#[test]
fn running_out_of_space_fails_cleanly_and_leaves_the_last_commit_intact() {
    let mut s = Store::format(blank(128)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, b"safe").unwrap();
    s.commit().unwrap();
    let g = s.create_obj(KIND_FILE).unwrap();
    let r = s.write_at(g, 0, &vec![1u8; 2 * 1024 * 1024]);
    assert_eq!(r.err(), Some(FsErr::NoSpace));
    // the failed write rolled back; the volume is usable and the committed file is intact
    assert_eq!(s.read_all(f).unwrap(), b"safe");
    assert_exact_accounting(&s);
    let h = s.create_obj(KIND_FILE).unwrap();
    s.write_at(h, 0, b"still works").unwrap();
    s.commit().unwrap();
    assert_eq!(s.read_all(h).unwrap(), b"still works");
}

#[test]
fn bad_blocks_are_retired_persist_and_are_never_allocated() {
    let mut s = Store::format(blank(IMG_BLOCKS)).unwrap();
    let f = s.create_obj(KIND_FILE).unwrap();
    s.write_at(f, 0, &vec![5u8; BLOCK_SIZE]).unwrap();
    s.commit().unwrap();
    let victim = match s.get_at(&s.root_ptr(), (f, 0)).unwrap() {
        Some(Val::Data(p)) => p.lba,
        _ => panic!(),
    };
    s.retire_bad_block(victim).unwrap();
    s.commit().unwrap();
    assert_eq!(s.bad_blocks(), vec![victim]);
    let dev = s.unmount().unwrap();
    let mut s = Store::mount(dev).unwrap();
    assert_eq!(s.bad_blocks(), vec![victim], "the bad-block list survives a remount");
    // Fill the whole volume: the retired block must never come back.
    let g = s.create_obj(KIND_FILE).unwrap();
    let mut off = 0u64;
    while s.write_at(g, off, &vec![3u8; BLOCK_SIZE]).is_ok() {
        off += BLOCK_SIZE as u64;
        if off.is_multiple_of(64 * BLOCK_SIZE as u64) {
            s.commit().unwrap();
        }
    }
    s.commit().unwrap();
    let mut all_data = Vec::new();
    for (k, v) in s.scan_at(&s.root_ptr(), (g, 0), (g, IDX_INODE - 1)).unwrap() {
        if let Val::Data(p) = v {
            all_data.push((k, p.lba));
        }
    }
    assert!(all_data.iter().all(|&(_, lba)| lba != victim), "a retired block was reallocated");
    assert!(!all_data.is_empty());
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Capability-gate tests for the on-disk volume (P1431 for the SYNTHYRIONFS store).

use alloc::vec;
use alloc::vec::Vec;

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::CapAuthority;
use synthyrion_storage::RamDisk;

use crate::format::*;
use crate::store_tests::{blank, IMG_BLOCKS};
use crate::volume::*;

const SECRET: [u8; 64] = [0x42; 64];

fn vol() -> (DiskVolume<RamDisk>, synthyrion_capauth::SealedCap) {
    DiskVolume::format(blank(IMG_BLOCKS), SECRET).unwrap()
}

#[test]
fn files_and_directories_by_path_from_a_directory_capability() {
    let (mut v, root) = vol();
    let f = v.create_path(&root, "apps/editor/notes/todo.txt", KIND_FILE).unwrap();
    v.write(&f, 0, b"buy milk").unwrap();
    let (again, kind) = v.resolve(&root, "apps/editor/notes/todo.txt").unwrap();
    assert_eq!(kind, KIND_FILE);
    assert_eq!(v.read_all(&again).unwrap(), b"buy milk");
    let names: Vec<_> = v.list(&v.resolve(&root, "apps/editor").unwrap().0).unwrap().into_iter().map(|e| e.name).collect();
    assert_eq!(names, vec!["notes"]);
    assert_eq!(v.create(&root, "apps", KIND_DIR).err(), Some(FsErr::Exists));
    assert_eq!(v.lookup(&root, "nope").err(), Some(FsErr::NotFound));
}

#[test]
fn bad_names_are_refused() {
    let (mut v, root) = vol();
    for n in ["", ".", "..", "a/b", "a\0b"] {
        assert_eq!(v.create(&root, n, KIND_FILE).err(), Some(FsErr::BadName), "{n:?}");
    }
    let long = "x".repeat(256);
    assert_eq!(v.create(&root, &long, KIND_FILE).err(), Some(FsErr::BadName));
}

/// P1431: the write path is closed to a cap that does not say WRITE, whatever the neighbour.
#[test]
fn a_read_only_capability_cannot_write_create_unlink_truncate_or_snapshot_restore() {
    let (mut v, root) = vol();
    let f = v.create(&root, "a.txt", KIND_FILE).unwrap();
    v.write(&f, 0, b"data").unwrap();
    let ro_root = root.attenuate(Rights::READ);
    let (ro_file, _) = v.lookup(&ro_root, "a.txt").unwrap();
    assert_eq!(v.read_all(&ro_file).unwrap(), b"data");
    assert_eq!(v.write(&ro_file, 0, b"x"), Err(FsErr::Denied));
    assert_eq!(v.replace(&ro_file, b"x"), Err(FsErr::Denied));
    assert_eq!(v.truncate(&ro_file, 0), Err(FsErr::Denied));
    assert_eq!(v.create(&ro_root, "b.txt", KIND_FILE).err(), Some(FsErr::Denied));
    assert_eq!(v.unlink(&ro_root, "a.txt"), Err(FsErr::Denied));
    assert_eq!(v.rename(&ro_root, "a.txt", "z"), Err(FsErr::Denied));
    assert_eq!(v.sync(&ro_file), Err(FsErr::Denied));
    assert_eq!(v.snapshot_restore(&ro_file, 1), Err(FsErr::Denied));
    assert_eq!(v.read_all(&f).unwrap(), b"data", "nothing changed");
}

#[test]
fn only_the_root_with_grant_can_administer_the_volume() {
    let (mut v, root) = vol();
    let f = v.create(&root, "a.txt", KIND_FILE).unwrap();
    let no_grant = root.attenuate(Rights::READ.union(Rights::WRITE));
    assert_eq!(v.snapshot_create(&no_grant, b"x").err(), Some(FsErr::Denied));
    assert_eq!(v.scrub(&no_grant).err(), Some(FsErr::Denied));
    assert_eq!(v.retire_bad_block(&no_grant, 100), Err(FsErr::Denied));
    assert_eq!(v.reclaim(&no_grant), Err(FsErr::Denied));
    assert_eq!(v.snapshot_rollback(&no_grant, 1), Err(FsErr::Denied));
    assert_eq!(v.mint(&no_grant, 5, Rights::READ).err(), Some(FsErr::Denied));
    // a file cap, even with GRANT, is delegation of that file only, not administration
    let id = v.stat(&f).unwrap().id;
    let file_grant = v.mint(&root, id, Rights::READ.union(Rights::WRITE).union(Rights::GRANT)).unwrap();
    assert_eq!(v.snapshot_create(&file_grant, b"x").err(), Some(FsErr::Denied));
    // the root can
    let s = v.snapshot_create(&root, b"ok").unwrap();
    assert_eq!(v.snapshots().len(), 1);
    assert!(v.scrub(&root).unwrap().bad.is_empty());
    v.snapshot_delete(&root, s).unwrap();
}

#[test]
fn child_capabilities_never_exceed_the_parent_and_never_carry_grant() {
    let (mut v, root) = vol();
    v.create(&root, "d", KIND_DIR).unwrap();
    let (d, _) = v.lookup(&root, "d").unwrap();
    assert!(!d.allows(Rights::GRANT), "GRANT must not flow down a lookup");
    let ro = root.attenuate(Rights::READ);
    v.create_path(&root, "d/x", KIND_FILE).unwrap();
    let (rod, _) = v.lookup(&ro, "d").unwrap();
    let (rox, _) = v.lookup(&rod, "x").unwrap();
    assert!(rox.allows(Rights::READ) && !rox.allows(Rights::WRITE));
}

#[test]
fn a_path_cannot_climb_out_of_the_directory_it_started_from() {
    let (mut v, root) = vol();
    v.create_path(&root, "apps/a/secret.txt", KIND_FILE).unwrap();
    v.create_path(&root, "apps/b/mine.txt", KIND_FILE).unwrap();
    let (b, _) = v.resolve(&root, "apps/b").unwrap();
    for p in ["../a/secret.txt", "..", "/apps/a/secret.txt", "../../apps/a"] {
        assert!(v.resolve(&b, p).is_err(), "{p} resolved from inside apps/b");
    }
    assert!(v.resolve(&b, "mine.txt").is_ok());
}

#[test]
fn forged_and_foreign_capabilities_are_denied_everywhere() {
    let (mut v, root) = vol();
    let f = v.create(&root, "a.txt", KIND_FILE).unwrap();
    let id = v.stat(&f).unwrap().id;
    let attacker = CapAuthority::new([0xEE; 32]);
    let forged = attacker.mint(ObjKind::Memory, id, Rights::READ.union(Rights::WRITE).union(Rights::GRANT));
    let forged_root = attacker.mint(ObjKind::Memory, OBJ_ROOT_DIR, Rights::READ.union(Rights::WRITE).union(Rights::GRANT));
    assert_eq!(v.read_all(&forged).err(), Some(FsErr::Denied));
    assert_eq!(v.write(&forged, 0, b"x"), Err(FsErr::Denied));
    assert_eq!(v.unlink(&forged_root, "a.txt"), Err(FsErr::Denied));
    assert_eq!(v.snapshot_create(&forged_root, b"x").err(), Some(FsErr::Denied));
    assert_eq!(v.retire_bad_block(&forged_root, 100), Err(FsErr::Denied));
    // wrong object kind is also refused
    let wrong_kind = CapAuthority::new512(SECRET).mint(ObjKind::Endpoint, id, Rights::READ);
    assert_eq!(v.read_all(&wrong_kind).err(), Some(FsErr::Denied));
}

#[test]
fn unlinking_revokes_outstanding_capabilities_and_frees_the_blocks() {
    let (mut v, root) = vol();
    let free0 = v.free_blocks();
    let f = v.create(&root, "a.txt", KIND_FILE).unwrap();
    v.write(&f, 0, &vec![1u8; 50_000]).unwrap();
    let held = f; // a copy handed to an app
    v.unlink(&root, "a.txt").unwrap();
    assert_eq!(v.read_all(&held).err(), Some(FsErr::Denied), "revoked");
    assert_eq!(v.lookup(&root, "a.txt").err(), Some(FsErr::NotFound));
    // directory entries and object are both gone and the space is back (the empty dir block aside)
    assert!(v.free_blocks() + 4 >= free0, "free {} vs {}", v.free_blocks(), free0);
}

#[test]
fn a_non_empty_directory_cannot_be_unlinked() {
    let (mut v, root) = vol();
    v.create_path(&root, "d/x", KIND_FILE).unwrap();
    assert_eq!(v.unlink(&root, "d"), Err(FsErr::NotEmpty));
    let (d, _) = v.lookup(&root, "d").unwrap();
    v.unlink(&d, "x").unwrap();
    v.unlink(&root, "d").unwrap();
}

#[test]
fn rename_keeps_the_object_and_its_capability() {
    let (mut v, root) = vol();
    let f = v.create(&root, "old", KIND_FILE).unwrap();
    v.write(&f, 0, b"payload").unwrap();
    v.rename(&root, "old", "new").unwrap();
    assert_eq!(v.lookup(&root, "old").err(), Some(FsErr::NotFound));
    assert_eq!(v.read_all(&f).unwrap(), b"payload");
    let (n, _) = v.lookup(&root, "new").unwrap();
    assert_eq!(v.read_all(&n).unwrap(), b"payload");
}

/// THE USER-VISIBLE CASE: an editor Save. The file survives unmount and a fresh mount (a restart).
#[test]
fn a_saved_file_survives_a_remount_with_the_same_secret() {
    let (mut v, root) = vol();
    let f = v.create_path(&root, "home/user/doc.txt", KIND_FILE).unwrap();
    v.replace(&f, b"first draft").unwrap();
    v.replace(&f, b"second draft, longer than the first").unwrap();
    let dev = v.unmount(&root).unwrap();
    let (v2, root2) = DiskVolume::mount(dev, SECRET).unwrap();
    let (f2, _) = v2.resolve(&root2, "home/user/doc.txt").unwrap();
    assert_eq!(v2.read_all(&f2).unwrap(), b"second draft, longer than the first");
    // the capability held before the restart still names the same file (same secret)
    assert_eq!(v2.read_all(&f).unwrap(), b"second draft, longer than the first");
}

#[test]
fn a_remount_with_a_different_secret_invalidates_every_old_capability() {
    let (mut v, root) = vol();
    let f = v.create(&root, "a", KIND_FILE).unwrap();
    v.replace(&f, b"x").unwrap();
    let dev = v.unmount(&root).unwrap();
    let (v2, _root2) = DiskVolume::mount(dev, [0x99; 64]).unwrap();
    assert_eq!(v2.read_all(&f).err(), Some(FsErr::Denied));
    assert_eq!(v2.read_all(&root).err(), Some(FsErr::Denied));
}

#[test]
fn replace_is_all_old_or_all_new_across_a_cut() {
    // The cut-everything enumeration of the store covers the commit; this pins the volume-level claim for
    // `replace` specifically: until the commit point a remount sees the OLD content.
    let (mut v, root) = vol();
    let f = v.create(&root, "a", KIND_FILE).unwrap();
    v.replace(&f, b"OLD CONTENT OLD CONTENT").unwrap();
    v.set_autocommit(false);
    v.replace(&f, b"new").unwrap();
    let dev = RamDisk::new(v.device().image().to_vec(), 512);
    let (v2, root2) = DiskVolume::mount(dev, SECRET).unwrap();
    let (f2, _) = v2.resolve(&root2, "a").unwrap();
    assert_eq!(v2.read_all(&f2).unwrap(), b"OLD CONTENT OLD CONTENT");
    v.sync(&root).unwrap();
    let dev = RamDisk::new(v.device().image().to_vec(), 512);
    let (v3, root3) = DiskVolume::mount(dev, SECRET).unwrap();
    let (f3, _) = v3.resolve(&root3, "a").unwrap();
    assert_eq!(v3.read_all(&f3).unwrap(), b"new");
}

#[test]
fn snapshot_restore_heals_a_tampered_file_and_rollback_heals_the_volume() {
    let (mut v, root) = vol();
    let f = v.create_path(&root, "os/kernel.cfg", KIND_FILE).unwrap();
    v.replace(&f, b"trusted master").unwrap();
    let snap = v.snapshot_create(&root, b"master").unwrap();
    v.replace(&f, b"rootkit was here").unwrap();
    assert_eq!(v.snapshot_read(&f, snap, 0, u64::MAX).unwrap(), b"trusted master");
    v.snapshot_restore(&f, snap).unwrap();
    assert_eq!(v.read_all(&f).unwrap(), b"trusted master");
    // volume-wide: a dropper file and a modified file both vanish on rollback
    let (d, _) = v.resolve(&root, "os").unwrap();
    let dropper = v.create(&d, "dropper.bin", KIND_FILE).unwrap();
    v.replace(&dropper, b"MZ").unwrap();
    v.replace(&f, b"tampered again").unwrap();
    v.snapshot_rollback(&root, snap).unwrap();
    let (f, _) = v.resolve(&root, "os/kernel.cfg").unwrap();
    assert_eq!(v.read_all(&f).unwrap(), b"trusted master");
    assert_eq!(v.lookup(&d, "dropper.bin").err(), Some(FsErr::NotFound));
    assert!(v.scrub(&root).unwrap().bad.is_empty());
}

#[test]
fn bad_block_retirement_is_admin_only_and_persistent() {
    let (mut v, root) = vol();
    let f = v.create(&root, "a", KIND_FILE).unwrap();
    v.replace(&f, &vec![9u8; 4096]).unwrap();
    assert_eq!(v.retire_bad_block(&f, 100), Err(FsErr::Denied));
    v.retire_bad_block(&root, 200).unwrap();
    let dev = v.unmount(&root).unwrap();
    let (v2, _) = DiskVolume::mount(dev, SECRET).unwrap();
    assert_eq!(v2.bad_blocks(), vec![200]);
}

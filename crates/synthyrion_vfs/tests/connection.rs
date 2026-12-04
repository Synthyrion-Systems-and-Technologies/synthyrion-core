// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_vfs` wired to `synthyrion_storage`. A file read off a real block device (FAT via
//! synthyrion_storage) is installed into the VFS namespace and read back by path — proving the in-memory namespace
//! correctly ingests bytes that came from persistent storage.

use synthyrion_storage::{read_file, RamDisk};
use synthyrion_vfs::Vfs;

#[test]
fn a_file_from_storage_is_ingested_and_read_by_path() {
    let content = b"persisted bytes, now in the namespace";
    let disk = RamDisk::new(synthyrion_storage::fat32_demo_image(b"DATA    BIN", content), 512);

    // Pull the file off the device, then expose it in the VFS.
    let bytes = read_file(&disk, b"DATA    BIN").expect("read from storage");
    let mut vfs = Vfs::new();
    vfs.create("/data.bin").unwrap();
    vfs.write("/data.bin", &bytes).unwrap();

    assert_eq!(vfs.read("/data.bin").unwrap(), content);
    // Overwriting through the VFS is independent of the on-disk copy.
    vfs.write("/data.bin", b"changed in memory").unwrap();
    assert_eq!(vfs.read("/data.bin").unwrap(), b"changed in memory");
    assert_eq!(read_file(&disk, b"DATA    BIN").unwrap(), content, "the device copy is untouched");
}

/// T2 NEGATIVE HALF — REFUSES **and** IS SAFE, as two separate claims.
///
/// Claim 1 (refusal): every malformed operation on the storage-ingested namespace is refused —
/// reads/writes/appends of absent paths, descending THROUGH a file, unlinking what does not exist,
/// creating a duplicate, reading a directory as a file, and pulling a name that is not on the disk
/// image. Twelve candidates, each must error.
/// Claim 2 (intact): each refusal leaves the namespace byte-identical — inode count, root listing,
/// and the ingested file's content are checked after EVERY refusal, because a `write` that
/// "helpfully" created the missing file (the tab-tree defect class: mutate, then return failure)
/// would pass every `is_err` assertion here.
#[test]
fn t2_negative_malformed_operations_are_refused_and_the_ingested_namespace_is_untouched() {
    let content = b"persisted bytes, guarded by the negative half";
    let disk = RamDisk::new(synthyrion_storage::fat32_demo_image(b"DATA    BIN", content), 512);
    let bytes = read_file(&disk, b"DATA    BIN").expect("read from storage");
    let mut vfs = Vfs::new();
    vfs.create("/data.bin").unwrap();
    vfs.write("/data.bin", &bytes).unwrap();

    let inodes0 = vfs.inode_count();
    let root0 = vfs.list("/").unwrap();

    let mut candidates = 0usize;
    let mut violations: Vec<String> = Vec::new();
    for op in 0..12u32 {
        candidates += 1;
        let (label, refused) = match op {
            0 => ("read of an absent path", vfs.read("/missing").is_err()),
            1 => ("write to an absent path", vfs.write("/missing", b"x").is_err()),
            2 => ("append to an absent path", vfs.append("/missing", b"x").is_err()),
            3 => ("descending through a FILE", vfs.read("/data.bin/child").is_err()),
            4 => ("creating under a FILE", vfs.create("/data.bin/child").is_err()),
            5 => ("mkdir under an absent parent", vfs.mkdir("/no/such/parent").is_err()),
            6 => ("unlink of an absent path", vfs.unlink("/missing").is_err()),
            7 => ("duplicate create", vfs.create("/data.bin").is_err()),
            8 => ("reading the root as a file", vfs.read("/").is_err()),
            9 => ("writing the root as a file", vfs.write("/", b"x").is_err()),
            10 => ("listing a file as a directory", vfs.list("/data.bin").is_err()),
            _ => ("a name that is not on the disk image", read_file(&disk, b"NOPE    BIN").is_err()),
        };
        if !refused {
            violations.push(format!("ACCEPTED: {label}"));
        }
        // The intact half, after EVERY refusal, over the whole observable namespace.
        if vfs.inode_count() != inodes0 {
            violations.push(format!("{label}: refusal changed the inode count"));
        }
        if vfs.list("/").ok().as_ref() != Some(&root0) {
            violations.push(format!("{label}: refusal changed the root listing"));
        }
        if vfs.read("/data.bin").ok().as_deref() != Some(&bytes[..]) {
            violations.push(format!("{label}: refusal changed the ingested file"));
        }
    }

    assert_eq!(candidates, 12, "denominator: twelve refusal candidates must run");
    assert!(
        violations.is_empty(),
        "REFUSES-AND-IS-SAFE violated in {} of {candidates} candidates: {violations:?}",
        violations.len()
    );

    // ALIVENESS — a VFS that refuses everything passes the sweep; the real path must still read,
    // and a real create/write/unlink must still work end to end.
    assert_eq!(vfs.read("/data.bin").unwrap(), bytes, "the ingested file still reads");
    vfs.create("/new.txt").expect("a real create still works");
    vfs.write("/new.txt", b"alive").expect("a real write still works");
    assert_eq!(vfs.read("/new.txt").unwrap(), b"alive");
    vfs.unlink("/new.txt").expect("a real unlink still works");
    assert_eq!(vfs.inode_count(), inodes0, "and the namespace returns to its baseline");
}

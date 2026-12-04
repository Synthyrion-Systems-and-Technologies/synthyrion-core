// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_vfs` as the namespace in the full mount subsystem — `synthyrion_storage` (device+FAT)
//! plus `synthyrion_fs_fat` (format). A FAT file is mounted into the VFS, then exercised with real namespace
//! operations (subdirectories, listing, lookup, unlink) — proving the VFS composes with the storage stack
//! that populates it.

use synthyrion_fs_fat::Bpb;
use synthyrion_storage::{mount_file, BlockDevice, RamDisk};
use synthyrion_vfs::Vfs;

#[test]
fn mounted_files_participate_in_full_namespace_operations() {
    let disk = RamDisk::new(synthyrion_storage::fat32_demo_image(b"NOTES   TXT", b"boot notes"), 512);

    // Sanity: synthyrion_fs_fat sees a real volume on the device.
    let mut boot = [0u8; 512];
    disk.read_sector(0, &mut boot);
    assert!(Bpb::parse(&boot).is_some());

    let mut vfs = Vfs::new();
    vfs.mkdir("/etc").unwrap();
    mount_file(&disk, b"NOTES   TXT", &mut vfs, "/etc/notes.txt").expect("mounts under /etc");

    // Namespace operations on the mounted file.
    assert_eq!(vfs.read("/etc/notes.txt").unwrap(), b"boot notes");
    assert!(vfs.lookup("/etc/notes.txt").is_ok());
    assert!(vfs.list("/etc").unwrap().iter().any(|n| n == "notes.txt"));
    vfs.unlink("/etc/notes.txt").unwrap();
    assert!(vfs.lookup("/etc/notes.txt").is_err(), "unlinked file is gone from the namespace");
}

// ─── T3 NEGATIVE HALF — the OTHER half of the mount bridge's refusals ───────────────────────────────
//
// `mount_file` can fail on either side of the bridge, and only one side is defended.
//
//   * THE FAT SIDE — `synthyrion_storage/tests/proofs.rs:526-583` (`p8_mount_is_faithful_and_fails_without_
//     residue`) sweeps four corrupt-image classes and requires `vfs.read(path).is_err()` after each:
//     a mount that half-creates on a FAT failure is already refused.
//   * THE VFS SIDE — a mount whose DESTINATION is refused. No suite anywhere calls `mount_file` with a
//     destination the namespace will not accept. `synthyrion_vfs/tests/connection.rs:37` sweeps twelve
//     malformed namespace operations and checks the ingested file's bytes after each, but it drives
//     `Vfs` directly and never goes through the bridge.
//
// That asymmetry matters because the bridge is where the two crates meet: the FAT bytes are in hand
// before the namespace is consulted, so a destination refusal is the one moment when a full payload
// and a path that already belongs to somebody else are both live in the same call. The component that
// holds the state is the `Vfs` — `mount_file` returns the verdict and owns nothing.
//
// Every candidate below returns the SAME `MountError::Vfs(..)` it returns today; only the namespace
// left behind can differ.

/// COMPLEMENT over 8 refused destinations x 2 source images: every one is refused as `MountError::Vfs`
/// and the namespace is byte-identical afterwards — inode count, every directory listing, and every
/// file's exact contents — while the block device is still readable and a legitimate mount still lands.
#[test]
fn a_mount_the_namespace_refuses_leaves_the_namespace_byte_identical() {
    let disk_a = RamDisk::new(synthyrion_storage::fat32_demo_image(b"ALPHA   BIN", b"payload ALPHA"), 512);
    let disk_b = RamDisk::new(synthyrion_storage::fat32_demo_image(b"BETA    BIN", b"a DIFFERENT payload, BETA"), 512);

    let mut vfs = Vfs::new();
    vfs.mkdir("/etc").unwrap();
    vfs.mkdir("/lib").unwrap();
    vfs.create("/readme.txt").unwrap();
    vfs.write("/readme.txt", b"the original bytes").unwrap();
    mount_file(&disk_a, b"ALPHA   BIN", &mut vfs, "/etc/notes.txt").expect("the fixture mounts once");

    // The observable namespace: every directory's listing and every file's exact bytes. A snapshot,
    // not a scalar — a refusal that swapped two files' contents conserves the inode count exactly.
    fn namespace(v: &Vfs) -> Vec<String> {
        let mut out = vec![format!("inodes={}", v.inode_count())];
        for dir in ["/", "/etc", "/lib"] {
            out.push(format!("list({dir})={:?}", v.list(dir)));
        }
        for file in ["/readme.txt", "/etc/notes.txt", "/etc/absent", "/lib/absent"] {
            // Rendered as text, not as a byte-vector Debug: the premise assertions below have to be
            // able to SEE the payloads, and `Ok([112, 97, ...])` hides them from any reader too.
            out.push(match v.read(file) {
                Ok(bytes) => format!("read({file})=Ok({})", String::from_utf8_lossy(&bytes)),
                Err(e) => format!("read({file})=Err({e:?})"),
            });
        }
        out
    }
    let before = namespace(&vfs);

    // PREMISE — the snapshot really carries the payloads, or "byte-identical" is a claim about an
    // empty namespace and a clobbered file could never show up in it.
    assert_eq!(vfs.read("/readme.txt").unwrap(), b"the original bytes");
    assert_eq!(vfs.read("/etc/notes.txt").unwrap(), b"payload ALPHA");
    assert!(before.iter().any(|s| s.contains("payload ALPHA")), "the snapshot must contain the mounted bytes");
    assert!(before.iter().any(|s| s.contains("original bytes")), "the snapshot must contain the pre-existing bytes");

    // The candidate set: every way the DESTINATION can be refused, from either source image. Both
    // images are used because a clobber is only visible when the incoming payload differs from the
    // resident one, and each image is the other's difference.
    let destinations: [(&str, &str); 8] = [
        ("Exists — a mounted file", "/etc/notes.txt"),
        ("Exists — an ordinary file", "/readme.txt"),
        ("Exists — a directory", "/etc"),
        ("Exists — an empty directory", "/lib"),
        ("Exists — the root itself", "/"),
        ("NotFound — an absent parent", "/nope/deep.bin"),
        ("NotADir — the parent is a file", "/readme.txt/child"),
        ("NotADir — the parent is a mounted file", "/etc/notes.txt/child"),
    ];
    let sources: [(&str, &[u8; 11]); 2] = [("ALPHA", b"ALPHA   BIN"), ("BETA", b"BETA    BIN")];
    let candidates = destinations.len() * sources.len();
    assert_eq!(candidates, 8 * 2, "the candidate set is arithmetic, not a magic number");
    assert_eq!(candidates, 16);

    let mut violations: Vec<String> = Vec::new();
    for (src_label, name) in sources {
        let dev: &dyn BlockDevice = if src_label == "ALPHA" { &disk_a } else { &disk_b };
        for (label, path) in destinations {
            let got = mount_file(dev, name, &mut vfs, path);
            match got {
                Err(MountError::Vfs(_)) => {}
                other => violations.push(format!("{src_label} -> {path} ({label}): {other:?}, expected MountError::Vfs")),
            }
            // The intact half, after EVERY refusal, over the WHOLE observable namespace.
            let after = namespace(&vfs);
            for (b, a) in before.iter().zip(after.iter()) {
                if b != a {
                    violations.push(format!("{src_label} -> {path} ({label}) changed the namespace: {b} => {a}"));
                }
            }
            if after.len() != before.len() {
                violations.push(format!("{src_label} -> {path} ({label}) changed the namespace's SHAPE"));
            }
        }
    }
    assert!(violations.is_empty(), "a refused mount was not free of residue: {violations:?}");

    // ALIVENESS — the bridge is not simply broken: the device still reads, and a legitimate mount of
    // the OTHER image still lands, at its own path, without disturbing the first.
    let mut boot = [0u8; 512];
    disk_b.read_sector(0, &mut boot);
    assert!(Bpb::parse(&boot).is_some(), "the block device is unchanged and still carries a volume");
    mount_file(&disk_b, b"BETA    BIN", &mut vfs, "/lib/beta.bin").expect("a legitimate mount still lands");
    assert_eq!(vfs.read("/lib/beta.bin").unwrap(), b"a DIFFERENT payload, BETA");
    assert_eq!(vfs.read("/etc/notes.txt").unwrap(), b"payload ALPHA", "the first mount survived the second");
    assert_eq!(vfs.read("/readme.txt").unwrap(), b"the original bytes");
}

use synthyrion_storage::MountError;


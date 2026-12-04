// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_vfs` (the virtual filesystem name model) via `synthyrion_verify`.
//!   P1 create+write+read round-trips a file's bytes; writing an absent path fails NotFound.
//!   P2 the directory tree resolves: mkdir/create nest, list enumerates children, lookup finds them;
//!      a duplicate name is Exists and creating under a non-directory is NotADir.
//!   P3 unlink removes a name (a later read is NotFound); append concatenates onto existing content.

use synthyrion_verify::for_all_in;
use synthyrion_vfs::{Vfs, VfsError};

#[test]
fn proof_create_write_read_round_trips() {
    let v = for_all_in(0, 64, |n| {
        let mut fs = Vfs::new();
        fs.create("/data").unwrap();
        let bytes: Vec<u8> = (0..n).map(|k| (k as u8) ^ 0x5A).collect();
        fs.write("/data", &bytes).unwrap();
        fs.read("/data") == Ok(bytes)
    });
    assert!(v.is_proven_nonvacuous(), "round-trip wrong at len={:?}", v.counterexample());
    assert_eq!(v.cases(), 65);

    // Writing a path that was never created is NotFound (no accidental auto-create).
    let mut fs = Vfs::new();
    assert_eq!(fs.write("/ghost", b"x"), Err(VfsError::NotFound));
}

#[test]
fn proof_directory_tree_resolves() {
    let mut fs = Vfs::new();
    fs.mkdir("/dir").unwrap();
    fs.create("/dir/a").unwrap();
    fs.create("/dir/b").unwrap();

    let mut kids = fs.list("/dir").unwrap();
    kids.sort();
    assert_eq!(kids, vec!["a".to_string(), "b".to_string()], "both children enumerated");
    assert!(fs.lookup("/dir/a").is_ok(), "a nested name resolves");
    assert_eq!(fs.lookup("/dir/missing"), Err(VfsError::NotFound));

    // A duplicate name is rejected, and you cannot create *inside* a regular file.
    assert_eq!(fs.create("/dir/a"), Err(VfsError::Exists));
    assert_eq!(fs.create("/dir/a/deeper"), Err(VfsError::NotADir));
}

#[test]
fn proof_unlink_removes_and_append_concatenates() {
    let mut fs = Vfs::new();
    fs.create("/f").unwrap();
    fs.write("/f", b"abc").unwrap();
    fs.append("/f", b"def").unwrap();
    assert_eq!(fs.read("/f"), Ok(b"abcdef".to_vec()), "append concatenates onto existing content");

    fs.unlink("/f").unwrap();
    assert_eq!(fs.read("/f"), Err(VfsError::NotFound), "the name is gone after unlink");
    assert_eq!(fs.unlink("/f"), Err(VfsError::NotFound), "a second unlink finds nothing");
}

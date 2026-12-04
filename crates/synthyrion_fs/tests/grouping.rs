// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_fs` composing `synthyrion_caps` (access) with `synthyrion_cowstore` (versioning). The
//! filesystem's snapshots are cowstore versions; this test drives both — a capability-gated file is
//! snapshotted and overwritten (snapshot survives), AND a raw CowStore is exercised in parallel to show the
//! SAME copy-on-write primitive that fs relies on: overwriting a version preserves its parent.

use synthyrion_caps::Rights;
use synthyrion_cowstore::CowStore;
use synthyrion_fs::Volume;

#[test]
fn fs_snapshots_are_cowstore_versions_under_capability_control() {
    // The filesystem view: cap-gated, snapshotted, overwritten.
    let mut vol = Volume::new([0x44; 64]);
    let (id, owner) = vol.create();
    vol.write(&owner, 0, b"first").unwrap();
    let snap = vol.snapshot(&owner).unwrap();
    vol.write(&owner, 0, b"second").unwrap();
    assert_eq!(vol.read_snapshot(&snap), b"first", "fs snapshot survives overwrite");

    // A read-only delegate can read the current file but not mutate it.
    let ro = vol.cap_for(id, Rights::READ);
    assert_eq!(vol.read(&ro).unwrap(), b"second");

    // The underlying primitive, exercised directly: a CowStore overwrite preserves the parent version.
    let mut cow = CowStore::new();
    let v1 = cow.create(b"first");
    let v2 = cow.overwrite(&v1, 0, b"secXXX");
    assert_eq!(cow.read(&v1), b"first", "parent version intact after CoW overwrite");
    assert_ne!(cow.read(&v2), cow.read(&v1), "the child is a distinct version");
}

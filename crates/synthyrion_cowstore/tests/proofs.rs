// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_cowstore` (the copy-on-write versioned block store) via `synthyrion_verify`.
//!   P1 create -> read round-trips the exact bytes (variable content and length).
//!   P2 overwrite is copy-on-write: the parent version is untouched; an out-of-range offset is refused.
//!   P3 block accounting: releasing a version's last hold frees its blocks; a retained hold keeps them alive.

use synthyrion_cowstore::CowStore;
use synthyrion_verify::for_all_in;

#[test]
fn proof_create_read_round_trips() {
    // Vary both the length (0..40 bytes, spanning many 8-byte blocks incl. a partial tail) and content.
    let v = for_all_in(0, 40, |n| {
        let mut s = CowStore::new();
        let data: Vec<u8> = (0..n).map(|k| (k as u8).wrapping_mul(37).wrapping_add(1)).collect();
        let ver = s.create(&data);
        s.read(&ver) == data && ver.len() == n
    });
    assert!(v.is_proven_nonvacuous(), "round-trip wrong at len={:?}", v.counterexample());
    assert_eq!(v.cases(), 41);
}

#[test]
fn proof_overwrite_is_copy_on_write_and_range_checked() {
    let mut s = CowStore::new();
    let parent = s.create(b"AAAABBBBCCCC");

    // A CoW overwrite yields a new version with the write applied; the parent still reads its old bytes.
    let child = s.overwrite(&parent, 0, b"Z");
    assert_eq!(s.read(&parent), b"AAAABBBBCCCC", "parent version is an untouched snapshot");
    assert_eq!(&s.read(&child)[..1], b"Z", "child carries the write");
    assert_eq!(s.read(&child).len(), 12, "unchanged length");

    // Extending past the end grows the file (zero-filled gap).
    let grown = s.overwrite(&parent, 14, b"Q");
    let g = s.read(&grown);
    assert_eq!(g.len(), 15);
    assert_eq!(g[13], 0, "the gap is zero-filled");
    assert_eq!(g[14], b'Q');

    // An absurd offset is refused (returns the parent unchanged) rather than OOM-ing.
    let refused = s.overwrite(&parent, usize::MAX, b"x");
    assert_eq!(s.read(&refused), b"AAAABBBBCCCC", "out-of-range write refused, parent returned");
}

#[test]
fn proof_release_frees_and_retain_keeps_alive() {
    let mut s = CowStore::new();
    assert_eq!(s.live_blocks(), 0);

    let v = s.create(b"payload-here"); // several blocks
    assert!(s.live_blocks() > 0, "creating a version allocates blocks");

    // A second, independent hold via retain; releasing one hold must NOT free the shared blocks.
    s.retain(&v);
    let blocks_alive = s.live_blocks();
    s.release(v.clone());
    assert_eq!(s.live_blocks(), blocks_alive, "the retained hold keeps every block alive");

    // Releasing the last hold frees everything.
    s.release(v);
    assert_eq!(s.live_blocks(), 0, "the final release frees all blocks");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_cowstore` wired to its consumer `synthyrion_fs`. The SYNTHYRION filesystem's snapshots ARE
//! cowstore's copy-on-write versioning; this proves the guarantee surfaces through the filesystem — a
//! snapshot taken before an overwrite still reads the original bytes, because cowstore preserved the old
//! blocks by structural sharing rather than copying.

use synthyrion_cowstore::{CowStore, Version, MAX_FILE_BYTES};
use synthyrion_fs::Volume;

#[test]
fn a_filesystem_snapshot_preserves_pre_overwrite_data_via_cow() {
    let mut vol = Volume::new([0x11; 64]);
    let (_id, owner) = vol.create();
    vol.write(&owner, 0, b"version one").unwrap();

    // Snapshot, then overwrite the live file.
    let snap = vol.snapshot(&owner).expect("snapshot");
    vol.write(&owner, 0, b"version two").unwrap();

    // Live file changed; the snapshot still shows the old bytes (cowstore kept the old version).
    assert_eq!(vol.read(&owner).unwrap(), b"version two");
    assert_eq!(vol.read_snapshot(&snap), b"version one", "CoW preserved the snapshot's data");
}

// ---------------------------------------------------------------------------------------------
// TIER 2 — NEGATIVE HALF (WD-N5 batch 5). THE CONJUNCT: **OBJECT** — the byte range a write names.
//
// `overwrite` range-checks `offset + len` against `MAX_FILE_BYTES` and refuses by returning the
// parent, because the alternative is a multi-hundred-megabyte sparse `resize` and an OOM during a
// filesystem write. `tests/proofs.rs::proof_overwrite_is_copy_on_write_and_range_checked` exercises
// that refusal at exactly one offset and reads exactly one thing: the BYTES of what came back.
//
// What it cannot see is the cost. The refusal sits between `self.read(parent)` and the block
// rebuild loop, so moving it four lines later — after the loop rather than before — would return
// the same bytes at every offset while allocating a fresh block for every chunk of a file that
// may be a quarter of a gigabyte, and then throwing the handle away. Leaked blocks, green suite.
// `live_blocks()` is the store's own sharing metric and the only thing that would notice, and
// nothing asserts it across a refusal.
// ---------------------------------------------------------------------------------------------

/// The store's whole observable state: the live block count, and the bytes every live version
/// still reads. A leak moves the first; a corrupted refcount moves the second.
fn store_view(s: &CowStore, versions: &[&Version]) -> (usize, Vec<Vec<u8>>) {
    (s.live_blocks(), versions.iter().map(|v| s.read(v)).collect())
}

#[test]
fn a_refused_overwrite_must_not_allocate_or_disturb_a_single_block() {
    const BASE: &[u8] = b"AAAAAAAABBBBBBBBCCCCCCCCDDDDDDDD"; // 4 blocks at BLOCK_SIZE 8

    // THE PREMISE, ASSERTED: the store holds shared blocks with refcounts above one, so both a
    // leak and an over-decref have somewhere to show. An empty store would satisfy everything.
    {
        let mut s = CowStore::new();
        let parent = s.create(BASE);
        let child = s.overwrite(&parent, 8, b"XXXXXXXX");
        assert_eq!(s.live_blocks(), 5, "4 parent blocks + 1 rewritten; three are SHARED");
        assert_eq!(s.read(&parent), BASE);
        assert_eq!(&s.read(&child)[8..16], b"XXXXXXXX");
    }

    // THE CANDIDATE SET: every (offset, write length) pair whose end runs past MAX_FILE_BYTES or
    // overflows `usize` outright. `MAX_FILE_BYTES` itself is the boundary offset — end is one past
    // the limit for even a single byte — and the two extremes catch a missing `checked_add`.
    let offsets: [usize; 5] =
        [MAX_FILE_BYTES, MAX_FILE_BYTES + 1, usize::MAX / 2, usize::MAX - 3, usize::MAX];
    let lengths: [usize; 3] = [1, 8, 17];
    let mut candidates: Vec<(usize, usize)> = Vec::new();
    for off in offsets {
        for len in lengths {
            candidates.push((off, len));
        }
    }
    assert_eq!(candidates.len(), offsets.len() * lengths.len(), "the denominator, as arithmetic");
    assert_eq!(candidates.len(), 15, "the denominator, as a literal — a silent shrink fails here");

    let mut violations: Vec<String> = Vec::new();
    for (offset, len) in candidates.iter().copied() {
        let mut s = CowStore::new();
        let parent = s.create(BASE);
        let child = s.overwrite(&parent, 8, b"XXXXXXXX");
        let before = store_view(&s, &[&parent, &child]);

        let refused = s.overwrite(&parent, offset, &vec![b'Z'; len]);
        let after = store_view(&s, &[&parent, &child]);

        // CLAIM 1 — it was refused: what came back is the parent's content, byte for byte, with
        // none of the write in it.
        let got = s.read(&refused);
        if got != BASE {
            violations.push(format!("offset {offset} len {len}: refusal returned {} bytes", got.len()));
        }
        if got.contains(&b'Z') {
            violations.push(format!("offset {offset} len {len}: the refused write LANDED"));
        }
        // CLAIM 2 — nothing was allocated and nothing was freed: the sharing metric and every live
        // version's bytes are exactly as they were.
        if after != before {
            violations.push(format!(
                "offset {offset} len {len} DISTURBED the store: {} live blocks -> {}",
                before.0, after.0
            ));
        }
        // CLAIM 3 — THE LEAK WITNESS, and the reason claims 1 and 2 are not enough. `live_blocks`
        // counts BLOCKS, not references, so a refusal that ran the sharing loop before checking
        // the range would incref every block it touched and move neither number above. Releasing
        // the two real holders must take the store to empty; a stray reference is exactly what
        // stops that. WD-24.2 RULED, 2026-08-07: `refused` used to alias the parent's ids WITHOUT an
        // incref, so this line had to be `drop(refused)` — releasing it would have freed blocks the
        // parent still named. `overwrite` now `retain`s on the refusal path, so the handle it returns
        // is a real one and is released like any other. Reverting that fix fails this line.
        s.release(refused);
        s.release(child);
        s.release(parent);
        if s.live_blocks() != 0 {
            violations.push(format!(
                "offset {offset} len {len} LEAKED a reference: {} block(s) outlive every holder",
                s.live_blocks()
            ));
        }
    }
    assert!(
        violations.is_empty(),
        "a refused overwrite must allocate nothing and free nothing; {} violation(s): {:#?}",
        violations.len(),
        violations
    );

    // THE CONTROL. Without it, a CowStore whose `overwrite` refused everything would pass all 15:
    // an in-range write must still produce a new version, still share the untouched blocks, and
    // still leave the parent readable.
    let mut s = CowStore::new();
    let parent = s.create(BASE);
    let child = s.overwrite(&parent, 24, b"YYYYYYYY");
    assert_eq!(s.live_blocks(), 5, "one new block; the other three are shared");
    assert_eq!(&s.read(&child)[24..], b"YYYYYYYY", "the in-range write lands");
    assert_eq!(s.read(&parent), BASE, "and the parent is still an untouched snapshot");
}

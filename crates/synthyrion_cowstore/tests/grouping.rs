// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_cowstore` under the capability-addressed filesystem — `synthyrion_fs` + `synthyrion_caps`.
//! Shows the two roles cowstore plays composed together: structural sharing (a snapshot survives an
//! overwrite) AND capability gating (a read-only cap can read the file but not mutate it). The versioned
//! store and the capability model meet at the filesystem.

use synthyrion_caps::Rights;
use synthyrion_fs::{FsError, Volume};

#[test]
fn versioned_capability_addressed_file_snapshots_and_gates_access() {
    let mut vol = Volume::new([0x22; 64]);
    let (id, owner) = vol.create();
    vol.write(&owner, 0, b"original").unwrap();
    let snap = vol.snapshot(&owner).unwrap();

    // A read-only capability may read but not write (capability gate).
    let ro = vol.cap_for(id, Rights::READ);
    assert_eq!(vol.read(&ro).unwrap(), b"original");
    assert_eq!(vol.write(&ro, 0, b"hijack"), Err(FsError::Denied), "read-only cap cannot mutate");

    // The owner overwrites; the snapshot still holds the original (cowstore structural sharing).
    vol.write(&owner, 0, b"rewritten").unwrap();
    assert_eq!(vol.read(&owner).unwrap(), b"rewritten");
    assert_eq!(vol.read_snapshot(&snap), b"original", "snapshot survives the overwrite");
}

// ─── T3 NEGATIVE HALF — a DENIED operation must leave the whole store, not just the file ─────────────
//
// The positive test asserts `Err(FsError::Denied)` and then re-reads ONE file. What it cannot see is
// the layer underneath: `Volume::write` does `overwrite` then `release(old)`, so a denial that leaks
// past the authority gate into the CoW bookkeeping frees blocks other versions still depend on. The
// file reads correctly afterwards — until the block is reused. That is the wallet shape exactly: the
// guarded query stays right while the composition is damaged.
//
// COUNTED FIXTURE AUDIT over the whole group (synthyrion_fs + synthyrion_cowstore, 18 tests: 4+1+1+3 fs,
// 4+1+1+3 cowstore): `live_blocks()` has 17 call sites and **0 of them follow a DENIED operation** —
// every one measures accounting after a SUCCESSFUL create/write/release. `FsError::Denied` is
// asserted at 5 sites and not one re-checks block accounting or any OTHER file. So the composed
// claim "a denial costs the store nothing" is asserted nowhere in the tree.
//
// WD-13.6 REDUNDANCY, identified in advance and NOT probed: the `authorize` rights/kind conjuncts
// are already killed by `synthyrion_fs`'s own `forged cap must be denied` unit test. A probe there proves
// nothing about this file. The probe below targets the accounting, which nothing else reaches.

#[test]
fn a_denied_operation_costs_the_backing_store_nothing() {
    let mut vol = Volume::new([0x33; 64]);

    // A populated group: three files, a snapshot on each, and a bystander written after its snapshot
    // so live blocks are genuinely SHARED rather than one version per file.
    let (id_a, owner_a) = vol.create();
    let (id_b, owner_b) = vol.create();
    let (id_c, owner_c) = vol.create();
    vol.write(&owner_a, 0, b"alpha-alpha-alpha").unwrap();
    vol.write(&owner_b, 0, b"bravo-bravo-bravo").unwrap();
    vol.write(&owner_c, 0, b"charlie-charlie--").unwrap();
    let snap_a = vol.snapshot(&owner_a).unwrap();
    let snap_b = vol.snapshot(&owner_b).unwrap();
    vol.write(&owner_b, 0, b"BRAVO").unwrap(); // b now shares blocks with its own snapshot

    // Baseline over the WHOLE group, and the accounting asserted NON-VACUOUS before it is trusted:
    // a store with 0 live blocks would make every "unchanged" claim below a 0 == 0 green.
    let blocks_before = vol.live_blocks();
    assert!(blocks_before > 0, "NO DENOMINATOR — the store holds no blocks, so unchanged proves nothing");
    let files_before: Vec<Vec<u8>> = [&owner_a, &owner_b, &owner_c]
        .iter()
        .map(|c| vol.read(c).expect("the owner may read"))
        .collect();
    let snaps_before = (vol.read_snapshot(&snap_a), vol.read_snapshot(&snap_b));
    assert!(files_before.iter().all(|f| !f.is_empty()), "a baseline file is empty — the fixture is vacuous");

    // THE BATTERY — every refusal route the composed volume exposes, each asserted by NAME.
    // (a) an attenuated read-only cap attempting each mutating operation;
    // (b) a cap sealed by a FOREIGN authority (the forgery route);
    // (c) a genuine-authority cap for a file id that does not exist -> NotFound, a DIFFERENT refusal
    //     that must be just as free of side effects.
    let ro_a = vol.cap_for(id_a, Rights::READ);
    let foreign = Volume::new([0x99; 64]).cap_for(id_b, Rights::READ.union(Rights::WRITE));
    let ghost = vol.cap_for(4242, Rights::READ.union(Rights::WRITE));

    assert_eq!(vol.write(&ro_a, 0, b"hijack"), Err(FsError::Denied), "read-only cap must not write");
    assert_eq!(vol.write(&ro_a, 900, b"far"), Err(FsError::Denied), "nor write past the end");
    assert_eq!(vol.write(&foreign, 0, b"hijack"), Err(FsError::Denied), "a foreign-authority cap must not write");
    assert!(vol.read(&foreign).is_err(), "nor read");
    assert!(vol.snapshot(&foreign).is_err(), "nor snapshot");
    assert_eq!(vol.write(&ghost, 0, b"hijack"), Err(FsError::NotFound), "a cap for no file must not write");
    assert!(vol.read(&ghost).is_err(), "nor read");
    assert!(vol.snapshot(&ghost).is_err(), "nor snapshot");

    // THE WHOLE-GROUP ORACLE. Half 1: the file contents, all three, by name.
    let files_after: Vec<Vec<u8>> = [&owner_a, &owner_b, &owner_c]
        .iter()
        .map(|c| vol.read(c).expect("the owner may still read"))
        .collect();
    let mut moved: Vec<(u64, Vec<u8>, Vec<u8>)> = Vec::new();
    for (i, id) in [id_a, id_b, id_c].into_iter().enumerate() {
        if files_after[i] != files_before[i] {
            moved.push((id, files_before[i].clone(), files_after[i].clone()));
        }
    }
    assert!(moved.is_empty(), "a denied operation changed a file — (id, was, now): {moved:?}");

    // Half 2: the SNAPSHOTS, which no refusal names and every refusal could orphan.
    assert_eq!(
        (vol.read_snapshot(&snap_a), vol.read_snapshot(&snap_b)),
        snaps_before,
        "a denied operation moved a snapshot's bytes"
    );

    // Half 3: THE BLOCK ACCOUNTING — the layer the refusal is two calls above, and the only place a
    // released-but-still-referenced block is visible before it is reused.
    assert_eq!(
        vol.live_blocks(),
        blocks_before,
        "a denied operation moved the live block count — the CoW store paid for a refusal"
    );

    // ALIVENESS — a volume that denied everything would satisfy every assertion above. The genuine
    // owner cap must still work, and the snapshot must still be independent of the new write.
    vol.write(&owner_a, 0, b"AFTER").unwrap();
    assert_eq!(&vol.read(&owner_a).unwrap()[..5], b"AFTER", "the genuine cap must still write");
    assert_eq!(vol.read_snapshot(&snap_a), snaps_before.0, "the snapshot is still independent");

    // Half 4: THE DIFFERENTIAL, and it is here because HALF 3 WAS NOT ENOUGH — measured, not assumed.
    //
    // `live_blocks()` counts DISTINCT live blocks, not holds. A denial that takes an extra retain and
    // never drops it leaks a REFCOUNT, which half 3 cannot see at all: the count is identical while
    // the block can now never be freed. That was probe F2, and this test passed it. So the oracle is
    // finished by draining BOTH volumes to the same point and comparing — a twin that received every
    // successful operation and NONE of the denials. Any hold the refusals took shows up as a block
    // the real volume cannot free and the twin can.
    let mut twin = Volume::new([0x33; 64]);
    let (_ta, towner_a) = twin.create();
    let (_tb, towner_b) = twin.create();
    let (_tc, towner_c) = twin.create();
    twin.write(&towner_a, 0, b"alpha-alpha-alpha").unwrap();
    twin.write(&towner_b, 0, b"bravo-bravo-bravo").unwrap();
    twin.write(&towner_c, 0, b"charlie-charlie--").unwrap();
    let tsnap_a = twin.snapshot(&towner_a).unwrap();
    let tsnap_b = twin.snapshot(&towner_b).unwrap();
    twin.write(&towner_b, 0, b"BRAVO").unwrap();
    twin.write(&towner_a, 0, b"AFTER").unwrap();

    assert_eq!(
        vol.live_blocks(),
        twin.live_blocks(),
        "the denied operations left the store holding blocks a denial-free twin does not"
    );
    vol.drop_snapshot(snap_a);
    vol.drop_snapshot(snap_b);
    twin.drop_snapshot(tsnap_a);
    twin.drop_snapshot(tsnap_b);
    assert_eq!(
        vol.live_blocks(),
        twin.live_blocks(),
        "after every snapshot is returned, the denials still hold blocks the twin has freed — a LEAKED HOLD"
    );
    // Non-vacuity of the differential itself: if both volumes drained to nothing the comparison above
    // would be 0 == 0 and could not fail. The three live files must still hold blocks.
    assert!(twin.live_blocks() > 0, "NO DENOMINATOR — the twin drained to zero, so the comparison is vacuous");
}

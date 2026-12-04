// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_fs` (the capability-addressed, CoW filesystem) via `synthyrion_verify`.
//!   P1 write-then-read round-trips the bytes; a capability minted by another volume opens nothing.
//!   P2 an attenuated (read-only) capability reads but is denied writes — authority is enforced, not advisory.
//!   P3 a snapshot is point-in-time: it keeps the old bytes through a later overwrite (copy-on-write).

use synthyrion_caps::Rights;
use synthyrion_fs::Volume;
use synthyrion_verify::for_all_in;

#[test]
fn proof_round_trip_and_foreign_cap_is_denied() {
    // A cap from a DIFFERENT volume (different sealing secret) must never open a file here — the
    // authority gate rejects it even though the file ids collide (both volumes start at id 0).
    let mut other = Volume::new([0x22; 64]);
    let (_f, foreign_cap) = other.create();

    let v = for_all_in(0, 255, |i| {
        let mut vol = Volume::new([0x11; 64]);
        let (_file, cap) = vol.create();
        let payload = [i as u8, 0xAA, (i >> 1) as u8, 0xBB];
        vol.write(&cap, 0, &payload).unwrap();
        let read_back = vol.read(&cap).unwrap() == payload.to_vec();
        let foreign_denied = vol.read(&foreign_cap).is_err();
        read_back && foreign_denied
    });
    assert!(v.is_proven_nonvacuous(), "round-trip/authority wrong at i={:?}", v.counterexample());
    assert_eq!(v.cases(), 256);
}

#[test]
fn proof_attenuated_cap_reads_but_cannot_write() {
    let mut vol = Volume::new([0x33; 64]);
    let (file, owner) = vol.create();
    vol.write(&owner, 0, b"secret-contents").unwrap();

    // Hand out a read-only cap for the same file: it can read, but a write through it is refused.
    let ro = vol.cap_for(file, Rights::READ);
    assert_eq!(vol.read(&ro).unwrap(), b"secret-contents", "the read-only cap can read");
    assert!(vol.write(&ro, 0, b"tampered").is_err(), "a read-only cap cannot write");
    // and the file is untouched by the rejected write
    assert_eq!(vol.read(&owner).unwrap(), b"secret-contents");
}

#[test]
fn proof_snapshot_is_point_in_time_under_cow() {
    let mut vol = Volume::new([0x44; 64]);
    let (_file, cap) = vol.create();
    vol.write(&cap, 0, b"version-one").unwrap();

    let snap = vol.snapshot(&cap).unwrap();
    vol.write(&cap, 0, b"version-two-is-longer").unwrap(); // overwrite AND extend

    assert_eq!(vol.read_snapshot(&snap), b"version-one", "the snapshot still reads the old version");
    assert_eq!(vol.read(&cap).unwrap(), b"version-two-is-longer", "the live file moved on");
    vol.drop_snapshot(snap);
}

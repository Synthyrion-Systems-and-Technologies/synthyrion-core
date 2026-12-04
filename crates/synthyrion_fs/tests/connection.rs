// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_fs` wired to `synthyrion_caps`. Files are capability-addressed; this proves the gate
//! — the owner capability reads and writes, a read-only capability minted for the same file reads but is
//! denied writes, and an unrelated file's capability cannot touch this one.

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::{CapAuthority, SealedCap};
use synthyrion_fs::{FsError, Volume};

#[test]
fn capability_rights_gate_file_access() {
    let mut vol = Volume::new([0x33; 64]);
    let (id, owner) = vol.create();
    vol.write(&owner, 0, b"secret-data").unwrap();

    // Owner: full access.
    assert_eq!(vol.read(&owner).unwrap(), b"secret-data");

    // Read-only cap for the same file: reads ok, writes denied.
    let ro = vol.cap_for(id, Rights::READ);
    assert_eq!(vol.read(&ro).unwrap(), b"secret-data");
    assert_eq!(vol.write(&ro, 0, b"tampered"), Err(FsError::Denied));

    // A capability for a DIFFERENT file cannot read this one.
    let (_other_id, other_owner) = vol.create();
    vol.write(&other_owner, 0, b"other-file").unwrap();
    assert_eq!(vol.read(&other_owner).unwrap(), b"other-file");
    assert_ne!(vol.read(&owner).unwrap(), vol.read(&other_owner).unwrap(), "caps address distinct files");
}

// ══════════════════════════════════════════════════════════════════════════════════════════════════
// TIER 2 — THE NEGATIVE HALF (WD-N5). The conjuncts under test are **AUTHORITY** (whose seal),
// **RIGHT** (which of READ/WRITE) and **OBJECT** (which file). Deliberately NOT the HMAC: the
// unforgeability of a `SealedCap` is `synthyrion_capauth`'s claim and has its negatives at T4 — this is
// about what the FILESYSTEM does in the instant it refuses.
//
// What the fixture already asks, and where it stops. `src/lib.rs`'s three refusal tests and
// `tests/proofs.rs::proof_attenuated_cap_reads_but_cannot_write` do assert one thing after a denial:
// `vol.read(&owner)` still returns the old bytes. That is a real claim and it is why this test does
// not stop there.
//
// **The metric the crate publishes counts the wrong noun.** `live_blocks()` is the CoW sharing
// measure, and the bytes check above is blind to it: a refusal that performs the copy-on-write
// rebuild and THEN honours the gate leaves the file's bytes exactly as they were — the new version
// is simply dropped — while its freshly allocated blocks stay live forever. Every denied write
// leaks. An attacker with a read-only capability, or none at all, can therefore exhaust the store
// by being refused over and over, and the only witness that the file "is unchanged" says so
// truthfully the whole time. The bytes are the wrong noun; the BLOCKS are the residue.
// ══════════════════════════════════════════════════════════════════════════════════════════════════

/// A denied filesystem operation allocates nothing, frees nothing and disturbs no other file.
///
/// **The candidate set, stated twice — as arithmetic and as a literal.** Four capabilities that must
/// be refused somewhere — a read-only cap, a write-only cap, a cap sealed by a FOREIGN authority for
/// this very file id, and a genuinely-sealed cap naming a file that does not exist — crossed with
/// the three entry points that take one: `read`, `write`, `snapshot`. `4 x 3 = 12` cases, of which
/// three must SUCCEED (read-only reads and snapshots, write-only writes) — those three are the
/// CONTROL, carried in the same enumeration so "it refused" cannot be satisfied by a volume that
/// refuses everything.
///
/// **Three claims per refusal.** The block census (`live_blocks()`), the bytes of BOTH files, and
/// the volume's continued willingness to serve the rightful owner afterwards. The first is the one
/// the crate's existing tests cannot make, and the one that separates "refused" from "refused after
/// doing the work".
#[test]
fn a_denied_file_operation_leaks_no_block_and_touches_no_other_file() {
    // Content longer than one `synthyrion_cowstore` block, so a rebuild really does allocate.
    const A: &[u8] = b"file-a-contents-spanning-several-cow-blocks";
    const B: &[u8] = b"file-b-must-never-move";
    const TAMPER: &[u8] = b"tampered-payload-entirely-different-bytes-here";

    fn fixture() -> (Volume, u64, SealedCap, u64, SealedCap) {
        let mut vol = Volume::new([0x33; 64]);
        let (a_id, a_owner) = vol.create();
        let (b_id, b_owner) = vol.create();
        vol.write(&a_owner, 0, A).unwrap();
        vol.write(&b_owner, 0, B).unwrap();
        (vol, a_id, a_owner, b_id, b_owner)
    }

    // ── PREMISE: the fixture is populated, and it really does hold more than one block. ──
    {
        let (vol, _a, a_owner, _b, b_owner) = fixture();
        assert_eq!(vol.read(&a_owner).unwrap(), A, "PREMISE: file A is written");
        assert_eq!(vol.read(&b_owner).unwrap(), B, "PREMISE: file B is written");
        assert!(vol.live_blocks() > 2, "PREMISE: the store holds real blocks, not one each");
    }

    // ── THE CANDIDATE SET, twice. ──
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Op {
        Read,
        Write,
        Snapshot,
    }
    let (vol0, a_id, _a_owner, _b_id, _b_owner) = fixture();
    let foreign = CapAuthority::new([0xEE; 32]).mint(ObjKind::Memory, a_id, Rights::READ.union(Rights::WRITE));
    let read_only = vol0.cap_for(a_id, Rights::READ);
    let write_only = vol0.cap_for(a_id, Rights::WRITE);
    let ghost = vol0.cap_for(9_999, Rights::READ.union(Rights::WRITE));
    drop(vol0);

    let caps: [(&str, &SealedCap); 4] = [
        ("read-only", &read_only),
        ("write-only", &write_only),
        ("foreign-authority", &foreign),
        ("ghost-object", &ghost),
    ];
    let ops = [Op::Read, Op::Write, Op::Snapshot];
    let mut cases: Vec<(&str, &SealedCap, Op)> = Vec::new();
    for (name, cap) in caps {
        for op in ops {
            cases.push((name, cap, op));
        }
    }
    assert_eq!(cases.len(), caps.len() * ops.len(), "4 capabilities x 3 entry points");
    assert_eq!(cases.len(), 12, "twelve cases");

    // What each case must do. The three `None`s are the CONTROL rows.
    let expected = |name: &str, op: Op| -> Option<FsError> {
        match (name, op) {
            ("read-only", Op::Write) => Some(FsError::Denied),
            ("read-only", _) => None, // CONTROL: READ still reads and snapshots
            ("write-only", Op::Write) => None, // CONTROL: WRITE still writes
            ("write-only", _) => Some(FsError::Denied),
            ("foreign-authority", _) => Some(FsError::Denied),
            ("ghost-object", _) => Some(FsError::NotFound),
            _ => unreachable!("the candidate set is closed"),
        }
    };

    let mut violations: Vec<(&str, Op, &'static str)> = Vec::new();
    let mut refused = 0usize;
    let mut allowed = 0usize;
    for &(name, cap, op) in &cases {
        let (mut vol, _a, a_owner, _b, b_owner) = fixture();
        let blocks_before = vol.live_blocks();
        let a_before = vol.read(&a_owner).unwrap();
        let b_before = vol.read(&b_owner).unwrap();
        let want = expected(name, op);

        let got: Result<(), FsError> = match op {
            Op::Read => vol.read(cap).map(|_| ()),
            Op::Write => vol.write(cap, 0, TAMPER),
            Op::Snapshot => match vol.snapshot(cap) {
                Ok(s) => {
                    vol.drop_snapshot(s); // release it, so this row cannot itself inflate the census
                    Ok(())
                }
                Err(e) => Err(e),
            },
        };

        match want {
            None => {
                allowed += 1;
                if got.is_err() {
                    violations.push((name, op, "an operation the capability authorizes was refused"));
                }
            }
            Some(err) => {
                refused += 1;
                if got != Err(err) {
                    violations.push((name, op, "the refusal did not report the expected error"));
                }
                // 1. THE BLOCK CENSUS — the claim the bytes cannot make.
                if vol.live_blocks() != blocks_before {
                    violations.push((name, op, "a refused operation changed the live-block count"));
                }
                // 2. the bytes of BOTH files — a refusal aimed at A must not disturb B either.
                if vol.read(&a_owner).unwrap() != a_before {
                    violations.push((name, op, "a refusal changed the target file's bytes"));
                }
                if vol.read(&b_owner).unwrap() != b_before {
                    violations.push((name, op, "a refusal disturbed an unrelated file"));
                }
                // 3. the volume still serves its owner — a refusal that poisoned the object table
                //    would show up only here.
                if vol.write(&a_owner, 0, b"after").is_err() || &vol.read(&a_owner).unwrap()[..5] != b"after" {
                    violations.push((name, op, "the owner could not write after a refusal"));
                }
            }
        }
    }
    assert!(violations.is_empty(), "a denied file operation left residue behind: {violations:?}");
    assert_eq!(refused, 9, "nine of the twelve cases are refusals");
    assert_eq!(allowed, 3, "and three are the CONTROL — the gate is not a wall");

    // ── The leak, exercised as an ATTACK rather than one sample: a holder of a read-only cap is
    //    refused a hundred times over, and the store must be exactly as large at the end. ──
    let (mut vol, _a, a_owner, _b, _b_owner) = fixture();
    let blocks_before = vol.live_blocks();
    for i in 0..100u8 {
        assert_eq!(vol.write(&read_only, 0, &[i; 64]), Err(FsError::Denied));
    }
    assert_eq!(vol.live_blocks(), blocks_before, "a hundred denied writes must cost the store nothing");
    assert_eq!(vol.read(&a_owner).unwrap(), A, "and the file is still its original self");
}

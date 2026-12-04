// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_caps` (the Rights/ObjKind primitive) realized through `synthyrion_capauth`. The caps
//! crate defines WHAT authority means; capauth makes it unforgeable. Proves the rights lattice composes with
//! sealing — a union of rights round-trips through a sealed cap, and an object/kind mismatch is visible.

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::CapAuthority;

#[test]
fn the_rights_lattice_survives_sealing() {
    let auth = CapAuthority::new([5u8; 32]);
    let full = Rights::READ.union(Rights::WRITE).union(Rights::GRANT);
    let cap = auth.mint(ObjKind::Device, 9, full);

    assert_eq!(cap.rights(), full, "the exact rights set round-trips through the seal");
    assert!(cap.allows(Rights::GRANT), "GRANT (delegation) is present");
    assert_eq!(cap.kind(), ObjKind::Device);
    assert_eq!(cap.object(), 9);

    // Different object kinds are distinct capabilities even at the same id.
    let other = auth.mint(ObjKind::Task, 9, Rights::READ);
    assert_ne!(cap.kind(), other.kind(), "Device@9 and Task@9 are different capabilities");
}

/// T2 NEGATIVE HALF — REFUSES **and** IS SAFE, as two separate claims.
///
/// Claim 1 (refusal): a cap sealed by any FOREIGN authority is refused by this authority, and every
/// right the genuine cap was NOT minted with is denied by the rights algebra.
/// Claim 2 (intact): each refusal leaves the authority's observable state — generation and the
/// object's epoch — exactly where it was. A refused verify that rotated an epoch would silently
/// revoke bystander capabilities (the `synthyrion_capauth` K2 defect class), and every pre-existing test
/// here would stay green; this assertion is what makes that visible at the caps↔capauth seam.
///
/// DENOMINATOR: 6 foreign authorities + 6 ungranted rights = 12 refusal candidates, asserted below —
/// an enumeration that silently shrank to 0 fails rather than passing vacuously.
#[test]
fn t2_negative_foreign_seals_and_ungranted_rights_are_refused_and_disturb_nothing() {
    let auth = CapAuthority::new([5u8; 32]);
    let genuine = auth.mint(ObjKind::Device, 9, Rights::READ);
    let gen0 = auth.generation();
    let epoch0 = auth.object_epoch(9);

    let mut candidates = 0usize;
    let mut violations: Vec<String> = Vec::new();

    // Refusal candidates, band 1: right-shaped caps from six WRONG authorities.
    for seed in [[0u8; 32], [1u8; 32], [4u8; 32], [6u8; 32], [0x5Au8; 32], [0xFFu8; 32]] {
        candidates += 1;
        let foreign = CapAuthority::new(seed)
            .mint(ObjKind::Device, 9, Rights::READ.union(Rights::WRITE).union(Rights::GRANT));
        if auth.verify(&foreign) {
            violations.push(format!("foreign seal from seed {:02x} VERIFIED", seed[0]));
        }
        if auth.generation() != gen0 || auth.object_epoch(9) != epoch0 {
            violations.push(format!(
                "refusing seed {:02x} moved authority state: gen {}->{}, epoch {}->{}",
                seed[0], gen0, auth.generation(), epoch0, auth.object_epoch(9)
            ));
        }
    }

    // Refusal candidates, band 2: every right the genuine READ-only cap was not minted with.
    for (name, r) in [
        ("WRITE", Rights::WRITE),
        ("EXECUTE", Rights::EXECUTE),
        ("MAP", Rights::MAP),
        ("GRANT", Rights::GRANT),
        ("SIGN", Rights::SIGN),
        ("DECRYPT", Rights::DECRYPT),
    ] {
        candidates += 1;
        if genuine.allows(r) {
            violations.push(format!("READ-only cap allows {name}"));
        }
    }

    assert_eq!(candidates, 12, "denominator: the refusal enumeration must actually run");
    assert!(
        violations.is_empty(),
        "REFUSES-AND-IS-SAFE violated in {} of {candidates} candidates: {violations:?}",
        violations.len()
    );

    // ALIVENESS — a seam that refuses everything cannot pass this test: the genuine seal still
    // verifies and the granted right is still allowed, AFTER all twelve refusals.
    assert!(auth.verify(&genuine), "the genuine seal must still verify after the refusals");
    assert!(genuine.allows(Rights::READ), "the granted right must still be allowed");
    assert_eq!(auth.object_epoch(9), epoch0, "and the epoch is untouched end to end");
}

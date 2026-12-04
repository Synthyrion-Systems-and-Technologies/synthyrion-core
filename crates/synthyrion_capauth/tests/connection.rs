// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_capauth` wired to `synthyrion_caps`. Proves the authenticated-capability contract
//! over the caps rights/kind model: a minted cap verifies and reports its object/rights, and attenuation
//! only ever REMOVES rights (you can drop WRITE but cannot widen a read-only cap back up).

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::CapAuthority;

#[test]
fn mint_verify_and_attenuate_downward_only() {
    let auth = CapAuthority::new([1u8; 32]);
    let cap = auth.mint(ObjKind::Endpoint, 42, Rights::READ.union(Rights::WRITE));

    assert!(auth.verify(&cap), "a freshly minted cap verifies");
    assert_eq!(cap.kind(), ObjKind::Endpoint);
    assert_eq!(cap.object(), 42);
    assert!(cap.allows(Rights::READ) && cap.allows(Rights::WRITE));
    assert!(!cap.allows(Rights::EXECUTE), "unrequested rights are denied");

    // Attenuate to read-only: still valid (no secret needed), but cannot be widened back.
    let ro = cap.attenuate(Rights::READ);
    assert!(auth.verify(&ro), "an attenuated cap still verifies (forge nothing, drop freely)");
    assert!(ro.allows(Rights::READ) && !ro.allows(Rights::WRITE), "WRITE cannot return");
}

// ─── R5 NEGATIVE HALF — what this seam must REFUSE, by closed enumeration ────────────────────────────
//
// The positive test above proves the seam works. None of it can distinguish a working authority from one
// that accepts everything: a `verify` that always returns true passes every assertion up there. The tests
// below quantify over what must NOT happen, with the permitted set derived from the FAR side of the seam
// (the `synthyrion_caps` rights algebra and the mint arguments), never from `SealedCap`'s own accessors.
//
// REACHABILITY (audited before writing, per the synthyrion_reach discipline): byte-level tampering of a
// `SealedCap` (flipping MAC or field bits in place) is UNREACHABLE from this test — every field is
// private and there is no test route. That claim belongs to the crate's own inline tests. The refusal
// routes that ARE reachable through the public API, each enumerated below: a foreign-secret authority
// (`CapAuthority::new` is public), attenuation (public), and revocation (public).

/// COMPLEMENT over the whole rights lattice: for EVERY subset the mint could grant and EVERY subset a
/// holder could request, the sealed cap allows the request iff the grant contains it. 128 x 128 = 16,384
/// cells — granting one set leaves every non-subset refused, not just the spot-checked EXECUTE above.
#[test]
fn sealing_grants_exactly_the_minted_subset_and_nothing_else() {
    let auth = CapAuthority::new([0x42u8; 32]);
    let mut violations: Vec<(u32, u32)> = Vec::new();
    for g in 0u32..128 {
        let granted = Rights::from_bits_truncate(g);
        let cap = auth.mint(ObjKind::Endpoint, 7, granted);
        for r in 0u32..128 {
            let req = Rights::from_bits_truncate(r);
            // Oracle from the FAR side: the caps algebra's own containment, on the values WE minted.
            if cap.allows(req) != granted.contains(req) {
                violations.push((g, r));
            }
        }
    }
    assert!(
        violations.is_empty(),
        "the seal leaks authority: (granted_bits, requested_bits) cells where allows() disagrees with \
         the minted grant: {violations:?}"
    );
}

/// COMPLEMENT over attenuation: for every (granted, keep) pair, the attenuated cap's rights are EXACTLY
/// granted ∩ keep — nothing survives outside the intersection, and the cap still verifies (attenuation
/// must not launder validity in either direction).
#[test]
fn attenuation_leaves_nothing_outside_the_intersection() {
    let auth = CapAuthority::new([0x42u8; 32]);
    let mut violations: Vec<(u32, u32, u32)> = Vec::new();
    for g in 0u32..128 {
        let granted = Rights::from_bits_truncate(g);
        let cap = auth.mint(ObjKind::Device, 9, granted);
        for k in 0u32..128 {
            let keep = Rights::from_bits_truncate(k);
            let att = cap.attenuate(keep);
            let expect = granted.intersection(keep);
            if att.rights() != expect || !auth.verify(&att) {
                violations.push((g, k, att.rights().bits()));
            }
        }
    }
    assert!(
        violations.is_empty(),
        "attenuation widened or invalidated: (granted, keep, got) triples: {violations:?}"
    );
}

/// CLOSED ENUMERATION over the reachable forgery surface: an authority whose secret differs from the
/// real one in ANY single bit — all 256 positions — mints a byte-identical-looking cap that the real
/// authority must refuse, and must refuse as FORGED (`is_revoked` false), never as merely revoked.
/// The genuine cap is asserted to verify in the same breath, so the 256 refusals cannot pass by silence.
#[test]
fn every_single_bit_foreign_secret_is_refused_by_name() {
    let secret = [0x42u8; 32];
    let auth = CapAuthority::new(secret);
    let genuine = auth.mint(ObjKind::Vault, 3, Rights::READ.union(Rights::SIGN));
    assert!(auth.verify(&genuine), "the genuine cap must verify, or the refusals below are silence");

    let mut accepted: Vec<usize> = Vec::new();
    let mut misnamed: Vec<usize> = Vec::new();
    for bit in 0..256 {
        let mut s = secret;
        s[bit / 8] ^= 1 << (bit % 8);
        let forged = CapAuthority::new(s).mint(ObjKind::Vault, 3, Rights::READ.union(Rights::SIGN));
        if auth.verify(&forged) {
            accepted.push(bit);
        }
        if auth.is_revoked(&forged) {
            misnamed.push(bit); // refused, but blamed on revocation instead of forgery
        }
    }
    assert!(accepted.is_empty(), "forged caps ACCEPTED at secret bit(s): {accepted:?}");
    assert!(misnamed.is_empty(), "forged caps misreported as revoked at secret bit(s): {misnamed:?}");
}

/// COMPLEMENT over revocation: revoking one object must invalidate EXACTLY the caps of that object and leave every
/// other cap valid. This used to document a 64-slot blast radius (objects shared an epoch mod 64, so revoking N also
/// withdrew N + 64 and N + 128); that aliasing was a liveness defect and is gone (SEL4-EQUIV, 2026-10-20): the epoch is
/// keyed by the full object id, and the oracle is now simply "same object or not".
#[test]
fn revoking_one_object_kills_exactly_that_object_and_no_other_cap() {
    let mut auth = CapAuthority::new([0x42u8; 32]);
    let caps: Vec<_> = (0u64..192).map(|o| auth.mint(ObjKind::Memory, o, Rights::READ)).collect();

    let victim = 5u64;
    auth.revoke_object(victim);

    let mut wrongly_dead: Vec<u64> = Vec::new();
    let mut wrongly_alive: Vec<u64> = Vec::new();
    for (o, cap) in (0u64..192).zip(&caps) {
        // FAR-side oracle: the object id, not the authority's own verdict.
        let should_die = o == victim;
        match (auth.verify(cap), should_die) {
            (true, true) => wrongly_alive.push(o),
            (false, false) => wrongly_dead.push(o),
            _ => {}
        }
    }
    assert!(wrongly_alive.is_empty(), "revocation MISSED the victim object: {wrongly_alive:?}");
    assert!(
        wrongly_dead.is_empty(),
        "revocation SPILLED onto other objects (an epoch shared between ids): {wrongly_dead:?}"
    );
}

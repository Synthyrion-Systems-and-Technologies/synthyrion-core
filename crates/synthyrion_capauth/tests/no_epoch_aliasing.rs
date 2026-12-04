// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SEL4-EQUIV: revoking one object must never withdraw another, whatever the ids. The 64-slot epoch table this replaced aliased
//! `object % 64`: revoking N withdrew N + 64, N + 128 ... (found by a bounded-exhaustive sweep of badged endpoints, 2026-10-20, where
//! revoking badge 1 withdrew the server's own endpoint capability because task id 1 and the badged object shared slot 1).
#![forbid(unsafe_code)]

use synthyrion_capauth::{CapAuthority, OBJECT_EPOCH_SLOTS};
use synthyrion_caps::{ObjKind, Rights};

/// Revoke N, then N + 64 (and every other id 64 apart, and the extremes of the id space) must still verify; N itself must not.
/// Planted fault: the epoch key is `object % 64` again -> N + 64 dies with N and this goes RED.
#[test]
fn revoking_object_n_leaves_n_plus_64_and_every_other_id_alone() {
    let mut a = CapAuthority::new([0x5Au8; 32]);
    let step = OBJECT_EPOCH_SLOTS as u64;
    let ids: Vec<u64> = [1u64, 2, 63, 64, 65, 127, 128, 1 << 32, (1 << 32) + 64, u64::MAX - 63, u64::MAX].to_vec();
    let caps: Vec<_> = ids.iter().map(|&o| (o, a.mint(ObjKind::Endpoint, o, Rights::READ))).collect();
    for &victim in &ids {
        let mut a2 = CapAuthority::new([0x5Au8; 32]);
        a2.revoke_object(victim);
        for (o, cap) in &caps {
            assert_eq!(a2.verify(cap), *o != victim, "revoking {victim} gave the wrong verdict for {o} (slot stride {step})");
        }
    }
    // the specific pair the badge sweep tripped on, and one revoke after another
    a.revoke_object(1);
    assert!(!a.verify(&caps[0].1), "object 1 is revoked");
    assert!(a.verify(&caps[3].1) && a.verify(&caps[4].1), "objects 64 and 65 are not");
    a.revoke_object(65);
    assert!(!a.verify(&caps[4].1) && a.verify(&caps[3].1) && a.verify(&caps[1].1), "revoking 65 left 1's neighbours and 64 alone");
}

/// A cap minted AFTER a revoke carries the new epoch and verifies; the epoch is per object and counts (it does not return to 0).
#[test]
fn a_cap_minted_after_a_revoke_verifies_and_the_old_one_does_not() {
    let mut a = CapAuthority::new([0x77u8; 32]);
    let old = a.mint(ObjKind::Task, 70, Rights::WRITE);
    assert_eq!(a.object_epoch(70), 0);
    assert_eq!(a.revoke_object(70), 1);
    let new = a.mint(ObjKind::Task, 70, Rights::WRITE);
    assert!(!a.verify(&old) && a.verify(&new));
    assert_eq!((a.object_epoch(70), a.object_epoch(6), a.object_epoch(134)), (1, 0, 0), "70, 6 and 134 shared a slot before");
}

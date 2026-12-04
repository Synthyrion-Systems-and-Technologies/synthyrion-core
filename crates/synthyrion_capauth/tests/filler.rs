// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE INERT FILLER NEVER VERIFIES** (F29). A fixed-size capability list needs an element for its unused places; `SealedCap::FILLER` is that element. It is not a capability, so the
//! one thing that matters is that no key, generation, epoch or MAC can make it pass `verify_at`, and that no real capability is mistaken for it.
//! Planted fault (feature `plant_filler_contained`): the filler satisfies the containment rule -> `the_filler_is_recognised_by_the_property_that_makes_it_inert` goes RED.
use synthyrion_capauth::{CapAuthority, SealedCap};
use synthyrion_caps::{ObjKind, Rights};

fn keys() -> [[u8; 32]; 4] {
    [[0u8; 32], [0xFFu8; 32], *b"synt.capauth.filler.test.key.001", *b"another.key.not.the.first.one.!!"]
}

#[test]
fn the_filler_is_recognised_by_the_property_that_makes_it_inert() {
    assert!(SealedCap::FILLER.is_filler(), "the filler's rights are not within its maximum");
}

#[test]
fn the_filler_never_verifies_under_any_key_generation_or_epoch() {
    for key in keys() {
        let a = CapAuthority::new(key);
        for epoch in [0u32, 1, 7, u32::MAX - 1, u32::MAX] {
            assert!(!a.verify_at(&SealedCap::FILLER, epoch), "the filler verified under key {:02x?} at epoch {epoch}", &key[..4]);
        }
        assert!(!a.verify(&SealedCap::FILLER), "the filler verified through verify()");
    }
}

#[test]
fn a_real_capability_is_never_taken_for_the_filler() {
    let a = CapAuthority::new(*b"synt.capauth.filler.test.key.001");
    for kind in [ObjKind::Memory, ObjKind::Endpoint, ObjKind::Device, ObjKind::Vault, ObjKind::Task, ObjKind::Notification] {
        for rights in [Rights::EMPTY, Rights::READ, Rights::READ.union(Rights::WRITE), Rights::ALL] {
            let c = a.mint(kind, 5, rights);
            assert!(!c.is_filler(), "a minted capability ({kind:?}, {rights:?}) looked like the filler");
            assert!(!c.attenuate(Rights::EMPTY).is_filler(), "an attenuated capability looked like the filler");
        }
    }
}

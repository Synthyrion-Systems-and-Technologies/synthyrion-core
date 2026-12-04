// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F25c ASIDs, unit U2: the allocator keeps two LIVE tasks apart without a full flush, and a rollover invalidates everything and makes every core flush once.
#![forbid(unsafe_code)]
use synthyrion_a32::asid::*;
use std::collections::HashSet;

#[test]
fn live_assignments_of_one_generation_never_share_an_asid_even_across_rollovers() {
    let mut al = AsidAlloc::with_limit(5);
    let mut seen: HashSet<(u32, u8)> = HashSet::new();
    for n in 0..100 {
        let a = al.assign();
        assert!(a.asid >= 1 && a.asid <= 5, "asid {} out of the pool", a.asid);
        assert!(seen.insert((a.gen, a.asid)), "assignment {n}: ASID {} of generation {} handed out twice", a.asid, a.gen);
    }
    assert_eq!(al.rollovers(), 19, "100 assignments from a pool of 5 start 19 new generations");
}

#[test]
fn asid_zero_is_never_assigned_and_the_default_pool_is_one_to_255() {
    let mut al = AsidAlloc::new();
    let mut max = 0u8;
    for _ in 0..255 {
        let a = al.assign();
        assert_ne!(a.asid, 0);
        max = max.max(a.asid);
    }
    assert_eq!((max, al.rollovers()), (255, 0));
    assert_eq!(al.assign().asid, 1, "the 256th assignment rolls over to 1");
    assert_eq!(al.rollovers(), 1);
}

#[test]
fn a_rollover_invalidates_every_earlier_assignment() {
    let mut al = AsidAlloc::with_limit(2);
    let a = al.assign();
    let _b = al.assign();
    assert!(al.is_current(&a));
    let _c = al.assign(); // pool exhausted: new generation
    assert!(!al.is_current(&a), "an assignment of the old generation must be invalid");
    let mut slot = Some(a);
    let fresh = al.ensure(&mut slot);
    assert!(al.is_current(&fresh) && slot == Some(fresh), "ensure re-assigns a stale task");
    let again = al.ensure(&mut slot);
    assert_eq!(again, fresh, "a current assignment is kept, not re-issued");
}

#[test]
fn every_core_flushes_exactly_once_per_generation() {
    let mut al = AsidAlloc::with_limit(2);
    for core in 0..4 {
        assert!(al.core_must_flush(core), "core {core} has not flushed yet in generation 1");
        assert!(!al.core_must_flush(core), "core {core} flushes only once per generation");
    }
    let _ = (al.assign(), al.assign(), al.assign()); // roll over
    for core in 0..4 {
        assert!(al.core_must_flush(core), "core {core} must flush again after the rollover");
        assert!(!al.core_must_flush(core));
    }
    assert!(al.core_must_flush(CORES), "a core outside the table is told to flush every time, never skipped");
    assert!(al.core_must_flush(CORES));
}

#[test]
fn the_nonglobal_bit_is_bit_11_and_round_trips() {
    use synthyrion_a32::{page_desc_l3, user_attrs};
    let d = page_desc_l3(0x4F00_0000, user_attrs(true, false).unwrap()).unwrap();
    assert!(!is_nonglobal(d), "page_desc_l3 builds global entries");
    assert!(is_nonglobal(nonglobal(d)));
    assert_eq!(nonglobal(d) & !NG_BIT, d, "only bit 11 changes");
    assert_eq!(NG_BIT, 1 << 11);
}

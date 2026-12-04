// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The ASID pool: clean versus recycled grants, pinning, release, exhaustion. Facts: RISC-V Privileged spec (`satp.ASID`, `sfence.vma`).
#![forbid(unsafe_code)]
use synthyrion_rv64::asid::{AsidPool, Grant, POOL_MAX};

#[test]
fn fresh_numbers_are_clean_and_start_at_one() {
    let mut p = AsidPool::new(3);
    assert_eq!(p.acquire(10), Grant::Clean(1));
    assert_eq!(p.acquire(11), Grant::Clean(2));
    assert_eq!(p.acquire(12), Grant::Clean(3));
    assert_eq!(p.lookup(11), Some(2));
    // asking again for a held owner changes nothing and owes no flush
    assert_eq!(p.acquire(11), Grant::Held(2));
}

#[test]
fn taking_a_number_from_another_owner_is_recycled_and_names_the_victim() {
    let mut p = AsidPool::new(2);
    p.acquire(1);
    p.acquire(2);
    match p.acquire(3) {
        Grant::Recycled { asid, from: Some(v) } => {
            assert!(asid == 1 || asid == 2);
            assert!(v == 1 || v == 2);
            assert_eq!(p.lookup(3), Some(asid));
            assert_eq!(p.lookup(v), None, "the old owner no longer holds it");
        }
        other => panic!("expected a recycled grant, got {other:?}"),
    }
}

#[test]
fn a_released_number_is_recycled_not_clean_when_it_is_next_granted() {
    let mut p = AsidPool::new(2);
    assert_eq!(p.acquire(1), Grant::Clean(1));
    p.release(1);
    // number 2 was never used: it is the clean one; number 1 was used, so granting it again owes a flush
    assert_eq!(p.acquire(2), Grant::Clean(2));
    assert_eq!(p.acquire(3), Grant::Recycled { asid: 1, from: None });
}

#[test]
fn a_pinned_number_is_never_taken_and_all_pinned_is_exhausted() {
    let mut p = AsidPool::new(2);
    assert_eq!(p.acquire(1), Grant::Clean(1));
    assert_eq!(p.acquire(2), Grant::Clean(2));
    p.pin(1);
    // only number 2 can be taken while 1 is pinned, however often it is asked
    for owner in 100..104 {
        assert!(matches!(p.acquire(owner), Grant::Recycled { asid: 2, .. }));
        assert_eq!(p.lookup(1), Some(1), "the pinned number stays with its owner");
    }
    p.pin(2);
    assert_eq!(p.acquire(7), Grant::Exhausted);
    p.unpin(1);
    assert!(matches!(p.acquire(7), Grant::Recycled { asid: 1, from: Some(1) }));
}

#[test]
fn the_kernel_asid_zero_and_owner_zero_are_never_granted() {
    let mut p = AsidPool::new(4);
    assert_eq!(p.acquire(0), Grant::Exhausted);
    for o in 1..=4 {
        let Grant::Clean(a) = p.acquire(o) else { panic!("clean") };
        assert!(a >= 1);
    }
    assert_eq!(p.lookup(0), None);
}

#[test]
fn a_size_outside_the_range_is_clamped() {
    assert_eq!(AsidPool::new(0).size(), 1);
    assert_eq!(AsidPool::new(10_000).size(), POOL_MAX);
}

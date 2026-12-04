// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! HEAP-1 item 2: the multikernel's per-node partition carve (`boot_uefi/src/mk.rs`, `NodeAlloc::alloc`) used to be its own copy of the bump rule,
//! in unchecked address arithmetic:
//!
//! ```text
//! start = (base + cur + align - 1) & !(align - 1);      // can wrap
//! end   = start + size;                                  // can wrap
//! if end > base + len { refuse }                         // a wrapped `end` is SMALL, so it is not > base + len
//! ```
//!
//! It is now `synthyrion_hal::bump_claim`, the one bump rule, whose every address step is checked. This test is the PLANT for the wrap that removal
//! closes: the OLD rule, reproduced here exactly (with wrapping arithmetic -- what the release build did), ACCEPTS a request no partition can hold
//! and would hand back a pointer; `bump_claim` refuses it, and reserves nothing.

use synthyrion_hal::bump_claim;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The retired carve, byte for byte, with the arithmetic wrapping as it does in a release build. Returns the new cursor offset and the start address.
fn old_node_carve(next: &AtomicUsize, base: usize, len: usize, size: usize, align: usize) -> Option<(usize, usize)> {
    let cur = next.load(Ordering::Relaxed);
    let start = base.wrapping_add(cur).wrapping_add(align).wrapping_sub(1) & !(align.wrapping_sub(1));
    let end = start.wrapping_add(size);
    if end > base.wrapping_add(len) {
        return None;
    }
    next.store(end.wrapping_sub(base), Ordering::Relaxed);
    Some((start, end.wrapping_sub(base)))
}

const BASE: usize = 0x4000_0000;
const LEN: usize = 8 << 20;

/// PLANT: the old rule accepts an impossible request (the wrap), the new one does not.
#[test]
fn the_retired_carve_accepts_a_request_that_wraps_and_bump_claim_refuses_it() {
    for (size, align) in [(usize::MAX - 0x100, 8usize), (usize::MAX, 1), (usize::MAX - BASE + 1, 16), (0usize.wrapping_sub(BASE), 1)] {
        let old_cursor = AtomicUsize::new(0);
        let old = old_node_carve(&old_cursor, BASE, LEN, size, align);
        assert!(old.is_some(), "the PLANT must be the old behaviour: size {size:#x} align {align} was accepted by the wrapping carve (it handed out a pointer for it)");
        let new_cursor = AtomicUsize::new(0);
        assert_eq!(bump_claim(&new_cursor, BASE, LEN, size, align), None, "bump_claim must refuse size {size:#x}");
        assert_eq!(new_cursor.load(Ordering::Relaxed), 0, "a refusal reserves nothing (size {size:#x})");
    }
}

/// An alignment so large that `base + cur + align - 1` wraps (the old rule computed a start BELOW the partition): `bump_claim` refuses, or claims inside and aligned.
#[test]
fn a_wrapping_alignment_is_refused() {
    let align = 1usize << 63;
    let cur2 = AtomicUsize::new(0);
    match bump_claim(&cur2, BASE, LEN, 16, align) {
        None => {}
        Some(off) => assert!(off.checked_add(16).is_some_and(|e| e <= LEN) && (BASE + off) % align == 0, "an accepted claim must be inside the partition and aligned"),
    }
}

/// Every claim `bump_claim` accepts lies inside the partition, is aligned as an ADDRESS, and never overlaps an earlier claim; a sweep over sizes and
/// alignments around the wrap boundaries (the partition's top and `usize::MAX`) with a moving cursor.
#[test]
fn every_accepted_claim_is_inside_aligned_and_disjoint() {
    let sizes = [0usize, 1, 7, 8, 16, 4096, LEN - 1, LEN, LEN + 1, usize::MAX / 2, usize::MAX - LEN, usize::MAX - BASE, usize::MAX - 1, usize::MAX];
    let aligns = [1usize, 2, 8, 64, 4096, 1 << 20, 1 << 32, 1 << 62];
    let cur = AtomicUsize::new(0);
    let mut claimed: Vec<(usize, usize)> = Vec::new();
    let mut accepted = 0;
    for round in 0..4 {
        for &size in &sizes {
            for &align in &aligns {
                let before = cur.load(Ordering::Relaxed);
                match bump_claim(&cur, BASE, LEN, size, align) {
                    Some(off) => {
                        accepted += 1;
                        let end = off.checked_add(size).expect("accepted claim end overflowed");
                        assert!(end <= LEN, "round {round}: claim ({size:#x}, {align:#x}) runs past the partition: off {off:#x}");
                        assert_eq!((BASE + off) % align, 0, "round {round}: claim ({size:#x}, {align:#x}) misaligned");
                        assert!(off >= before, "the cursor only moves forward");
                        for &(s, e) in &claimed {
                            assert!(end <= s || off >= e || size == 0, "round {round}: overlap with an earlier claim");
                        }
                        claimed.push((off, end));
                    }
                    None => assert_eq!(cur.load(Ordering::Relaxed), before, "a refusal reserves nothing"),
                }
            }
        }
    }
    assert!(accepted > 8, "the sweep must accept something, or it proves nothing: {accepted}");
}

/// The sweep above is a check that CAN FAIL: run the same property ("an accepted claim ends inside the partition") against the retired rule and it
/// is violated, by name -- on the same inputs `bump_claim` passes.
#[test]
fn the_same_property_is_violated_by_the_retired_carve() {
    let sizes = [0usize, 1, 16, LEN, LEN + 1, usize::MAX / 2, usize::MAX - LEN, usize::MAX - BASE, usize::MAX - 1, usize::MAX];
    let aligns = [1usize, 8, 4096, 1 << 62];
    let (mut old_violations, mut new_violations) = (Vec::new(), 0);
    for &size in &sizes {
        for &align in &aligns {
            let c = AtomicUsize::new(0);
            if let Some((start, end_off)) = old_node_carve(&c, BASE, LEN, size, align) {
                let inside = start >= BASE && start.checked_add(size).is_some_and(|e| e <= BASE + LEN) && end_off <= LEN;
                if !inside {
                    old_violations.push((size, align));
                }
            }
            let c = AtomicUsize::new(0);
            if let Some(off) = bump_claim(&c, BASE, LEN, size, align) {
                if !off.checked_add(size).is_some_and(|e| e <= LEN) {
                    new_violations += 1;
                }
            }
        }
    }
    assert!(!old_violations.is_empty(), "PLANT: the retired carve must violate 'inside the partition' somewhere in this sweep");
    assert_eq!(new_violations, 0, "bump_claim violated it");
    println!("RETIRED CARVE violates 'inside the partition' on {} of {} (size, align) pairs, e.g. {:?}; bump_claim on 0", old_violations.len(), sizes.len() * aligns.len(), old_violations.first());
}

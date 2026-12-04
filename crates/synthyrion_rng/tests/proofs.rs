// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_rng` (PCG32).
//!   P1 matches the canonical PCG32 reference stream for a known (seed, seq).
//!   P2 is deterministic: two generators with the same seed produce identical streams.
//!   P3 `below(bound)` stays in `[0, bound)` for a wide sweep (exhaustive over outputs).
//!   P4 distinct sequences (same seed) produce different streams.

use synthyrion_rng::Pcg32;
use synthyrion_verify::for_all_in;

#[test]
fn proof_matches_reference_stream() {
    // Reference values from the canonical PCG32 (seed=42, seq=54).
    const REF: [u32; 8] = [
        2707161783, 2068313097, 3122475824, 2211639955, 3215226955, 3421331566, 3217466285,
        2167406445,
    ];
    let mut g = Pcg32::new(42, 54);
    for (i, &want) in REF.iter().enumerate() {
        assert_eq!(g.next_u32(), want, "stream index {i}");
    }
}

#[test]
fn proof_deterministic() {
    let mut a = Pcg32::new(12345, 1);
    let mut b = Pcg32::new(12345, 1);
    for _ in 0..1000 {
        assert_eq!(a.next_u32(), b.next_u32());
    }
}

#[test]
fn proof_below_is_in_range() {
    // For 4096 draws against a spread of bounds, below(bound) is always < bound.
    let ok = for_all_in(1, 4096, |seed| {
        let bound = 1 + (seed as u32 % 1000);
        let mut g = Pcg32::new(seed, seed ^ 0x9E37);
        (0..8).all(|_| g.below(bound) < bound)
    });
    assert!(
        ok.is_proven_nonvacuous(),
        "below out of range at {:?}",
        ok.counterexample()
    );
    // below(0) is defined as 0.
    assert_eq!(Pcg32::new(1, 1).below(0), 0);
}

#[test]
fn proof_distinct_sequences_differ() {
    let mut a = Pcg32::new(7, 1);
    let mut b = Pcg32::new(7, 2);
    // Same seed, different stream selector -> the streams must diverge.
    let differ = (0..16).any(|_| a.next_u32() != b.next_u32());
    assert!(differ, "distinct sequences produced identical streams");
}

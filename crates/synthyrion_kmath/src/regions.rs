// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **`microkernel::regions_overlap`: THE PROPERTIES IT IS DOCUMENTED TO HAVE** (lane SEL4-EQUIV, 2026-10-19; found by the first outside-tool run, Kani,
//! on kernel code: a ZERO-LENGTH region strictly inside a non-empty one was reported as overlapping it).
//!
//! The predicate is checked over EVERY quadruple `(a, alen, b, blen)` drawn from a grid that holds the small values `0..=6` and the top of the word
//! (`MAX - 6 ..= MAX`), 14 values per field, 38,416 quadruples, against a reference written with 128-bit interval arithmetic:
//!
//! 1. **empty overlaps nothing**: if either length is 0 the answer is `false`;
//! 2. **symmetry**;
//! 3. **agreement with the reference** `[a, min(a+alen, MAX)) intersect [b, min(b+blen, MAX)) != empty` for non-empty regions, which is the
//!    documented saturating semantics (a length that would wrap saturates to the top of the space).
//!
//! BOUNDED-EXHAUSTIVE over that grid; the symbolic 64-bit statement of symmetry is `microkernel/tests/tier5_symbolic.rs`.

/// The values each field takes.
fn grid() -> Vec<u64> {
    let mut v: Vec<u64> = (0..=6).collect();
    v.extend((0..=6).map(|i| u64::MAX - i));
    v
}

/// The reference: half-open intervals in 128-bit arithmetic, the end saturated to the top of the 64-bit space.
fn reference(a: u64, alen: u64, b: u64, blen: u64) -> bool {
    if alen == 0 || blen == 0 {
        return false;
    }
    let top = u128::from(u64::MAX);
    let (ae, be) = ((u128::from(a) + u128::from(alen)).min(top), (u128::from(b) + u128::from(blen)).min(top));
    u128::from(a) < be && u128::from(b) < ae
}

/// What the sweep found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegionsProof {
    Holds { quadruples: usize },
    Violated { a: u64, alen: u64, b: u64, blen: u64, property: &'static str },
}

/// Check the three properties over the grid, for the predicate `f`.
pub fn check_regions_overlap(f: fn(u64, u64, u64, u64) -> bool) -> RegionsProof {
    let g = grid();
    let mut n = 0usize;
    for &a in &g {
        for &alen in &g {
            for &b in &g {
                for &blen in &g {
                    n += 1;
                    let got = f(a, alen, b, blen);
                    if (alen == 0 || blen == 0) && got {
                        return RegionsProof::Violated { a, alen, b, blen, property: "an empty region overlaps nothing" };
                    }
                    if got != f(b, blen, a, alen) {
                        return RegionsProof::Violated { a, alen, b, blen, property: "symmetry" };
                    }
                    if got != reference(a, alen, b, blen) {
                        return RegionsProof::Violated { a, alen, b, blen, property: "agreement with the 128-bit reference" };
                    }
                }
            }
        }
    }
    RegionsProof::Holds { quadruples: n }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The real predicate has all three properties over the grid.
    /// Planted fault: the `alen != 0 && blen != 0` guard is removed (the old line) -> an empty region inside another reports an overlap and this goes RED.
    #[test]
    fn the_real_regions_overlap_has_its_documented_properties() {
        assert_eq!(check_regions_overlap(microkernel::regions_overlap), RegionsProof::Holds { quadruples: 14 * 14 * 14 * 14 });
    }

    /// The old predicate (kept here as a value) is refuted, and by exactly the Kani counter-example shape: a zero-length region inside a non-empty one.
    #[test]
    fn the_old_predicate_is_refuted_by_a_zero_length_region_inside_another() {
        fn old(a: u64, alen: u64, b: u64, blen: u64) -> bool {
            a < b.saturating_add(blen) && b < a.saturating_add(alen)
        }
        match check_regions_overlap(old) {
            RegionsProof::Violated { alen, blen, property, .. } => {
                assert_eq!(property, "an empty region overlaps nothing");
                assert!(alen == 0 || blen == 0);
            }
            other => panic!("the sweep failed to refute the old predicate: {other:?}"),
        }
    }
}

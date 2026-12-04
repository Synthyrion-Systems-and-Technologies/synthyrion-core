// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — a first-party deterministic PRNG (PCG32).
//!
//! PCG (Permuted Congruential Generator, O'Neill 2014) advances a 64-bit LCG state and applies an
//! output permutation (xorshift-then-rotate) to produce a well-distributed 32-bit result. It is small,
//! fast, integer-only, and — being fully deterministic from its seed — reproducible, which is exactly
//! what dithering, sampling, procedural generation, and test fixtures want. `no_std`.
//!
//! # ⚠ THIS CRATE IS REPRODUCIBLE BY DESIGN. IT IS NOT A CSPRNG.
//!
//! Same seed ⇒ same stream, forever, on every platform. That is the FEATURE, and it is also exactly
//! what makes this crate a **key-recovery bug** anywhere a secret is derived: the whole state is 64
//! bits, so anyone who can guess the seed reproduces every byte you drew. `synthyrion_mldsa::keygen_internal`
//! is a deterministic expansion of its 32-byte seed, so a key seeded from here is recoverable from
//! the public key by searching the seed space — that is not a hypothetical, it is carried out in
//! `synthyrion_csprng/tests/grouping.rs::a_deterministic_prng_seed_hands_over_the_signing_key`.
//!
//! | want | use |
//! |---|---|
//! | a stream you can REPLAY — dithering, sampling, procedural content, fuzz corpora, test fixtures | **this crate** |
//! | a stream that must NEVER repeat — key seeds, nonces, signature hedging, session material | [`synthyrion_csprng`](../synthyrion_csprng/index.html), a SHAKE256 sponge seeded from live hardware |
//!
//! `synthyrion_csprng` does not supersede this crate and neither replaces the other; they are opposites and
//! both are load-bearing. Reaching for the wrong one costs a key in one direction and a lost fuzz
//! reproduction in the other.

#![no_std]
#![forbid(unsafe_code)]

/// A PCG32 generator. Same seed + sequence -> identical stream on every platform.
#[derive(Clone)]
pub struct Pcg32 {
    state: u64,
    inc: u64,
}

const MULT: u64 = 6364136223846793005;

impl Pcg32 {
    /// Seed the generator. `seq` selects one of 2^63 distinct streams for the same `seed`.
    pub fn new(seed: u64, seq: u64) -> Self {
        let mut g = Pcg32 {
            state: 0,
            inc: (seq << 1) | 1,
        };
        g.next_u32(); // absorb the seed per the reference init sequence
        g.state = g.state.wrapping_add(seed);
        g.next_u32();
        g
    }

    /// Next 32-bit output.
    pub fn next_u32(&mut self) -> u32 {
        let old = self.state;
        self.state = old.wrapping_mul(MULT).wrapping_add(self.inc);
        // Output permutation: xorshift high bits, then rotate by the top 5 bits.
        let xorshifted = (((old >> 18) ^ old) >> 27) as u32;
        let rot = (old >> 59) as u32;
        xorshifted.rotate_right(rot)
    }

    /// A uniform value in `[0, bound)` without modulo bias (rejection of the low residue). `bound == 0`
    /// returns 0.
    pub fn below(&mut self, bound: u32) -> u32 {
        if bound == 0 {
            return 0;
        }
        let threshold = bound.wrapping_neg() % bound; // = 2^32 mod bound
        loop {
            let r = self.next_u32();
            if r >= threshold {
                return r % bound;
            }
        }
    }
}

/// A 64-bit linear congruential generator (Knuth's MMIX multiplier and increment), returning the TOP 31 bits of each state.
/// The fixture generator the tests of `synthyrion_models`, `synthyrion_fs` and `synthyrion_gpu_compute` each carried a private copy of
/// (dupegate convicted them); the stream is bit-identical to those copies, so no fixture moved. Reproducible by design and
/// NOT a CSPRNG, exactly like [`Pcg32`].
#[derive(Clone)]
pub struct Lcg64(pub u64);

impl Lcg64 {
    /// The next value, in `[0, 2^31)`.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(MULT).wrapping_add(1442695040888963407);
        self.0 >> 33
    }

    /// A value in `[0, n)` by modulo (a small bias, which a fixture accepts). `n == 0` panics, as a remainder by zero does.
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// A value in `[lo, hi]` inclusive, by modulo. `hi < lo` is a caller error.
    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }
}

/// Marsaglia's xorshift64 (shifts 12, 25, 27) with Vigna's multiplier: the other fixture generator the tests carried private copies of
/// (synthyrion_dnsd's hostile test is the first caller moved over; the stream is bit-identical). State 0 stays 0 forever, so seed non-zero.
/// Reproducible by design and NOT a CSPRNG.
#[derive(Clone)]
pub struct XorShift64Star(pub u64);

impl XorShift64Star {
    /// The next 64-bit value.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

#[cfg(test)]
mod xorshift_tests {
    use super::XorShift64Star;

    /// Reference values computed independently (Python big-int arithmetic).
    #[test]
    fn the_stream_is_the_published_one() {
        let mut g = XorShift64Star(0xD15EA5E5);
        assert_eq!([g.next(), g.next(), g.next()], [6281109352608459902, 12422964929315310786, 3742757767804949568]);
    }

    #[test]
    fn a_zero_state_is_a_fixed_point() {
        let mut g = XorShift64Star(0);
        assert_eq!([g.next(), g.next()], [0, 0]);
    }
}

#[cfg(test)]
mod lcg64_tests {
    use super::Lcg64;

    /// Reference values computed independently (Python big-int arithmetic, state = (state * 6364136223846793005 + 1442695040888963407) mod 2^64, output = state >> 33).
    #[test]
    fn the_stream_is_the_published_one() {
        let mut g = Lcg64(0x5EED_0000);
        assert_eq!([g.next(), g.next(), g.next(), g.next()], [1644831564, 1917554936, 1971266761, 1033201782]);
    }

    #[test]
    fn range_covers_both_ends_and_stays_inside() {
        let mut g = Lcg64(1);
        assert_eq!([g.range(-40, 40), g.range(-40, 40), g.range(-40, 40)], [-8, -10, -1]);
        let mut h = Lcg64(9);
        let mut hit = [false; 5];
        for _ in 0..2000 {
            let v = h.range(-2, 2);
            assert!((-2..=2).contains(&v));
            hit[(v + 2) as usize] = true;
        }
        assert_eq!(hit, [true; 5], "every value in the range, both ends included, must occur");
    }

    #[test]
    fn below_is_next_modulo_n() {
        let mut a = Lcg64(77);
        let mut b = Lcg64(77);
        for n in [1u64, 2, 7, 1000] {
            assert_eq!(a.below(n), b.next() % n);
        }
    }
}

#[cfg(test)]
mod tests {
    //! TIER 1 — ISOLATED. The unit alone, reaching the two things no integration test can:
    //! the PRIVATE state words, and the REJECTION arm of `below`.
    //!
    //! # The gap these exist for, counted against `tests/proofs.rs`
    //!
    //! | claim in `tests/proofs.rs` | what it would still accept |
    //! |---|---|
    //! | P1 pins the reference stream for `(seed=42, seq=54)` | any `inc` derivation that happens to be right for **that one `seq`** — `seq` is never varied |
    //! | P3 `below(bound) < bound` over 4096 draws | **`fn below(_) -> 0`**. A constant zero is always in range |
    //! | P3 (same) | a `threshold` of `0`, i.e. the modulo bias the rejection loop exists to remove: every returned value is still `< bound` |
    //!
    //! So the three properties below are: `inc` is odd **across the whole `seq` domain** (that is
    //! what makes the LCG period full, and it is invisible at one `seq`); the state transition is
    //! exactly the LCG recurrence, read off the PRIVATE field the output permutation hides; and
    //! `below` **actually rejects** — observed by finding a draw the rejection arm must discard and
    //! requiring the returned value to come from the NEXT draw, with the number of such seeds
    //! asserted non-zero so the property cannot pass by never having been exercised.

    use super::*;

    /// A full-period LCG needs `inc` ODD. `Pcg32::new` builds it as `(seq << 1) | 1`, and `inc` is
    /// private, so this claim is only reachable from inside the crate.
    ///
    /// `seq` is swept including `u64::MAX`, where `seq << 1` overflows to `0xFFFF_FFFF_FFFF_FFFE`
    /// and the `| 1` is the only thing keeping it odd. `tests/proofs.rs` uses `seq` 54, 1 and 2 and
    /// could not see a break here.
    #[test]
    fn inc_is_odd_at_every_seq_which_is_what_makes_the_period_full() {
        let mut seen_high_bit = false;
        for seq in [0u64, 1, 2, 54, 0x7FFF_FFFF_FFFF_FFFF, 0x8000_0000_0000_0000, u64::MAX] {
            let g = Pcg32::new(0xDEAD_BEEF, seq);
            assert_eq!(g.inc & 1, 1, "inc must be odd for seq={seq:#x}, got {:#x}", g.inc);
            assert_eq!(g.inc, (seq << 1) | 1, "inc must be the stream selector shifted, seq={seq:#x}");
            if seq >= 0x8000_0000_0000_0000 {
                seen_high_bit = true;
            }
        }
        assert!(seen_high_bit, "the overflowing half of the seq domain must be in the sweep");
    }

    /// The multiplier PCG32 is DEFINED with, transcribed from O'Neill's reference implementation
    /// (`PCG_DEFAULT_MULTIPLIER_64 = 6364136223846793005 = 0x5851F42D4C957F2D`) rather than read out
    /// of [`MULT`].
    ///
    /// # Why this literal is here and not `MULT`
    ///
    /// The first version of the test below wrote `old.wrapping_mul(MULT)`. Planting a mutation on
    /// `MULT` in the source then moved BOTH sides together and the test stayed GREEN — a second
    /// witness that was algebraically the first. It was caught by running exactly that plant, and
    /// this constant is the fix: an oracle that does not participate in the thing it judges.
    const PCG32_REFERENCE_MULTIPLIER: u64 = 0x5851_F42D_4C95_7F2D;

    /// The crate's multiplier IS the published one. Stated on its own so a wrong constant is named
    /// as a wrong constant rather than surfacing as a diverging stream fifty steps later.
    #[test]
    fn the_multiplier_is_the_published_pcg32_constant() {
        assert_eq!(
            MULT, PCG32_REFERENCE_MULTIPLIER,
            "MULT must be PCG's 64-bit default multiplier; a different one is a different generator"
        );
        // The decimal spelling used in the source, checked against the hex, so a transcription slip
        // in either form is visible.
        assert_eq!(PCG32_REFERENCE_MULTIPLIER, 6_364_136_223_846_793_005);
    }

    /// The state transition is the LCG recurrence and nothing else. Read from the PRIVATE `state`
    /// before and after one call: the output permutation is a pure function of the OLD state, so an
    /// external observer of `next_u32` cannot separate a wrong multiplier from a wrong permutation.
    #[test]
    fn next_u32_advances_the_state_by_exactly_the_lcg_recurrence() {
        let mut g = Pcg32::new(12345, 7);
        for step in 0..64 {
            let old = g.state;
            let inc = g.inc;
            g.next_u32();
            assert_eq!(
                g.state,
                old.wrapping_mul(PCG32_REFERENCE_MULTIPLIER).wrapping_add(inc),
                "state transition diverged at step {step}"
            );
        }
    }

    /// The output permutation is a function of the OLD state only — it does not consult the new one.
    /// Stated separately because it is the half of `next_u32` the recurrence test above cannot see.
    #[test]
    fn the_output_permutation_is_computed_from_the_pre_advance_state() {
        let mut g = Pcg32::new(999, 3);
        for _ in 0..32 {
            let old = g.state;
            let got = g.next_u32();
            // Written from the PCG32 output function, not by calling the crate a second time.
            let want = (((old >> 18) ^ old) >> 27) as u32;
            let want = want.rotate_right((old >> 59) as u32);
            assert_eq!(got, want, "output must be permute(old_state), old={old:#x}");
        }
    }

    /// **THE REJECTION ARM ACTUALLY RUNS.** `below` removes modulo bias by discarding raw draws
    /// below `2^32 mod bound`; delete the discard and every assertion in `tests/proofs.rs` still
    /// passes, because a biased value is still an in-range value.
    ///
    /// `bound = 0x8000_0001` makes the threshold `0x7FFF_FFFF` — very nearly half the 32-bit range —
    /// so roughly one draw in two MUST be discarded. For each seed whose first raw draw falls below
    /// that threshold, the value `below` returns must be derived from the SECOND draw.
    ///
    /// The count of such seeds is asserted non-zero: a rejection test that never met a rejectable
    /// draw would be a property holding over an empty population, which is not a pass.
    #[test]
    fn below_discards_the_low_residue_rather_than_returning_it() {
        const BOUND: u32 = 0x8000_0001;
        // 2^32 mod BOUND, derived here from the definition rather than from the expression in `below`.
        const THRESHOLD: u32 = ((1u64 << 32) % BOUND as u64) as u32;
        assert_eq!(THRESHOLD, 0x7FFF_FFFF, "the sweep needs a threshold near half the range");

        let mut seeds_that_rejected = 0u32;
        let mut seeds_taken_first_try = 0u32;
        let mut longest_reject_run = 0u32;
        for seed in 0..512u64 {
            // The raw stream, read WITHOUT `below` — the reference this test judges against.
            let mut probe = Pcg32::new(seed, seed ^ 0x9E37);
            let mut discarded = 0u32;
            let used = loop {
                let r = probe.next_u32();
                if r >= THRESHOLD {
                    break r;
                }
                discarded += 1;
                assert!(discarded < 64, "seed {seed}: implausible reject run — bad threshold?");
            };

            let mut g = Pcg32::new(seed, seed ^ 0x9E37);
            let got = g.below(BOUND);
            assert_eq!(
                got,
                used % BOUND,
                "seed {seed}: the answer must be the residue of the FIRST in-band draw ({used}), \
                 after discarding {discarded} draw(s) below the threshold {THRESHOLD}"
            );

            if discarded > 0 {
                seeds_that_rejected += 1;
                longest_reject_run = longest_reject_run.max(discarded);
            } else {
                seeds_taken_first_try += 1;
            }
        }
        assert!(
            seeds_that_rejected > 0,
            "no rejectable draw occurred — the property held over an empty set"
        );
        assert!(seeds_taken_first_try > 0, "no accepted-first draw occurred — the control side is empty");
        assert!(longest_reject_run >= 1, "the discard path was never taken");
    }

    /// `below` must REACH every residue, not merely stay under the bound. `fn below(_) -> 0`
    /// satisfies `tests/proofs.rs` P3 in full; it fails here.
    #[test]
    fn below_reaches_every_residue_not_merely_stays_under_the_bound() {
        for bound in [2u32, 3, 5, 8, 17] {
            let mut hit = [false; 17];
            let mut g = Pcg32::new(0xC0FFEE, bound as u64);
            for _ in 0..4096 {
                let v = g.below(bound);
                assert!(v < bound, "below({bound}) returned {v}");
                hit[v as usize] = true;
            }
            let missing = (0..bound).filter(|&i| !hit[i as usize]).count();
            let first_missing = (0..bound).find(|&i| !hit[i as usize]);
            assert_eq!(
                missing, 0,
                "below({bound}) never produced {first_missing:?} (and {missing} residue(s) in all)"
            );
        }
    }

    /// The two degenerate bounds, which have no residue to reach.
    #[test]
    fn a_bound_with_no_choice_in_it_returns_zero() {
        let mut g = Pcg32::new(1, 1);
        assert_eq!(g.below(0), 0, "bound 0 is defined as 0");
        // `below(1)`: threshold = (-1u32) % 1 = 0, so the first draw is always taken and r % 1 == 0.
        for _ in 0..64 {
            assert_eq!(g.below(1), 0, "the only residue modulo 1 is 0");
        }
    }
}

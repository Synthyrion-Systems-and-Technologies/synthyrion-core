// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING for `synthyrion_rng`: the generator used the way a caller uses it — ONE object,
//! MIXED calls, CLONED mid-stream, and MANY streams side by side.
//!
//! # The structural gap, counted
//!
//! `Pcg32` has three public entry points and a derived `Clone`. Across every existing test:
//!
//! | test | `new` | `next_u32` | `below` | `clone` | on the SAME generator |
//! |---|---|---|---|---|---|
//! | `proofs.rs` P1 reference stream | yes | yes | no | no | — |
//! | `proofs.rs` P2 determinism | yes | yes | no | no | — |
//! | `proofs.rs` P3 in-range | yes | no | yes | no | — |
//! | `proofs.rs` P4 distinct sequences | yes | yes | no | no | — |
//! | `src/lib.rs` (T1) recurrence / permutation | yes | yes | no | no | — |
//! | `src/lib.rs` (T1) rejection arm | yes | yes (a separate probe generator) | yes (a fresh one) | no | **no** |
//! | `src/lib.rs` (T1) residue reach | yes | no | yes | no | — |
//!
//! **Every test in the crate uses exactly one kind of draw per generator, and `Clone` is never
//! exercised at all.** The T1 rejection test comes closest — it compares `below`'s answer against a
//! raw stream — but it does so with two SEPARATE generators created from the same seed, so it
//! establishes what `below` returns and never what it leaves behind.
//!
//! That is precisely the seam a stream has. A generator that buffered a draw, advanced twice, reset
//! on a call boundary, or consumed a draw for `below(0)` would be internally consistent on every
//! single-call-type fixture above and would desynchronise the moment a caller mixed calls — which is
//! the normal way a PRNG is used (draw a raw word here, a bounded index there).
//!
//! # The three claims
//!
//! 1. **A MIXED PROGRAM CONSUMES EXACTLY THE RAW DRAWS THE RULES PREDICT.** A scripted interleaving
//!    of `next_u32` and `below` is replayed against an independently written model of the raw stream,
//!    over a grid of seeds and streams. `below(0)` is in the script deliberately: it is documented to
//!    return 0, and nothing anywhere establishes that it does so **without consuming a draw**.
//! 2. **`Clone` FORKS, it does not alias or restart.** Two continuations from the fork point must be
//!    identical to each other and to the parent's own continuation, and the parent must be
//!    unaffected by the clone existing. Never tested.
//! 3. **NEGATIVE HALF, COMPLEMENT — no two distinct streams collide, and none is a SHIFTED COPY of
//!    another.** `proofs.rs` P4 asks whether two streams differ *somewhere* in 16 draws, which is
//!    satisfied by a single differing bit. The claim that matters for a stream selector is that the
//!    whole grid of streams is pairwise distinct at every alignment, so an `inc` derivation that
//!    merely offset one stream into another cannot pass.
//!
//! # Anti-vacuity
//!
//! Every count is asserted, and the rejection arm and the acceptance arm are each required to have
//! fired at least once across the grid — a consumption model that never met a rejected draw would be
//! agreeing with `below` about a branch neither of them took.

use synthyrion_rng::Pcg32;

/// One step of a mixed caller program.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// Take a raw 32-bit word.
    Raw,
    /// Take a bounded value.
    Below(u32),
}

/// The caller program every seed in the grid is run through.
///
/// Deliberately mixed and deliberately ordered so that a desynchronisation shows up in the SUBSEQUENT
/// steps rather than only in the step that caused it: raw draws sit on both sides of every `below`,
/// and the two degenerate bounds are placed in the middle rather than at the end.
const PROGRAM: [Step; 14] = [
    Step::Raw,
    Step::Below(7),
    Step::Raw,
    Step::Below(0x8000_0001), // threshold ~2^31 — the rejection arm fires about half the time
    Step::Below(1),           // threshold 0 — always taken first try, always returns 0
    Step::Raw,
    Step::Below(0), // documented as 0. MUST NOT CONSUME A DRAW.
    Step::Raw,
    Step::Below(1000),
    Step::Below(0x8000_0001),
    Step::Raw,
    Step::Below(0), // a second time, after the stream has moved on
    Step::Below(3),
    Step::Raw,
];

/// The `(seed, seq)` grid. Small enough to run instantly, wide enough that both arms of the
/// rejection rule are met and that the shifted-copy sweep below has something to compare.
fn grid() -> Vec<(u64, u64)> {
    let mut g = Vec::new();
    for seed in [0u64, 1, 42, 12345, 0xDEAD_BEEF, u64::MAX] {
        for seq in [0u64, 1, 54, 0x8000_0000_0000_0000] {
            g.push((seed, seq));
        }
    }
    g
}

/// What one `below(bound)` call must return and how many raw draws it must consume, written from the
/// DOCUMENTED rule rather than by calling `below`.
///
/// > *A uniform value in `[0, bound)` without modulo bias (rejection of the low residue).
/// > `bound == 0` returns 0.*
///
/// The threshold is derived here as `2^32 mod bound` from the definition, not from the crate's
/// `bound.wrapping_neg() % bound` spelling — an oracle that copied the expression would agree with a
/// wrong one.
fn model_below(raw: &mut Pcg32, bound: u32) -> (u32, usize) {
    if bound == 0 {
        // Returns 0 and — the claim nothing else in the crate makes — touches nothing.
        return (0, 0);
    }
    let threshold = ((1u64 << 32) % bound as u64) as u32;
    let mut consumed = 0usize;
    loop {
        let r = raw.next_u32();
        consumed += 1;
        if r >= threshold {
            return (r % bound, consumed);
        }
        assert!(consumed < 4096, "implausible reject run — the model's threshold must be wrong");
    }
}

/// **CLAIM 1 — a mixed program consumes exactly the draws the rules predict.**
///
/// The generator under test runs [`PROGRAM`]; a second generator, seeded identically, plays the role
/// of the raw stream and is advanced by the model. After every step the two must agree on the VALUE,
/// and at the end the generator under test must be at exactly the position the model says — checked
/// by requiring their subsequent raw draws to match, which is the only externally visible statement
/// of "the same place in the stream".
#[test]
fn a_mixed_program_of_raw_and_bounded_draws_stays_in_step_with_the_raw_stream() {
    let mut steps_checked = 0usize;
    let mut rejections_seen = 0usize;
    let mut first_try_seen = 0usize;
    let mut zero_bound_calls = 0usize;
    let mut wrong: Vec<String> = Vec::new();

    for (seed, seq) in grid() {
        let mut under_test = Pcg32::new(seed, seq);
        let mut model = Pcg32::new(seed, seq);
        let mut model_draws = 0usize;

        for (i, step) in PROGRAM.iter().enumerate() {
            steps_checked += 1;
            match *step {
                Step::Raw => {
                    let got = under_test.next_u32();
                    let want = model.next_u32();
                    model_draws += 1;
                    if got != want {
                        wrong.push(format!(
                            "(seed={seed:#x}, seq={seq:#x}) step {i} Raw: got {got}, the raw stream \
                             is at {want} — the generator is {} draw(s) out of step",
                            model_draws
                        ));
                    }
                }
                Step::Below(b) => {
                    let got = under_test.below(b);
                    let (want, consumed) = model_below(&mut model, b);
                    model_draws += consumed;
                    if b == 0 {
                        zero_bound_calls += 1;
                    } else if consumed > 1 {
                        rejections_seen += 1;
                    } else {
                        first_try_seen += 1;
                    }
                    if got != want {
                        wrong.push(format!(
                            "(seed={seed:#x}, seq={seq:#x}) step {i} below({b}): got {got}, the \
                             rule says {want} after consuming {consumed} draw(s)"
                        ));
                    }
                }
            }
        }

        // THE POSITION CLAIM. Values agreeing step by step is not the same as being in the same
        // place: a call that consumed one draw too many and one too few would cancel out across a
        // pair of steps and show up only here.
        for k in 0..8 {
            let got = under_test.next_u32();
            let want = model.next_u32();
            if got != want {
                wrong.push(format!(
                    "(seed={seed:#x}, seq={seq:#x}) tail draw {k}: got {got}, expected {want} — \
                     the program's values all matched but the stream position did not, so some call \
                     consumed the wrong number of draws"
                ));
                break;
            }
        }
    }

    // THE DENOMINATOR. Each of these is a separate way this test could pass while measuring nothing.
    assert_eq!(
        steps_checked,
        grid().len() * PROGRAM.len(),
        "NO DENOMINATOR: {steps_checked} steps ran, expected {}",
        grid().len() * PROGRAM.len()
    );
    assert_eq!(
        zero_bound_calls,
        grid().len() * 2,
        "NO DENOMINATOR: the two `below(0)` steps must run for every grid entry"
    );
    assert!(
        rejections_seen > 0,
        "NO DENOMINATOR: not one bounded draw was rejected across the whole grid, so the model and \
         the crate agree about a branch neither of them took"
    );
    assert!(
        first_try_seen > 0,
        "NO DENOMINATOR: every bounded draw was rejected at least once — the accepting arm is \
         unexercised"
    );
    assert!(wrong.is_empty(), "the mixed program desynchronised:\n  {}", wrong.join("\n  "));
}

/// **CLAIM 2 — `Clone` forks the stream; it neither aliases nor restarts it.**
///
/// `Clone` is derived and no test in the crate touches it. The three ways a derived-looking clone can
/// still be wrong are each asserted, and each on the SAME object mid-stream rather than at creation:
///
/// * the clone must continue from the fork point, not from the seed (a restart);
/// * the parent must be unaffected by the clone advancing (an alias);
/// * two clones taken at the same point must be identical to each other.
///
/// The fork is taken at several offsets, including 0, so "the clone happens to match because nothing
/// had happened yet" cannot be the reason it passes.
#[test]
fn cloning_mid_stream_forks_the_generator_rather_than_aliasing_or_restarting_it() {
    let mut forks = 0usize;
    let mut wrong: Vec<String> = Vec::new();

    for (seed, seq) in grid() {
        for offset in [0usize, 1, 5, 37] {
            forks += 1;
            let mut parent = Pcg32::new(seed, seq);
            for _ in 0..offset {
                parent.next_u32();
            }

            // What the parent WOULD have produced, taken from an independent generator advanced the
            // same distance — so the expectation does not come from the object being cloned.
            let mut reference = Pcg32::new(seed, seq);
            for _ in 0..offset {
                reference.next_u32();
            }
            let expected: Vec<u32> = (0..16).map(|_| reference.next_u32()).collect();

            let mut clone_a = parent.clone();
            let mut clone_b = parent.clone();

            let from_a: Vec<u32> = (0..16).map(|_| clone_a.next_u32()).collect();
            if from_a != expected {
                wrong.push(format!(
                    "(seed={seed:#x}, seq={seq:#x}, offset={offset}) the clone did not continue \
                     from the fork point: {:?} vs {:?}",
                    &from_a[..4],
                    &expected[..4]
                ));
            }

            // The parent, drawn AFTER the clone was advanced 16 steps, must be untouched.
            let from_parent: Vec<u32> = (0..16).map(|_| parent.next_u32()).collect();
            if from_parent != expected {
                wrong.push(format!(
                    "(seed={seed:#x}, seq={seq:#x}, offset={offset}) advancing the clone moved the \
                     PARENT — the clone aliases rather than forks: {:?} vs {:?}",
                    &from_parent[..4],
                    &expected[..4]
                ));
            }

            // And the second clone, still at the fork point, agrees with the first.
            let from_b: Vec<u32> = (0..16).map(|_| clone_b.next_u32()).collect();
            if from_b != from_a {
                wrong.push(format!(
                    "(seed={seed:#x}, seq={seq:#x}, offset={offset}) two clones of the same object \
                     produced different streams"
                ));
            }

            // A clone also has to carry the BOUNDED path, not just the raw one — `below` reads the
            // same private state and a partial clone would show up only here.
            let mut c = parent.clone();
            let mut p2 = parent.clone();
            if c.below(1000) != p2.below(1000) {
                wrong.push(format!(
                    "(seed={seed:#x}, seq={seq:#x}, offset={offset}) clones disagreed on a bounded \
                     draw, so the clone is not carrying the full state"
                ));
            }
        }
    }

    assert_eq!(forks, grid().len() * 4, "NO DENOMINATOR: {forks} fork points were exercised");
    assert!(wrong.is_empty(), "Clone does not fork the stream:\n  {}", wrong.join("\n  "));
}

/// The ORBIT a `(seed, seq)` pair lands on is selected by `seq` ALONE, through `inc = (seq << 1) | 1`.
///
/// Two pairs with the same `inc` walk the same 2^64-state LCG cycle and differ only in where on it
/// they start; two pairs with different `inc` walk different cycles. That distinction is what makes
/// the sweep below correct, and it is derived from the documented construction rather than measured.
fn selector(seq: u64) -> u64 {
    (seq << 1) | 1
}

/// **CLAIM 3 — THE NEGATIVE HALF, as a COMPLEMENT over every cross-orbit pair at every alignment.**
///
/// `proofs.rs` P4 asks whether the streams for `seq` 1 and 2 differ *somewhere* in 16 draws — a
/// claim satisfied by a single differing bit at a single index. The claim a stream selector actually
/// has to meet is that streams on DIFFERENT ORBITS never coincide **at any alignment**: the
/// characteristic failure of a selector that does not really select is one stream reappearing inside
/// another a few steps along, where every index-0 comparison still "differs".
///
/// # The oracle this test was written with FIRST was WRONG, and the run said so
///
/// The draft asserted that NO two grid streams coincide at any shift. It went red on the unmutated
/// tree, and the crate was right. **An LCG with a fixed multiplier and increment has exactly ONE
/// cycle covering all 2^64 states**, so any two seeds sharing a `seq` are necessarily on the same
/// orbit and are, by construction, shifted copies of one another — usually by an offset far too
/// large to find, and occasionally by a small one. Asserting otherwise would have manufactured a
/// finding out of the definition of the generator.
///
/// So the sweep is split by orbit, and only the CROSS-ORBIT half is a "must never collide" claim.
/// The same-orbit half asserts what is genuinely required of it — that distinct seeds start at
/// DISTINCT POSITIONS — and the small-shift coincidences it does contain are pinned as their own
/// derived property in
/// [`seed_zero_and_seed_max_land_one_step_apart_on_the_same_orbit`], where they can be checked
/// against the init arithmetic instead of being written off as noise.
#[test]
fn streams_on_different_orbits_never_coincide_at_any_alignment() {
    const LEN: usize = 64;
    const MAX_SHIFT: usize = 16;

    let g = grid();
    let streams: Vec<Vec<u32>> = g
        .iter()
        .map(|&(seed, seq)| {
            let mut r = Pcg32::new(seed, seq);
            (0..LEN + MAX_SHIFT).map(|_| r.next_u32()).collect()
        })
        .collect();

    let mut cross_orbit = 0usize;
    let mut same_orbit_start = 0usize;
    let mut collisions: Vec<String> = Vec::new();

    for i in 0..streams.len() {
        for j in 0..streams.len() {
            if i == j {
                continue;
            }
            let different_orbit = selector(g[i].1) != selector(g[j].1);
            if different_orbit {
                for shift in 0..MAX_SHIFT {
                    cross_orbit += 1;
                    if streams[i][..LEN] == streams[j][shift..shift + LEN] {
                        collisions.push(format!(
                            "CROSS-ORBIT: stream {:?} (inc {:#x}) equals stream {:?} (inc {:#x}) \
                             shifted by {shift} over {LEN} draws — the stream selector does not \
                             select",
                            g[i],
                            selector(g[i].1),
                            g[j],
                            selector(g[j].1)
                        ));
                    }
                }
            } else if g[i].0 != g[j].0 {
                // Same orbit, different seed: a shifted match is inherent and expected. What must
                // NOT happen is two distinct seeds starting at the SAME point, which would mean the
                // seed was not absorbed.
                same_orbit_start += 1;
                if streams[i][..LEN] == streams[j][..LEN] {
                    collisions.push(format!(
                        "SAME START: seeds {:#x} and {:#x} on inc {:#x} begin at the identical \
                         position — the seed is not being absorbed",
                        g[i].0,
                        g[j].0,
                        selector(g[i].1)
                    ));
                }
            }
        }
    }

    // THE DENOMINATOR, for both halves separately — a single total would let one of them be zero.
    assert_eq!(g.len(), 24, "NO DENOMINATOR: the grid must hold 24 (seed, seq) pairs");
    assert!(
        cross_orbit > 1000,
        "NO DENOMINATOR: only {cross_orbit} cross-orbit comparisons were made; the grid must span \
         several distinct stream selectors"
    );
    assert!(
        same_orbit_start > 0,
        "NO DENOMINATOR: no two grid entries shared an orbit, so the seed-absorption half of this \
         test ran over nothing"
    );
    assert!(collisions.is_empty(), "streams collide:\n  {}", collisions.join("\n  "));
}

/// **`seq` IS 63 BITS, NOT 64 — its top bit is discarded, and the doc says so obliquely.**
///
/// > *`seq` selects one of **2^63** distinct streams for the same `seed`.*
///
/// `inc = (seq << 1) | 1` drops the top bit off the end, so `seq` and `seq ^ 2^63` are the SAME
/// stream. Nothing in the crate stated that, and a caller handing out 64-bit stream identifiers
/// would be issuing each of them twice — two "independent" consumers walking one sequence.
///
/// Found by this file's grid, which included `seq = 2^63` alongside `seq = 0`.
#[test]
fn the_top_bit_of_seq_is_discarded_so_a_seq_and_its_complement_are_one_stream() {
    const TOP: u64 = 1 << 63;
    let mut aliased = 0usize;
    let mut distinct = 0usize;

    for seq in [0u64, 1, 54, 0x1234_5678, TOP - 1] {
        let partner = seq ^ TOP;
        assert_eq!(
            selector(seq),
            selector(partner),
            "seq {seq:#x} and {partner:#x} must derive the same increment"
        );
        let mut a = Pcg32::new(0xABCD_EF01, seq);
        let mut b = Pcg32::new(0xABCD_EF01, partner);
        let sa: Vec<u32> = (0..32).map(|_| a.next_u32()).collect();
        let sb: Vec<u32> = (0..32).map(|_| b.next_u32()).collect();
        assert_eq!(sa, sb, "seq {seq:#x} and {partner:#x} must be the same stream, not two");
        aliased += 1;

        // THE CONTROL. Without it, "identical streams" would also be satisfied by a generator that
        // ignored `seq` altogether — which is the opposite defect and would read identically here.
        let mut c = Pcg32::new(0xABCD_EF01, seq ^ 1);
        let sc: Vec<u32> = (0..32).map(|_| c.next_u32()).collect();
        assert_ne!(
            sa, sc,
            "flipping the LOW bit of seq must change the stream, or `seq` is being ignored entirely"
        );
        distinct += 1;
    }

    assert_eq!(aliased, 5, "NO DENOMINATOR: five aliasing pairs must have been checked");
    assert_eq!(distinct, 5, "NO DENOMINATOR: five control pairs must have been checked");
}

/// **`seed = 0` AND `seed = u64::MAX` LAND ONE STEP APART ON THE SAME ORBIT.**
///
/// Not a defect — it is what the reference init sequence does — but it was undocumented, and it is
/// the kind of relation that matters if seeds are ever chosen by anything other than a counter.
///
/// Derived from the construction rather than measured. `Pcg32::new` sets `state = 0`, draws once
/// (leaving `state = inc`), adds the seed, and draws again:
///
/// * `seed = 0`     — `state = inc`, then the second draw advances it to `inc·MULT + inc`.
/// * `seed = u64::MAX` — `inc + u64::MAX` wraps to `inc - 1`; with `inc = 1` that is `0`, and the
///   second draw advances `0` to `inc`. So this generator finishes construction at exactly the state
///   the `seed = 0` generator held BEFORE its final advance.
///
/// The consequence is that `seed = 0`'s stream is `seed = u64::MAX`'s stream with the first output
/// removed — asserted here at the only `seq` values for which `inc == 1`, and asserted NOT to hold
/// for other increments, so the claim is the specific one and not a general coincidence.
#[test]
fn seed_zero_and_seed_max_land_one_step_apart_on_the_same_orbit() {
    const LEN: usize = 48;
    let mut confirmed = 0usize;
    let mut controls = 0usize;

    for seq in [0u64, 1 << 63] {
        assert_eq!(selector(seq), 1, "this relation is derived for inc == 1");
        let mut zero = Pcg32::new(0, seq);
        let mut max = Pcg32::new(u64::MAX, seq);
        let s_zero: Vec<u32> = (0..LEN).map(|_| zero.next_u32()).collect();
        let s_max: Vec<u32> = (0..LEN + 1).map(|_| max.next_u32()).collect();
        assert_eq!(
            s_zero,
            s_max[1..],
            "seq {seq:#x}: seed 0's stream must be seed u64::MAX's stream with the first output \
             dropped"
        );
        assert_ne!(s_zero[0], s_max[0], "and they must not simply be identical");
        confirmed += 1;
    }

    // THE CONTROL — the relation is a consequence of `inc == 1` and must NOT hold for other
    // increments. Without this the test would be satisfied by a generator that ignored the seed.
    for seq in [1u64, 54] {
        assert_ne!(selector(seq), 1, "the control needs a different increment");
        let mut zero = Pcg32::new(0, seq);
        let mut max = Pcg32::new(u64::MAX, seq);
        let s_zero: Vec<u32> = (0..LEN).map(|_| zero.next_u32()).collect();
        let s_max: Vec<u32> = (0..LEN + 1).map(|_| max.next_u32()).collect();
        assert_ne!(
            s_zero,
            s_max[1..],
            "seq {seq:#x}: the one-step relation is specific to inc == 1 and must not hold here"
        );
        controls += 1;
    }

    assert_eq!(confirmed, 2, "NO DENOMINATOR: both inc==1 stream selectors must be checked");
    assert_eq!(controls, 2, "NO DENOMINATOR: both control selectors must be checked");
}

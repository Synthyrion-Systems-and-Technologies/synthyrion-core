// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs of the engine's HONESTY SURFACE: the machinery by which a proof declares how much
//! it actually did.
//!
//! # The gap
//!
//! `Verdict::is_proven_nonvacuous` is what every tier-4 proof in this workspace asserts on. It closes
//! exactly one hole — an **empty domain** — and `proofs.rs` P4 proves it closes that one. It is
//! structurally unable to close the other:
//!
//! ```ignore
//! for_all_in(0, 1000, |x| {
//!     if !interesting(x) { return true; }   // <- COUNTED AS A CASE. Nothing was checked.
//!     real_property(x)
//! })
//! ```
//!
//! The skip happens on the far side of the combinator. By the time the engine sees the answer, a
//! declined input and a passing input are the same `true`, and the verdict reads
//! `Proven { cases: 1001 }` whether `interesting` admits everything, one input, or nothing at all. No
//! `cases` figure can recover the difference, because the difference never crossed back into the
//! engine. A survey of this workspace counted **31 such early exits across 23 `proofs.rs` files** —
//! bare `return true;` inside a function that calls a combinator — every one of them indistinguishable
//! from work. **All 31 have since been migrated and none remain.** The only bare `return true;` left
//! in any `tests/*.rs` in this workspace is the one in D3 below, which is deliberate: it is the
//! specimen the property measures against, and deleting it would delete the measurement.
//!
//! `for_all_where` does not have this problem — its precondition is a *separate closure*, so the
//! engine does the filtering and records a genuine zero. The gap is precisely the case where the
//! author filtered inside the predicate, which is the natural way to write it when the decision needs
//! the same computation the property does.
//!
//! # What closes it
//!
//! [`for_all_deciding`] takes a predicate returning `Option<bool>`: `None` means "declined". The
//! decline crosses back into the engine, so it becomes a number, and the harvest that `synthyrion_cover`
//! reads records the **decided** count rather than the enumerated one — a proof that declined
//! everything confers no coverage, which is what it earned.
//!
//!   D1 A DECLINED INPUT IS NOT A CASE — decided counts only what the predicate decided, over every
//!      admission rate from 0 to 100%, against independently computed arithmetic.
//!   D2 NOTHING IS LOST OR DOUBLE-COUNTED — decided + skipped is exactly the domain size.
//!   D3 THE GAP, SHOWN — the SAME property written the two ways, side by side: the plain combinator
//!      reports a healthy `Proven { cases: n }` for a predicate that examined nothing, and the
//!      deciding one refuses it. **This is the deliverable; the rest is the machinery working.**
//!   D4 REFUTATION IS STILL REACHABLE — the P1 anchor, for the new entry point. A combinator that
//!      cannot refute is a rubber stamp no matter how it counts.
//!   D5 A DECLINE IS NOT A PASS AND NOT A FAILURE — the three predicate answers are three distinct
//!      outcomes, over every position in the domain at which the decline can occur.
//!   D6 THE HARVESTED FIGURE IS THE DECIDED ONE — `cases()`, which is what `synthyrion_cover` reads, never
//!      counts a declined input. If it did, the honest combinator would launder vacuity rather than
//!      expose it.
//!
//! # The migration, and the two combinators it needed
//!
//! D1–D6 proved the mechanism. They did not move a single one of the 31 early exits, because
//! `for_all_deciding` takes an iterator and 30 of the 31 sit inside `for_all_in` or `for_all_pairs` —
//! so migrating any of them meant also restructuring the domain expression, and a migration with a
//! restructure attached is one that gets deferred. [`for_all_in_deciding`] and
//! [`for_all_pairs_deciding`] make it a change of two tokens.
//!
//! # What the completed migration found
//!
//! The skip rates were not incidental. Measured through the harvest, in this crate alone:
//! **A10 reported 40,000 cases and had decided 5,467** (86% skip); A8 reported 3,072 and decided
//! 1,723; A4 reported 9,000 and decided 7,500. Run against an engine induced to prove nothing, the
//! pre-migration A10 returned `Proven { cases: 40000 }` with `is_proven_nonvacuous() == true` — a
//! full-coverage false proof — where the deciding form returns `cases: 0, skipped: 40000` and is
//! refused. Two proofs (A8, A10) also carried hand-written censuses that re-ran the whole engine a
//! second time purely to count what the sweep had already seen; the deciding form reports it from the
//! sweep that actually refereed, so the audit can no longer drift from the proof it audits.
//!
//! `for_all_pairs_deciding` earns its place beyond convenience: a pair proof's characteristic early
//! exit is the **diagonal** (`if a == b { return true; }`) or an ordering guard
//! (`if i >= j { return true; }`), which declines between half and all-but-`n` of the product. Those
//! are the skips likeliest to be mistaken for work, because the enumerated figure `n²` reads as
//! thorough while the decided figure may be a small fraction of it.
//!
//!   D7 THE RANGE FORM IS THE ITERATOR FORM — `for_all_in_deciding(lo, hi, p)` decides, declines and
//!      refutes exactly as `for_all_deciding(lo..=hi, p)` does, at every admission rate. A wrapper
//!      that dropped an endpoint would be invisible in every proof written through it.
//!   D8 THE PAIR FORM COUNTS THE PRODUCT, NOT THE DIAGONAL — decided + skipped is `|a| × |b|` at
//!      every admission rate, refutation is reachable, and the diagonal-skip shape that motivates the
//!      combinator is measured rather than described.

use synthyrion_verify::{
    for_all_deciding, for_all_in, for_all_in_deciding, for_all_pairs, for_all_pairs_deciding,
    for_all_where, Verdict,
};

// ── D1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_d1_a_declined_input_is_not_counted_as_a_case() {
    // Over every admission rate the domain can express: `x % m == 0` admits ceil(101 / m) of the 101
    // inputs, and m runs from 1 (everything) to 200 (only x = 0). The expected count is computed by
    // arithmetic, not by a second call to the engine.
    let v = for_all_in(1, 200, |m| {
        let d = for_all_deciding(0u64..=100, |&x| (x % m == 0).then_some(true));
        let admitted = (0u64..=100).filter(|x| x % m == 0).count() as u64;
        d.decided() == admitted && d.skipped() == 101 - admitted && d.is_proven()
    });
    assert!(v.is_proven_nonvacuous(), "D1 FAILED — the decided count is not the admitted count: {v:?}");

    // The two ends, spelled out, because they are the ones that matter and the ones a proportional
    // formula can satisfy while being wrong at the boundary.
    let none = for_all_deciding(0u64..=100, |_| None::<bool>);
    assert_eq!((none.decided(), none.skipped()), (0, 101));
    let all = for_all_deciding(0u64..=100, |_| Some(true));
    assert_eq!((all.decided(), all.skipped()), (101, 0));
}

// ── D2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_d2_every_input_is_either_decided_or_declined_and_never_both() {
    // The conservation law. If the two counts could disagree with the domain size, the reported skip
    // rate would be a figure nobody could act on — and the whole point of the type is that the skip
    // rate is actionable.
    let v = for_all_in(0, 300, |n| {
        let d = for_all_deciding(0u64..n, |&x| (x % 3 == 0).then_some(true));
        d.decided() + d.skipped() == n && d.enumerated() == n
    });
    assert!(v.is_proven_nonvacuous(), "D2 FAILED — inputs were lost or double counted: {v:?}");

    // An empty domain is vacuous rather than a proof, exactly as for `for_all_in` — the reversed-range
    // typo must not become a silent success just because it went through a different combinator.
    let empty = for_all_deciding(0u64..0, |_| Some(true));
    assert_eq!(empty.decided(), 0);
    assert_eq!(empty.skipped(), 0);
    assert!(empty.is_vacuous() && !empty.is_proven_nonvacuous());
}

// ── D3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_d3_the_plain_combinator_calls_a_predicate_that_examined_nothing_a_proof() {
    // THE DELIVERABLE. The same property, written the two ways, over the same domain, at every
    // admission rate — including the rate at which nothing at all is examined.
    //
    // `is_prime_ish` stands in for the real shape: a predicate that needs a computation to decide
    // whether an input is even in scope, so the author writes the filter inside rather than as a
    // separate precondition closure.
    fn in_scope(x: u64, threshold: u64) -> bool {
        x >= threshold
    }
    fn real_property(x: u64) -> bool {
        x.wrapping_mul(2) / 2 == x
    }

    let v = for_all_in(0, 300, |threshold| {
        // The shape 31 proofs in this workspace are written in today.
        let plain = for_all_in(0, 200, |x| {
            if !in_scope(x, threshold) {
                return true; // declined — and counted as a case
            }
            real_property(x)
        });
        // The same thing, said honestly.
        let honest = for_all_deciding(0u64..=200, |&x| {
            in_scope(x, threshold).then(|| real_property(x))
        });

        let genuinely_examined = (0u64..=200).filter(|&x| in_scope(x, threshold)).count() as u64;

        // The plain verdict reports the WHOLE domain as cases regardless of how many were examined...
        let plain_overstates = plain.cases() == 201;
        // The honest verdict reports what was examined, and refuses when that is zero.
        let honest_is_honest = honest.decided() == genuinely_examined
            && honest.skipped() == 201 - genuinely_examined
            && honest.is_proven_nonvacuous() == (genuinely_examined > 0);

        plain_overstates && honest_is_honest
    });
    assert!(v.is_proven_nonvacuous(), "D3 FAILED: {v:?}");

    // The headline, asserted rather than described: there are thresholds at which the plain form
    // examined NOTHING and still satisfied `is_proven_nonvacuous`. If this count were ever zero the
    // gap would have closed by itself and this whole file would be unnecessary — so it is asserted
    // positive, and its being positive is the finding.
    let mut plain_passed_with_nothing_examined = 0usize;
    for threshold in 0u64..=300 {
        if (0u64..=200).all(|x| !in_scope(x, threshold)) {
            let plain = for_all_in(0, 200, |x| {
                if !in_scope(x, threshold) {
                    return true;
                }
                real_property(x)
            });
            plain_passed_with_nothing_examined += usize::from(plain.is_proven_nonvacuous());
        }
    }
    assert!(
        plain_passed_with_nothing_examined > 0,
        "D3 is vacuous — no threshold in the sample made the plain combinator pass on zero examined \
         inputs, so the gap this file exists for was never reached"
    );

    // The total blindness, in one line: a predicate that declines EVERY input.
    let blind = for_all_in(0, 1000, |_| true); // the `return true` in its purest form
    assert_eq!(blind, Verdict::Proven { cases: 1001 });
    assert!(blind.is_proven_nonvacuous(), "the plain combinator cannot tell — this is the gap");

    let seeing = for_all_deciding(0u64..=1000, |_| None::<bool>);
    assert!(seeing.is_vacuous(), "the deciding combinator can");
    assert!(!seeing.is_proven_nonvacuous());
    assert_eq!(seeing.skipped(), 1001);

    // And `for_all_where` — which does NOT have the gap, because its precondition is a separate
    // closure the engine can see. Asserted so the difference is on the record and nobody "fixes"
    // `for_all_where` looking for a hole that is not there.
    let filtered = for_all_where(0u64..=1000, |_| false, |_| true);
    assert_eq!(filtered, Verdict::Proven { cases: 0 });
    assert!(filtered.is_vacuous());
}

// ── D4 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_d4_refutation_is_reachable_through_the_deciding_combinator() {
    // The P1 anchor, for the new entry point. A counting scheme is worthless on a combinator that
    // cannot refute, and "cannot refute" is invisible in a green run — which is the defect class this
    // whole suite exists for, and there is no reason a new combinator should be exempt from the
    // check the old ones had to pass.
    //
    // Inspected by pattern match on the raw `Verdict`, not through the `is_*` predicates, for the
    // same reason P1 does it: those predicates are part of what is under test.
    const BREAKS_AT: u64 = 40;
    let d = for_all_deciding(0u64..=100, |&x| Some(x < BREAKS_AT));
    match d.verdict {
        Verdict::Refuted { counterexample, checked } => {
            assert_eq!(counterexample, BREAKS_AT, "refuted on the wrong input");
            assert_eq!(checked, BREAKS_AT, "refuted at the right input, wrong count");
        }
        Verdict::Proven { cases } => panic!(
            "D4 FAILED — `for_all_deciding` PROVED a false property over {cases} cases. Any proof \
             written through it would be a rubber stamp."
        ),
    }
    assert_eq!(d.skipped, 0, "no input was declined before the failure");

    // A refutation must still be reachable when most inputs are declined — a filter that happens to
    // skip past the counterexample would turn a refutation into a proof, which is worse than either.
    let mixed = for_all_deciding(0u64..=100, |&x| (x % 2 == 0).then_some(x < BREAKS_AT));
    assert_eq!(mixed.counterexample(), Some(&BREAKS_AT), "an even counterexample must survive filtering");
    assert_eq!(mixed.skipped(), 20, "the 20 odd values below 40 were declined");
    assert_eq!(mixed.decided(), 20, "the 20 even values below 40 were decided");

    // And the counterexample genuinely breaks the predicate, re-evaluated independently of the
    // verdict — quantified, so this is a property of the mechanism rather than of one case.
    let v = for_all_in(1, 60, |threshold| {
        let d = for_all_deciding(0u64..=200, |&x| Some(x < threshold));
        match d.verdict {
            Verdict::Refuted { counterexample, .. } => counterexample >= threshold,
            Verdict::Proven { .. } => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "D4 FAILED — a counterexample did not break the predicate: {v:?}");
}

// ── D5 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_d5_decline_pass_and_fail_are_three_distinct_outcomes() {
    // `Option<bool>` has three inhabitants and the combinator must treat them as three things. The
    // two ways to get this wrong are both silent: folding `None` into `Some(true)` reproduces exactly
    // the gap the type exists to close, and folding it into `Some(false)` turns every out-of-scope
    // input into a spurious counterexample.
    //
    // Quantified over the POSITION of the special input, because a decline at index 0 and a decline
    // at the last index exercise different paths through the loop.
    let n = 100u64;
    let v = for_all_in(0, n - 1, |k| {
        let declined = for_all_deciding(0..n, |&x| if x == k { None } else { Some(true) });
        let failed = for_all_deciding(0..n, |&x| Some(x != k));

        declined.is_proven()
            && declined.decided() == n - 1
            && declined.skipped() == 1
            && declined.counterexample().is_none()
            // The same input, answered `Some(false)`, is a refutation and not a decline.
            && !failed.is_proven()
            && failed.counterexample() == Some(&k)
            && failed.skipped() == 0
            && failed.decided() == k
    });
    assert!(v.is_proven_nonvacuous(), "D5 FAILED — the three answers are not three outcomes: {v:?}");
}

// ── D6 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_d6_the_figure_synthyrion_cover_reads_is_the_decided_count() {
    // `synthyrion_cover::Proof::is_evidence()` is `cases > 0`, and `cases` comes from `Verdict::cases()` by
    // way of the harvest. So `cases()` is the number that decides whether this proof confers coverage
    // on anything — and if a declined input ever reached it, the honest combinator would LAUNDER
    // vacuity instead of exposing it, which is worse than not having it.
    //
    // Checked at every admission rate, against arithmetic.
    let v = for_all_in(1, 150, |m| {
        let d = for_all_deciding(0u64..=150, |&x| (x % m == 0).then_some(true));
        let admitted = (0u64..=150).filter(|x| x % m == 0).count() as u64;
        d.verdict.cases() == admitted && d.verdict.cases() == d.decided()
    });
    assert!(v.is_proven_nonvacuous(), "D6 FAILED — cases() is not the decided count: {v:?}");

    // The case that matters: everything declined. `cases()` must be 0, so `is_evidence()` is false
    // and the coverage this proof confers is nothing.
    let d = for_all_deciding(0u64..=150, |_| None::<bool>);
    assert_eq!(d.verdict.cases(), 0, "a proof that decided nothing must report zero cases");
    assert_eq!(d.skipped(), 151, "and must still say how many it walked past");

    // On a refutation, `cases()` is the passes before the failure — declines are not passes.
    let r = for_all_deciding(0u64..=150, |&x| (x % 2 == 0).then_some(x < 10));
    assert_eq!(r.verdict.cases(), 5, "0, 2, 4, 6, 8 passed; the odd values were declined, not passed");
    assert_eq!(r.counterexample(), Some(&10));
    assert_eq!(r.skipped(), 5, "1, 3, 5, 7, 9 were declined before the failure");
}

// ── D7 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_d7_the_range_form_is_the_iterator_form_over_the_same_range() {
    // `for_all_in_deciding` exists so migrating a proof off a bare `return true;` is a change of two
    // tokens. That makes it the most-called of the deciding combinators and the one whose defects
    // would be least visible: a wrapper that dropped an endpoint, or passed the range the wrong way
    // round, would leave every proof written through it green and one input short — and one input
    // short is exactly how `for_all_in(10, 5, ..)` becomes a vacuous proof nobody notices.
    //
    // The oracle is the ITERATOR form, which D1-D6 already stand over, plus arithmetic computed
    // independently of both. Swept over every admission rate the domain can express AND over the
    // range's own shape, because an off-by-one at the top end is invisible at any single width.
    let v = for_all_in(1, 120, |m| {
        let hi = 60 + m % 40;
        // The admission test and the property are deliberately written DIFFERENTLY here — one via
        // DIVISION, one via REMAINDER — so they are independent statements of the same fact rather
        // than one expression evaluated twice. `m >= 1` over the whole sweep, so the division is
        // total, and `(x / m) * m <= x` always, so it cannot overflow.
        //
        // This was `x.is_multiple_of(m)` until 2026-08-13. That was NOT independent — `is_multiple_of`
        // is defined as `self % rhs == 0`, so both sides were the same `%` twice and the comment above
        // was overstating what the test established. It also broke the PUBLISHED crate: that method is
        // stable only since Rust 1.87 and the published manifest promises `rust-version = "1.81"`, so
        // anyone on 1.81-1.86 could not compile the suite at all (`clippy::incompatible_msrv`).
        let admits = |x: u64| (x / m) * m == x;
        let a = for_all_in_deciding(0, hi, |x| admits(x).then_some(x % m == 0));
        let b = for_all_deciding(0..=hi, |&x| admits(x).then_some(x % m == 0));
        let expected = (0..=hi).filter(|&x| admits(x)).count() as u64;

        a.decided() == b.decided()
            && a.skipped() == b.skipped()
            && a.enumerated() == b.enumerated()
            // ...and against arithmetic, so a wrapper that is wrong in the SAME way as the iterator
            // form is still caught. Agreement with a second implementation is not a proof of either.
            && a.decided() == expected
            && a.enumerated() == hi + 1
            && a.is_proven_nonvacuous() == (expected > 0)
    });
    assert!(v.is_proven_nonvacuous(), "D7 FAILED — the range form is not the iterator form: {v:?}");

    // Refutation, and the counterexample's identity — the D4 anchor for this entry point.
    let r = for_all_in_deciding(0, 100, |x| (x % 2 == 0).then_some(x < 40));
    assert_eq!(r.counterexample(), Some(&40));
    assert_eq!((r.decided(), r.skipped()), (20, 20));

    // The reversed range: `for_all_in`'s own transposition behaviour, inherited rather than
    // reinvented. It enumerates nothing and must be VACUOUS, not proven.
    let backwards = for_all_in_deciding(10, 5, |_| Some(true));
    assert!(backwards.is_vacuous() && !backwards.is_proven_nonvacuous());
    assert_eq!((backwards.decided(), backwards.skipped()), (0, 0));

    // Both endpoints are inside. A wrapper written with `lo..hi` passes every count-based check on a
    // uniform predicate and loses the top of the domain, which is where the failures live.
    let ends = for_all_in_deciding(7, 9, |x| Some((7..=9).contains(&x)));
    assert_eq!(ends.decided(), 3, "the range is inclusive at both ends");
    assert!(for_all_in_deciding(7, 9, |x| Some(x != 9)).counterexample() == Some(&9));
}

// ── D8 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_d8_the_pair_form_counts_the_whole_product_and_the_diagonal_skip_is_measured() {
    // The conservation law over a two-dimensional domain, plus the shape the combinator exists for.
    //
    // A pair proof declines on the diagonal or on an ordering guard far more often than a range proof
    // declines on anything, and it is the case where the gap is widest: `n²` enumerated reads as
    // thorough, while `n(n-1)/2` decided is 45% of it at n = 10 and the enumerated figure is the one
    // the plain combinator reports.
    let sizes: Vec<u64> = (1..=12).collect();
    let v = for_all_pairs(&sizes, &sizes, |&n, &m| {
        let a: Vec<u64> = (0..n).collect();
        let b: Vec<u64> = (0..m).collect();

        // Ordered pairs only — the guard that motivates the combinator.
        let d = for_all_pairs_deciding(&a, &b, |&x, &y| (x < y).then_some(x < y));
        let ordered = a.iter().flat_map(|&x| b.iter().map(move |&y| (x, y)))
            .filter(|&(x, y)| x < y).count() as u64;

        // The whole product is enumerated; only the ordered part is decided.
        d.enumerated() == n * m
            && d.decided() == ordered
            && d.skipped() == n * m - ordered
            && d.is_proven_nonvacuous() == (ordered > 0)
            // And the plain form reports the WHOLE product as cases for the same predicate written
            // the old way — the overstatement, measured rather than asserted in prose.
            && for_all_pairs(&a, &b, |&x, &y| if x >= y { true } else { x < y }).cases() == n * m
    });
    assert!(v.is_proven_nonvacuous(), "D8 FAILED — the pair form miscounts the product: {v:?}");

    // Refutation is reachable, carries the right pair, and the count before it is the DECIDED count
    // rather than the enumerated one.
    let xs = [0u32, 1, 2, 3, 4];
    let r = for_all_pairs_deciding(&xs, &xs, |&i, &j| (i < j).then(|| i + j != 5));
    assert_eq!(r.counterexample(), Some(&(1, 4)), "1 + 4 == 5 is the first ordered pair that breaks it");
    assert!(!r.is_proven());

    // A predicate that declines EVERYTHING over a 25-cell product: the plain form would report
    // `Proven { cases: 25 }`, which is the gap. Here it is vacuous and says how much it walked past.
    let blind = for_all_pairs_deciding(&xs, &xs, |_, _| None::<bool>);
    assert!(blind.is_vacuous() && !blind.is_proven_nonvacuous());
    assert_eq!((blind.decided(), blind.skipped(), blind.enumerated()), (0, 25, 25));
    assert_eq!(for_all_pairs(&xs, &xs, |_, _| true).cases(), 25, "...where the plain form sees 25 cases");

    // The diagonal-skip gap at its widest in this sample, stated as a number so a future reader can
    // see what the enumerated figure was hiding: 20 of 25 cells declined.
    let diag = for_all_pairs_deciding(&xs, &xs, |&i, &j| (i == j).then_some(i == j));
    assert_eq!((diag.decided(), diag.skipped()), (5, 20));
}

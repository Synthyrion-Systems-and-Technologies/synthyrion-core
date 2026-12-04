// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — the proof engine's proofs OF ITSELF, and the one place that circularity has to be confronted.
//!
//! # Why this file is different from every other `proofs.rs`
//!
//! Every other tier-4 file in this workspace asserts `v.is_proven_nonvacuous()` and trusts this crate to
//! have computed `v` honestly. **222 crates depend on that trust.** So if `for_all` had a defect that made
//! it return `Proven` regardless of the predicate, every tier-4 proof in the tree would still pass, the
//! whole suite would report success, and nothing would be verified. That is not a hypothetical: it is the
//! exact defect class — a measurement that cannot fail — that this suite was built to catch, and the
//! engine is the one place where it would be invisible.
//!
//! Proving the engine WITH the engine cannot resolve that on its own. A rubber stamp certifies itself
//! perfectly. So the file is ordered deliberately:
//!
//! **P1 establishes falsifiability using no combinator's verdict as evidence.** It constructs a property
//! that is definitely false and pattern-matches the raw `Verdict` to confirm the engine says `Refuted`.
//! Nothing in P1 asks the engine whether the engine is right. Only once refutation is demonstrated to be
//! reachable does self-application mean anything — after that, a `Proven` verdict is informative because
//! `Refuted` is a live outcome and not an unused branch.
//!
//! Everything from P2 on may then quantify with the engine, because P1 has ruled out the stamp.
//!
//!   P1 REFUTATION IS REACHABLE — a definitely-false property yields `Refuted`, checked by hand. **The
//!      anchor. If this fails, every other proof in this workspace is worthless and none of them would
//!      say so.**
//!   P2 THE COUNTEREXAMPLE IS REAL — the returned input genuinely breaks the predicate, re-evaluated
//!      directly. A prover that returns an arbitrary value as "the counterexample" sends the reader to
//!      debug the wrong input, which is worse than reporting nothing.
//!   P3 `checked` COUNTS THE PASSES BEFORE THE FAILURE — against an independently known index. Off by
//!      one here misdirects every investigation that starts from the number.
//!   P4 VACUITY IS DETECTED — a precondition that rejects everything gives `Proven { cases: 0 }`, and
//!      `is_proven_nonvacuous` refuses it. This is the property every other proofs.rs relies on.
//!   P5 `is_proven_nonvacuous` == `is_proven && cases > 0` — over generated verdicts, against an
//!      independent expression, including the boundary at exactly one case.
//!   P6 COVERAGE IS THE WHOLE INCLUSIVE RANGE — `for_all_in(lo, hi)` checks exactly `hi - lo + 1`
//!      inputs. An inclusive/exclusive drift would silently shrink every proof in the tree by one case,
//!      and the missing case is always an endpoint, which is where the defects are.
//!   P7 PAIRS COVER THE PRODUCT — and catch a defect present at no single value, which is the only
//!      reason to enumerate pairs at all.
//!   P8 A REVERSED RANGE IS VACUOUS, NOT PROVEN — `for_all_in(10, 5, ..)` is an easy typo and must never
//!      read as a proof.
//!   P9 THE DOCUMENTED BLIND SPOT IS REAL — a predicate true by its type's own range is indistinguishable
//!      from a genuine property. Asserted as a fact rather than hoped away, so nobody later credits this
//!      engine with coverage it does not have.

use synthyrion_verify::{for_all, for_all_in, for_all_pairs, for_all_u8, for_all_where, Verdict};

/// The threshold used by the deliberately-false properties below.
///
/// Chosen inside the domain rather than at an edge so a refutation is reached partway through, which is
/// what makes P3's count meaningful — a failure on the first or last input would be consistent with
/// several different counting bugs.
const BREAKS_AT: u64 = 40;

#[test]
fn proof_p1_refutation_is_reachable_verified_without_using_a_verdict_as_evidence() {
    // THE ANCHOR, and the only test here that may not call a helper or trust a predicate about verdicts.
    //
    // `x < BREAKS_AT` is false for x = BREAKS_AT, which lies inside the range being enumerated. So a
    // correct engine MUST return Refuted. The result is inspected by pattern match on the enum, not via
    // is_proven()/is_vacuous() — because those are themselves part of what is under test, and asking a
    // suspect component to vouch for itself is how a rubber stamp passes an audit.
    let v = for_all_in(0, 100, |x| x < BREAKS_AT);
    match v {
        Verdict::Refuted { counterexample, checked } => {
            assert_eq!(counterexample, BREAKS_AT, "refuted, but on the wrong input");
            assert_eq!(checked, BREAKS_AT, "refuted at the right input, wrong count");
        }
        Verdict::Proven { cases } => panic!(
            "P1 FAILED — the engine PROVED a false property over {cases} cases. Every tier-4 proof in \
             this workspace is therefore meaningless, and none of them would have reported it."
        ),
    }

    // The same for each other entry point, so falsifiability is established for the whole surface rather
    // than for one combinator. A refutation path that works in `for_all_in` and is dead in `for_all_pairs`
    // would leave every pairwise proof in the tree unfalsifiable.
    assert!(
        matches!(for_all(0u64..=100, |&x| x < BREAKS_AT), Verdict::Refuted { .. }),
        "for_all cannot refute"
    );
    assert!(
        matches!(for_all_u8(|x| x < 200), Verdict::Refuted { .. }),
        "for_all_u8 cannot refute"
    );
    assert!(
        matches!(
            for_all_where(0u64..=100, |&x| x % 2 == 0, |&x| x < BREAKS_AT),
            Verdict::Refuted { .. }
        ),
        "for_all_where cannot refute"
    );
    assert!(
        matches!(
            for_all_pairs(&[1u64, 2, 3], &[1u64, 2, 3], |a, b| a + b < 5),
            Verdict::Refuted { .. }
        ),
        "for_all_pairs cannot refute"
    );
}

#[test]
fn proof_p2_the_reported_counterexample_genuinely_breaks_the_predicate() {
    // A counterexample is a debugging instruction: it says "start here". If the engine returned a value
    // that does not actually fail, the reader would spend their time proving a working input works, then
    // conclude the tool is unreliable — and be right, in a way that discredits the true findings too.
    //
    // Quantified over 60 different thresholds so this is a property of the mechanism, not of one case.
    let v = for_all_in(1, 60, |threshold| {
        let pred = |x: u64| x < threshold;
        match for_all_in(0, 200, pred) {
            // Re-evaluate the predicate on the returned input, independently of the verdict.
            Verdict::Refuted { counterexample, .. } => !pred(counterexample),
            // With threshold <= 60 and a domain reaching 200 a refutation is unavoidable, so a Proven
            // here is itself the failure and must not be silently accepted as "nothing to check".
            Verdict::Proven { .. } => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "P2 failed — a counterexample did not break the predicate: {v:?}");
}

#[test]
fn proof_p3_checked_is_the_number_of_inputs_that_passed_before_the_failure() {
    // The number a reader uses to locate the failure. Over a domain starting at zero with a threshold t,
    // exactly the values 0..t pass, so `checked` must equal t. Verified against arithmetic rather than
    // against another call to the engine.
    let v = for_all_in(0, 90, |t| match for_all_in(0, 100, |x| x < t) {
        Verdict::Refuted { checked, counterexample } => checked == t && counterexample == t,
        // t <= 90 always fails inside 0..=100; a Proven verdict is a defect, not an exemption.
        Verdict::Proven { .. } => false,
    });
    assert!(v.is_proven_nonvacuous(), "P3 failed — the pass count is wrong: {v:?}");
}

#[test]
fn proof_p4_a_precondition_that_rejects_everything_is_vacuous_and_refused() {
    // THE property every other proofs.rs in this workspace leans on. `for_all_where` reports Proven when
    // its precondition admitted nothing, which reads as success while zero inputs reached the predicate.
    // That is how a proof suite quietly stops proving: a precondition drifts out of step with its domain
    // and the tests stay green for years.
    //
    // The predicate here is `false` — it cannot hold for any input. So Proven is only possible if nothing
    // reached it, and the verdict must be marked vacuous rather than accepted.
    let empty = for_all_where(0u64..=100, |_| false, |_| false);
    assert_eq!(empty, Verdict::Proven { cases: 0 }, "an empty precondition must yield zero cases");
    assert!(empty.is_vacuous(), "zero cases must be reported as vacuous");
    assert!(!empty.is_proven_nonvacuous(), "a vacuous proof must not satisfy the tier-4 assertion");
    assert!(empty.is_proven(), "is_proven is deliberately true here — which is exactly why it is not the one to assert on");

    // And the boundary: ONE admitted input is not vacuous. A guard that also rejected the single-case
    // proof would push authors toward wider preconditions to satisfy the tool, weakening real proofs.
    let one = for_all_where(0u64..=100, |&x| x == 7, |&x| x == 7);
    assert_eq!(one, Verdict::Proven { cases: 1 });
    assert!(!one.is_vacuous() && one.is_proven_nonvacuous());
}

#[test]
fn proof_p5_nonvacuous_is_exactly_proven_and_nonzero_over_every_verdict_shape() {
    // Exhaustive over case counts including both boundaries, against an independently written expression.
    // If these two ever disagree, every assertion in the workspace is testing something other than what
    // its author wrote.
    let v = for_all_in(0, 300, |n| {
        let proven: Verdict<u64> = Verdict::Proven { cases: n };
        let refuted: Verdict<u64> = Verdict::Refuted { counterexample: n, checked: n };

        let independent_nonvacuous = matches!(proven, Verdict::Proven { cases } if cases > 0);
        proven.is_proven()
            && proven.is_proven_nonvacuous() == independent_nonvacuous
            && proven.is_vacuous() == (n == 0)
            && proven.cases() == n
            && proven.counterexample().is_none()
            // A refuted verdict is never proven, never vacuous, and always carries its input.
            && !refuted.is_proven()
            && !refuted.is_vacuous()
            && !refuted.is_proven_nonvacuous()
            && refuted.cases() == n
            && refuted.counterexample() == Some(&n)
    });
    assert!(v.is_proven_nonvacuous(), "P5 failed — the verdict predicates disagree: {v:?}");
}

#[test]
fn proof_p6_coverage_is_the_entire_inclusive_range_including_both_endpoints() {
    // An inclusive/exclusive slip would shrink every bounded proof in the tree by exactly one case, and
    // the case lost is always an endpoint — which is where off-by-one defects live. So the count is
    // checked against arithmetic, and separately the endpoints are checked to have actually been visited.
    let v = for_all_in(0, 120, |lo| {
        for_all_in(0, 60, |span| {
            let hi = lo + span;
            let expected = span + 1;
            let counted = for_all_in(lo, hi, |_| true).cases();
            // Endpoint presence, proven by a predicate that fails ONLY at an endpoint: if the enumerator
            // skipped it, the verdict would be Proven and this comparison catches it.
            let saw_lo = matches!(for_all_in(lo, hi, |x| x != lo), Verdict::Refuted { .. });
            let saw_hi = matches!(for_all_in(lo, hi, |x| x != hi), Verdict::Refuted { .. });
            counted == expected && saw_lo && saw_hi
        })
        .is_proven_nonvacuous()
    });
    assert!(v.is_proven_nonvacuous(), "P6 failed — range coverage is wrong: {v:?}");
}

#[test]
fn proof_p7_pairs_cover_the_product_and_catch_what_no_single_value_reveals() {
    // The only justification for enumerating pairs: a defect that appears at no individual value. Here
    // `a + b != 6` holds for every `a` alone and every `b` alone, and fails on (2,4), (3,3), (4,2).
    // A pairwise enumerator that iterated the two domains independently would report Proven.
    let a: Vec<u64> = (1..=5).collect();
    let b: Vec<u64> = (1..=5).collect();
    assert_eq!(for_all_pairs(&a, &b, |_, _| true).cases(), 25, "the product must be fully covered");

    let v = for_all_pairs(&a, &b, |x, y| x + y != 6);
    match v {
        Verdict::Refuted { counterexample: (x, y), .. } => assert_eq!(x + y, 6),
        Verdict::Proven { .. } => panic!("P7 FAILED — a pair-only defect was not found"),
    }

    // Rectangular domains too: a square-only implementation would silently miss part of the product.
    let short = [1u64, 2, 3];
    let long = [10u64, 20, 30, 40, 50, 60, 70];
    assert_eq!(for_all_pairs(&short, &long, |_, _| true).cases(), 21);
    assert_eq!(for_all_pairs(&long, &short, |_, _| true).cases(), 21);

    // An empty side yields zero cases, and that must read as vacuous rather than as a proof — the same
    // rule as P4, in the shape where it is easiest to introduce by accident (a filtered input list).
    let empty: [u64; 0] = [];
    let none = for_all_pairs(&empty, &long, |_, _| false);
    assert!(none.is_vacuous() && !none.is_proven_nonvacuous());
}

#[test]
fn proof_p8_a_reversed_range_proves_nothing_and_says_so() {
    // `for_all_in(hi, lo, ..)` with the arguments swapped is an ordinary typo, and Rust's `lo..=hi` yields
    // nothing when reversed. The danger is not the empty enumeration — it is that the empty enumeration
    // returns `Proven`. Without the vacuity flag, a transposed pair of arguments turns a real proof into a
    // silent no-op that stays green forever.
    let v = for_all_in(1, 200, |d| {
        let lo = 1000;
        let hi = lo - d; // strictly below lo, so the range is empty for every d
        let r = for_all_in(lo, hi, |_| false);
        r == Verdict::Proven { cases: 0 } && r.is_vacuous() && !r.is_proven_nonvacuous()
    });
    assert!(v.is_proven_nonvacuous(), "P8 failed — a reversed range was not caught: {v:?}");

    // The degenerate single-element range is NOT reversed and must still prove something. Treating
    // `lo == hi` as empty would quietly drop every single-value proof in the tree.
    let single = for_all_in(77, 77, |x| x == 77);
    assert_eq!(single, Verdict::Proven { cases: 1 });
}

#[test]
fn proof_p9_the_documented_blind_spot_is_real_and_stays_documented() {
    // The engine's own docs state that `is_proven_nonvacuous` catches an EMPTY DOMAIN, not a TRIVIAL
    // PREDICATE. This test exists so that claim is a verified fact rather than a caveat someone later
    // decides was excessive modesty — and so anyone reading the tier-4 standard sees the boundary of what
    // it buys.
    //
    // `x <= 255` is true for every u8 by the type's own range. It proves nothing whatsoever, and it is
    // indistinguishable, in every value this engine reports, from a genuine property over the same domain.
    //
    // WORTH RECORDING, and stronger than expected: the TOOLCHAIN catches this one. Writing it raised
    // rustc's `unused_comparisons` ("comparison is useless due to type limits") AND clippy's
    // `absurd_extreme_comparisons`, which is deny-by-default and fails the build outright. So for the
    // simplest shape of trivial predicate the compiler already provides the check this engine cannot, for
    // free, and refuses to let it through.
    //
    // It does not generalise, which is the part that matters. `x % 256 == x % 256`, or a predicate that
    // restates the implementation under test, is equally vacuous and provokes nothing at all — no warning,
    // no error, a clean `Proven` over 256 cases. The toolchain catches the tautology it can see
    // syntactically; it cannot see one that is only tautological because of what the code under test does.
    //
    // Both lints are silenced HERE, deliberately and only here, because the useless comparison IS the
    // subject of the test.
    #[allow(unused_comparisons, clippy::absurd_extreme_comparisons)]
    let trivial = for_all_u8(|x| x <= 255);
    let genuine = for_all_u8(|x| x.wrapping_add(1).wrapping_sub(1) == x);
    assert_eq!(trivial, genuine, "the trivial and the genuine property are observationally identical");
    assert!(trivial.is_proven_nonvacuous(), "and BOTH satisfy the tier-4 assertion");

    // So the guard against a trivial predicate is not mechanical and cannot be: it is comparing against an
    // independently computed reference, which is a thing an author does and a tool cannot check. Every
    // proof file in this workspace that compares to arithmetic rather than to a restatement of the code
    // under test is doing that work — and this assertion is the reason it has to be done by hand.
    //
    // Demonstrated rather than asserted: the SAME domain, with a reference value computed a different way,
    // does refute a wrong implementation.
    fn suspect_double(x: u8) -> u8 {
        // Deliberately wrong above 127, where the shift overflows the type.
        x << 1
    }
    let caught = for_all_u8(|x| {
        // Reference computed in a wider type — a different route to the same answer, which is what makes
        // the comparison informative.
        let reference = (x as u16) * 2;
        suspect_double(x) as u16 == reference
    });
    assert!(
        matches!(caught, Verdict::Refuted { .. }),
        "a wrong implementation must be refuted when compared against an independent reference"
    );
}

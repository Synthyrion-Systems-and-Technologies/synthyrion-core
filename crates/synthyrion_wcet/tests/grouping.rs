// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — `Graph` -> `analyse` -> `admits_named` -> `Report`, as the one pipeline the scheduler
//! actually depends on.
//!
//! # The gap, counted
//!
//! `tests/proofs.rs` is twelve properties, each about one function against an oracle: exactness on
//! acyclic graphs, soundness under loops, the four refusals, monotonicity in cost and in
//! iterations, admission exactness, the name/unit rules, and the label roster. Every one holds a
//! `Graph` still and varies one thing.
//!
//! Three things live only in the pipeline, and all three were unasserted:
//!
//! 1. **The answer must not depend on the order the caller wrote its declarations in.** `bounds`
//!    and `callee_costs` are `Vec`s the caller pushes to. Both were read with `.iter().find(..)`,
//!    so both took whichever declaration happened to be first — and when the first was the smaller,
//!    `analyse` returned a number BELOW its own bound. One graph, `Cycles(332)` or `Cycles(5502)`
//!    depending on the order of two lines. That is not a tie broken arbitrarily; it is the one
//!    direction this crate exists to rule out, arrived at by a rule nobody stated.
//!
//! 2. **The interprocedural composition.** The module docs describe the intended use — analyse the
//!    callees, feed their bounds in as `callee_costs`, analyse the caller — and nothing performed
//!    it. It is the loop that turns a per-function analysis into a whole-program one.
//!
//! 3. **`Report`'s counters as a partition.** `backed`, `unverified` and `blocking` are three
//!    filters over one vector, and the doc is explicit that "not blocking" and "backed" must never
//!    print the same number. Nothing had ever put all six `Admission` variants into one `Report`
//!    and counted.
//!
//! Every test below is required to be able to fail; the plant that reddens it is named in its doc.

use synthyrion_wcet::{
    admits, admits_in, admits_named, analyse, Admission, Block, Bound, Graph, Reason, Report,
};

/// The subject of the order-dependence tests: an outer loop (blocks 1, 2) with an inner cycle, so
/// the two blocks condense into ONE strongly-connected component and both carry a declared count.
fn nested_loop(bounds: &[(u32, u64)]) -> Graph {
    let mut g = Graph::new("nested");
    g.block(Block::new(0, 1).to(1));
    g.block(Block::new(1, 10).to(2).to(3));
    g.block(Block::new(2, 100).to(1));
    g.block(Block::new(3, 1));
    for (b, n) in bounds {
        g.bound(*b, *n);
    }
    g
}

// =================================================================================================
// G1 — THE FINDING. The answer is a function of the graph, not of the typing order.
// =================================================================================================

/// Every permutation of the same declarations must produce the same bound.
///
/// Reddened by: restoring `g.bounds.iter().find(..)` as the loop multiplier — which is how the
/// crate stood until this file was written, and which returns `Cycles(332)` for one ordering of
/// these exact two lines and `Cycles(5502)` for the other.
#[test]
fn the_bound_does_not_depend_on_the_order_the_loop_counts_were_declared_in() {
    let a = analyse(&nested_loop(&[(1, 3), (2, 50)]));
    let b = analyse(&nested_loop(&[(2, 50), (1, 3)]));
    assert_eq!(a, b, "the same graph analysed to two different bounds: {a:?} vs {b:?}");
    assert!(a.is_bounded(), "the fixture must actually produce a number");

    // And the number is not below either single-count reading — a multiplier chosen from among the
    // declarations, rather than combining them, is exactly what was wrong.
    let only_outer = analyse(&nested_loop(&[(1, 3)])).cycles().unwrap();
    let only_inner = analyse(&nested_loop(&[(2, 50)])).cycles().unwrap();
    let both = a.cycles().unwrap();
    assert!(
        both >= only_outer && both >= only_inner,
        "declaring MORE about the loop lowered the bound: both={both}, outer={only_outer}, inner={only_inner}"
    );
    assert!(
        only_outer != only_inner,
        "the fixture's two counts must give different single-count readings, or this proves nothing"
    );

    // Redundancy is idempotent: naming one block twice must not square its count.
    assert_eq!(
        analyse(&nested_loop(&[(1, 3), (1, 3)])),
        analyse(&nested_loop(&[(1, 3)])),
        "a repeated declaration of one block changed the answer"
    );
    // ...and the larger of two counts for one block wins, in either order.
    assert_eq!(
        analyse(&nested_loop(&[(1, 3), (1, 9)])),
        analyse(&nested_loop(&[(1, 9), (1, 3)]))
    );
    assert_eq!(
        analyse(&nested_loop(&[(1, 3), (1, 9)])),
        analyse(&nested_loop(&[(1, 9)]))
    );
}

/// The same property for callee costs, which had the same `.find(..)` and the same failure.
///
/// Reddened by: restoring `callee_costs.iter().find(..)` in `Graph::cost_of` — `Cycles(6)` one way,
/// `Cycles(501)` the other.
#[test]
fn the_bound_does_not_depend_on_the_order_the_callee_costs_were_declared_in() {
    let build = |costs: &[(&str, u64)]| {
        let mut g = Graph::new("caller");
        g.block(Block::new(0, 1).calling("c").to(1));
        g.block(Block::new(1, 2).calling("d"));
        for (n, c) in costs {
            g.callee(n, *c);
        }
        g
    };

    let ascending = analyse(&build(&[("c", 5), ("c", 500), ("d", 7)]));
    let descending = analyse(&build(&[("c", 500), ("c", 5), ("d", 7)]));
    assert_eq!(ascending, descending, "{ascending:?} vs {descending:?}");
    assert_eq!(ascending, Bound::Cycles(1 + 500 + 2 + 7));

    // A callee that is never declared still refuses — the fix must not have turned a missing
    // declaration into a zero.
    let undeclared = analyse(&build(&[("c", 5)]));
    assert_eq!(
        undeclared,
        Bound::Unbounded(Reason::UncostedCall { from: 1, callee: String::from("d") }),
        "an undeclared callee must refuse, not cost nothing"
    );
}

// =================================================================================================
// G2 — the interprocedural composition the module docs describe and nothing performed.
// =================================================================================================

/// Analyse the callee, feed its bound in as the caller's `callee_costs`, analyse the caller. The
/// caller's bound must include the callee's, and a caller that loops over a call must multiply it.
///
/// Reddened by: `analyse` skipping `b.calls` for live blocks (the caller's bound stops covering the
/// callee's work), or the loop multiplier not applying to the call cost.
#[test]
fn a_callee_analysed_first_and_fed_in_is_counted_in_the_caller() {
    // The callee: a bounded loop of its own.
    let mut callee = Graph::new("inner");
    callee.block(Block::new(0, 2).to(1));
    callee.block(Block::new(1, 3).to(1).to(2));
    callee.block(Block::new(2, 1));
    callee.bound(1, 10);
    let callee_bound = analyse(&callee).cycles().expect("the callee must be bounded");
    assert_eq!(callee_bound, 2 + 3 * 10 + 1);

    // The caller: one straight-line call.
    let mut once = Graph::new("outer");
    once.block(Block::new(0, 1).calling("inner"));
    once.callee("inner", callee_bound);
    let once_bound = analyse(&once).cycles().expect("bounded");
    assert_eq!(once_bound, 1 + callee_bound);
    assert!(once_bound > callee_bound, "the caller must cost more than the callee alone");

    // The caller calling it inside a bounded loop: the callee's cost is paid per iteration.
    let mut looped = Graph::new("outer_loop");
    looped.block(Block::new(0, 1).to(1));
    looped.block(Block::new(1, 0).calling("inner").to(1).to(2));
    looped.block(Block::new(2, 0));
    looped.callee("inner", callee_bound);
    looped.bound(1, 4);
    let looped_bound = analyse(&looped).cycles().expect("bounded");
    assert_eq!(looped_bound, 1 + callee_bound * 4);
    assert!(
        looped_bound > once_bound,
        "calling the same function four times must not cost the same as once"
    );

    // And the refusal composes too: if the callee is UNBOUNDED there is no number to feed in, so
    // the caller must refuse rather than inherit a plausible one.
    let mut unbounded_callee = Graph::new("inner");
    unbounded_callee.block(Block::new(0, 1).to(1));
    unbounded_callee.block(Block::new(1, 1).to(1));
    assert!(!analyse(&unbounded_callee).is_bounded());
    let mut caller = Graph::new("outer");
    caller.block(Block::new(0, 1).calling("inner"));
    assert_eq!(
        analyse(&caller),
        Bound::Unbounded(Reason::UncostedCall { from: 0, callee: String::from("inner") }),
        "a caller of an unbounded callee has nothing to declare and must refuse"
    );
}

// =================================================================================================
// G3 — Report's counters over all six Admission variants at once.
// =================================================================================================

/// One `Report` holding every `Admission` variant, with all three counters asserted against the
/// same population. `backed` and "not blocking" must be different numbers, which is only visible
/// when `Unverified` and `Sound` are both present.
///
/// Reddened by: `backed()` counting anything other than `Sound`, `blocking()` including
/// `Unverified`, `Admission::blocking` dropping a variant, or `Report::add` not counting.
#[test]
fn a_report_separates_evidence_from_its_absence_and_from_refutation() {
    let mut straight = Graph::new("straight");
    straight.block(Block::new(0, 4).to(1));
    straight.block(Block::new(1, 6));
    let bounded = analyse(&straight);
    assert_eq!(bounded, Bound::Cycles(10));

    let mut spinning = Graph::new("spinning");
    spinning.block(Block::new(0, 1).to(1));
    spinning.block(Block::new(1, 1).to(1));
    let unbounded = analyse(&spinning);
    assert!(!unbounded.is_bounded());

    let analyses = vec![
        (String::from("straight"), bounded.clone()),
        (String::from("spinning"), unbounded.clone()),
        (String::from("a::twin"), Bound::Cycles(1)),
        (String::from("b::twin"), Bound::Cycles(2)),
    ];

    let mut r = Report::default();
    assert!(r.is_vacuous(), "an empty report establishes nothing");
    r.add("straight", &bounded);
    r.add("spinning", &unbounded);
    assert!(!r.is_vacuous());
    assert_eq!(r.analysed, 2);
    assert_eq!(r.bounded, 1);
    assert_eq!(r.unbounded.len(), 1);
    assert_eq!(r.unbounded[0].0, "spinning");

    // One of each of the six.
    let cases: [(&str, Admission); 6] = [
        ("sound", admits_named(20, "mir", "straight", &analyses, "mir")),
        ("under", admits_named(3, "mir", "straight", &analyses, "mir")),
        ("unverified", admits_named(20, "mir", "spinning", &analyses, "mir")),
        ("unresolved", admits_named(20, "mir", "no_such_fn", &analyses, "mir")),
        ("ambiguous", admits_named(20, "mir", "twin", &analyses, "mir")),
        ("units", admits_named(20, "microseconds", "straight", &analyses, "mir")),
    ];
    let expected: [&str; 6] = [
        "sound",
        "UNDER-DECLARED",
        "unverified",
        "UNRESOLVED",
        "AMBIGUOUS",
        "UNIT MISMATCH",
    ];
    for ((name, a), want) in cases.iter().zip(expected.iter()) {
        assert_eq!(a.label(), *want, "case {name} produced the wrong variant: {a:?}");
    }
    // All six labels distinct, so the assertions above are six different facts.
    for i in 0..expected.len() {
        for j in (i + 1)..expected.len() {
            assert_ne!(expected[i], expected[j]);
        }
    }

    for (name, a) in cases.iter() {
        r.admission(name, a.clone());
    }
    assert_eq!(r.admissions.len(), 6);
    assert_eq!(r.backed(), 1, "exactly one admission is real evidence");
    assert_eq!(r.unverified(), 1, "exactly one is an honest absence of evidence");
    assert_eq!(r.blocking(), 4, "under-declared, unresolved, ambiguous and unit-mismatch all block");
    assert_ne!(
        r.backed(),
        r.admissions.len() - r.blocking(),
        "backed and 'not blocking' must not be the same number — that is the whole point of \
         counting them separately"
    );
    // The three counters partition the six: 1 backed + 1 unverified + 4 blocking.
    assert_eq!(r.backed() + r.unverified() + r.blocking(), r.admissions.len());
}

/// The comparison itself, walked through the pipeline rather than called directly: a declared value
/// exactly equal to the bound is `Sound`, one below it is `UnderDeclared`, and the boundary is
/// where a `>` written for a `>=` shows up.
///
/// Reddened by: `admits`'s `declared >= *b` becoming `>`, or `admits_in` comparing units with
/// `eq_ignore_ascii_case` (a unit is a label, and "MS" is not "ms" is not "microseconds").
#[test]
fn the_admission_boundary_is_exactly_at_the_bound_and_units_are_never_folded() {
    let mut g = Graph::new("f");
    g.block(Block::new(0, 100));
    let b = analyse(&g);
    assert_eq!(b, Bound::Cycles(100));

    assert_eq!(admits(101, &b), Admission::Sound { declared: 101, bound: 100 });
    assert_eq!(admits(100, &b), Admission::Sound { declared: 100, bound: 100 });
    assert_eq!(admits(99, &b), Admission::UnderDeclared { declared: 99, bound: 100 });
    assert_eq!(admits(0, &b), Admission::UnderDeclared { declared: 0, bound: 100 });
    assert!(!admits(100, &b).blocking());
    assert!(admits(99, &b).blocking());

    for (d, bu) in [("ms", "MS"), ("ms", "ms "), ("cycles", "cycle"), ("mir", "microseconds")] {
        let a = admits_in(u64::MAX, d, &b, bu);
        assert_eq!(a.label(), "UNIT MISMATCH", "units {d:?} and {bu:?} were folded together");
        assert!(a.blocking(), "a meaningless comparison must block");
    }
    assert_eq!(
        admits_in(100, "mir", &b, "mir"),
        Admission::Sound { declared: 100, bound: 100 },
        "identical unit labels must compare normally"
    );

    // An unbounded analysis is never Sound and never blocking, whatever the declared value.
    let mut spin = Graph::new("spin");
    spin.block(Block::new(0, 1).to(0));
    let u = analyse(&spin);
    assert!(!u.is_bounded());
    for declared in [0u64, 1, u64::MAX] {
        let a = admits(declared, &u);
        assert_eq!(a.label(), "unverified");
        assert!(!a.blocking(), "an honest gap must not block the build");
        assert!(!matches!(a, Admission::Sound { .. }));
    }
}

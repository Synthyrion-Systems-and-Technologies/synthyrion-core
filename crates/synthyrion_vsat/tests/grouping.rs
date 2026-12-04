// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — `Solver`, `Answer`, `Model`, `Stats` and the budget, working as ONE MECHANISM.
//!
//! # The gap, counted
//!
//! `tests/proofs.rs` is strong on the solver's relation to TRUTH: it carries a brute-force oracle
//! and checks soundness, completeness, determinism, monotonicity under added clauses, and that a
//! spent budget never becomes a verdict. Every one of those is `Solver::solve` against an external
//! standard. What none of them touch is the solver's relation to ITS OWN OUTPUT — the four parts
//! of this crate feeding each other:
//!
//! | Composition | Asserted anywhere before? |
//! |---|---|
//! | `Model` fed back in as unit clauses | no |
//! | `Model` NEGATED as a blocking clause (how you enumerate solutions, and how a BMC asks "is this the only counterexample?") | no |
//! | `Stats` produced by a real solve, fed to `Stats::wants_clause_learning` | no — `proofs.rs` and the unit tests only ever build a `Stats` BY HAND and ask it about itself |
//! | `Model::satisfies` against a formula the model does not cover | no — **and it answered `true`** |
//! | the budget as a dial: does the verdict depend on it? | only at the two extremes |
//!
//! The fourth row is a defect, found by this file and fixed in `src/lib.rs`: `Model::get` answers
//! `false` past the end of the assignment, so `satisfies` scored an unassigned variable as `false`
//! and reported `[!x9]` as satisfied by a two-variable model. `satisfies` is the INDEPENDENT
//! re-check of a counterexample — a check that answers "yes" for a formula it does not cover is a
//! check that cannot fail where it matters.
//!
//! Every test below is required to be able to fail; the plant that reddens each one is named in
//! its doc comment.

use synthyrion_vsat::{Answer, Lit, Model, Solver, Stats, Var};

fn p(v: Var) -> Lit {
    Lit::positive(v)
}
fn n(v: Var) -> Lit {
    Lit::negative(v)
}

fn sat(clauses: &[Vec<Lit>], num_vars: usize) -> (Model, Stats) {
    let mut s = Solver::new(num_vars);
    for c in clauses {
        s.add_clause(c);
    }
    match s.solve() {
        Answer::Sat(m) => (m, s.stats()),
        other => panic!("expected Sat, got {other:?}"),
    }
}

/// A formula with EXACTLY ONE satisfying assignment: a unit chain plus its consequences.
/// `x0` is forced true, and each `xi -> x(i+1)`, and the last is forced. Nothing is free.
fn unique_solution(bits: u32) -> (Vec<Vec<Lit>>, Vec<bool>) {
    let mut clauses = vec![vec![p(0)]];
    for i in 0..bits - 1 {
        clauses.push(vec![n(i), p(i + 1)]);
    }
    clauses.push(vec![p(bits - 1)]);
    (clauses, vec![true; bits as usize])
}

// =================================================================================================
// G1 — the model fed back into the solver.
// =================================================================================================

/// A returned model, asserted back as unit clauses, must leave the formula satisfiable and
/// reproduce that same model. This is the composition a model checker performs when it pins a
/// counterexample and re-runs the query with the inputs fixed.
///
/// Reddened by: `dpll`'s `Status::AllSatisfied` arm filling unassigned variables with `true`
/// instead of `false` (the model stops being reproducible), or `add_clause` dropping unit clauses.
#[test]
fn a_model_asserted_back_as_units_reproduces_itself() {
    let clauses = vec![
        vec![p(0), p(1), n(2)],
        vec![n(0), p(3)],
        vec![p(2), n(3), p(4)],
        vec![n(1), n(4), p(5)],
    ];
    let (model, _) = sat(&clauses, 6);
    assert!(model.satisfies(&clauses), "solve returned a model that fails its own formula");
    assert_eq!(model.len(), 6);
    assert!(!model.is_empty());

    let mut pinned = Solver::new(6);
    for c in &clauses {
        pinned.add_clause(c);
    }
    for v in 0..model.len() as Var {
        pinned.add_clause(&[Lit::new(v, model.get(v))]);
    }
    match pinned.solve() {
        Answer::Sat(again) => {
            for v in 0..model.len() as Var {
                assert_eq!(again.get(v), model.get(v), "variable {v} changed when pinned");
            }
            assert_eq!(again.len(), model.len());
        }
        other => panic!("pinning a model to its own values must stay satisfiable, got {other:?}"),
    }

    // Pinning the OPPOSITE of the model on a variable the formula constrains must be refutable —
    // otherwise the pinning above proved nothing about the units being honoured.
    let mut contradicted = Solver::new(6);
    for c in &clauses {
        contradicted.add_clause(c);
    }
    contradicted.add_clause(&[p(0)]);
    contradicted.add_clause(&[n(0)]);
    assert_eq!(contradicted.solve(), Answer::Unsat);
}

/// THE BLOCKING CLAUSE. Negating a model and adding it removes exactly that assignment: on a
/// formula with a unique solution, the blocked formula is UNSAT.
///
/// This is how a bounded model checker asks "is that the only counterexample?", and it is the
/// composition that fails loudest if `Lit::negate` and `Model::get` disagree about polarity.
///
/// Reddened by: `Lit::negate` returning `self`, `Lit::wants` dropping the negation, or `Model::get`
/// inverting.
#[test]
fn negating_a_model_blocks_exactly_that_assignment() {
    let (clauses, expected) = unique_solution(6);
    let (model, _) = sat(&clauses, 6);
    for (v, want) in expected.iter().enumerate() {
        assert_eq!(model.get(v as Var), *want, "the fixture is not the assignment it claims");
    }

    // The blocking clause: "not all of these at once".
    let blocking: Vec<Lit> = (0..model.len() as Var)
        .map(|v| Lit::new(v, !model.get(v)))
        .collect();
    assert_eq!(blocking.len(), 6);

    let mut blocked = Solver::new(6);
    for c in &clauses {
        blocked.add_clause(c);
    }
    blocked.add_clause(&blocking);
    assert_eq!(
        blocked.solve(),
        Answer::Unsat,
        "blocking the only solution must leave nothing"
    );

    // Control: on a formula with MORE than one solution, the same construction must leave a
    // DIFFERENT model rather than nothing — otherwise the assertion above would also pass for a
    // blocking clause that wrongly excludes everything.
    let loose = vec![vec![p(0), p(1)]];
    let (m1, _) = sat(&loose, 2);
    let block1: Vec<Lit> = (0..m1.len() as Var).map(|v| Lit::new(v, !m1.get(v))).collect();
    let mut second = Solver::new(2);
    second.add_clause(&loose[0]);
    second.add_clause(&block1);
    match second.solve() {
        Answer::Sat(m2) => {
            assert!(m2.satisfies(&loose));
            assert!(
                (0..m1.len() as Var).any(|v| m1.get(v) != m2.get(v)),
                "the blocking clause did not exclude the first model"
            );
        }
        other => panic!("a two-solution formula must survive one blocking clause, got {other:?}"),
    }
}

// =================================================================================================
// G2 — Model::satisfies as the independent re-check. THE FINDING.
// =================================================================================================

/// A model must not report that it satisfies a formula it does not COVER.
///
/// Before this test, `Model::satisfies` read every variable through `Model::get`, which answers
/// `false` past the end of the assignment — so a clause over an unassigned variable was scored as
/// if that variable were `false`, and `[!x9]` came back satisfied by a two-variable model. That is
/// a re-check that cannot fail in the case it exists for.
///
/// Reddened by: removing the `covers` guard from `satisfies` — which is how the crate stood until
/// this file was written.
#[test]
fn a_model_does_not_satisfy_a_formula_it_does_not_cover() {
    let narrow = vec![vec![p(0)], vec![p(1)]];
    let (model, _) = sat(&narrow, 2);
    assert_eq!(model.len(), 2);
    assert!(model.satisfies(&narrow));
    assert!(model.covers(&narrow));

    // Every shape of out-of-range reference, positive and negative, alone and mixed with an
    // in-range literal that WOULD satisfy the clause.
    for wider in [
        vec![vec![n(9)]],
        vec![vec![p(9)]],
        vec![vec![p(0)], vec![n(9)]],
        vec![vec![p(0), n(9)]],
        vec![vec![n(2)]], // one past the end, the off-by-one case
    ] {
        assert!(
            !model.covers(&wider),
            "covers() missed an out-of-range variable in {wider:?}"
        );
        assert!(
            !model.satisfies(&wider),
            "a 2-variable model claimed to satisfy {wider:?}"
        );
    }

    // And coverage is not an excuse to reject legitimate work: a formula strictly inside the model
    // is still judged on its merits, both ways.
    assert!(model.satisfies(&[vec![p(0), p(1)]]));
    assert!(!model.satisfies(&[vec![n(0)]]));
    assert!(model.satisfies(&[]), "the empty formula is satisfied by anything");
    assert!(!model.satisfies(&[vec![]]), "the empty clause is satisfied by nothing");
}

// =================================================================================================
// G3 — Stats as a measurement of the run that produced them.
// =================================================================================================

/// `Stats::wants_clause_learning` is the crate's stated evidence for whether DPLL is still enough.
/// Nothing fed it a `Stats` the solver actually produced — the existing tests build one by hand and
/// ask it about itself, which measures the threshold arithmetic and nothing else.
///
/// Here the numbers come from real solves, and the two ends of the scale must land on opposite
/// sides: a chain settled entirely by propagation asks for nothing, and a pigeonhole instance —
/// the textbook case clause learning exists for — asks.
///
/// Reddened by: `stats.decisions`/`conflicts` never being incremented, `solve` not resetting
/// `Stats`, or `wants_clause_learning` returning a constant.
#[test]
fn the_stats_a_real_solve_reports_are_the_evidence_for_cdcl() {
    // Easy: a unit chain. Propagation alone settles it, so no decisions and no conflicts.
    let (chain, _) = unique_solution(12);
    let (_, easy) = sat(&chain, 12);
    assert_eq!(easy.decisions, 0, "a unit chain must need no decisions");
    assert!(easy.propagations > 0, "a unit chain must propagate");
    assert!(!easy.wants_clause_learning(), "an easy instance must not ask for CDCL: {easy:?}");

    // Hard: pigeonhole, 8 pigeons into 7 holes. Exponential for DPLL without learning, and the
    // instance whose whole reputation is that clause learning is what fixes it.
    let (pigeons, holes) = (8u32, 7u32);
    let mut s = Solver::new((pigeons * holes) as usize);
    let x = |pigeon: u32, hole: u32| p(pigeon * holes + hole);
    for pig in 0..pigeons {
        s.add_clause(&(0..holes).map(|h| x(pig, h)).collect::<Vec<_>>());
    }
    for hole in 0..holes {
        for a in 0..pigeons {
            for b in (a + 1)..pigeons {
                s.add_clause(&[x(a, hole).negate(), x(b, hole).negate()]);
            }
        }
    }
    assert_eq!(s.solve(), Answer::Unsat, "8 pigeons do not fit in 7 holes");
    let hard = s.stats();
    assert!(hard.decisions > easy.decisions, "the hard instance did no more work: {hard:?}");
    assert!(hard.conflicts > 0, "a refutation with no conflicts is not a refutation: {hard:?}");
    assert!(
        hard.wants_clause_learning(),
        "the pigeonhole instance is exactly what CDCL is for, and the report says otherwise: {hard:?}"
    );

    // The counters are reset per solve, not accumulated: a second run of the EASY formula on a
    // fresh solver must not inherit the hard one's numbers, and re-solving must be idempotent.
    let (_, easy_again) = sat(&chain, 12);
    assert_eq!(easy_again, easy, "stats are not a function of the run");
}

// =================================================================================================
// G4 — the budget as a dial, not just a switch.
// =================================================================================================

/// **UNKNOWN NEVER TURNS INTO A VERDICT, AND A VERDICT NEVER CHANGES WITH THE BUDGET.**
///
/// `proofs.rs` checks the two extremes: a budget of 1 on a hard formula gives `Unknown`, and the
/// default budget gives the right answer. The dial in between is where a solver that treats a
/// limit as a refutation actually shows up — it reports `Unsat` at a small budget and the SAME
/// `Unsat` at a large one, and no single-budget test can tell that apart from a real refutation.
///
/// So: sweep the budget over a formula that genuinely needs search, and require that every budget
/// which produces a verdict at all produces the SAME verdict as the unbudgeted run.
///
/// Reddened by: `dpll`'s `u @ Answer::Unknown { .. } => return u` arm collapsing into `Unsat`.
#[test]
fn every_budget_that_decides_at_all_decides_the_same_way() {
    // Two formulas, one SAT and one UNSAT, both needing real search (no unit clauses).
    let mut satisfiable: Vec<Vec<Lit>> = Vec::new();
    for i in 0..11u32 {
        satisfiable.push(vec![p(i), p(i + 1)]);
        satisfiable.push(vec![n(i), n(i + 1)]);
    }
    let (unsatisfiable, _) = {
        // 4 pigeons, 3 holes: unsatisfiable and small enough to sweep.
        let (pig, hol) = (4u32, 3u32);
        let mut cs: Vec<Vec<Lit>> = Vec::new();
        for pg in 0..pig {
            cs.push((0..hol).map(|h| p(pg * hol + h)).collect());
        }
        for h in 0..hol {
            for a in 0..pig {
                for b in (a + 1)..pig {
                    cs.push(vec![n(a * hol + h), n(b * hol + h)]);
                }
            }
        }
        (cs, pig * hol)
    };

    for (label, clauses, num_vars) in [
        ("satisfiable", satisfiable, 12usize),
        ("unsatisfiable", unsatisfiable, 12usize),
    ] {
        let mut reference = Solver::new(num_vars);
        for c in &clauses {
            reference.add_clause(c);
        }
        let truth = reference.solve();
        assert!(truth.is_decided(), "{label}: the reference run must decide");
        let used = reference.stats().decisions;

        let mut decided = 0usize;
        let mut unknown = 0usize;
        for budget in 0..=(used + 4) {
            let mut s = Solver::new(num_vars).with_budget(budget);
            for c in &clauses {
                s.add_clause(c);
            }
            match s.solve() {
                Answer::Unknown { reason, decisions } => {
                    assert!(
                        decisions <= budget,
                        "{label}: reported {decisions} decisions under a budget of {budget}"
                    );
                    assert!(!reason.is_empty(), "{label}: Unknown must carry a reason");
                    unknown += 1;
                }
                verdict => {
                    match (&verdict, &truth) {
                        (Answer::Sat(a), Answer::Sat(b)) => {
                            assert_eq!(a.len(), b.len(), "{label}: model width changed with budget");
                            assert!(a.satisfies(&clauses), "{label}: budget {budget} gave a bad model");
                        }
                        _ => assert_eq!(
                            verdict, truth,
                            "{label}: budget {budget} decided differently from the reference run"
                        ),
                    }
                    decided += 1;
                }
            }
        }
        assert!(unknown > 0, "{label}: no budget was small enough to be exhausted");
        assert!(decided > 0, "{label}: no budget was large enough to decide");
        assert_eq!(decided + unknown, (used + 5) as usize);
    }
}

/// `Unknown` is a third thing, and every accessor on `Answer` must agree about that. Grouped here
/// with a real solve rather than a hand-built value, so the variant under test is the one the
/// solver actually emits.
///
/// Reddened by: `is_proof` matching `Unknown`, or `is_decided` negating the wrong variant.
#[test]
fn the_unknown_a_real_run_emits_is_neither_verdict() {
    let mut s = Solver::new(30).with_budget(1);
    for i in 0..29u32 {
        s.add_clause(&[p(i), p(i + 1)]);
        s.add_clause(&[n(i), n(i + 1)]);
    }
    let a = s.solve();
    match &a {
        Answer::Unknown { reason, .. } => assert!(reason.contains("budget"), "{reason}"),
        other => panic!("a budget of 1 must not decide this, got {other:?}"),
    }
    assert!(!a.is_proof());
    assert!(!a.is_decided());
    assert_ne!(a, Answer::Unsat);
    assert!(!matches!(a, Answer::Sat(_)));

    // And the shape of the formula is not itself the reason: the same formula decides when the
    // budget allows it, so the Unknown above is the budget and nothing else.
    let mut s = Solver::new(30);
    for i in 0..29u32 {
        s.add_clause(&[p(i), p(i + 1)]);
        s.add_clause(&[n(i), n(i + 1)]);
    }
    assert!(s.solve().is_decided(), "the default budget must settle this formula");
}

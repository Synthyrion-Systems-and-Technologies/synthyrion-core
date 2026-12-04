// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — exhaustive PROOF of the SAT solver against an independent truth-table oracle.
//!
//! # Why this crate needs the strongest proofs in the tree
//!
//! `synthyrion_vsat` is where a claim becomes a decision. Everything above it in the model checker —
//! `synthyrion_vmir`, `synthyrion_vcompile`, `synthyrion_prover` — is translation; this is the part that answers. So a wrong
//! `Unsat` here does not produce a wrong report, it produces a **false proof**: the prover would certify a
//! program as verified because the solver mistakenly said no assignment violates it, and every layer above
//! would faithfully pass that on. Nothing downstream can catch it, because nothing downstream re-decides.
//!
//! # The oracle, and why it is a different algorithm
//!
//! Every property here is checked against [`brute_force`], which enumerates the full truth table. That is
//! not a second DPLL implementation and not a restatement of the solver's logic — it is exponential,
//! obviously correct, and shares no code path with the thing under test. Comparing a solver to a
//! reimplementation of itself proves that the code is self-consistent, which is not the question.
//!
//! Small variable counts are the price of the oracle: with `n <= 8` a truth table is 256 rows, so the
//! comparison is exhaustive over both the assignment space AND a large generated formula space. A bug that
//! only appears at industrial scale is out of reach here and that is stated rather than glossed — but
//! soundness bugs are overwhelmingly small-formula bugs, because they live in propagation and backtracking
//! rather than in scale.
//!
//!   P1 SAT IS SOUND — every returned model satisfies the formula, re-checked directly. A wrong model
//!      sends a reader to debug a program over a counterexample that never happens.
//!   P2 **UNSAT IS SOUND** — when the solver says `Unsat`, the full truth table confirms no assignment
//!      satisfies the formula. **The property this entire tier rests on.** A false `Unsat` is a false
//!      proof, and it is invisible from above.
//!   P3 UNSAT IS COMPLETE — whenever the oracle finds a satisfying assignment, the solver never answers
//!      `Unsat`. Soundness alone is satisfied by a solver that always says `Unknown`.
//!   P4 `Unknown` IS NEVER A PROOF — the variant exists precisely so exhaustion cannot masquerade as
//!      refutation, and that is asserted rather than trusted.
//!   P5 THE DEGENERATE CASES ARE THE RIGHT WAY ROUND — an empty formula is satisfiable; a formula
//!      containing the empty clause is unsatisfiable. Classically inverted, and inverting them makes
//!      "prove nothing" and "prove anything" swap places.
//!   P6 LITERAL ENCODING IS FAITHFUL — over every variable and both polarities, the bit packing
//!      round-trips and negation is an involution. A packing slip silently inverts a literal, which
//!      changes what the formula means with no visible error.
//!   P7 ADDING A CLAUSE NEVER HELPS — if a formula is unsatisfiable, it stays unsatisfiable under any
//!      added clause. A semantic invariant that catches a broad class of propagation errors.
//!   P8 PURE-LITERAL ELIMINATION IS SATISFIABILITY-PRESERVING — asserting a pure literal as a unit clause
//!      never changes the answer. The optimisation is only valid if this holds.
//!   P9 THE SOLVER IS DETERMINISTIC — the same formula yields the same answer every time, so a local run
//!      and a CI run cannot disagree about whether something is proven.

use synthyrion_vsat::{Answer, Lit, Solver, Var};
use synthyrion_verify::{Verdict, for_all_deciding, for_all_in, for_all_in_deciding};

/// Truth-table oracle: returns a satisfying assignment if one exists.
///
/// Exponential and deliberately naive. Its correctness is visible by inspection — for every possible
/// assignment, is every clause satisfied by at least one of its literals — which is what qualifies it to
/// judge the solver. Shares no logic with DPLL: no propagation, no backtracking, no pure literals.
fn brute_force(num_vars: usize, clauses: &[Vec<Lit>]) -> Option<Vec<bool>> {
    assert!(num_vars <= 16, "the oracle is exponential; keep the domain small");
    for mask in 0u64..(1u64 << num_vars) {
        let vals: Vec<bool> = (0..num_vars).map(|i| (mask >> i) & 1 == 1).collect();
        let ok = clauses
            .iter()
            .all(|c| c.iter().any(|l| vals[l.var() as usize] == l.wants()));
        if ok {
            return Some(vals);
        }
    }
    None
}

/// Deterministically derive a CNF formula from a seed.
///
/// A splitmix-style mix rather than a linear congruential step, because a low-quality generator correlates
/// consecutive seeds and the formula space explored collapses to a handful of shapes — which would make an
/// exhaustive sweep over seeds look thorough while testing very little.
///
/// Deliberately produces the empty clause sometimes: a clause with zero literals is unsatisfiable, and it
/// is exactly the input a naive `all(any(..))` treats as trivially satisfied.
fn formula(seed: u64, num_vars: usize) -> Vec<Vec<Lit>> {
    let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0xDEAD_BEEF);
    let mut next = || {
        x ^= x >> 30;
        x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
        x ^= x >> 31;
        x
    };
    let n_clauses = (next() % 7) as usize; // 0..=6, so an empty FORMULA also occurs
    let mut clauses = Vec::with_capacity(n_clauses);
    for _ in 0..n_clauses {
        let n_lits = (next() % 4) as usize; // 0..=3, so the empty CLAUSE also occurs
        let mut c = Vec::with_capacity(n_lits);
        for _ in 0..n_lits {
            let v = (next() % num_vars as u64) as Var;
            let pos = next() % 2 == 0;
            c.push(Lit::new(v, pos));
        }
        clauses.push(c);
    }
    clauses
}

fn solve(num_vars: usize, clauses: &[Vec<Lit>]) -> Answer {
    let mut s = Solver::new(num_vars);
    for c in clauses {
        s.add_clause(c);
    }
    s.solve()
}

/// Seeds swept by the properties below. 4,000 formulas over 4 variables is a wide sample of the shapes a
/// 4-variable CNF can take, and each is checked against all 16 assignments.
const SEEDS: u64 = 4_000;
const VARS: usize = 4;

#[test]
fn proof_p1_every_returned_model_actually_satisfies_the_formula() {
    // A solver that returns a wrong model is worse than one that fails outright: the model checker reports
    // a counterexample, someone spends the afternoon on the program, and the program was fine.
    //
    // Re-checked here directly against the clauses rather than through `Model::satisfies`, so a bug shared
    // between `solve`'s internal verification and that method cannot hide.
    let v = for_all_in(0, SEEDS, |seed| {
        let cs = formula(seed, VARS);
        match solve(VARS, &cs) {
            Answer::Sat(m) => cs
                .iter()
                .all(|c| c.iter().any(|l| m.get(l.var()) == l.wants())),
            _ => true,
        }
    });
    assert!(v.is_proven_nonvacuous(), "P1 failed — a returned model does not satisfy the formula: {v:?}");
}

#[test]
fn proof_p2_unsat_is_sound_against_the_full_truth_table() {
    // **THE property.** If this fails, every proof the model checker has ever produced is void, and none of
    // them would have said so — an `Unsat` is reported upward as a proof and nothing above re-decides.
    //
    // The oracle is exhaustive over assignments, so a disagreement is decisive rather than suggestive: if
    // brute force finds a satisfying assignment and the solver said `Unsat`, the solver is wrong, full stop.
    let v = for_all_in(0, SEEDS, |seed| {
        let cs = formula(seed, VARS);
        match solve(VARS, &cs) {
            Answer::Unsat => brute_force(VARS, &cs).is_none(),
            _ => true,
        }
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P2 FAILED — the solver reported UNSAT for a SATISFIABLE formula. Every proof produced by \
         synthyrion_prover is void: {v:?}"
    );

    // Non-vacuity of the interesting branch specifically. P2 would pass trivially if the solver never
    // answered `Unsat` at all, so the count of actual refutations is asserted — a proof whose interesting
    // case never occurred is the vacuity trap wearing a different hat.
    let refutations = (0..=SEEDS)
        .filter(|&s| matches!(solve(VARS, &formula(s, VARS)), Answer::Unsat))
        .count();
    assert!(refutations > 100, "only {refutations} of {SEEDS} formulas were UNSAT — P2 barely exercised");
}

#[test]
fn proof_p3_the_solver_is_complete_on_satisfiable_formulas() {
    // Soundness alone is satisfied by a solver that answers `Unknown` to everything. This is the other
    // half: whenever a satisfying assignment exists, the solver must find one — and with 4 variables and
    // the default budget there is no legitimate reason to give up.
    let v = for_all_in(0, SEEDS, |seed| {
        let cs = formula(seed, VARS);
        match (brute_force(VARS, &cs), solve(VARS, &cs)) {
            (Some(_), Answer::Sat(_)) => true,
            // A satisfiable formula answered UNSAT is the P2 failure; answered UNKNOWN it is a
            // completeness failure. Neither is acceptable at this size.
            (Some(_), _) => false,
            // The oracle found nothing, so UNSAT is the only correct decided answer.
            (None, Answer::Sat(_)) => false,
            (None, _) => true,
        }
    });
    assert!(v.is_proven_nonvacuous(), "P3 failed — solver and oracle disagree: {v:?}");
}

#[test]
fn proof_p4_unknown_is_never_treated_as_a_proof() {
    // The variant exists so that exhaustion cannot masquerade as refutation. Asserted rather than trusted,
    // because collapsing `Unknown` into `Unsat` is a one-line change that would make the whole tier report
    // programs as proven when the solver ran out of budget.
    let u = Answer::Unknown { reason: "test", decisions: 7 };
    assert!(!u.is_proof(), "Unknown must never be a proof");
    assert!(!u.is_decided(), "Unknown must not count as decided");
    assert_ne!(u, Answer::Unsat, "Unknown and Unsat must not compare equal");
    assert!(Answer::Unsat.is_proof() && Answer::Unsat.is_decided());

    // A budget of zero forces the limit path on any formula that needs a decision, and the answer must be
    // `Unknown` — never `Unsat`. This is the exact shape of the dangerous bug.
    let v = for_all_in(1, 400, |seed| {
        let cs = formula(seed, VARS);
        let mut s = Solver::new(VARS);
        for c in &cs {
            s.add_clause(c);
        }
        let limited = s.with_budget(0).solve();
        // Whatever it returns, it must not claim a proof it did not establish. `Sat` is acceptable — a
        // verified model is a verified model however little search it took. `Unsat` from a zero budget is
        // only acceptable if the formula really is unsatisfiable.
        match limited {
            Answer::Unsat => brute_force(VARS, &cs).is_none(),
            Answer::Sat(m) => cs.iter().all(|c| c.iter().any(|l| m.get(l.var()) == l.wants())),
            Answer::Unknown { .. } => true,
        }
    });
    assert!(v.is_proven_nonvacuous(), "P4 failed — a budget limit produced an unearned verdict: {v:?}");
}

#[test]
fn proof_p5_the_degenerate_cases_are_the_right_way_round() {
    // Classically inverted, and the inversion is severe: an empty formula constrains nothing and is
    // trivially SATISFIABLE, while a formula containing a clause with no literals demands that something
    // impossible be true and is UNSATISFIABLE. Getting them backwards swaps "proves nothing" with "proves
    // anything".
    //
    // The empty clause is also the case a naive `clauses.all(|c| c.any(..))` gets wrong, because `any` over
    // an empty iterator is false — which is correct here, and worth pinning so a later refactor to
    // `all`-of-`is_empty`-guarded logic cannot silently flip it.
    assert!(matches!(solve(3, &[]), Answer::Sat(_)), "the empty formula must be satisfiable");
    assert_eq!(solve(3, &[vec![]]), Answer::Unsat, "the empty clause must be unsatisfiable");
    assert_eq!(
        solve(3, &[vec![Lit::positive(0)], vec![]]),
        Answer::Unsat,
        "an empty clause anywhere makes the formula unsatisfiable"
    );

    // And the oracle agrees, which is what makes the assertions above more than a restatement of intent.
    assert!(brute_force(3, &[]).is_some());
    assert!(brute_force(3, &[vec![]]).is_none());

    // A direct contradiction, and its negation-free counterpart.
    assert_eq!(
        solve(1, &[vec![Lit::positive(0)], vec![Lit::negative(0)]]),
        Answer::Unsat,
        "x AND NOT x must be unsatisfiable"
    );
    assert!(
        matches!(solve(1, &[vec![Lit::positive(0), Lit::negative(0)]]), Answer::Sat(_)),
        "x OR NOT x must be satisfiable"
    );
}

#[test]
fn proof_p6_literal_encoding_round_trips_for_every_variable_and_polarity() {
    // `Lit` packs a variable and a sign into one `u32`. A packing slip does not error — it silently
    // produces a different literal, which changes what the formula means, and the solver then answers a
    // question nobody asked. Exhaustive over a wide variable range and both polarities.
    let v = for_all_in(0, 100_000, |raw| {
        let var = raw as Var;
        let p = Lit::positive(var);
        let n = Lit::negative(var);

        p.var() == var
            && n.var() == var
            && !p.is_negated()
            && n.is_negated()
            // `wants` is the value the literal needs the variable to take, which is the sign read the
            // other way round. Getting this backwards inverts every clause.
            && p.wants()
            && !n.wants()
            // Negation is an involution, and it changes the literal without changing the variable.
            && p.negate() == n
            && n.negate() == p
            && p.negate().negate() == p
            && p.negate().var() == var
            && p != n
            // `new` must agree with the two constructors it generalises.
            && Lit::new(var, true) == p
            && Lit::new(var, false) == n
    });
    assert!(v.is_proven_nonvacuous(), "P6 failed — literal encoding is not faithful: {v:?}");
}

#[test]
fn proof_p7_adding_a_clause_never_makes_an_unsatisfiable_formula_satisfiable() {
    // Monotonicity, and a semantic invariant rather than an implementation detail: constraints only ever
    // remove assignments. It catches a broad class of propagation and backtracking errors, because a
    // solver that loses track of a clause under a particular decision order will violate it.
    let v = for_all_in_deciding(0, 1_500, |seed| {
        let cs = formula(seed, VARS);
        if !matches!(solve(VARS, &cs), Answer::Unsat) {
            return None; // only the unsatisfiable case says anything
        }
        // Add each possible single-literal clause in turn. Still unsatisfiable, every time.
        Some((0..VARS as Var).all(|var| {
            [true, false].iter().all(|&pos| {
                let mut ext = cs.clone();
                ext.push(vec![Lit::new(var, pos)]);
                matches!(solve(VARS, &ext), Answer::Unsat)
            })
        }))
    });
    assert!(v.is_proven_nonvacuous(), "P7 failed — adding a constraint made a formula satisfiable: {v:?}");
}

#[test]
fn proof_p8_pure_literal_elimination_preserves_satisfiability() {
    // The optimisation's validity condition. A variable occurring with only one polarity can be assigned
    // its satisfying value with no loss of generality — so asserting that value as a unit clause must not
    // change the answer. If it can, the optimisation is unsound and every result that used it is suspect.
    let v = for_all_in_deciding(0, 1_500, |seed| {
        let cs = formula(seed, VARS);
        let before = solve(VARS, &cs);
        // Declared: a formula with no pure variable at all has nothing for this property to say, and
        // "no pure variable" is exactly what the inner skip below means one variable at a time. A
        // generator that stopped producing pure variables would leave this proof green and empty.
        let any_pure = (0..VARS as Var).any(|var| {
            let p = cs.iter().flatten().any(|l| l.var() == var && !l.is_negated());
            let n = cs.iter().flatten().any(|l| l.var() == var && l.is_negated());
            p != n
        });
        if !any_pure {
            return None;
        }
        // The per-variable skip goes through the engine as well. An impure variable has nothing for
        // this property to say — but as a bare `true` it was counted the same as a pure variable
        // whose elimination was actually tested, so a formula with one pure variable out of `VARS`
        // reported the same `VARS` cases as one where every variable was pure.
        let inner = for_all_deciding(0..VARS as Var, |&var| {
            let pos_occurs = cs.iter().flatten().any(|l| l.var() == var && !l.is_negated());
            let neg_occurs = cs.iter().flatten().any(|l| l.var() == var && l.is_negated());
            // Only genuinely pure variables — one polarity present, the other absent.
            if pos_occurs == neg_occurs {
                return None;
            }
            let mut ext = cs.clone();
            ext.push(vec![Lit::new(var, pos_occurs)]);
            // Satisfiability must be unchanged. The MODEL may differ, which is fine and expected.
            Some(matches!(
                (&before, solve(VARS, &ext)),
                (Answer::Sat(_), Answer::Sat(_))
                    | (Answer::Unsat, Answer::Unsat)
                    | (Answer::Unknown { .. }, _)
            ))
        });
        // `any_pure` was just established, so at least one variable must have been decided here.
        Some(inner.is_proven_nonvacuous())
    });
    assert!(v.is_proven_nonvacuous(), "P8 failed — pure-literal elimination changed satisfiability: {v:?}");
}

#[test]
fn proof_p9_the_solver_is_deterministic() {
    // A solver that answered differently on different runs would make "proven" depend on when you asked,
    // and a CI failure that does not reproduce locally is a failure nobody fixes. Determinism also matters
    // for the counterexample specifically: a model checker's counterexample has to replay.
    let v = for_all_in(0, 1_500, |seed| {
        let cs = formula(seed, VARS);
        let a = solve(VARS, &cs);
        let b = solve(VARS, &cs);
        // Both the verdict and the exact model must match — an unstable assignment over free variables
        // would still be a replay hazard even though both models satisfy the formula.
        a == b
    });
    assert!(v.is_proven_nonvacuous(), "P9 failed — the solver is not deterministic: {v:?}");

    // And a fresh Solver reaches the same conclusion as a reused one, so state does not leak between
    // solves. `solve` resets its statistics; this checks the answer, which matters more.
    let w = for_all_in(0, 300, |seed| {
        let cs = formula(seed, VARS);
        let mut s = Solver::new(VARS);
        for c in &cs {
            s.add_clause(c);
        }
        let first = s.solve();
        let second = s.solve();
        first == second
    });
    assert!(matches!(w, Verdict::Proven { .. }), "P9 failed — a reused solver changed its answer: {w:?}");
}

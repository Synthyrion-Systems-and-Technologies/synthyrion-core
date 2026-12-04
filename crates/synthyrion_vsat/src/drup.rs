// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **An independent checker for UNSAT answers** (VALPARITY-N, 2026-10-17; the first-party answer to seL4's small trusted proof kernel).
//!
//! # Why this exists
//!
//! `Answer::Unsat` is how every "PROVEN" verdict in the model checker ends: the bit-blasted negation of a property has no model. Until now that
//! answer was only as trustworthy as the solver (`lib.rs` DPLL plus `cdcl.rs`, a few thousand lines). Isabelle/HOL's answer to the same worry
//! is the LCF kernel: every theorem is built by a few hundred lines that check each step, so a bug in the (large) proof search cannot produce
//! a false theorem. This module is that kernel for SAT: the solver emits a *refutation* (the clauses it learned, in order) and this checker,
//! which **shares no code with the solver**, verifies it. The trusted base shrinks from "the solver" to "this file".
//!
//! # What is checked: reverse unit propagation (RUP)
//!
//! A lemma `C` is accepted when, assuming every literal of `C` false and propagating unit clauses over the input clauses plus the lemmas
//! already accepted, some clause becomes all-false (a conflict). That is sound: it shows `clauses AND lemmas AND NOT C` is unsatisfiable, so `C`
//! follows. A refutation is accepted when every lemma is accepted in order AND, after the last, propagation over the whole database from the
//! empty assignment ends in a conflict (the empty clause is itself RUP). A first-UIP learned clause is always RUP, which is why a CDCL solver
//! with no clause deletion can emit its learned clauses verbatim.
//!
//! # Deliberately simple
//!
//! Propagation here rescans the whole database to a fixed point: no watched literals, no occurrence lists, no heuristics. It is slower than
//! the solver by design; every line of it can be read against the definition above. A work cap turns "too slow" into [`ProofError::OutOfWork`],
//! which is a rejection (an unchecked proof is not a proof), never a pass.
//!
//! # Not covered
//!
//! The checker proves the *formula handed to it* is unsatisfiable. That the formula faithfully encodes the program property is the job of the
//! encoding crates (`synthyrion_vcompile`), which keep their own reference tests.

use alloc::vec::Vec;

use crate::Lit;

/// Why a refutation was rejected. Every variant is a REJECTION: none of them is "probably fine".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofError {
    /// Lemma `index` (0-based, in proof order) is not implied by unit propagation over the input plus the lemmas before it.
    LemmaNotImplied { index: usize },
    /// Every lemma checked, but propagation over input plus lemmas does not reach a conflict: it is not a refutation.
    NoConflict,
    /// An input clause (`lemma == None`) or lemma (`Some(index)`) names a variable at or beyond `num_vars`.
    VariableOutOfRange { lemma: Option<usize> },
    /// The checker's work cap was reached before it could decide. Rejected: an unchecked proof is not accepted.
    OutOfWork,
}

/// What a successful check did, so a caller can tell a trivial proof from a substantial one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofStats {
    /// Lemmas accepted.
    pub lemmas: usize,
    /// Literal visits made while propagating (the unit of the work cap).
    pub work: u64,
}

/// Truth of a literal under a per-variable assignment (`0` unassigned, `1` true, `-1` false).
fn truth(val: &[i8], l: Lit) -> i8 {
    let x = val[l.var() as usize];
    if l.wants() {
        x
    } else {
        -x
    }
}

/// Make `l` true. Returns `true` when that contradicts the current assignment (a conflict).
fn make_true(val: &mut [i8], l: Lit) -> bool {
    let want = if l.wants() { 1 } else { -1 };
    let slot = &mut val[l.var() as usize];
    if *slot == -want {
        return true;
    }
    *slot = want;
    false
}

/// Does assuming every literal of `assume` TRUE, then propagating units over `db` to a fixed point, reach a conflict?
fn propagates_to_conflict(db: &[Vec<Lit>], num_vars: usize, assume: &[Lit], work: &mut u64, max_work: u64) -> Result<bool, ProofError> {
    let mut val = alloc::vec![0i8; num_vars];
    for &l in assume {
        if make_true(&mut val, l) {
            return Ok(true);
        }
    }
    loop {
        let mut changed = false;
        for clause in db {
            *work += clause.len() as u64 + 1;
            if *work > max_work {
                return Err(ProofError::OutOfWork);
            }
            let mut satisfied = false;
            let mut open_lits: Vec<Lit> = Vec::new();
            for &l in clause {
                match truth(&val, l) {
                    1 => {
                        satisfied = true;
                        break;
                    }
                    // The same literal twice in one clause is ONE open literal: (x or x or y) with y false is unit on x.
                    0 if !open_lits.contains(&l) => open_lits.push(l),
                    _ => {}
                }
            }
            if satisfied {
                continue;
            }
            match open_lits.as_slice() {
                [] => return Ok(true),
                [unit] => {
                    // `unit` is open, so it cannot contradict anything.
                    let _ = make_true(&mut val, *unit);
                    changed = true;
                }
                _ => {}
            }
        }
        if !changed {
            return Ok(false);
        }
    }
}

/// The negation of every literal of a lemma: what RUP assumes.
fn negation(lemma: &[Lit]) -> Vec<Lit> {
    lemma.iter().map(|l| l.negate()).collect()
}

/// Check that `proof` (a sequence of lemmas) refutes `clauses` over `num_vars` variables, within `max_work` literal visits.
pub fn check_refutation_within(num_vars: usize, clauses: &[Vec<Lit>], proof: &[Vec<Lit>], max_work: u64) -> Result<ProofStats, ProofError> {
    if clauses.iter().flatten().any(|l| l.var() as usize >= num_vars) {
        return Err(ProofError::VariableOutOfRange { lemma: None });
    }
    for (i, lemma) in proof.iter().enumerate() {
        if lemma.iter().any(|l| l.var() as usize >= num_vars) {
            return Err(ProofError::VariableOutOfRange { lemma: Some(i) });
        }
    }
    let mut db: Vec<Vec<Lit>> = clauses.to_vec();
    let mut work = 0u64;
    for (i, lemma) in proof.iter().enumerate() {
        if !propagates_to_conflict(&db, num_vars, &negation(lemma), &mut work, max_work)? {
            return Err(ProofError::LemmaNotImplied { index: i });
        }
        db.push(lemma.clone());
    }
    if !propagates_to_conflict(&db, num_vars, &[], &mut work, max_work)? {
        return Err(ProofError::NoConflict);
    }
    Ok(ProofStats { lemmas: proof.len(), work })
}

/// [`check_refutation_within`] with a cap generous enough for the formulas the model checker produces and finite enough to return.
pub fn check_refutation(num_vars: usize, clauses: &[Vec<Lit>], proof: &[Vec<Lit>]) -> Result<ProofStats, ProofError> {
    check_refutation_within(num_vars, clauses, proof, 2_000_000_000)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Answer, Solver, Var};

    fn p(v: Var) -> Lit {
        Lit::positive(v)
    }
    fn n(v: Var) -> Lit {
        Lit::negative(v)
    }

    /// The four clauses over (x0, x1) that exclude every assignment.
    fn square() -> Vec<Vec<Lit>> {
        vec![vec![p(0), p(1)], vec![n(0), p(1)], vec![p(0), n(1)], vec![n(0), n(1)]]
    }

    /// Pigeonhole: `pigeons` pigeons into `holes` holes. Unsatisfiable when pigeons > holes, and with no unit-propagation refutation.
    fn pigeonhole(pigeons: u32, holes: u32) -> Solver {
        let var = |pi: u32, h: u32| pi * holes + h;
        let mut s = Solver::new((pigeons * holes) as usize);
        for pi in 0..pigeons {
            let c: Vec<Lit> = (0..holes).map(|h| p(var(pi, h))).collect();
            s.add_clause(&c);
        }
        for h in 0..holes {
            for a in 0..pigeons {
                for b in a + 1..pigeons {
                    s.add_clause(&[n(var(a, h)), n(var(b, h))]);
                }
            }
        }
        s
    }

    fn certified(s: &mut Solver) -> (Answer, Vec<Vec<Lit>>) {
        let c = s.solve_certified();
        (c.answer, c.proof)
    }

    #[test]
    fn a_hand_written_refutation_is_accepted() {
        // (x1) follows from the first and second clauses by RUP; then propagation alone refutes.
        let proof = vec![vec![p(1)]];
        let st = check_refutation(2, &square(), &proof).expect("a correct refutation");
        assert_eq!(st.lemmas, 1);
    }

    #[test]
    fn the_solvers_own_refutations_check_on_pigeonhole() {
        for (pigeons, holes) in [(2, 1), (3, 2), (4, 3), (5, 4)] {
            let mut s = pigeonhole(pigeons, holes);
            let (ans, proof) = certified(&mut s);
            assert!(matches!(ans, Answer::Unsat), "PHP({pigeons},{holes}) is unsatisfiable");
            check_refutation(s.num_vars(), s.clauses(), &proof).unwrap_or_else(|e| panic!("PHP({pigeons},{holes}): {e:?}"));
        }
    }

    /// The control that makes the pigeonhole test mean something: with the lemmas removed, PHP(5,4) is NOT refuted by propagation alone.
    #[test]
    fn pigeonhole_needs_its_lemmas() {
        let mut s = pigeonhole(5, 4);
        let (_, proof) = certified(&mut s);
        assert!(!proof.is_empty(), "the proof of PHP(5,4) must contain learned clauses, or this test proves nothing");
        assert_eq!(check_refutation(s.num_vars(), s.clauses(), &[]), Err(ProofError::NoConflict));
    }

    #[test]
    fn every_unsat_answer_on_random_formulas_checks_and_some_are_unsat() {
        let mut unsat = 0;
        for seed in 1..=300u64 {
            let mut r = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
            let mut draw = || {
                r ^= r >> 12;
                r ^= r << 25;
                r ^= r >> 27;
                r.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33
            };
            let mut s = Solver::new(14);
            for _ in 0..70 {
                let c: Vec<Lit> = (0..3).map(|_| Lit::new((draw() % 14) as Var, draw() & 1 == 0)).collect();
                s.add_clause(&c);
            }
            let (ans, proof) = certified(&mut s);
            if matches!(ans, Answer::Unsat) {
                unsat += 1;
                check_refutation(s.num_vars(), s.clauses(), &proof).unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
            }
        }
        assert!(unsat >= 30, "the corpus must contain real refutations (got {unsat}); otherwise this test checks nothing");
    }

    // ---- the hostile fixtures: each is a proof the checker MUST refuse -----------------------------------------------------------------

    #[test]
    fn a_lemma_that_cuts_off_a_model_is_refused() {
        // (x0 or x1) is satisfiable; the "lemma" (not x0) is not implied.
        let clauses = vec![vec![p(0), p(1)]];
        assert_eq!(check_refutation(2, &clauses, &[vec![n(0)]]), Err(ProofError::LemmaNotImplied { index: 0 }));
    }

    #[test]
    fn the_empty_clause_is_refused_on_a_satisfiable_formula() {
        let clauses = vec![vec![p(0), p(1)]];
        assert_eq!(check_refutation(2, &clauses, &[vec![]]), Err(ProofError::LemmaNotImplied { index: 0 }));
    }

    #[test]
    fn no_proof_at_all_does_not_refute_a_satisfiable_formula() {
        let clauses = vec![vec![p(0), p(1)], vec![n(0), p(1)]];
        assert_eq!(check_refutation(2, &clauses, &[]), Err(ProofError::NoConflict));
    }

    #[test]
    fn lemmas_in_the_wrong_order_are_refused() {
        // The empty clause first: nothing makes it RUP yet. Correct order is [(x1), ()].
        assert_eq!(check_refutation(2, &square(), &[vec![], vec![p(1)]]), Err(ProofError::LemmaNotImplied { index: 0 }));
        assert!(check_refutation(2, &square(), &[vec![p(1)], vec![]]).is_ok(), "control: the right order passes");
    }

    #[test]
    fn a_tampered_solver_proof_is_refused() {
        // Take a genuine proof of PHP(4,3), then corrupt EACH lemma in turn by deleting its first literal (a stronger, false clause).
        // At least one corruption must be caught; a checker that accepted all of them would accept anything.
        let mut s = pigeonhole(4, 3);
        let (_, proof) = certified(&mut s);
        assert!(check_refutation(s.num_vars(), s.clauses(), &proof).is_ok(), "control: the untouched proof checks");
        let mut caught = 0;
        for i in 0..proof.len() {
            if proof[i].len() < 2 {
                continue;
            }
            let mut bad = proof.clone();
            bad[i].remove(0);
            if check_refutation(s.num_vars(), s.clauses(), &bad).is_err() {
                caught += 1;
            }
        }
        assert!(caught > 0, "deleting a literal from a learned clause must be caught for at least one lemma (of {})", proof.len());
    }

    #[test]
    fn a_variable_outside_the_declared_range_is_refused() {
        assert_eq!(check_refutation(2, &square(), &[vec![p(5)]]), Err(ProofError::VariableOutOfRange { lemma: Some(0) }));
        assert_eq!(check_refutation(1, &square(), &[]), Err(ProofError::VariableOutOfRange { lemma: None }));
    }

    #[test]
    fn running_out_of_work_is_a_rejection_not_a_pass() {
        assert_eq!(check_refutation_within(2, &square(), &[vec![p(1)]], 3), Err(ProofError::OutOfWork));
    }

    /// The bug the random corpus found in this checker's first draft: a clause repeating a literal was never recognised as unit.
    #[test]
    fn a_clause_repeating_a_literal_is_still_unit() {
        // (x0 or x0 or x1) with x1 false forces x0; (not x0) then conflicts, so lemma (x1) IS accepted. The formula itself is satisfiable
        // (x0 false, x1 true), so the verdict is NoConflict -- and not LemmaNotImplied, which is what the first draft answered.
        let clauses = vec![vec![p(0), p(0), p(1)], vec![n(0)]];
        assert_eq!(check_refutation(2, &clauses, &[vec![p(1)]]), Err(ProofError::NoConflict));
        // not just adjacent repeats
        let clauses = vec![vec![p(0), p(1), p(0)], vec![n(0)]];
        assert_eq!(check_refutation(2, &clauses, &[vec![p(1)]]), Err(ProofError::NoConflict));
    }

    #[test]
    fn a_tautological_lemma_is_accepted_and_harmless() {
        // (x0 or not x0) is implied by anything; it must not let a satisfiable formula through.
        let clauses = vec![vec![p(0), p(1)]];
        assert_eq!(check_refutation(2, &clauses, &[vec![p(0), n(0)]]), Err(ProofError::NoConflict));
    }

    // ---- the solver-level entry points ---------------------------------------------------------------------------------------------

    #[test]
    fn solve_checked_gives_unsat_only_when_the_proof_checks() {
        let mut s = pigeonhole(5, 4);
        assert_eq!(s.solve_checked(), Answer::Unsat);
        let mut sat = Solver::new(2);
        sat.add_clause(&[p(0), p(1)]);
        assert!(matches!(sat.solve_checked(), Answer::Sat(_)), "a satisfiable formula keeps its (verified) model");
    }

    #[test]
    fn a_budget_stop_stays_unknown_under_the_certified_entry_point() {
        let mut s = pigeonhole(7, 6).with_work_budget(50);
        assert!(matches!(s.solve_checked(), Answer::Unknown { .. }));
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! LRAT checker tests. Every REJECTION test sits beside the acceptance it was derived from, so a checker that
//! accepts everything cannot pass the file: the forgeries are made from a certificate that DOES check.

use super::*;
use crate::lrat_emit::{from_rup, to_text};
use crate::{Answer, Solver, Var};

fn p(v: Var) -> Lit {
    Lit::positive(v)
}
fn n(v: Var) -> Lit {
    Lit::negative(v)
}

/// The four clauses over (x0, x1) that exclude every assignment. Ids 1..=4.
fn square() -> Vec<Vec<Lit>> {
    vec![vec![p(0), p(1)], vec![n(0), p(1)], vec![p(0), n(1)], vec![n(0), n(1)]]
}

/// A correct LRAT for `square`: 5 = (x1) from clauses 1,2 ; 6 = () from 5, 3, 4.
const SQUARE_LRAT: &str = "5 2 0 1 2 0\n6 0 5 3 4 0\n";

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

/// A real solver run on `pigeons` into `holes`, as (clauses, lrat steps).
fn solver_certificate(pigeons: u32, holes: u32) -> (usize, Vec<Vec<Lit>>, Vec<Step>) {
    let mut s = pigeonhole(pigeons, holes);
    let clauses = s.clauses().to_vec();
    let nv = s.num_vars();
    let c = s.solve_certified();
    assert!(matches!(c.answer, Answer::Unsat), "pigeonhole is unsatisfiable");
    let steps = from_rup(nv, &clauses, &c.proof).expect("the solver's proof is RUP, so hints exist");
    (nv, clauses, steps)
}

#[test]
fn a_hand_written_certificate_is_accepted_and_counted() {
    let st = check_lrat(2, &square(), SQUARE_LRAT).expect("accepted");
    assert_eq!((st.additions, st.deletions), (2, 0));
    assert_eq!(st.hint_visits, 5);
}

#[test]
fn certificates_from_real_solver_runs_are_accepted_through_the_text_format() {
    for (pi, ho) in [(3, 2), (4, 3), (5, 4)] {
        let (nv, cl, steps) = solver_certificate(pi, ho);
        let text = to_text(&steps);
        let st = check_lrat(nv, &cl, &text).unwrap_or_else(|e| panic!("{pi}->{ho}: {e:?}"));
        assert!(st.additions >= 1 && st.hint_visits >= 1, "{st:?}");
        // the parse -> render -> parse round trip is the identity (no hint is lost in transit)
        assert_eq!(parse_lrat(&text).expect("parses"), steps);
    }
}

// ---- FORGERIES: each is the accepted certificate above with one thing wrong -----------------------------------------

#[test]
fn a_forged_lemma_on_a_satisfiable_formula_is_refused() {
    // (x0 or x1) alone is satisfiable. Claim (x0) with the "hint" that clause 1 is unit: it is not.
    let cl = vec![vec![p(0), p(1)]];
    let e = check_lrat(2, &cl, "2 1 0 1 0\n").expect_err("forged");
    assert!(matches!(e, LratError::HintNotUnit { .. } | LratError::NoConflict { .. }), "{e:?}");
}

#[test]
fn the_empty_clause_claimed_on_a_satisfiable_formula_is_refused_with_any_hints() {
    let cl = vec![vec![p(0)], vec![p(0), p(1)]];
    for proof in ["3 0 0\n", "3 0 1 0\n", "3 0 1 2 0\n", "3 0 2 1 0\n"] {
        assert!(check_lrat(2, &cl, proof).is_err(), "accepted a forged refutation: {proof:?}");
    }
}

#[test]
fn dropping_the_last_hint_leaves_no_conflict() {
    let e = check_lrat(2, &square(), "5 2 0 1 2 0\n6 0 5 3 0\n").expect_err("one hint short");
    assert_eq!(e, LratError::NoConflict { step: 1 });
}

#[test]
fn an_extra_hint_after_the_conflict_is_refused() {
    let e = check_lrat(2, &square(), "5 2 0 1 2 0\n6 0 5 3 4 1 0\n").expect_err("hint after conflict");
    assert_eq!(e, LratError::HintsAfterConflict { step: 1 });
}

#[test]
fn a_hint_that_is_already_satisfied_is_refused_not_skipped() {
    // Hint clause 1 = (x0 or x1) while assuming (x1) false -> assume x1 false; clause 1 is unit on x0, fine.
    // But hint clause 2 first: (not x0 or x1) with x1 false is unit on not x0; then clause 1 is falsified. A
    // satisfied hint: for lemma (x1), hint clause 4 = (not x0 or not x1): x1 false makes it satisfied.
    let e = check_lrat(2, &square(), "5 2 0 4 1 2 0\n").expect_err("satisfied hint");
    assert_eq!(e, LratError::HintNotUnit { step: 0, id: 4 });
}

#[test]
fn a_hint_with_two_open_literals_is_refused() {
    // Lemma (x0 or x1 or x2) over a formula whose clause 1 is (x0 or x1 or x2): assuming all three false makes
    // clause 1 falsified (fine). Instead lemma (x0): assume x0 false; clause 1 (x0 or x1 or x2) has two open.
    let cl = vec![vec![p(0), p(1), p(2)]];
    let e = check_lrat(3, &cl, "2 1 0 1 0\n").expect_err("two open literals");
    assert_eq!(e, LratError::HintNotUnit { step: 0, id: 1 });
}

#[test]
fn hints_in_the_wrong_order_are_refused_when_the_replay_depends_on_the_order() {
    // 6 needs 5 to be unit-derived first: hinting 3 before 5 leaves clause 3 = (x0 or not x1) with two... x0, x1 are
    // both open at the empty assumption, so it is not unit.
    let e = check_lrat(2, &square(), "5 2 0 1 2 0\n6 0 3 5 4 0\n").expect_err("wrong order");
    assert!(matches!(e, LratError::HintNotUnit { step: 1, id: 3 }), "{e:?}");
}

#[test]
fn a_hint_naming_a_clause_that_does_not_exist_yet_or_was_deleted_is_refused() {
    let e = check_lrat(2, &square(), "5 2 0 1 2 0\n6 0 7 3 4 0\n").expect_err("future id");
    assert_eq!(e, LratError::UnknownHint { step: 1, id: 7 });
    let e = check_lrat(2, &square(), "5 2 0 1 2 0\n5 d 5 0\n6 0 5 3 4 0\n").expect_err("deleted id");
    assert_eq!(e, LratError::UnknownHint { step: 2, id: 5 });
}

#[test]
fn a_reused_or_decreasing_id_is_refused() {
    let e = check_lrat(2, &square(), "4 2 0 1 2 0\n").expect_err("id 4 is an input clause");
    assert_eq!(e, LratError::IdNotIncreasing { step: 0 });
    let e = check_lrat(2, &square(), "5 2 0 1 2 0\n5 0 5 3 4 0\n").expect_err("id 5 reused");
    assert_eq!(e, LratError::IdNotIncreasing { step: 1 });
}

#[test]
fn a_rat_hint_is_refused_not_accepted_as_rup() {
    let e = check_lrat(2, &square(), "5 2 0 1 -2 0\n").expect_err("negative hint");
    assert_eq!(e, LratError::RatNotSupported { step: 0 });
}

#[test]
fn deleting_a_clause_that_is_not_there_is_refused() {
    let e = check_lrat(2, &square(), "5 d 9 0\n").expect_err("unknown delete");
    assert_eq!(e, LratError::DeleteUnknown { step: 0, id: 9 });
    // deleting an input clause the proof then needs breaks the replay
    let e = check_lrat(2, &square(), "5 d 1 0\n5 2 0 1 2 0\n").expect_err("hint to a deleted input clause");
    assert!(matches!(e, LratError::UnknownHint { id: 1, .. } | LratError::IdNotIncreasing { .. }), "{e:?}");
}

#[test]
fn a_proof_that_never_derives_the_empty_clause_is_not_a_refutation() {
    let e = check_lrat(2, &square(), "5 2 0 1 2 0\n").expect_err("no empty clause");
    assert_eq!(e, LratError::NoRefutation);
    let e = check_lrat(2, &square(), "").expect_err("empty proof of a formula that needs lemmas");
    assert_eq!(e, LratError::NoRefutation);
}

#[test]
fn a_variable_outside_the_declared_range_is_refused() {
    assert_eq!(check_lrat(1, &square(), SQUARE_LRAT).expect_err("input"), LratError::VariableOutOfRange { step: None });
    let e = check_lrat(2, &square(), "5 3 0 1 2 0\n").expect_err("lemma var 2 with num_vars 2");
    assert_eq!(e, LratError::VariableOutOfRange { step: Some(0) });
}

#[test]
fn malformed_text_is_a_parse_error_with_its_line() {
    assert_eq!(parse_lrat("5 2 0 1 2\n"), Err(LratError::Parse { line: 1 }));
    assert_eq!(parse_lrat("5 2 0 1 2 0\n6 x 0 0\n"), Err(LratError::Parse { line: 2 }));
    assert_eq!(parse_lrat("5 d 1 2\n"), Err(LratError::Parse { line: 1 }));
    assert_eq!(parse_lrat("5 2 0 1 2 0 7\n"), Err(LratError::Parse { line: 1 }));
    // comments and blanks are not steps
    assert_eq!(parse_lrat("c hello\n\n5 2 0 1 2 0\n").expect("parses").len(), 1);
}

#[test]
fn an_empty_input_clause_is_a_refutation_by_itself() {
    assert!(check_lrat(1, &[vec![]], "").is_ok());
}

#[test]
fn a_tautological_lemma_is_accepted_and_harmless() {
    // (x0 or not x0) is true under every assignment; adding it changes nothing and needs no hints.
    let e = check_lrat(2, &square(), "5 1 -1 0 0\n").expect_err("a tautology is not a refutation");
    assert_eq!(e, LratError::NoRefutation, "accepted as a step, but it derives nothing");
    assert!(check_lrat(2, &square(), "5 1 -1 0 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n").is_ok());
}

#[test]
fn zero_hints_never_prove_a_non_tautological_lemma() {
    // For EVERY step of a real certificate: erase its hints and the checker must refuse (the empty assumption
    // from a non-tautological lemma reaches no conflict without a hinted clause).
    let (nv, cl, steps) = solver_certificate(4, 3);
    assert!(check_lrat_steps(nv, &cl, &steps).is_ok());
    for i in 0..steps.len() {
        let mut forged = steps.clone();
        if let Step::Add { hints, .. } = &mut forged[i] {
            if hints.is_empty() {
                continue;
            }
            hints.clear();
        }
        assert!(check_lrat_steps(nv, &cl, &forged).is_err(), "erasing the hints of step {i} was accepted");
    }
}

#[test]
fn flipping_one_literal_of_any_lemma_is_refused_somewhere() {
    // A solver lemma with one literal negated is, in general, not implied. Not EVERY flip is detectable (a flipped
    // lemma can still be RUP), so the claim is: the unmutated proof passes and at least half the mutants fail.
    let (nv, cl, steps) = solver_certificate(5, 4);
    assert!(check_lrat_steps(nv, &cl, &steps).is_ok());
    let (mut tried, mut refused) = (0usize, 0usize);
    for i in 0..steps.len() {
        let Step::Add { lits, .. } = &steps[i] else { continue };
        if lits.is_empty() {
            continue;
        }
        let mut forged = steps.clone();
        if let Step::Add { lits, .. } = &mut forged[i] {
            lits[0] = lits[0].negate();
        }
        tried += 1;
        if check_lrat_steps(nv, &cl, &forged).is_err() {
            refused += 1;
        }
    }
    assert!(tried >= 4, "too few lemmas to say anything: {tried}");
    assert!(refused * 2 >= tried, "only {refused} of {tried} forged lemmas were refused");
}

#[test]
fn the_dimacs_reader_feeds_the_checker_end_to_end() {
    let cnf = "c the square\np cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n";
    let (nv, cl) = parse_dimacs(cnf).expect("parses");
    assert_eq!((nv, cl.len()), (2, 4));
    assert!(check_lrat(nv, &cl, SQUARE_LRAT).is_ok());
    // a CNF whose last clause is not closed is refused
    assert!(parse_dimacs("p cnf 2 1\n1 2\n").is_err());
}

#[test]
fn a_literal_repeated_in_a_hint_clause_is_still_unit() {
    // (x0 or x0): under x0 false it is unit on x0? No: it is FALSIFIED (one distinct literal, assigned false). The
    // distinct-literal count is what makes (x0 or x0 or x1) with x1 false a unit clause on x0.
    let cl = vec![vec![p(0), p(0), p(1)], vec![n(0)], vec![n(1)]];
    // lemma () : hints: clause 3 (not x1) unit -> x1 true?? the empty assumption leaves everything open, so 2 is unit on not x0,
    // then 1 = (x0 x0 x1) is unit on x1, then 3 = (not x1) is falsified.
    assert!(check_lrat(2, &cl, "4 0 2 1 3 0\n").is_ok());
}

// ---- THE CLAIM ENTRY POINT: `solve_lrat_checked` -----------------------------------------------------------------

#[test]
fn a_claim_is_unsat_only_with_a_certificate_the_checker_accepts() {
    let mut s = pigeonhole(4, 3);
    assert_eq!(s.solve_lrat_checked(), Answer::Unsat, "an honest solver's certificate must check");
    // SAT stays SAT, and an Unknown stays Unknown: the certificate gate only ever narrows `Unsat`.
    let mut sat = Solver::new(2);
    sat.add_clause(&[p(0), p(1)]);
    assert!(matches!(sat.solve_lrat_checked(), Answer::Sat(_)));
}

#[test]
fn a_lying_solver_cannot_present_a_bad_hint_as_a_proof() {
    // Each tamper is the certificate of an honest run with ONE thing wrong; the claim must NOT come back Unsat.
    let drop_last_hint = |steps: &mut Vec<Step>| {
        if let Some(Step::Add { hints, .. }) = steps.last_mut() {
            hints.pop();
        }
    };
    let bogus_hint = |steps: &mut Vec<Step>| {
        if let Some(Step::Add { hints, .. }) = steps.first_mut() {
            hints.insert(0, 1);
            hints.insert(0, 1);
        }
    };
    let no_empty_clause = |steps: &mut Vec<Step>| {
        steps.pop();
    };
    for (name, f) in [
        ("drop the last hint", &drop_last_hint as &dyn Fn(&mut Vec<Step>)),
        ("a repeated hint", &bogus_hint),
        ("no empty clause", &no_empty_clause),
    ] {
        let mut s = pigeonhole(4, 3);
        let a = s.solve_lrat_checked_via(f);
        assert!(
            matches!(a, Answer::Unknown { reason, .. } if reason.contains("LRAT")),
            "{name}: a rejected certificate must be Unknown naming the checker, got {a:?}"
        );
    }
    // control: the identity tamper is the honest path
    assert_eq!(pigeonhole(4, 3).solve_lrat_checked_via(&|_| {}), Answer::Unsat);
}

#[test]
fn the_shipped_certificate_checks_on_the_receiving_side_without_the_solver() {
    let mut s = pigeonhole(5, 4);
    let clauses = s.clauses().to_vec();
    let nv = s.num_vars();
    let (ans, steps) = s.solve_lrat();
    assert_eq!(ans, Answer::Unsat);
    let text = to_text(&steps.expect("an Unsat carries steps"));
    // the receiver has only the formula and the text
    assert!(check_lrat(nv, &clauses, &text).is_ok());
}

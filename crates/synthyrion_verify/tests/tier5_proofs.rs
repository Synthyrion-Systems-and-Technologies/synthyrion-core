// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs of the TIER 5 engine, and of the crypto the ledger's authenticity rests on.
//!
//! # Why this file exists, and why it is separate from `proofs.rs`
//!
//! `proofs.rs` establishes that the *enumerating* engine (`for_all`) can refute. It says nothing about
//! `symbolic`, which is a different engine answering a strictly stronger question — a property over all
//! 2^64 values of a variable, decided without visiting any of them — and which nothing had ever
//! examined. `synthyrion_cover` measured this crate at **143 of 181 functions untouched**, the worst figure
//! in the workspace, and almost all of it is here: the interval abstract interpreter, the refinement
//! loop, the inductive-invariant checker, the WOTS/Merkle signatures and SHA-512.
//!
//! That is the most load-bearing gap in the tree. Every tier-5 claim anywhere in this workspace is a
//! claim `prove_forall_n` made, and if the interval transfer functions ever *under*-approximate — if
//! the computed interval is ever missing a value the expression can actually take — then `Proven` can
//! be returned for a property that is false, and no proof in the workspace would say so.
//!
//! # The oracle: concrete semantics, written from the documentation
//!
//! The subject is the ABSTRACT interpreter. The referee is the CONCRETE one: [`eval`] and [`holds`]
//! below evaluate an [`Expr`]/[`Prop`] at a specific assignment using ordinary wrapping `u64`
//! arithmetic, which is what the module documents its expressions to mean. They share no code with the
//! interval domain, the three-valued logic, the corner probe or the refinement loop, and they are
//! trivial enough to read in one sitting — which is the point. A referee nobody can check is not a
//! referee.
//!
//! Every property below therefore has the same shape: run the symbolic engine over a small domain,
//! then ENUMERATE that domain concretely and check the verdict against what actually happens.
//!
//!   S1 A `Proven` VERDICT IS TRUE — over 6,400 expression/domain combinations, no assignment in the
//!      domain falsifies a property the engine proved. **The anchor: this is the claim 222 crates rest
//!      on, and it is the one that had never been checked.**
//!   S2 A `Refuted` WITNESS IS REAL AND IN THE DOMAIN — never spurious, never out of bounds.
//!   S3 REFINEMENT NEVER CONTRADICTS — `prove_forall_refine` and `prove_forall_n` never return
//!      opposite verdicts, at any split budget. Refinement may only convert `Unknown` into a decision.
//!   S4 OVERFLOW SAFETY AGREES WITH CHECKED ARITHMETIC — `prove_no_overflow` Proven means no
//!      assignment faults; Refuted means the named one does, and `fault_at` says which fault.
//!   S5 SUBSTITUTION IS SUBSTITUTION — `Prop::subst` composed with evaluation equals evaluation after
//!      substituting concretely. `prove_inductive` is built on this, so an error here would silently
//!      prove invariants of a transition system nobody wrote.
//!   S6 AN INDUCTIVE INVARIANT SURVIVES CONCRETE EXECUTION — a `Proven` invariant is checked by
//!      actually running the transition system.
//!   S7 A CONTRACT IS THE IMPLICATION — `prove_contract` agrees with the implication it claims to be,
//!      and its `Proven` verdicts survive concrete enumeration.
//!   S8 SHA-512 MATCHES FIPS 180-4 — against the published vectors, not against a second copy of the
//!      same code.
//!   S9 THE HASH CHAIN DETECTS EVERY SINGLE-BYTE TAMPER — at every position of every payload.
//!  S10 A WOTS SIGNATURE VERIFIES AND A CHANGED MESSAGE DOES NOT — over every one of the 512 bits.
//!  S11 A MERKLE SIGNATURE IS BOUND TO ITS LEAF AND ITS ROOT — a signature from one key never
//!      verifies under another, and the key refuses to reuse a leaf.
//!
//! # What is NOT claimed
//!
//! Nothing here proves the interval domain is *precise*. `Unknown` is always a legal answer and S1
//! treats it as no claim, exactly as the module documents. What is proved is that the engine never
//! makes a claim that turns out to be false, which is the only property soundness needs — and the
//! non-vacuity assertions below require that all three verdicts actually occur in the sample, so
//! "never wrong" is not being satisfied by an engine that never decides anything.

use synthyrion_verify::ledger::{sha512, Entry, Ledger};
use synthyrion_verify::symbolic::{
    fault_at, prove_contract, prove_forall_n, prove_forall_refine, prove_inductive,
    prove_no_overflow, Expr, Iv, Prop, SymVerdict,
};
use synthyrion_verify::{for_all, for_all_in, mss, pqsig};

// ══ the independent oracle ═══════════════════════════════════════════════════════════════════════

/// Concrete evaluation of an expression, from the documented semantics: "evaluated in the `u64`
/// bitvector domain (wrapping arithmetic, like real Rust `u64`)".
///
/// Deliberately the dullest possible implementation. It shares nothing with `Iv`, `Tri`, the corner
/// probe or the refinement loop — the whole apparatus this file is refereeing.
fn eval(e: &Expr, xs: &[u64]) -> u64 {
    match e {
        Expr::Var(i) => xs.get(*i as usize).copied().unwrap_or(0),
        Expr::Const(v) => *v,
        Expr::Add(a, b) => eval(a, xs).wrapping_add(eval(b, xs)),
        Expr::Sub(a, b) => eval(a, xs).wrapping_sub(eval(b, xs)),
        Expr::Mul(a, b) => eval(a, xs).wrapping_mul(eval(b, xs)),
        Expr::Shl(a, k) => eval(a, xs).wrapping_shl(*k),
        Expr::Shr(a, k) => eval(a, xs).wrapping_shr(*k),
        Expr::And(a, m) => eval(a, xs) & *m,
        Expr::Or(a, m) => eval(a, xs) | *m,
        Expr::Rem(a, m) => {
            if *m == 0 {
                0
            } else {
                eval(a, xs) % *m
            }
        }
        // ── the variable-by-variable bitwise/shift nodes ─────────────────────────────────────
        // Restated from `Expr`'s documentation: the same u64 bitvector semantics as the constant
        // forms above, with the shift amount MASKED (`wrapping_shl`/`wrapping_shr`).
        Expr::AndE(a, b) => eval(a, xs) & eval(b, xs),
        Expr::OrE(a, b) => eval(a, xs) | eval(b, xs),
        Expr::XorE(a, b) => eval(a, xs) ^ eval(b, xs),
        Expr::ShlE(a, b) => eval(a, xs).wrapping_shl(eval(b, xs) as u32),
        Expr::ShrE(a, b) => eval(a, xs).wrapping_shr(eval(b, xs) as u32),
    }
}

/// Concrete truth of a proposition at an assignment.
fn holds(p: &Prop, xs: &[u64]) -> bool {
    match p {
        Prop::Le(a, b) => eval(a, xs) <= eval(b, xs),
        Prop::Lt(a, b) => eval(a, xs) < eval(b, xs),
        Prop::Ge(a, b) => eval(a, xs) >= eval(b, xs),
        Prop::Gt(a, b) => eval(a, xs) > eval(b, xs),
        Prop::Eq(a, b) => eval(a, xs) == eval(b, xs),
        Prop::Ne(a, b) => eval(a, xs) != eval(b, xs),
        Prop::And(a, b) => holds(a, xs) && holds(b, xs),
        Prop::Or(a, b) => holds(a, xs) || holds(b, xs),
        Prop::Not(a) => !holds(a, xs),
        Prop::Implies(a, b) => !holds(a, xs) || holds(b, xs),
    }
}

/// Every assignment of two variables over the small boxes used below.
fn assignments(doms: &[Iv]) -> Vec<Vec<u64>> {
    let mut out = vec![Vec::new()];
    for d in doms {
        let mut next = Vec::new();
        for base in &out {
            for v in d.lo..=d.hi {
                let mut row = base.clone();
                row.push(v);
                next.push(row);
            }
        }
        out = next;
    }
    out
}

// ══ the generated sample ═════════════════════════════════════════════════════════════════════════

/// The number of expression shapes. The sample below is the EXACT product
/// `EXPRS * EXPRS * PROPS * DOMS`, so `for_all_in` over it is exhaustive on the sample space rather
/// than a stride through it — a stride can silently skip exactly the combination that fails.
const EXPRS: u64 = 20;
const PROPS: u64 = 8;
const DOMS: u64 = 2;
const SAMPLE: u64 = EXPRS * EXPRS * PROPS * DOMS;

/// Twenty expression shapes over two variables, chosen to exercise every transfer function including
/// the ones that widen to the full domain — a sample that avoided widening would be testing the easy
/// half of the abstraction and reporting it as the whole.
///
/// # Shapes 16-19 are here because their absence hid a real defect
///
/// The first version of this file had no bare **constants**. Every proposition therefore compared one
/// computed expression against another, and a comparison against a literal — overwhelmingly the
/// commonest shape in real code, and the only shape that can catch an interval whose LOW end is
/// wrong — never occurred. An induced under-approximation in `Iv::rem` (returning `[1, m-1]` instead
/// of `[0, m-1]`, so the value zero was dropped from the abstraction) was caught by S3 and **missed
/// entirely by S1**, the anchor property. The domain could not reach the failure, and the proof
/// reported that as completeness. Constants are here so it can.
fn expr_of(i: u64) -> Expr {
    let x = Expr::var_at(0);
    let y = Expr::var_at(1);
    match i % EXPRS {
        0 => x,
        1 => y,
        2 => x.add(y),
        3 => x.sub(y),
        4 => x.mul(y),
        5 => x.shl(1),
        6 => x.shr(1),
        7 => x.and(0b1010),
        8 => x.or(0b0101),
        9 => x.rem(3),
        10 => x.add(Expr::c(7)).sub(y),
        11 => x.mul(Expr::c(0)).add(y),
        12 => x.sub(x_clone()).add(Expr::c(1)), // correlated: interval loses it, and must say Unknown
        13 => y.rem(0),                         // rem 0: the DivByZero shape
        14 => x.shl(63),                        // shifts bits out for most inputs
        15 => x.and(u64::MAX).or(0),
        // The constants. Zero and one straddle the low end of every interval this file builds, which
        // is exactly where an under-approximation shows up and nowhere else.
        16 => Expr::c(0),
        17 => Expr::c(1),
        18 => Expr::c(2),
        _ => Expr::c(5),
    }
}

/// `Expr` is not `Copy` and variable 0 is needed twice in shape 12.
fn x_clone() -> Expr {
    Expr::var_at(0)
}

/// Eight proposition shapes, spanning every comparison and every connective.
fn prop_of(i: u64) -> Prop {
    let a = expr_of(i % EXPRS);
    let b = expr_of(i / EXPRS % EXPRS);
    match (i / (EXPRS * EXPRS)) % PROPS {
        0 => Prop::Le(a, b),
        1 => Prop::Lt(a, b),
        2 => Prop::Ge(a, b),
        3 => Prop::Gt(a, b),
        4 => Prop::Eq(a, b),
        5 => Prop::Ne(a, b),
        6 => Prop::Le(a, b.clone()).and(Prop::Ge(expr_of(i % EXPRS), b)),
        _ => Prop::Lt(a, b.clone()).or(Prop::Ge(expr_of(i % EXPRS), b)).not(),
    }
}

/// Small two-variable boxes. Small enough to enumerate exhaustively — which is the only way the
/// referee can be exhaustive rather than a sample of a sample.
fn doms_of(i: u64) -> Vec<Iv> {
    match (i / (EXPRS * EXPRS * PROPS)) % DOMS {
        0 => vec![Iv::new(0, 5), Iv::new(0, 5)],
        _ => vec![Iv::new(3, 9), Iv::new(0, 2)],
    }
}

/// Verdict tallies, so a property proved over a sample where one verdict never occurred can say so.
#[derive(Default, Clone, Copy)]
struct Seen {
    proven: usize,
    refuted: usize,
    unknown: usize,
}

impl Seen {
    fn note(&mut self, v: &SymVerdict) {
        match v {
            SymVerdict::Proven => self.proven += 1,
            SymVerdict::Refuted { .. } => self.refuted += 1,
            SymVerdict::Unknown => self.unknown += 1,
        }
    }
    /// All three outcomes occurred. Without this, "the engine was never wrong" is satisfied by an
    /// engine that answered `Unknown` to everything.
    fn all_three(&self) -> bool {
        self.proven > 0 && self.refuted > 0 && self.unknown > 0
    }
}

// ── S1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s1_a_proven_verdict_is_true_at_every_point_of_the_domain() {
    // THE ANCHOR. If the interval transfer functions ever under-approximate — if the computed interval
    // is missing a value the expression can really take — the three-valued comparison can read `True`
    // where the truth is mixed, and `Proven` comes back for a false property. Nothing downstream
    // re-derives it, so nothing downstream could catch it.
    let mut seen = Seen::default();
    let mut checked_points = 0usize;
    let v = for_all_in(0, SAMPLE - 1, |i| {
        let doms = doms_of(i);
        let p = prop_of(i);
        matches!(prove_forall_n(&doms, &p), SymVerdict::Proven)
            .then(|| assignments(&doms).iter().all(|xs| holds(&p, xs)))
            .unwrap_or(true)
    });
    assert!(v.is_proven_nonvacuous(), "S1 FAILED — the engine PROVED a false property: {v:?}");

    // Non-vacuity that matters more than the case count: `Proven` must actually have occurred, and
    // the referee must actually have enumerated points. A sample in which nothing was proven would
    // satisfy the property above trivially.
    for i in 0..SAMPLE {
        let doms = doms_of(i);
        let verdict = prove_forall_n(&doms, &prop_of(i));
        seen.note(&verdict);
        if verdict == SymVerdict::Proven {
            checked_points += assignments(&doms).len();
        }
    }
    assert!(
        seen.all_three(),
        "S1 is vacuous — verdicts were {}/{}/{} (proven/refuted/unknown); all three must occur or \
         'never wrong' is being satisfied by an engine that never decides",
        seen.proven,
        seen.refuted,
        seen.unknown
    );
    assert!(checked_points > 1000, "only {checked_points} points were actually enumerated");
}

// ── S2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s2_a_refuted_witness_is_real_and_inside_the_domain() {
    // A counterexample is a debugging instruction. One that does not actually fail sends the reader to
    // prove a working input works; one outside the domain is worse still, because the property may be
    // perfectly true on the domain that was asked about.
    let v = for_all_in(0, SAMPLE - 1, |i| {
        let doms = doms_of(i);
        let p = prop_of(i);
        match prove_forall_n(&doms, &p) {
            SymVerdict::Refuted { witness } => {
                witness.len() == doms.len()
                    && witness.iter().zip(&doms).all(|(x, d)| d.contains(*x))
                    && !holds(&p, &witness)
            }
            _ => true,
        }
    });
    assert!(v.is_proven_nonvacuous(), "S2 FAILED — a witness was spurious or out of domain: {v:?}");
}

// ── S3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s3_refinement_never_contradicts_the_unrefined_answer() {
    // Refinement bisects the domain box and recurses, which is a different algorithm reaching for the
    // same truth. It may legitimately turn `Unknown` into a decision — that is what it is for — and it
    // may legitimately fail to reproduce a probe hit, since bisection preserves the endpoints but not
    // the interior special values. What it must never do is DISAGREE: a `Proven` against a `Refuted`
    // is two engines with one name, and whichever a caller happened to invoke would decide the answer.
    let mut improved = 0usize;
    let v = for_all_in(0, SAMPLE - 1, |i| {
        let doms = doms_of(i);
        let p = prop_of(i);
        let plain = prove_forall_n(&doms, &p);
        // Several budgets, because a contradiction that only appears once splitting is deep would be
        // invisible at a single one.
        [0u32, 1, 4, 32].iter().all(|&budget| {
            let refined = prove_forall_refine(&doms, &p, budget);
            match (&plain, &refined) {
                (SymVerdict::Proven, SymVerdict::Refuted { .. })
                | (SymVerdict::Refuted { .. }, SymVerdict::Proven) => false,
                // And whatever refinement decides must still be true of the concrete domain.
                (_, SymVerdict::Proven) => assignments(&doms).iter().all(|xs| holds(&p, xs)),
                (_, SymVerdict::Refuted { witness }) => {
                    witness.iter().zip(&doms).all(|(x, d)| d.contains(*x)) && !holds(&p, witness)
                }
                _ => true,
            }
        })
    });
    assert!(v.is_proven_nonvacuous(), "S3 FAILED — the two engines disagree: {v:?}");

    for i in 0..SAMPLE {
        let doms = doms_of(i);
        let p = prop_of(i);
        if prove_forall_n(&doms, &p) == SymVerdict::Unknown
            && prove_forall_refine(&doms, &p, 32) != SymVerdict::Unknown
        {
            improved += 1;
        }
    }
    // Refinement that never improved on the plain analysis would make this property a comparison of
    // one engine with itself.
    assert!(improved > 0, "refinement decided nothing the plain analysis could not — S3 is vacuous");
}

// ── S4 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s4_overflow_safety_agrees_with_checked_arithmetic() {
    // `prove_no_overflow` is the automatic property — the caller states no invariant and the faults
    // come from the arithmetic itself, which makes it the one most likely to be trusted without being
    // read. Refereed against `fault_at`, which is checked arithmetic at a point: a different mechanism
    // answering the same question.
    let mut seen = Seen::default();
    let v = for_all_in(0, SAMPLE - 1, |i| {
        let doms = doms_of(i);
        let e = expr_of(i);
        match prove_no_overflow(&doms, &e) {
            // Proven must mean NO assignment in the domain faults.
            SymVerdict::Proven => assignments(&doms).iter().all(|xs| fault_at(&e, xs).is_none()),
            // Refuted must name an assignment that genuinely does, inside the domain.
            SymVerdict::Refuted { witness } => {
                witness.iter().zip(&doms).all(|(x, d)| d.contains(*x))
                    && fault_at(&e, &witness).is_some()
            }
            SymVerdict::Unknown => true,
        }
    });
    assert!(v.is_proven_nonvacuous(), "S4 FAILED: {v:?}");

    for i in 0..SAMPLE {
        seen.note(&prove_no_overflow(&doms_of(i), &expr_of(i)));
    }
    assert!(
        seen.proven > 0 && seen.refuted > 0,
        "S4 sample never both proved and refuted ({}/{}/{})",
        seen.proven,
        seen.refuted,
        seen.unknown
    );

    // The documented imprecision, pinned as a fact rather than left as a caveat: `x - x` never
    // underflows, and interval analysis cannot see that because it discards the correlation. The
    // honest answer is `Unknown`, and a future "improvement" that reported `Refuted` here would be
    // inventing a fault.
    let xx = Expr::var().sub(Expr::var());
    assert_eq!(
        prove_no_overflow(&[Iv::new(0, 10)], &xx),
        SymVerdict::Unknown,
        "S4: a correlated expression must degrade to Unknown, never to a false Refuted"
    );
    assert!(assignments(&[Iv::new(0, 10)])
        .iter()
        .all(|xs| fault_at(&xx, xs).is_none()));
}

// ── S5 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s5_substitution_commutes_with_evaluation() {
    // `prove_inductive` turns `inv(state)` into `inv(next_state)` with exactly this operation. If
    // substitution ever produced a different proposition from the one the caller meant, the engine
    // would prove an invariant of a transition system nobody wrote — and would report `Proven`.
    let v = for_all_in(0, SAMPLE - 1, |i| {
        let p = prop_of(i);
        let next = [expr_of(i / 3), expr_of(i / 7)];
        let substituted = p.subst(&next);
        assignments(&[Iv::new(0, 4), Iv::new(0, 4)]).iter().all(|xs| {
            // Substituting then evaluating must equal evaluating the next-state values first.
            let stepped: Vec<u64> = next.iter().map(|e| eval(e, xs)).collect();
            holds(&substituted, xs) == holds(&p, &stepped)
        })
    });
    assert!(v.is_proven_nonvacuous(), "S5 FAILED — subst is not substitution: {v:?}");
}

// ── S6 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s6_a_proven_inductive_invariant_survives_concrete_execution() {
    // The inductive checker is the only one that reasons about STATE, and its two conditions
    // (initiation and consecution) are the classic ones — which is exactly why an error in it would
    // look correct. Refereed by running the machine: start in an initial state, step while the guard
    // holds, and require the invariant at every state actually visited.
    //
    // The machine: `x` counts up by one while `x < 10`, invariant `x <= 10`.
    let guard = Prop::Lt(Expr::var(), Expr::c(10));
    let transition = [Expr::var().add(Expr::c(1))];
    let invariant = Prop::Le(Expr::var(), Expr::c(10));
    let verdict = prove_inductive(
        &[Iv::new(0, 0)],
        &guard,
        &transition,
        &invariant,
        &[Iv::new(0, 10)],
        32,
    );
    assert_eq!(verdict, SymVerdict::Proven, "the counter invariant must be provable");

    // Now RUN it. A hundred steps is far past the guard's bound, so the loop's exit is exercised too,
    // and the invariant must hold at every state actually visited.
    let run = for_all_in(0, 99, |step| {
        let mut x = 0u64;
        for _ in 0..step {
            if !holds(&guard, &[x]) {
                break;
            }
            x = eval(&transition[0], &[x]);
        }
        holds(&invariant, &[x])
    });
    assert!(run.is_proven_nonvacuous(), "S6 FAILED — the proven invariant broke in execution: {run:?}");

    // And the control, which is what makes the assertion above mean anything: a FALSE invariant over
    // the same machine must not be proven. Without this, `prove_inductive` returning `Proven`
    // unconditionally would pass everything written so far.
    let too_tight = Prop::Le(Expr::var(), Expr::c(5));
    assert_ne!(
        prove_inductive(&[Iv::new(0, 0)], &guard, &transition, &too_tight, &[Iv::new(0, 10)], 32),
        SymVerdict::Proven,
        "S6 control FAILED — an invariant the machine violates at x=6 was proven"
    );
    // ...and it is genuinely violated, by execution.
    assert!(!holds(&too_tight, &[6]));

    // Initiation is checked as well as consecution: an invariant that is preserved by the step but
    // false in the initial state must not be proven either. `x >= 1` is preserved by `x + 1` forever
    // and is false at the initial x = 0.
    assert_ne!(
        prove_inductive(
            &[Iv::new(0, 0)],
            &guard,
            &transition,
            &Prop::Ge(Expr::var(), Expr::c(1)),
            &[Iv::new(0, 10)],
            32
        ),
        SymVerdict::Proven,
        "S6 FAILED — an invariant false in the initial state was proven"
    );
}

// ── S7 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s7_a_contract_is_exactly_the_implication_it_claims_to_be() {
    let v = for_all_in(0, SAMPLE - 1, |i| {
        let doms = doms_of(i);
        let pre = prop_of(i);
        let post = prop_of(i / 5 + 1);
        let contract = prove_contract(&doms, &pre, &post);
        // It must equal the implication, run through the same engine...
        let implication = prove_forall_n(&doms, &pre.clone().implies(post.clone()));
        if contract != implication {
            return false;
        }
        // ...and a Proven contract must survive concrete enumeration.
        match contract {
            SymVerdict::Proven => assignments(&doms)
                .iter()
                .all(|xs| !holds(&pre, xs) || holds(&post, xs)),
            SymVerdict::Refuted { witness } => holds(&pre, &witness) && !holds(&post, &witness),
            SymVerdict::Unknown => true,
        }
    });
    assert!(v.is_proven_nonvacuous(), "S7 FAILED: {v:?}");

    // A contract whose precondition is unsatisfiable is vacuously true, and the engine says `Proven`.
    // Asserted so the limit is on the record: tier 5 has no vacuity flag of its own, so a precondition
    // that admits nothing produces a proof of nothing — the same trap `for_all_where` carries, in a
    // place where no `cases` count exists to expose it.
    let never = Prop::Lt(Expr::var(), Expr::c(0)); // no unsigned value is below zero
    assert_eq!(
        prove_contract(&[Iv::new(0, 100)], &never, &Prop::Eq(Expr::var(), Expr::c(999))),
        SymVerdict::Proven,
        "documenting the limit: an unsatisfiable precondition proves any postcondition"
    );
    assert!(assignments(&[Iv::new(0, 100)]).iter().all(|xs| !holds(&never, xs)));
}

// ══ the crypto the ledger's authenticity rests on ════════════════════════════════════════════════

// ── S8 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s8_sha512_matches_the_fips_180_4_published_vectors() {
    // The oracle is the STANDARD, not a second copy of this code. `ledger`, `pqsig` and `mss` all rest
    // entirely on this one function: the hash chain's tamper-evidence, the WOTS chains, and the Merkle
    // root are the same primitive three times over. A subtly wrong SHA-512 would leave every one of
    // them internally consistent and none of them interoperable with anything else in the world.
    //
    // Vectors from FIPS 180-4 / the NIST CSRC example set. Quantified rather than asserted one at a
    // time, so the count of vectors actually compared is a number the harvest records — an assertion
    // list can be commented out one line at a time and still read as "SHA-512 is verified".
    fn hex(bytes: &[u8; 64]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }
    // The two-block, 896-bit example, spelled out without the line continuation that would inject
    // whitespace into the message.
    let two_block: Vec<u8> = [
        "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno",
        "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
    ]
    .concat()
    .into_bytes();

    let vectors: Vec<(Vec<u8>, &str)> = vec![
        // The empty string.
        (
            Vec::new(),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
             47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e",
        ),
        // "abc" — the one-block example.
        (
            b"abc".to_vec(),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
        ),
        // The two-block example, which is the one that exercises the padding boundary.
        (
            two_block,
            "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018\
             501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909",
        ),
    ];
    let v = for_all(vectors.iter(), |(msg, want)| {
        hex(&sha512(msg)) == want.replace(' ', "")
    });
    assert!(v.is_proven_nonvacuous(), "S8 FAILED — SHA-512 disagrees with FIPS 180-4: {v:?}");
    assert_eq!(v.cases(), 3, "all three published vectors must have been compared");

    // The 111/112-byte boundary, where the message length no longer fits beside the padding in one
    // block. A length-encoding error lives exactly here and nowhere the vectors above reach.
    assert_ne!(sha512(&[0x61u8; 111]), sha512(&[0x61u8; 112]));
    assert_eq!(sha512(&[0x61u8; 112]).len(), 64);
}

// ── S9 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s9_the_hash_chain_detects_every_single_byte_tamper() {
    // The ledger's whole promise is that no past entry can be altered undetected. Proved by ALTERING
    // EVERY BYTE: for each entry, each payload position, and each of two flipped values, the rebuilt
    // chain must be refused — and refused AT THE RIGHT ENTRY, because a report that names the wrong
    // record sends an auditor to the wrong place.
    let mut led = Ledger::new();
    for k in 0u8..6 {
        led.append(&[k, k.wrapping_mul(37), 0xAA]);
    }
    assert_eq!(led.verify(), Ok(()), "an untampered chain must verify");
    let original: Vec<Entry> = led.entries().to_vec();

    let v = for_all_in(0, (original.len() * 3 * 2) as u64 - 1, |i| {
        let entry = (i / 6) as usize;
        let pos = ((i / 2) % 3) as usize;
        let flip = if i % 2 == 0 { 0x01 } else { 0x80 };
        let mut tampered = original.clone();
        tampered[entry].data[pos] ^= flip;
        Ledger::from_entries(tampered).verify() == Err(entry as u64)
    });
    assert!(v.is_proven_nonvacuous(), "S9 FAILED — a payload tamper went undetected: {v:?}");

    // Deletion, which is the tamper the hash alone cannot catch — it is the SEQUENCE check that does.
    let mut deleted = original.clone();
    deleted.remove(2);
    assert_eq!(Ledger::from_entries(deleted).verify(), Err(2), "a deleted entry must be caught");

    // A re-chained forgery: rewrite entry 2 and recompute every hash after it honestly. The chain is
    // then internally perfect and the ONLY thing that exposes it is the externally anchored head —
    // which is exactly what the module documents, and is asserted here so the limit stays on record.
    let anchored = led.head();
    let mut forged = Ledger::new();
    for (i, e) in original.iter().enumerate() {
        forged.append(if i == 2 { b"forged" } else { &e.data });
    }
    assert_eq!(forged.verify(), Ok(()), "a fully re-chained forgery verifies internally");
    assert_ne!(forged.head(), anchored, "and is caught ONLY by the anchored head");
}

// ── S10 ──────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s10_a_wots_signature_verifies_and_no_altered_message_does() {
    // A one-time hash-based signature. The property that matters is not that a good signature
    // verifies — that is a round trip and it would pass with `verify` returning `true` unconditionally
    // — but that EVERY altered message fails. Quantified over all 512 bit positions of the digest.
    let seed = [0x11u8; 64];
    let msg = sha512(b"the head of the ledger at snapshot 1");
    let pk = pqsig::keygen(&seed);
    let sig = pqsig::sign(&seed, &msg);
    assert!(pqsig::verify(&pk, &msg, &sig), "an honest signature must verify");

    let v = for_all_in(0, 511, |bit| {
        let mut altered = msg;
        altered[(bit / 8) as usize] ^= 1 << (bit % 8);
        !pqsig::verify(&pk, &altered, &sig)
    });
    assert!(v.is_proven_nonvacuous(), "S10 FAILED — an altered message verified: {v:?}");

    // A different key must not verify it either — otherwise the signature authenticates the message
    // and not the signer, which is the whole point of a public key.
    let other = pqsig::keygen(&[0x22u8; 64]);
    assert!(!pqsig::verify(&other, &msg, &sig));

    // And every single-element corruption of the signature itself is rejected.
    let w = for_all_in(0, (sig.0.len() as u64) - 1, |i| {
        let mut bad = sig.clone();
        bad.0[i as usize][0] ^= 0xFF;
        !pqsig::verify(&pk, &msg, &bad)
    });
    assert!(w.is_proven_nonvacuous(), "S10 FAILED — a corrupted signature verified: {w:?}");
}

// ── S11 ──────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s11_a_merkle_signature_is_bound_to_its_root_and_its_leaf_is_used_once() {
    // The many-time lift. Its two failure modes are both silent: a signature that verifies under the
    // wrong root (the authentication path is not actually binding), and a leaf signed twice (WOTS is
    // one-time, and reuse leaks the private key).
    const H: u32 = 3; // 8 leaves — enough to exercise a real path, small enough to keygen instantly
    let mut key = mss::MerkleKey::keygen(&[0x33u8; 64], H);
    let root = key.root;
    assert_eq!(key.capacity(), 1 << H);
    assert_eq!(key.used(), 0);

    // Every leaf signs, every signature verifies, and the index advances by exactly one each time.
    let mut sigs = Vec::new();
    for i in 0..key.capacity() {
        let msg = sha512(&i.to_be_bytes());
        let sig = key.sign(&msg).expect("a leaf must be available");
        assert!(mss::verify(&root, H, &msg, &sig), "leaf {i} did not verify");
        assert_eq!(key.used(), i + 1, "the leaf index must advance exactly once per signature");
        sigs.push((msg, sig));
    }
    // Exhausted: the key must REFUSE rather than reuse. Reuse is not a degraded signature, it is a
    // key disclosure.
    assert!(key.sign(&sha512(b"one too many")).is_none(), "an exhausted key must refuse to sign");

    // Every signature is bound to the root: a different tree's root must reject all of them.
    let other_root = mss::MerkleKey::keygen(&[0x44u8; 64], H).root;
    assert_ne!(other_root, root);
    let v = for_all_in(0, (sigs.len() as u64) - 1, |i| {
        let (msg, sig) = &sigs[i as usize];
        mss::verify(&root, H, msg, sig) && !mss::verify(&other_root, H, msg, sig)
    });
    assert!(v.is_proven_nonvacuous(), "S11 FAILED — a signature verified under the wrong root: {v:?}");

    // And bound to its message: swapping two signatures must fail both ways.
    let (m0, s0) = &sigs[0];
    let (m1, s1) = &sigs[1];
    assert!(!mss::verify(&root, H, m1, s0));
    assert!(!mss::verify(&root, H, m0, s1));
}

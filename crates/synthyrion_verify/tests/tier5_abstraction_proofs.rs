// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs of the ABSTRACTION the tier-5 engine computes every verdict from.
//!
//! # Why this file is not a second copy of `tier5_proofs.rs`
//!
//! `tier5_proofs.rs` refereed the engine's **verdicts**: run `prove_forall_n`, then enumerate the
//! domain concretely and check that a `Proven` is true. That is the right property, and it found
//! nothing, because it can only see an unsound abstraction *when the unsoundness happens to flip a
//! comparison*. Whether it does depends on the sample containing both the faulty shape and an operand
//! positioned to expose it — and the file says so in its own words, having already been bitten once:
//! an induced under-approximation in `Iv::rem` was missed entirely by S1, the anchor, because the
//! sample had no bare constants.
//!
//! That is a detour around the actual defect. The actual defect is a violation of one lemma:
//!
//! > **For every assignment in the domain, the concrete value of an expression lies inside the
//! > interval the abstraction computes for it.**
//!
//! Every `Proven` this workspace has ever printed at tier 5 rests on it, and it was not checkable
//! from outside the crate at all — the abstraction was private. [`interval_of`] now exposes it, and
//! **A1 asserts the lemma directly, at every node of every expression, where the violation is rather
//! than three inference steps downstream of it.**
//!
//! # What this file found
//!
//! Written against the abstraction rather than the verdicts, it found two defects on the first run,
//! both of which the eleven existing properties were green over:
//!
//!  1. **`Iv::shr` under-approximated every shift of 64 or more.** `Expr::eval_at` evaluates `Shr`
//!     with `wrapping_shr`, which masks the shift amount, so `x >> 64` is `x`. The abstraction
//!     returned `[0, 0]`. `prove_forall_n(&[Iv::point(5)], &Prop::Eq(Expr::var().shr(64), c(0)))`
//!     returned **`Proven` for a property false at the only point of its domain**. No shift wider
//!     than 63 appears anywhere in the S-series sample.
//!  2. **`Affine` coefficients overflowed `i128`.** `to_affine` multiplies a coefficient on every
//!     `Mul`-by-const and `Shl`, so `(x * u64::MAX) * u64::MAX` asks for `≈3.4e38` against an
//!     `i128::MAX` of `≈1.7e38`. Under `debug-assertions` the engine **panicked**; in a release build
//!     it **wrapped negative**, `bounds` reported a maximum of 0 for a positive form, and
//!     `prove_forall_n(&[Iv::new(0,3)], &Prop::Le((x*MAX)*MAX, c(0)))` returned **`Proven`** — false
//!     at x = 1. A proof engine that answers differently depending on the optimisation level is not
//!     one, and the release answer was the wrong one.
//!
//! # The oracle
//!
//! `eval` / `holds` / `checked` below are written from the DOCUMENTATION — the module's "wrapping
//! arithmetic, like real Rust `u64`" and the five `Fault` variants' own doc comments — and share no
//! code with `Iv`, `Tri`, `Affine`, the corner probe or the refinement loop. `checked` in particular
//! is written from the `Fault` doc comments rather than from `Expr::eval_checked`, so `fault_at` is
//! compared against a statement of intent and not against itself.
//!
//!   A1 THE SOUNDNESS LEMMA — at EVERY NODE of every expression, `interval_of` contains the concrete
//!      value. **The anchor. An under-approximation here is the only way a false `Proven` can be
//!      produced by the interval half of the engine, and this is the first check of it that exists.**
//!   A2 A `Proven` VERDICT IS TRUE — over a sample built from the shapes the S-series cannot reach:
//!      shifts of 64 and beyond, `u64::MAX`-adjacent domains, and constants large enough to overflow
//!      the affine form.
//!   A3 WIDENING THE DOMAIN WIDENS THE INTERVAL — monotonicity. Refinement narrows boxes and reuses
//!      the same transfer functions, so a non-monotone one would make splitting unsound.
//!   A4 BISECTION LOSES NOTHING — every point of a box is in one of its halves, and each half's
//!      interval is contained in the whole box's. This is the step `prove_forall_refine` takes.
//!   A5 REFINEMENT NEVER CONTRADICTS — over the wide sample, at four budgets, and every decision it
//!      reaches survives concrete enumeration.
//!   A6 FAULTS AGREE WITH AN INDEPENDENT CHECKED EVALUATOR — `fault_at` at every point, and
//!      `prove_no_overflow`'s `Proven`/`Refuted` against it.
//!   A7 `prove_forall` IS `prove_forall_n` ON ONE VARIABLE — a public entry point nothing had called,
//!      where a swapped or dropped argument would be invisible.
//!   A8 AN INDUCTIVE INVARIANT SURVIVES EXECUTION — over a FAMILY of counter machines, refereed by
//!      running each one, rather than over the single machine S6 checks.
//!   A9 A REVERSED `Iv` IS SWAPPED, NOT EMPTY — and the tier-4/tier-5 asymmetry that creates is
//!      pinned as a fact, because the same transposed-arguments typo means opposite things in the two
//!      engines.
//!  A10 A TWO-VARIABLE INVARIANT SURVIVES THE WHOLE REACHABLE SET — refereed by breadth-first
//!      exploration of every state the machine can actually get to, not one trajectory. This is the
//!      only property that exercises `assume_narrow`, the Phase-G box narrowing.
//!  A11 THE SOUNDNESS LEMMA AT FOUR VARIABLES AND DEPTH FIVE — A1's claim where a fault in a subterm
//!      is several operators from the root and outer widening can hide it.
//!  A12 REFINEMENT COMBINES BOTH HALVES — at budgets out to `u32::MAX`. A recursion that proved the
//!      left half and returned would be `Proven` for a property false on the right.
//!  A13 A BOX-EXPRESSIBLE CONTRACT IS EXACTLY ITS IMPLICATION — the shape a component contract
//!      actually takes, over a precondition `assume_narrow` can act on.
//!
//! # What is NOT claimed
//!
//! Nothing here claims the abstraction is PRECISE. `Unknown` is always legal and is treated as no
//! claim. What is claimed is that it never reports an interval that is too small, and never a verdict
//! that is false — and the tallies below require all three verdicts to occur, so "never wrong" cannot
//! be satisfied by an engine that never decides.

use synthyrion_verify::symbolic::{
    fault_at, interval_of, prove_contract, prove_forall, prove_forall_n, prove_forall_refine,
    prove_inductive, prove_no_overflow, Expr, Fault, Iv, Prop, SymVerdict,
};
use synthyrion_verify::{for_all_in, for_all_in_deciding};

// ══ the independent oracle, written from the documentation ═══════════════════════════════════════

/// Concrete evaluation, from "evaluated in the `u64` bitvector domain (wrapping arithmetic, like real
/// Rust `u64`)". The dullest possible implementation, on purpose.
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

/// Checked evaluation, written from the five [`Fault`] variants' own doc comments:
///
/// * `AddOverflow` — `a + b` exceeded `u64::MAX`
/// * `SubUnderflow` — `a - b` went below zero
/// * `MulOverflow` — `a * b` exceeded `u64::MAX`
/// * `ShlOverflow` — `a << k` shifted bits out, or `k >= 64`
/// * `DivByZero` — `a % 0`
///
/// There is no variant for a right shift, so `Shr` is not a fault and follows the wrapping value
/// semantics the module documents. Written from the contract rather than from `Expr::eval_checked`,
/// which is the function it is refereeing.
fn checked(e: &Expr, xs: &[u64]) -> Result<u64, Fault> {
    Ok(match e {
        Expr::Var(i) => xs.get(*i as usize).copied().unwrap_or(0),
        Expr::Const(v) => *v,
        Expr::Add(a, b) => checked(a, xs)?
            .checked_add(checked(b, xs)?)
            .ok_or(Fault::AddOverflow)?,
        Expr::Sub(a, b) => checked(a, xs)?
            .checked_sub(checked(b, xs)?)
            .ok_or(Fault::SubUnderflow)?,
        Expr::Mul(a, b) => checked(a, xs)?
            .checked_mul(checked(b, xs)?)
            .ok_or(Fault::MulOverflow)?,
        Expr::Shl(a, k) => {
            let v = checked(a, xs)?;
            // "shifted bits out, or k >= 64": v << k loses a bit exactly when v has fewer than k
            // leading zeros. Zero never loses one.
            if *k >= 64 || (v != 0 && v.leading_zeros() < *k) {
                return Err(Fault::ShlOverflow);
            }
            v << *k
        }
        Expr::Shr(a, k) => checked(a, xs)? >> (*k % 64),
        Expr::And(a, m) => checked(a, xs)? & *m,
        Expr::Or(a, m) => checked(a, xs)? | *m,
        // The operand FIRST, then the modulus. `eval_checked` documents itself as returning "the
        // first fault", and Rust evaluates `a % b` left to right — so `(1 << 64) % 0` is a
        // `ShlOverflow`, not a `DivByZero`.
        //
        // Worth recording, because this is what the property caught on its first run and it was the
        // ORACLE that was wrong: written the other way round it reported `DivByZero` for that
        // expression and accused the engine. The resolution came from the documented rule, not from
        // reading `eval_checked` and copying it — which would have made the referee agree with the
        // subject by construction and proved nothing at all.
        Expr::Rem(a, m) => {
            let v = checked(a, xs)?;
            if *m == 0 {
                return Err(Fault::DivByZero);
            }
            v % *m
        }
        // ── the variable-by-variable nodes ────────────────────────────────────────────────────────
        // From the same contract: `Fault` has variants for add/sub/mul overflow, SHL overflow and
        // division by zero, and none for a bitwise operation or a right shift. So AND/OR/XOR and
        // `ShrE` cannot fault and only propagate their operands' faults, while `ShlE` faults on the
        // same condition `Shl` does — with the shift amount now a value rather than a literal.
        Expr::AndE(a, b) => checked(a, xs)? & checked(b, xs)?,
        Expr::OrE(a, b) => checked(a, xs)? | checked(b, xs)?,
        Expr::XorE(a, b) => checked(a, xs)? ^ checked(b, xs)?,
        Expr::ShlE(a, b) => {
            let v = checked(a, xs)?;
            let k = checked(b, xs)?;
            if k >= 64 || (v != 0 && u64::from(v.leading_zeros()) < k) {
                return Err(Fault::ShlOverflow);
            }
            v << k
        }
        Expr::ShrE(a, b) => {
            let v = checked(a, xs)?;
            let k = checked(b, xs)?;
            v >> (k % 64)
        }
    })
}

/// Every sub-expression of `e`, itself included — so the soundness lemma is asserted where a
/// violation happens rather than only at the root, where an outer widening can hide it.
fn subterms<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    out.push(e);
    match e {
        Expr::Var(_) | Expr::Const(_) => {}
        // Both operands recursed into, for the two-operand nodes. The variable-by-variable bitwise
        // and shift nodes belong here rather than with the constant forms below: their SECOND
        // operand is an expression, and a sub-term the lemma is never asserted at is a sub-term an
        // unsound widening can hide in.
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::AndE(a, b)
        | Expr::OrE(a, b)
        | Expr::XorE(a, b)
        | Expr::ShlE(a, b)
        | Expr::ShrE(a, b) => {
            subterms(a, out);
            subterms(b, out);
        }
        Expr::Shl(a, _) | Expr::Shr(a, _) | Expr::And(a, _) | Expr::Or(a, _) | Expr::Rem(a, _) => {
            subterms(a, out)
        }
    }
}

/// Every assignment in a box. The boxes below are kept small precisely so this is exhaustive — a
/// referee that samples is a referee that can miss the point that matters.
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

// ══ the sample ═══════════════════════════════════════════════════════════════════════════════════

/// Leaf shapes. Three variables and a constant table that reaches both ends of the domain.
///
/// `u64::MAX` and `u64::MAX - 1` are here because they are what makes an affine coefficient overflow,
/// and `0` / `1` because they are what makes a wrong interval LOW end visible — the two shapes whose
/// absence hid the two defects this file found.
const LEAVES: u64 = 9;
fn leaf(i: u64) -> Expr {
    match i % LEAVES {
        0 => Expr::var_at(0),
        1 => Expr::var_at(1),
        2 => Expr::var_at(2),
        3 => Expr::c(0),
        4 => Expr::c(1),
        5 => Expr::c(2),
        6 => Expr::c(u64::MAX),
        7 => Expr::c(u64::MAX - 1),
        _ => Expr::c(1u64 << 63),
    }
}

/// Shift amounts. **63, 64 and 65 are the point**: `Expr::eval_at` masks the shift, so 64 is the
/// identity and not zero, and no shift above 63 occurs anywhere in `tier5_proofs.rs`.
const SHIFTS: [u32; 8] = [0, 1, 31, 32, 62, 63, 64, 65];
const MASKS: [u64; 5] = [0, 1, 0x0F, u64::MAX >> 1, u64::MAX];
/// `0` is the `DivByZero` shape; `1` collapses every value to zero; `u64::MAX` is the identity above.
const MODS: [u64; 5] = [0, 1, 2, 7, u64::MAX];

/// Ten ways to combine two leaves — every operator the DSL has, plus the two projections so single
/// leaves appear in their own right.
const COMBINERS: u64 = 10;
fn combine(a: Expr, b: Expr, k: u64, s: u64) -> Expr {
    match k % COMBINERS {
        0 => a,
        1 => b,
        2 => a.add(b),
        3 => a.sub(b),
        4 => a.mul(b),
        5 => a.shl(SHIFTS[s as usize % SHIFTS.len()]),
        6 => a.shr(SHIFTS[s as usize % SHIFTS.len()]),
        7 => a.and(MASKS[s as usize % MASKS.len()]),
        8 => a.or(MASKS[s as usize % MASKS.len()]),
        _ => a.rem(MODS[s as usize % MODS.len()]),
    }
}

/// The expression sample: an inner combination of two leaves, combined again with a third leaf.
/// Depth 3, which is enough for a fault in a subterm to be masked by an outer operator — the case
/// A1's per-node walk exists for.
const EXPRS: u64 = LEAVES * LEAVES * COMBINERS * LEAVES * COMBINERS; // 9*9*10*9*10 = 72_900
fn expr_of(i: u64) -> Expr {
    let inner = combine(
        leaf(i),
        leaf(i / LEAVES),
        i / (LEAVES * LEAVES),
        i / (LEAVES * LEAVES * COMBINERS),
    );
    combine(
        inner,
        leaf(i / (LEAVES * LEAVES * COMBINERS)),
        i / (LEAVES * LEAVES * COMBINERS * LEAVES),
        i / 7,
    )
}

/// Ten proposition shapes: every comparison and every connective.
const PROPS: u64 = 10;
fn prop_of(i: u64) -> Prop {
    let a = expr_of(i);
    let b = expr_of(i / 13 + 1);
    match (i / 3) % PROPS {
        0 => Prop::Le(a, b),
        1 => Prop::Lt(a, b),
        2 => Prop::Ge(a, b),
        3 => Prop::Gt(a, b),
        4 => Prop::Eq(a, b),
        5 => Prop::Ne(a, b),
        6 => Prop::And(Box_le(a, b), Box_ge(expr_of(i / 5), expr_of(i / 11 + 2))),
        7 => Prop::Or(Box_lt(a, b), Box_gt(expr_of(i / 5), expr_of(i / 11 + 2))),
        8 => Prop::Not(Box::new(Prop::Eq(a, b))),
        _ => Prop::Implies(Box_le(a, b), Box_le(expr_of(i / 5), expr_of(i / 11 + 2))),
    }
}

#[allow(non_snake_case)]
fn Box_le(a: Expr, b: Expr) -> Box<Prop> {
    Box::new(Prop::Le(a, b))
}
#[allow(non_snake_case)]
fn Box_lt(a: Expr, b: Expr) -> Box<Prop> {
    Box::new(Prop::Lt(a, b))
}
#[allow(non_snake_case)]
fn Box_ge(a: Expr, b: Expr) -> Box<Prop> {
    Box::new(Prop::Ge(a, b))
}
#[allow(non_snake_case)]
fn Box_gt(a: Expr, b: Expr) -> Box<Prop> {
    Box::new(Prop::Gt(a, b))
}

/// Six three-variable boxes, small enough to enumerate exhaustively and positioned where the
/// arithmetic breaks: at zero, at `u64::MAX`, and at the sign bit.
const DOMS: u64 = 6;
fn doms_of(i: u64) -> Vec<Iv> {
    match i % DOMS {
        0 => vec![Iv::new(0, 2), Iv::new(0, 2), Iv::new(0, 2)],
        1 => vec![Iv::new(1, 3), Iv::new(2, 2), Iv::new(0, 1)],
        2 => vec![Iv::new(0, 0), Iv::new(u64::MAX - 2, u64::MAX), Iv::new(5, 6)],
        3 => vec![
            Iv::new(u64::MAX - 1, u64::MAX),
            Iv::new(0, 2),
            Iv::new(u64::MAX, u64::MAX),
        ],
        4 => vec![
            Iv::new(1 << 62, (1 << 62) + 2),
            Iv::new(0, 1),
            Iv::new(3, 3),
        ],
        _ => vec![Iv::new(7, 8), Iv::new(0, 0), Iv::new(1, 2)],
    }
}

/// How many `(shape, domain)` pairs each property walks. The stride below multiplies by a number
/// coprime with `EXPRS` so the walk visits distinct shapes rather than a repeating cycle.
const WALK: u64 = 9_000;
const STRIDE: u64 = 7_919; // prime, and not a factor of EXPRS

fn index(step: u64) -> u64 {
    step.wrapping_mul(STRIDE) % EXPRS
}

/// Verdict tallies, so a property proved over a sample where one verdict never occurred says so.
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
    fn all_three(&self) -> bool {
        self.proven > 0 && self.refuted > 0 && self.unknown > 0
    }
    fn describe(&self) -> String {
        format!("{}/{}/{} (proven/refuted/unknown)", self.proven, self.refuted, self.unknown)
    }
}

// ── A1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a1_the_computed_interval_contains_every_value_at_every_node() {
    // THE ANCHOR, and the lemma every tier-5 `Proven` in this workspace rests on.
    //
    // Checked at EVERY SUB-EXPRESSION, not only at the root. An under-approximation deep in a term
    // can be swallowed by an outer operator that widens to the full domain — `Iv::shr`'s was, in
    // exactly that way — and a root-only check would then report the expression as sound while the
    // node that computed it was not.
    //
    // The predicate is deliberately NOT "the interval is tight". Widening is legal and costs only
    // precision. Narrowing is the defect, and this is what narrowing looks like from outside.
    let mut nodes_checked = 0u64;
    let mut points_checked = 0u64;
    let v = for_all_in(0, WALK - 1, |step| {
        let i = index(step);
        let e = expr_of(i);
        let doms = doms_of(step);
        let mut terms = Vec::new();
        subterms(&e, &mut terms);
        terms.iter().all(|sub| {
            let iv = interval_of(&doms, sub);
            assignments(&doms).iter().all(|xs| iv.contains(eval(sub, xs)))
        })
    });
    assert!(
        v.is_proven_nonvacuous(),
        "A1 FAILED — the abstraction UNDER-APPROXIMATES. A missing value lets the three-valued \
         comparison read True where the truth is mixed, and every tier-5 Proven in this workspace \
         becomes a claim nothing checked: {v:?}"
    );

    // Non-vacuity that matters more than the case count: real nodes over real points. A sample whose
    // boxes were empty would satisfy the property above without evaluating anything.
    for step in 0..WALK {
        let e = expr_of(index(step));
        let doms = doms_of(step);
        let mut terms = Vec::new();
        subterms(&e, &mut terms);
        nodes_checked += terms.len() as u64;
        points_checked += (terms.len() * assignments(&doms).len()) as u64;
    }
    assert!(nodes_checked > 20_000, "only {nodes_checked} nodes were examined");
    assert!(points_checked > 100_000, "only {points_checked} points were examined");

    // And the shape that was wrong, pinned by name so a regression names itself. `wrapping_shr`
    // masks the shift amount: `x >> 64` is `x`. An abstraction that returns [0, 0] here is not
    // imprecise, it is wrong, and it produced `Proven` for `x >> 64 == 0` over the domain {5}.
    //
    // The expected answer comes from the ORACLE at each `k`, not from a list written by hand — which
    // is not fastidiousness. The first draft of this block asserted that `x >> k == 0` must never be
    // proven for every `k` in the list, and `127 % 64 == 63`, so `5 >> 127` really is 0 and the
    // engine was right. An expectation table would have been "corrected" by weakening the assertion;
    // the oracle corrects it by computing the answer.
    for k in [64u32, 65, 66, 96, 127, 128, 129, 191, 192, u32::MAX] {
        let e = Expr::var().shr(k);
        for x in [0u64, 1, 5, 1 << 63, u64::MAX] {
            let iv = interval_of(&[Iv::point(x)], &e);
            assert!(
                iv.contains(eval(&e, &[x])),
                "A1: shr({k}) at x={x} — {} is not in {iv:?}",
                eval(&e, &[x])
            );
        }
        let claim = Prop::Eq(Expr::var().shr(k), Expr::c(0));
        let truth = holds(&claim, &[5]);
        let verdict = prove_forall_n(&[Iv::point(5)], &claim);
        // The domain is one point, so the engine has no room for an honest `Unknown` about which way
        // the property goes — whatever it decides must be what the oracle says.
        match (&verdict, truth) {
            (SymVerdict::Proven, false) => panic!(
                "A1: `x >> {k} == 0` is FALSE at x = 5 (the value is {}) and was PROVEN",
                eval(&e, &[5])
            ),
            (SymVerdict::Refuted { .. }, true) => panic!(
                "A1: `x >> {k} == 0` is TRUE at x = 5 and was REFUTED — the witness is spurious"
            ),
            _ => {}
        }
    }
    // The k values in the list must straddle both answers, or the loop is one branch with a dead
    // partner — the shape of check this workspace has caught nine times.
    let zeroing = [64u32, 65, 66, 96, 127, 128, 129, 191, 192, u32::MAX]
        .iter()
        .filter(|&&k| 5u64.wrapping_shr(k) == 0)
        .count();
    assert!(
        zeroing > 0 && zeroing < 10,
        "the shift list must contain both k where `x >> k == 0` holds and k where it does not; \
         {zeroing} of 10 zero out"
    );
}

// ── A2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a2_a_proven_verdict_is_true_over_the_shapes_the_s_series_cannot_reach() {
    // S1 asks the same question over a sample of 20 expression shapes with no shift above 63 and no
    // constant above 5. Both defects this file found live outside that sample, so this is the same
    // property with the domain hole closed rather than a duplicate of it.
    let mut seen = Seen::default();
    let v = for_all_in(0, WALK - 1, |step| {
        let doms = doms_of(step);
        let p = prop_of(index(step));
        match prove_forall_n(&doms, &p) {
            SymVerdict::Proven => assignments(&doms).iter().all(|xs| holds(&p, xs)),
            SymVerdict::Refuted { witness } => {
                witness.len() == doms.len()
                    && witness.iter().zip(&doms).all(|(x, d)| d.contains(*x))
                    && !holds(&p, &witness)
            }
            SymVerdict::Unknown => true,
        }
    });
    assert!(
        v.is_proven_nonvacuous(),
        "A2 FAILED — a verdict was false or a witness was spurious: {v:?}"
    );

    for step in 0..WALK {
        seen.note(&prove_forall_n(&doms_of(step), &prop_of(index(step))));
    }
    assert!(
        seen.all_three(),
        "A2 is vacuous — verdicts were {}; all three must occur or 'never wrong' is being satisfied \
         by an engine that never decides",
        seen.describe()
    );

    // The affine-overflow shape, pinned by name. `(x * u64::MAX) * u64::MAX` needs a coefficient of
    // ~3.4e38 against an i128::MAX of ~1.7e38. Unchecked, it panicked under debug-assertions and
    // wrapped NEGATIVE in release, which made `bounds` report a maximum of 0 for a form whose values
    // are positive, and `a - b <= 0 everywhere` came back True.
    let blown = Expr::var().mul(Expr::c(u64::MAX)).mul(Expr::c(u64::MAX));
    let claim = Prop::Le(blown, Expr::c(0));
    let verdict = prove_forall_n(&[Iv::new(0, 3)], &claim);
    assert_ne!(
        verdict, SymVerdict::Proven,
        "A2: `(x * MAX) * MAX <= 0` is false at x = 1 (the product wraps to 1) and must not be proven"
    );
    // ...and it is genuinely false there, by the oracle.
    let e2 = Expr::var().mul(Expr::c(u64::MAX)).mul(Expr::c(u64::MAX));
    assert_eq!(eval(&e2, &[1]), 1, "(1 * MAX) * MAX wraps to 1");
    assert!(!holds(&Prop::Le(e2, Expr::c(0)), &[1]));
}

// ── A3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a3_widening_the_domain_can_only_widen_the_interval() {
    // Monotonicity. `prove_forall_refine` proves a property by NARROWING the box and reusing these
    // same transfer functions on the halves; if a narrower box could ever produce a WIDER interval,
    // a sub-box could be decided on an abstraction that does not correspond to it, and the
    // recombination of the two halves would be unsound.
    //
    // Stated as containment of intervals rather than of verdicts, because that is the level the
    // property actually lives at.
    let v = for_all_in(0, WALK - 1, |step| {
        let e = expr_of(index(step));
        let inner = doms_of(step);
        // A strictly wider box: each variable's interval grown by one at each end where it can be.
        let outer: Vec<Iv> = inner
            .iter()
            .map(|d| Iv::new(d.lo.saturating_sub(1), d.hi.saturating_add(1)))
            .collect();
        let (a, b) = (interval_of(&inner, &e), interval_of(&outer, &e));
        // Every variable's inner interval really is inside the outer one, so the premise holds...
        inner
            .iter()
            .zip(&outer)
            .all(|(i, o)| o.contains(i.lo) && o.contains(i.hi))
            // ...and the conclusion: the inner result is inside the outer result.
            && b.contains(a.lo)
            && b.contains(a.hi)
    });
    assert!(v.is_proven_nonvacuous(), "A3 FAILED — the abstraction is not monotone: {v:?}");
}

// ── A4 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a4_bisecting_a_box_loses_no_point_and_no_value() {
    // The single step `prove_forall_refine` takes: split the widest variable at its midpoint and
    // prove each half. "The property holds on the whole box iff it holds on both halves" is only
    // true if the halves COVER the box — an off-by-one at the seam (`[lo, mid]` and `[mid, hi]`, or
    // `[mid + 2, hi]`) would silently exclude a value, and the excluded value is at the midpoint,
    // which is nowhere near the endpoints anyone inspects.
    //
    // Checked directly on the domain rather than through a verdict, so a seam defect is visible even
    // where the property happens to hold on both sides of it.
    let v = for_all_in_deciding(0, WALK - 1, |step| {
        let e = expr_of(index(step));
        let doms = doms_of(step);
        // Split variable 0, the way `refine` does.
        let d = doms[0];
        if d.lo == d.hi {
            // DECLARED, not passed: a point cannot be bisected — `refine` probes instead — so there
            // is no seam here to get wrong. Returned as `true` this was indistinguishable from a
            // checked seam, and a sample that had drifted to all-points would have read as `WALK`
            // healthy cases while never splitting anything.
            return None;
        }
        let mid = d.lo + (d.hi - d.lo) / 2;
        let mut left = doms.clone();
        left[0] = Iv::new(d.lo, mid);
        let mut right = doms.clone();
        right[0] = Iv::new(mid + 1, d.hi);

        let whole_iv = interval_of(&doms, &e);
        let (liv, riv) = (interval_of(&left, &e), interval_of(&right, &e));
        // No point is lost at the seam...
        Some(
            (d.lo..=d.hi).all(|x| left[0].contains(x) || right[0].contains(x))
            // ...no point belongs to both, so the split is a partition...
            && (d.lo..=d.hi).all(|x| !(left[0].contains(x) && right[0].contains(x)))
            // ...and each half's abstraction is inside the whole's, which is what lets a proof on
            // both halves be combined into a proof on the box.
            && whole_iv.contains(liv.lo)
            && whole_iv.contains(liv.hi)
            && whole_iv.contains(riv.lo)
            && whole_iv.contains(riv.hi),
        )
    });
    assert!(v.is_proven_nonvacuous(), "A4 FAILED — bisection is not a partition: {v:?}");
    // Both sides of the decline must occur, and the SPLITTABLE side must dominate. A sample whose
    // boxes had all collapsed to points would satisfy the property above by never testing a seam;
    // the engine now reports that as `decided`, so it is an assertion rather than an audit.
    assert!(
        v.decided() > WALK / 2 && v.skipped() > 0,
        "A4 is not exercising bisection: {} boxes split, {} were points, out of {WALK}",
        v.decided(),
        v.skipped()
    );
}

// ── A5 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a5_refinement_never_contradicts_and_its_decisions_are_true() {
    // Two engines with one name. Refinement may turn `Unknown` into a decision — that is what it is
    // for — but a `Proven` against a `Refuted` would mean whichever entry point a caller happened to
    // reach for decided the answer.
    let mut improved = 0usize;
    let v = for_all_in(0, WALK - 1, |step| {
        let doms = doms_of(step);
        let p = prop_of(index(step));
        let plain = prove_forall_n(&doms, &p);
        [0u32, 1, 5, 40].iter().all(|&budget| {
            let refined = prove_forall_refine(&doms, &p, budget);
            match (&plain, &refined) {
                (SymVerdict::Proven, SymVerdict::Refuted { .. })
                | (SymVerdict::Refuted { .. }, SymVerdict::Proven) => false,
                (_, SymVerdict::Proven) => assignments(&doms).iter().all(|xs| holds(&p, xs)),
                (_, SymVerdict::Refuted { witness }) => {
                    witness.iter().zip(&doms).all(|(x, d)| d.contains(*x)) && !holds(&p, witness)
                }
                _ => true,
            }
        })
    });
    assert!(v.is_proven_nonvacuous(), "A5 FAILED — the two engines disagree: {v:?}");

    for step in 0..WALK {
        let doms = doms_of(step);
        let p = prop_of(index(step));
        if prove_forall_n(&doms, &p) == SymVerdict::Unknown
            && prove_forall_refine(&doms, &p, 40) != SymVerdict::Unknown
        {
            improved += 1;
        }
    }
    assert!(
        improved > 0,
        "refinement decided nothing the plain analysis could not — A5 is a comparison of one engine \
         with itself"
    );
}

// ── A6 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a6_faults_agree_with_an_independently_written_checked_evaluator() {
    // `prove_no_overflow` is the automatic property — the caller states no invariant, so it is the
    // one most likely to be trusted without being read. `fault_at` is its point-wise counterpart and
    // the thing that confirms a witness is genuine.
    //
    // The referee is `checked` above, written from the five `Fault` doc comments rather than from
    // `Expr::eval_checked`. That distinction is the whole value of the property: comparing
    // `eval_checked` against itself would have stayed green while it disagreed with `eval_at` about
    // what a wide right shift means, which is precisely what it was doing.
    let mut seen = Seen::default();
    let v = for_all_in(0, WALK - 1, |step| {
        let e = expr_of(index(step));
        let doms = doms_of(step);
        let point_agreement = assignments(&doms)
            .iter()
            .all(|xs| fault_at(&e, xs) == checked(&e, xs).err());
        let verdict_agreement = match prove_no_overflow(&doms, &e) {
            SymVerdict::Proven => assignments(&doms).iter().all(|xs| checked(&e, xs).is_ok()),
            SymVerdict::Refuted { witness } => {
                witness.iter().zip(&doms).all(|(x, d)| d.contains(*x))
                    && checked(&e, &witness).is_err()
            }
            SymVerdict::Unknown => true,
        };
        point_agreement && verdict_agreement
    });
    assert!(v.is_proven_nonvacuous(), "A6 FAILED: {v:?}");

    for step in 0..WALK {
        seen.note(&prove_no_overflow(&doms_of(step), &expr_of(index(step))));
    }
    assert!(
        seen.proven > 0 && seen.refuted > 0,
        "A6 sample never both proved and refuted ({}) — one of the two branches above did no work",
        seen.describe()
    );

    // The documented imprecision, pinned so a future "improvement" cannot quietly invent a fault:
    // `x - x` never underflows and the interval domain cannot see it.
    let xx = Expr::var().sub(Expr::var());
    assert_eq!(prove_no_overflow(&[Iv::new(0, 10)], &xx), SymVerdict::Unknown);
    assert!(assignments(&[Iv::new(0, 10)]).iter().all(|xs| checked(&xx, xs).is_ok()));
}

// ── A7 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a7_prove_forall_is_prove_forall_n_on_exactly_one_variable() {
    // A public entry point that nothing in this workspace had ever called. It is one line — it wraps
    // its argument in a slice and delegates — which is exactly the shape of code that gets a swapped
    // or dropped argument and never hears about it, because a one-line function reads as obviously
    // right.
    //
    // Quantified over the whole sample, and over both domain endpoints, rather than spot-checked.
    let v = for_all_in(0, WALK - 1, |step| {
        let p = prop_of(index(step));
        let d = doms_of(step)[0];
        prove_forall(d, &p) == prove_forall_n(&[d], &p)
    });
    assert!(v.is_proven_nonvacuous(), "A7 FAILED — the convenience wrapper is not the thing: {v:?}");

    // And the delegation is over the domain it was GIVEN, not some other one. A wrapper that passed
    // `Iv::full()` would agree with `prove_forall_n(&[Iv::full()], ..)` and disagree with nothing
    // above unless the domain is what decides the verdict — so here is a property where it is.
    let bounded = Prop::Le(Expr::var(), Expr::c(10));
    assert_eq!(prove_forall(Iv::new(0, 10), &bounded), SymVerdict::Proven);
    assert_ne!(
        prove_forall(Iv::new(0, 11), &bounded),
        SymVerdict::Proven,
        "A7: the wrapper must use the domain it was handed"
    );
    assert!(!holds(&bounded, &[11]));
}

// ── A8 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a8_every_proven_inductive_invariant_survives_running_the_machine() {
    // S6 checks one machine. The inductive checker's two conditions are the classic ones, which is
    // exactly why an error in it looks correct — so this runs a FAMILY: every combination of start
    // state, step size, guard bound and invariant bound below. Each machine that the engine proves is
    // then EXECUTED, and the invariant must hold at every state actually visited.
    const A8_MACHINES: u64 = 4 * 4 * 12 * 16;
    let v = for_all_in_deciding(0, A8_MACHINES - 1, |i| {
        let start = i % 4;
        let step = 1 + (i / 4) % 4;
        let bound = (i / 16) % 12;
        let inv_bound = (i / 192) % 16;
        let guard = Prop::Lt(Expr::var(), Expr::c(bound));
        let transition = [Expr::var().add(Expr::c(step))];
        let invariant = Prop::Le(Expr::var(), Expr::c(inv_bound));
        let verdict = prove_inductive(
            &[Iv::new(start, start)],
            &guard,
            &transition,
            &invariant,
            &[Iv::new(0, 64)],
            24,
        );
        if verdict != SymVerdict::Proven {
            // DECLARED to the engine. No claim was made about this machine, so there is nothing to
            // referee — but returned as `true` it was arithmetically identical to a machine that was
            // proven AND survived being run. An engine that had stopped proving anything would have
            // reported `Proven { cases: 3072 }` here with the referee never once executing.
            return None;
        }
        // RUN it. 200 steps is far past every guard bound here, so the exit is exercised too.
        let mut x = start;
        if !holds(&invariant, &[x]) {
            return Some(false); // initiation was not actually checked
        }
        for _ in 0..200 {
            if !holds(&guard, &[x]) {
                break;
            }
            x = eval(&transition[0], &[x]);
            if !holds(&invariant, &[x]) {
                return Some(false); // consecution was not actually checked
            }
        }
        Some(true)
    });
    assert!(
        v.is_proven_nonvacuous(),
        "A8 FAILED — an invariant the engine proved is broken by running the machine: {v:?}"
    );

    // Both outcomes must occur. A checker that proved every machine would satisfy the property above
    // only by luck, and one that proved none would satisfy it vacuously. This was a hand-written
    // second sweep that re-ran `prove_inductive` over the whole family; the deciding combinator
    // reports the same two numbers from the sweep that already happened, so the audit cannot drift
    // away from the proof it is auditing — and the machine family is solved once rather than twice.
    assert_eq!(
        v.enumerated(),
        A8_MACHINES,
        "A8: every machine must come back either decided or declined"
    );
    assert!(
        v.decided() > 100 && v.skipped() > 100,
        "A8 is one-sided: {} proven, {} not — the referee ran on {} machines and the control branch \
         on {}",
        v.decided(),
        v.skipped(),
        v.decided(),
        v.skipped()
    );
}

// ── A9 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a9_a_reversed_interval_is_swapped_and_the_two_engines_disagree_about_that() {
    // `Iv::new` documents itself as "the interval [lo, hi] (swapped if given out of order)". So the
    // transposed-arguments typo — the single commonest one there is — means OPPOSITE things in the
    // two engines of this crate:
    //
    //   tier 4: `for_all_in(10, 5, ..)` enumerates nothing and returns `Proven { cases: 0 }`, which
    //           `is_vacuous` catches and `is_proven_nonvacuous` refuses.
    //   tier 5: `prove_forall(Iv::new(10, 5), ..)` proves over [5, 10] — a real proof, over a domain
    //           the caller did not ask for, with no flag of any kind.
    //
    // Neither is a defect against its own documentation. The pair is a trap, and it is pinned here so
    // it is a known fact rather than a discovery someone makes during an incident.
    let v = for_all_in(0, 200, |d| {
        let lo = 1000u64;
        let hi = lo - d - 1; // strictly below lo
        let iv = Iv::new(lo, hi);
        // Swapped, not empty: the interval is [hi, lo] and contains both ends and everything between.
        iv.lo == hi && iv.hi == lo && iv.contains(hi) && iv.contains(lo) && iv.contains(hi + d / 2)
            // And the tier-4 combinator with the same transposition enumerates nothing.
            && for_all_in(lo, hi, |_| false).is_vacuous()
    });
    assert!(v.is_proven_nonvacuous(), "A9 FAILED: {v:?}");

    // The consequence, stated as a verdict rather than as a shape: a property FALSE on [5, 10] is
    // refuted by the reversed interval, because the engine really did examine [5, 10].
    let below_three = Prop::Lt(Expr::var(), Expr::c(3));
    assert_ne!(
        prove_forall(Iv::new(10, 5), &below_three),
        SymVerdict::Proven,
        "A9: the reversed interval must be the real domain [5, 10], on which `x < 3` is false"
    );
    assert!(!holds(&below_three, &[5]));
    // ...while the tier-4 transposition proves nothing at all and says so.
    let tier4 = for_all_in(10, 5, |x| x < 3);
    assert!(tier4.is_proven() && tier4.is_vacuous() && !tier4.is_proven_nonvacuous());

    // A point interval is not reversed and must still be a real domain of exactly one value.
    assert_eq!(Iv::new(77, 77), Iv::point(77));
    assert_eq!(prove_forall(Iv::point(77), &Prop::Eq(Expr::var(), Expr::c(77))), SymVerdict::Proven);
}

// ── A10 ──────────────────────────────────────────────────────────────────────────────────────────

/// One machine of the two-variable family: `(x0, y0, guard_x, guard_y, step_x, step_y, inv_x, inv_y)`.
fn machine_of(i: u64) -> (u64, u64, u64, u64, u64, u64, u64, u64) {
    (
        i % 3,
        (i / 3) % 3,
        i % 13,
        (i / 13) % 13,
        (i / 169) % 3,
        (i / 507) % 3,
        (i / 1521) % 14,
        (i / 21294) % 14,
    )
}

/// The guard, transition and invariant of machine `i`. Every one is a conjunction of
/// `variable vs constant` comparisons, which is precisely the fragment `assume_narrow` acts on.
fn system_of(i: u64) -> (Prop, [Expr; 2], Prop) {
    let (_, _, gb, yb, sx, sy, ix, iy) = machine_of(i);
    (
        Prop::And(
            Box::new(Prop::Lt(Expr::var_at(0), Expr::c(gb))),
            Box::new(Prop::Le(Expr::var_at(1), Expr::c(yb))),
        ),
        [
            Expr::var_at(0).add(Expr::c(sx)),
            Expr::var_at(1).add(Expr::c(sy)),
        ],
        Prop::And(
            Box::new(Prop::Le(Expr::var_at(0), Expr::c(ix))),
            Box::new(Prop::Le(Expr::var_at(1), Expr::c(iy))),
        ),
    )
}

/// The state box every machine below is declared over.
const STATE_LIMIT: u64 = 12;

fn is_proven_inductive(i: u64) -> bool {
    let (x0, y0, ..) = machine_of(i);
    let (guard, transition, invariant) = system_of(i);
    prove_inductive(
        &[Iv::point(x0), Iv::point(y0)],
        &guard,
        &transition,
        &invariant,
        &[Iv::new(0, STATE_LIMIT), Iv::new(0, STATE_LIMIT)],
        40,
    ) == SymVerdict::Proven
}

#[test]
fn proof_a10_a_two_variable_invariant_holds_over_the_whole_reachable_set() {
    // A8 runs one trajectory of a one-variable counter. Real invariants are relational and the state
    // space branches, so this referees against the **reachable set**: breadth-first from the initial
    // state, following the guard, requiring the invariant at every state the machine can get to.
    //
    // It is also the only property in this crate that exercises `assume_narrow` — the Phase-G move
    // that assumes `invariant AND guard` by narrowing the state box and proves preservation on the
    // narrowed region. A conjunction of `variable vs constant` comparisons is exactly what that code
    // path acts on, and it is what every machine here is built from. Nothing had reached it with more
    // than one variable, and with one variable the narrowing has nothing to get wrong.
    let v = for_all_in_deciding(0, 39_999, |i| {
        if !is_proven_inductive(i) {
            // DECLARED. No claim was made about this machine, so there is nothing to referee. As a
            // bare `true` this was the single most expensive blind spot in the file: 40,000 skips
            // report as 40,000 healthy cases, and `assume_narrow` — the Phase-G path this proof
            // exists to exercise — would never have been entered.
            return None;
        }
        let (x0, y0, ..) = machine_of(i);
        let (guard, transition, invariant) = system_of(i);
        let mut seen = vec![(x0, y0)];
        let mut queue = vec![(x0, y0)];
        while let Some((x, y)) = queue.pop() {
            if !holds(&invariant, &[x, y]) {
                return Some(false);
            }
            if !holds(&guard, &[x, y]) {
                continue;
            }
            let (nx, ny) = (eval(&transition[0], &[x, y]), eval(&transition[1], &[x, y]));
            // A successor outside the declared state box is outside what the engine was asked about
            // — the module makes `state_doms` the caller's obligation, and following it would referee
            // a claim nobody made.
            if nx > STATE_LIMIT || ny > STATE_LIMIT {
                continue;
            }
            if !seen.contains(&(nx, ny)) {
                seen.push((nx, ny));
                queue.push((nx, ny));
            }
        }
        Some(true)
    });
    assert!(
        v.is_proven_nonvacuous(),
        "A10 FAILED — a proven two-variable invariant is broken somewhere in the reachable set: {v:?}"
    );

    // The skip is now a number the engine reports. This was a hand-written census that ran
    // `is_proven_inductive` over all 40,000 machines a SECOND time purely to count them — the same
    // 40,000 inductive proofs, solved twice, with nothing tying the second sweep to the first. The
    // deciding combinator reports the split from the sweep that actually refereed.
    assert_eq!(
        v.enumerated(),
        40_000,
        "A10: every machine must come back either decided or declined"
    );
    assert!(
        v.decided() > 500 && v.skipped() > 500,
        "A10 is one-sided: {} machines proven, {} not — the referee ran on {} of them and the rest \
         were declined",
        v.decided(),
        v.skipped(),
        v.decided()
    );
}

// ── A11 ──────────────────────────────────────────────────────────────────────────────────────────

const SHIFTS4: [u32; 6] = [0, 1, 32, 63, 64, 65];
const MASKS4: [u64; 4] = [0, 1, 0xFF, u64::MAX];
const MODS4: [u64; 4] = [0, 1, 3, u64::MAX];

fn leaf4(i: u64) -> Expr {
    match i % 8 {
        0 => Expr::var_at(0),
        1 => Expr::var_at(1),
        2 => Expr::var_at(2),
        3 => Expr::var_at(3),
        4 => Expr::c(0),
        5 => Expr::c(1),
        6 => Expr::c(u64::MAX),
        _ => Expr::c(1u64 << 63),
    }
}

fn build4(i: u64, d: u32) -> Expr {
    if d == 0 {
        return leaf4(i);
    }
    let a = build4(i / 3 + 1, d - 1);
    match i % 9 {
        0 => a.add(build4(i / 5 + 2, d - 1)),
        1 => a.sub(build4(i / 5 + 2, d - 1)),
        2 => a.mul(build4(i / 5 + 2, d - 1)),
        3 => a.shl(SHIFTS4[(i / 7) as usize % SHIFTS4.len()]),
        4 => a.shr(SHIFTS4[(i / 7) as usize % SHIFTS4.len()]),
        5 => a.and(MASKS4[(i / 11) as usize % MASKS4.len()]),
        6 => a.or(MASKS4[(i / 11) as usize % MASKS4.len()]),
        7 => a.rem(MODS4[(i / 11) as usize % MODS4.len()]),
        _ => leaf4(i),
    }
}

/// Four-variable boxes, each small enough to enumerate whole and each positioned where the
/// arithmetic breaks: at zero, at `u64::MAX`, and at the sign bit.
fn doms4(i: u64) -> Vec<Iv> {
    match i % 4 {
        0 => vec![Iv::new(0, 1), Iv::new(0, 1), Iv::new(0, 1), Iv::new(0, 1)],
        1 => vec![
            Iv::new(u64::MAX - 1, u64::MAX),
            Iv::new(0, 1),
            Iv::point(1 << 63),
            Iv::new(2, 3),
        ],
        2 => vec![Iv::new(5, 6), Iv::point(0), Iv::new(0, 1), Iv::point(u64::MAX)],
        _ => vec![Iv::point(1 << 62), Iv::new(0, 1), Iv::new(7, 8), Iv::new(0, 1)],
    }
}

#[test]
fn proof_a11_the_soundness_lemma_holds_at_four_variables_and_depth_five() {
    // A1's claim, pushed out to where the shape of the expression stops being something a reader can
    // hold in their head. Depth five means a subterm's interval passes through up to five transfer
    // functions before reaching the root, and several of those widen to the whole domain — which is
    // exactly how `Iv::shr`'s under-approximation stayed invisible to a root-only check.
    let v = for_all_in(0, 19_999, |i| {
        let e = build4(i, 5);
        let doms = doms4(i);
        let mut terms = Vec::new();
        subterms(&e, &mut terms);
        terms.iter().all(|sub| {
            let iv = interval_of(&doms, sub);
            assignments(&doms).iter().all(|xs| iv.contains(eval(sub, xs)))
        })
    });
    assert!(
        v.is_proven_nonvacuous(),
        "A11 FAILED — the abstraction under-approximates at depth: {v:?}"
    );

    let mut nodes = 0u64;
    for i in 0..20_000u64 {
        let e = build4(i, 5);
        let mut terms = Vec::new();
        subterms(&e, &mut terms);
        nodes += terms.len() as u64;
    }
    assert!(nodes > 150_000, "only {nodes} nodes were examined — the sample is not deep");
}

// ── A12 ──────────────────────────────────────────────────────────────────────────────────────────

/// The refinement sample: correlated propositions over four variables, which is where a
/// non-relational interval domain needs splitting to decide anything at all.
fn refine_case(i: u64) -> (Prop, Vec<Iv>) {
    let a = Expr::var_at(0).add(Expr::var_at(1));
    let b = Expr::var_at(2).mul(Expr::c(1 + i % 4));
    let p = match i % 5 {
        0 => Prop::Le(a, b),
        1 => Prop::Lt(a.shr(1), b),
        2 => Prop::Ge(a.and(0xFF), b.rem(1 + i % 7)),
        3 => Prop::Eq(a.sub(Expr::var_at(0)), Expr::var_at(1)),
        _ => Prop::Ne(a.or(1), Expr::c(0)),
    };
    (
        p,
        vec![
            Iv::new(0, 3 + i % 5),
            Iv::new(0, 2 + i % 4),
            Iv::new(0, 1 + i % 3),
            Iv::new(0, 1),
        ],
    )
}

const BUDGETS: [u32; 5] = [0, 7, 100, 5_000, u32::MAX];

#[test]
fn proof_a12_refinement_combines_both_halves_at_every_budget() {
    // `refine` splits the widest variable and proves each half, then combines: "the property holds on
    // the box iff it holds on both halves". The combination is one line, and a recursion that proved
    // the left and returned would be `Proven` for a property false on the right — with no symptom
    // anywhere, because the left half really was proven.
    //
    // The budgets run out to `u32::MAX`. Nothing else in this crate refines past 40, and the budget
    // is the only thing bounding the recursion.
    let v = for_all_in(0, 2_999, |i| {
        let (p, doms) = refine_case(i);
        BUDGETS.iter().all(|&budget| match prove_forall_refine(&doms, &p, budget) {
            SymVerdict::Proven => assignments(&doms).iter().all(|xs| holds(&p, xs)),
            SymVerdict::Refuted { witness } => {
                witness.iter().zip(&doms).all(|(x, d)| d.contains(*x)) && !holds(&p, &witness)
            }
            SymVerdict::Unknown => true,
        })
    });
    assert!(v.is_proven_nonvacuous(), "A12 FAILED — refinement decided something false: {v:?}");

    // `Unknown` is the arm that checks nothing, so an engine that answered `Unknown` throughout would
    // satisfy the property above without deciding anything.
    let mut decided = 0usize;
    for i in 0..3_000u64 {
        let (p, doms) = refine_case(i);
        for budget in BUDGETS {
            if prove_forall_refine(&doms, &p, budget) != SymVerdict::Unknown {
                decided += 1;
            }
        }
    }
    assert!(decided > 1_000, "only {decided} decisions — A12 is mostly Unknown and proves little");
}

// ── A13 ──────────────────────────────────────────────────────────────────────────────────────────

/// A contract whose precondition is a RANGE — the shape a component contract really takes, and the
/// one `assume_narrow` is written for. S7's generated propositions are mostly not box-shaped.
fn contract_of(i: u64) -> (Prop, Prop) {
    let lo = i % 7;
    let hi = lo + (i / 7) % 7;
    let k = (i / 49) % 11;
    let pre = Prop::And(
        Box::new(Prop::Ge(Expr::var_at(0), Expr::c(lo))),
        Box::new(Prop::Le(Expr::var_at(0), Expr::c(hi))),
    );
    let post = match (i / 539) % 4 {
        0 => Prop::Le(Expr::var_at(0), Expr::c(k)),
        1 => Prop::Ge(Expr::var_at(0).mul(Expr::c(2)), Expr::var_at(0)),
        2 => Prop::Lt(Expr::var_at(0).rem(1 + k), Expr::c(1 + k)),
        _ => Prop::Ne(Expr::var_at(0).add(Expr::c(1)), Expr::var_at(0)),
    };
    (pre, post)
}

#[test]
fn proof_a13_a_box_expressible_contract_is_exactly_its_implication() {
    // The implication DIRECTION is the thing to pin. `pre -> post` and `post -> pre` are both
    // well-typed, both compile, and differ only in which side is vacuously satisfied when the other
    // is unsatisfiable — so a swap yields a contract engine that passes nearly everything, and every
    // "the contract holds" line in the tree would be about the wrong claim.
    let v = for_all_in(0, 29_999, |i| {
        let (pre, post) = contract_of(i);
        let doms = [Iv::new(0, 10)];
        let contract = prove_contract(&doms, &pre, &post);
        if contract != prove_forall_n(&doms, &pre.clone().implies(post.clone())) {
            return false;
        }
        match contract {
            SymVerdict::Proven => assignments(&doms)
                .iter()
                .all(|xs| !holds(&pre, xs) || holds(&post, xs)),
            SymVerdict::Refuted { witness } => holds(&pre, &witness) && !holds(&post, &witness),
            SymVerdict::Unknown => true,
        }
    });
    assert!(v.is_proven_nonvacuous(), "A13 FAILED: {v:?}");

    let mut seen = Seen::default();
    for i in 0..30_000u64 {
        let (pre, post) = contract_of(i);
        seen.note(&prove_contract(&[Iv::new(0, 10)], &pre, &post));
    }
    assert!(
        seen.proven > 100 && seen.refuted > 100,
        "A13 is one-sided ({}) — a contract engine that only ever proves, or only ever refutes, would \
         satisfy the property above without deciding anything",
        seen.describe()
    );
}

// ── A14 ──────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_a14_full_is_the_top_element_every_widening_in_the_engine_falls_back_to() {
    // `Iv::full` was the ONE public function in this crate that no test called directly — reached
    // only transitively, as the value eight separate arms of `interval_of` widen to when they cannot
    // stay precise (a wrapping add, a non-contiguous mask, a shift out of range, an out-of-range
    // variable index). Its correctness is therefore load-bearing for soundness in exactly the cases
    // the abstraction has already given up on being precise about.
    //
    // A widening fallback that is not actually the whole domain is the worst shape this engine has:
    // it does not crash and it does not refute, it makes `prove_forall_n` answer `Proven` for a
    // property that is false at some concrete assignment the narrowed "top" excluded. Every tier-5
    // `Proven` in this workspace rests on it, and it was pinned by nothing.

    // 1. The contract, restated from the doc comment ("The whole `u64` domain, `[0, u64::MAX]`")
    //    rather than read off the implementation.
    let f = Iv::full();
    assert_eq!((f.lo, f.hi), (0, u64::MAX), "full() must be exactly [0, u64::MAX]");
    assert!(!f.is_empty(), "the top element cannot be the empty set");

    // 2. It contains EVERY u64. Asserted at both ends and across the interior — the ends are the
    //    half a narrowed `full` loses first, and the interior is what makes this more than a
    //    two-point check.
    let v = for_all_in(0, 20_000, |i| {
        // three families: the bottom, the top, and a stride that lands on high bit patterns.
        let a = i;
        let b = u64::MAX - i;
        let c = i.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        f.contains(a) && f.contains(b) && f.contains(c)
    });
    assert!(v.is_proven_nonvacuous(), "A14 FAILED — full() excludes a u64: {v:?}");

    // 3. It is the TOP element: every interval the engine can build is inside it. This is the
    //    property the eight widening sites actually depend on — `Iv::full()` is sound as a fallback
    //    only if nothing it replaces could have reached outside it.
    let v = for_all_in(0, 5_000, |i| {
        let lo = i.wrapping_mul(0xD6E8_FEB8_6659_FD93);
        let hi = lo.wrapping_add(i);
        let iv = Iv::new(lo, hi);
        // `new` normalises, so this is a non-empty interval; both its ends are inside top.
        f.contains(iv.lo) && f.contains(iv.hi) && !iv.is_empty()
    });
    assert!(v.is_proven_nonvacuous(), "A14 FAILED — an interval escapes full(): {v:?}");

    // 4. The soundness lemma AT a widening site, which is the point of the whole proof. `x << k` for
    //    a large `k` is one of the arms that widens; `interval_of` must return something containing
    //    the concrete value, and a narrowed `full` is exactly what would break it.
    //
    //    Every shift amount, over a domain that is itself the whole u64 range — so the abstraction
    //    has no choice but to go through its widening path.
    let v = for_all_in(0, 200, |k| {
        let e = Expr::var().shl(k as u32);
        let iv = interval_of(&[Iv::full()], &e);
        // whatever it returns must contain the concrete result at several assignments, including
        // the ends of the domain it was given.
        [0u64, 1, 2, 0x8000_0000_0000_0000, u64::MAX - 1, u64::MAX].iter().all(|&x| {
            let concrete = x.wrapping_shl(k as u32);
            iv.contains(concrete)
        })
    });
    assert!(
        v.is_proven_nonvacuous(),
        "A14 FAILED — a widened shift excludes its own concrete value: {v:?}"
    );

    // 5. Non-vacuity of 4: the sweep must actually REACH the widening arm, or it proved only that
    //    the precise path is precise. Counted, because "the fallback was exercised" is the one thing
    //    that makes the rest of this proof about `full` at all.
    let widened = (0..=200u64)
        .filter(|&k| interval_of(&[Iv::full()], &Expr::var().shl(k as u32)) == Iv::full())
        .count();
    assert!(
        widened > 0,
        "A14 is vacuous — no shift in the sweep reached the widening fallback, so `full()` was \
         never the answer and this proof did not test it"
    );

    // 6. And the engine must not be able to PROVE a false property over the top element. If `full`
    //    were narrowed, a domain that is supposed to be everything would exclude the counterexample
    //    and the engine would answer `Proven` — the false proof this whole file exists to prevent.
    assert_ne!(
        prove_forall_n(&[Iv::full()], &Prop::Lt(Expr::var(), Expr::c(u64::MAX))),
        SymVerdict::Proven,
        "x < u64::MAX is FALSE at x = u64::MAX; proving it means the domain lost its top end"
    );
    // ...while a property that is genuinely true over the whole domain still proves, or the guard
    // above is satisfied by an engine that simply stopped proving anything.
    assert_eq!(
        prove_forall_n(&[Iv::full()], &Prop::Le(Expr::var(), Expr::c(u64::MAX))),
        SymVerdict::Proven,
        "x <= u64::MAX is true everywhere and must still be provable"
    );
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! SOUNDNESS OF THE VARIABLE-BY-VARIABLE BITWISE EXTENSION, AND OF THE TWO NEW DECISION RULES.
//!
//! Three things were added to `symbolic.rs` so that a function LIFTED FROM REAL MIR could be
//! verified at all (`synthyrion_vlift`). Each one can only do damage in one direction — by producing a
//! `Proven` that is not true — and each is checked here against ground truth rather than argued for
//! in a comment:
//!
//!   1. **`Expr::AndE`/`OrE`/`XorE`/`ShlE`/`ShrE`** — variable-by-variable bitwise and shift nodes,
//!      with new interval transfer functions. The soundness contract is
//!      [`interval_of`](synthyrion_verify::symbolic::interval_of)'s: the interval must CONTAIN every value
//!      the expression can take. A narrower interval is the one direction that produces a false
//!      proof, and nothing downstream re-derives it.
//!   2. **`bitwise_dominates`** — the structural rule that decides `x & y <= x` and friends, which
//!      no interval can see.
//!   3. **`entails`** — the structural rule that decides `P -> P` and its weakening
//!      `P -> (A -> P)`, which the interval domain answers `Unknown` for because it evaluates the
//!      two occurrences of `P` independently.
//!
//! # How these are checked
//!
//! By EXHAUSTION over a small domain, not by sampling. Every test below walks every value of a
//! deliberately tiny box and compares the abstract answer with the concrete truth computed the
//! ordinary way. A rule that is wrong anywhere in `[0, 15] x [0, 15]` is wrong, and 256 cases is
//! cheap enough to be complete.
//!
//! Small domains are the right place to look for an unsound rule, not a weak one: these rules are
//! structural and domain-independent, so a counterexample at any size is a counterexample at every
//! size — and a small box is the only size at which the truth can be enumerated for comparison.

use synthyrion_verify::symbolic::{
    interval_of, prove_forall_n, prove_forall_refine, Expr, Iv, Prop, SymVerdict,
};

/// Concrete evaluation, written independently of the engine so a shared bug cannot hide in both.
fn concrete(op: &str, a: u64, b: u64) -> u64 {
    match op {
        "and" => a & b,
        "or" => a | b,
        "xor" => a ^ b,
        "shl" => a.wrapping_shl(b as u32),
        "shr" => a.wrapping_shr(b as u32),
        other => panic!("unknown op {other}"),
    }
}

fn build(op: &str) -> Expr {
    let (x, y) = (Expr::var_at(0), Expr::var_at(1));
    match op {
        "and" => x.and_e(y),
        "or" => x.or_e(y),
        "xor" => x.xor_e(y),
        "shl" => x.shl_e(y),
        "shr" => x.shr_e(y),
        other => panic!("unknown op {other}"),
    }
}

/// THE CENTRAL SOUNDNESS LEMMA, exhaustively.
///
/// For every box in a range of boxes, and every assignment inside it, the concrete value must lie
/// inside the interval the abstraction computed. This is `interval_of`'s documented contract — the
/// one whose violation lets a comparison read `True` where the truth is mixed, and lets
/// `prove_forall_n` return `Proven` for a false property.
#[test]
fn every_new_bitwise_interval_contains_every_value_it_must() {
    let mut boxes_checked = 0u64;
    let mut points_checked = 0u64;
    for op in ["and", "or", "xor", "shl", "shr"] {
        let e = build(op);
        // Walk a family of boxes, not one: an over-approximation can be correct on the full domain
        // and wrong on a sub-box, which is exactly the shape `prove_forall_refine` creates when it
        // bisects.
        for alo in 0u64..8 {
            for ahi in alo..8 {
                for blo in 0u64..8 {
                    for bhi in blo..8 {
                        let doms = [Iv::new(alo, ahi), Iv::new(blo, bhi)];
                        let iv = interval_of(&doms, &e);
                        boxes_checked += 1;
                        for a in alo..=ahi {
                            for b in blo..=bhi {
                                let v = concrete(op, a, b);
                                points_checked += 1;
                                assert!(
                                    iv.contains(v),
                                    "UNSOUND: {op}({a},{b}) = {v} is OUTSIDE the computed interval \
                                     {iv:?} for box {doms:?} — an under-approximation lets a false \
                                     Proven through"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    // The figure the source does not contain: proof this test examined something.
    assert!(boxes_checked >= 5 * 36 * 36, "boxes: {boxes_checked}");
    assert!(points_checked > 10_000, "points: {points_checked}");
    eprintln!("containment checked over {boxes_checked} boxes / {points_checked} points");
}

/// The same lemma at the EXTREMES, where a shift or a bit-saturation bound is most likely to be
/// wrong. `u64::MAX` and the bit-63 boundary are the values that broke `Iv::shr` and `Affine` before.
#[test]
fn the_new_intervals_are_sound_at_the_extremes_too() {
    let interesting = [
        0u64,
        1,
        63,
        64,
        65,
        127,
        0x8000_0000_0000_0000,
        u64::MAX - 1,
        u64::MAX,
    ];
    for op in ["and", "or", "xor", "shl", "shr"] {
        let e = build(op);
        for &a in &interesting {
            for &b in &interesting {
                let doms = [Iv::point(a), Iv::point(b)];
                let iv = interval_of(&doms, &e);
                let v = concrete(op, a, b);
                assert!(
                    iv.contains(v),
                    "UNSOUND at a point: {op}({a},{b}) = {v} not in {iv:?}"
                );
            }
            // And over a wide box on the right-hand side, where the shift bounds do their work.
            for &b in &interesting {
                let doms = [Iv::point(a), Iv::new(0, b)];
                let iv = interval_of(&doms, &e);
                for bb in [0u64, 1, b / 2, b] {
                    if bb > b {
                        continue;
                    }
                    let v = concrete(op, a, bb);
                    assert!(
                        iv.contains(v),
                        "UNSOUND over a box: {op}({a},{bb}) = {v} not in {iv:?} for b in [0,{b}]"
                    );
                }
            }
        }
    }
}

/// EVERY `Proven` FROM THE NEW RULES IS CHECKED AGAINST GROUND TRUTH.
///
/// This is the test that would catch an unsound `bitwise_dominates` or `entails`: it asks the engine
/// a large family of bitwise comparisons over a small box and, for every `Proven`, verifies the
/// property really does hold at every point — and for every `Refuted`, that the witness really does
/// break it.
#[test]
fn no_verdict_from_the_new_rules_disagrees_with_exhaustive_truth() {
    let dom = Iv::new(0, 15);
    let doms = [dom, dom];
    let (x, y) = (|| Expr::var_at(0), || Expr::var_at(1));

    // A family covering the dominance rules and their FALSE twins. The twins are what make this a
    // discriminating test: if `bitwise_dominates` were wrong in the permissive direction it would
    // prove one of them.
    /// One row of the table: a name, the proposition handed to the engine, and the ORACLE — the same
    /// property computed the ordinary way, which is what every verdict is checked against.
    type Case = (&'static str, Prop, fn(u64, u64) -> bool);

    let cases: alloc_vec::Vec<Case> = alloc_vec::vec![
        ("x & y <= x", Prop::Le(x().and_e(y()), x()), |a, b| (a & b) <= a),
        ("x & y <= y", Prop::Le(x().and_e(y()), y()), |a, b| (a & b) <= b),
        ("x <= x | y", Prop::Le(x(), x().or_e(y())), |a, b| a <= (a | b)),
        ("y <= x | y", Prop::Le(y(), x().or_e(y())), |a, b| b <= (a | b)),
        // FALSE twins — each must NOT be Proven.
        ("x & y >= x (FALSE)", Prop::Ge(x().and_e(y()), x()), |a, b| (a & b) >= a),
        ("x >= x | y (FALSE)", Prop::Ge(x(), x().or_e(y())), |a, b| a >= (a | b)),
        ("x ^ y <= x (FALSE)", Prop::Le(x().xor_e(y()), x()), |a, b| (a ^ b) <= a),
        // FALSE twins where the OR is on the RIGHT of the comparison — the position that exercises
        // `bitwise_dominates`' second match block.
        //
        // THIS FAMILY WAS ADDED AFTER THE FIRST VERSION OF THIS TEST FAILED TO FAIL. Inducing a
        // deliberately permissive `Expr::OrE` arm (`|| true`) left every assertion here GREEN,
        // because every case in the list put the OR on the LEFT — so the rule that emits `True` for
        // `small <= big` when `big` is an `OrE` was never once consulted. A soundness test that
        // cannot fail is worth exactly nothing, and this is what it looked like.
        ("9 <= x | y (FALSE)", Prop::Le(Expr::c(9), x().or_e(y())), |a, b| 9 <= (a | b)),
        ("15 <= x | y (FALSE)", Prop::Le(Expr::c(15), x().or_e(y())), |a, b| 15 <= (a | b)),
        ("x & y <= 0 (FALSE)", Prop::Le(x().and_e(y()), Expr::c(0)), |a, b| (a & b) == 0),
        ("x <= x | 0 is TRUE", Prop::Le(x(), x().or(0)), |a, _| a <= a),
        // The same position with a constant mask on the right.
        ("9 <= x | 4 (FALSE)", Prop::Le(Expr::c(9), x().or(4)), |a, _| 9 <= (a | 4)),
        // Constant-mask forms, which route through the same rule.
        ("(x & 7) <= x", Prop::Le(x().and(7), x()), |a, _| (a & 7) <= a),
        ("x <= (x | 7)", Prop::Le(x(), x().or(7)), |a, _| a <= (a | 7)),
        ("(x >> 2) <= x", Prop::Le(x().shr(2), x()), |a, _| (a >> 2) <= a),
        ("(x % 5) <= x", Prop::Le(x().rem(5), x()), |a, _| (a % 5) <= a),
    ];

    for (name, prop, truth) in cases {
        // Ground truth by exhaustion over the same box.
        let mut holds_everywhere = true;
        for a in 0..=15u64 {
            for b in 0..=15u64 {
                if !truth(a, b) {
                    holds_everywhere = false;
                }
            }
        }
        let v = prove_forall_refine(&doms, &prop, 64);
        match &v {
            SymVerdict::Proven => assert!(
                holds_everywhere,
                "UNSOUND: `{name}` reported Proven but is FALSE somewhere in [0,15]^2"
            ),
            SymVerdict::Refuted { witness } => {
                let (a, b) = (witness[0], witness[1]);
                assert!(
                    !truth(a, b),
                    "UNSOUND: `{name}` reported Refuted at ({a},{b}) where the property HOLDS"
                );
            }
            SymVerdict::Unknown => {} // always a legal answer
        }
        // And the discriminating half: the true laws must actually be decided, not all Unknown.
        if holds_everywhere && !name.contains("FALSE") {
            assert_eq!(
                v,
                SymVerdict::Proven,
                "`{name}` is true everywhere and the new rule exists precisely to decide it"
            );
        }
    }
}

/// The `entails` rule, checked the same way: a tautology must be `Proven`, and a NON-tautology of the
/// same shape must not be.
#[test]
fn the_implication_rule_decides_tautologies_and_only_tautologies() {
    let doms = [Iv::new(0, 15), Iv::new(0, 15)];
    let p = || Prop::Eq(Expr::var_at(0).and_e(Expr::var_at(1)), Expr::var_at(1));
    let q = || Prop::Eq(Expr::var_at(0), Expr::var_at(1));

    // P -> P is a tautology.
    assert_eq!(
        prove_forall_refine(&doms, &p().implies(p()), 64),
        SymVerdict::Proven,
        "`P -> P` must be Proven — this is the rule lifted goals depend on"
    );
    // Weakening: P -> (A -> P) is a tautology for any A.
    assert_eq!(
        prove_forall_refine(&doms, &p().implies(q().implies(p())), 64),
        SymVerdict::Proven,
        "`P -> (A -> P)` must be Proven"
    );
    // Conjunction elimination: (P and Q) -> P.
    assert_eq!(
        prove_forall_refine(&doms, &p().and(q()).implies(p()), 64),
        SymVerdict::Proven,
        "`(P and Q) -> P` must be Proven"
    );

    // AND THE CONTROL. `P -> Q` with DIFFERENT P and Q is not a tautology, and must not be proven by
    // a rule that had grown too permissive. `(x & y == y) -> (x == y)` is false at x=3, y=1.
    let not_a_tautology = p().implies(q());
    let v = prove_forall_refine(&doms, &not_a_tautology, 64);
    assert_ne!(
        v,
        SymVerdict::Proven,
        "`(x & y == y) -> (x == y)` is FALSE at (3,1) and must never be Proven — got {v:?}"
    );
    // Confirm the counterexample is real, independently of the engine — by SEARCHING the box rather
    // than asserting a constant. (`assert!((3 & 1) == 1 && 3 != 1)` was the first version; clippy
    // was right that it is always true and therefore establishes nothing. A control that cannot fail
    // is the defect class this suite exists to eliminate, so it is replaced rather than silenced.)
    let mut witnesses = 0usize;
    for a in 0..=15u64 {
        for b in 0..=15u64 {
            if (a & b) == b && a != b {
                witnesses += 1;
            }
        }
    }
    assert!(
        witnesses > 0,
        "`(x & y == y) -> (x == y)` must have a real counterexample in [0,15]^2, else the \
         assertion above is vacuous"
    );

    // `Q -> P` is likewise not a tautology in general.
    let v2 = prove_forall_refine(&doms, &q().implies(p()), 64);
    if v2 == SymVerdict::Proven {
        // If the engine proves it, it must actually be true everywhere — check by exhaustion.
        for a in 0..=15u64 {
            for b in 0..=15u64 {
                if a == b {
                    assert_eq!(a & b, b, "Q -> P claimed Proven but fails at ({a},{b})");
                }
            }
        }
    }
}

/// The new nodes must not change any EXISTING answer.
///
/// `Expr::And(e, m)` (constant mask) and `Expr::AndE(e, Const(m))` denote the same function, so the
/// engine must not decide them differently in a way that contradicts. Where the constant form is
/// more precise that is fine and expected; what is not fine is one saying `Proven` and the other
/// `Refuted`.
#[test]
fn the_constant_and_variable_forms_never_contradict_each_other() {
    let dom = Iv::new(0, 31);
    let doms = [dom];
    for m in [0u64, 1, 7, 15, 31, 64, u64::MAX] {
        let const_form = Prop::Le(Expr::var().and(m), Expr::var());
        let var_form = Prop::Le(Expr::var().and_e(Expr::c(m)), Expr::var());
        let a = prove_forall_n(&doms, &const_form);
        let b = prove_forall_n(&doms, &var_form);
        let contradiction = matches!(
            (&a, &b),
            (SymVerdict::Proven, SymVerdict::Refuted { .. })
                | (SymVerdict::Refuted { .. }, SymVerdict::Proven)
        );
        assert!(
            !contradiction,
            "mask {m}: the constant form said {a:?} and the variable form said {b:?}"
        );
        // Both are `x & m <= x`, which is true. Neither may refute it.
        assert!(!matches!(a, SymVerdict::Refuted { .. }), "mask {m}: {a:?}");
        assert!(!matches!(b, SymVerdict::Refuted { .. }), "mask {m}: {b:?}");
    }
}

/// A variable left shift can lose bits, and `prove_no_overflow` must say so rather than pass it.
#[test]
fn a_variable_left_shift_is_not_silently_treated_as_safe() {
    use synthyrion_verify::symbolic::prove_no_overflow;
    let e = Expr::var_at(0).shl_e(Expr::var_at(1));
    // A large value shifted by a large amount definitely loses bits.
    let v = prove_no_overflow(&[Iv::full(), Iv::new(0, 63)], &e);
    assert_ne!(
        v,
        SymVerdict::Proven,
        "shifting an unbounded value by up to 63 CAN lose bits and must not be proven safe"
    );
    // Constrained so it provably cannot, it is safe.
    assert_eq!(
        prove_no_overflow(&[Iv::new(0, 1), Iv::new(0, 1)], &e),
        SymVerdict::Proven,
        "1 << 1 fits and must be provable"
    );
}

// ══ THE CONSTANT-MASK OR WAS STRICTLY WEAKER THAN ITS VARIABLE TWIN ══════════════════════════════

/// `Iv::bitor` (constant mask) must be exactly as precise as `Iv::bitor_iv` (two intervals).
///
/// # The defect
///
/// `bitor` returned `Iv { lo: max(mask, self.lo), hi: u64::MAX }` — it never bounded the high end,
/// even for a tightly bounded operand. `bitor_iv` had carried the correct bit-saturation bound all
/// along, so the CONSTANT case (where one side is known EXACTLY, and which should therefore be the
/// more informative of the two) was strictly less precise than the variable case.
///
/// This was not academic. rustc lowers `x | 1` to a constant-mask `Or`, so every lifted function
/// containing an OR-with-a-literal took the weak path: the contract `x <= 1 -> (x | 1) <= 1` was
/// `Unknown` when read from the compiler's MIR and `Proven` when the identical goal was typed by
/// hand with `OrE`. A property provable by hand and unprovable from the code is exactly the
/// asymmetry `synthyrion_vlift` exists to remove.
///
/// Both directions are asserted: the precision that was missing, and the soundness that must not
/// have been traded for it.
#[test]
fn the_constant_mask_or_is_no_weaker_than_the_two_interval_or() {
    // PRECISION — the case that was Unknown before.
    assert_eq!(
        interval_of(&[Iv::new(0, 1)], &Expr::var_at(0).or(1)),
        Iv { lo: 1, hi: 1 },
        "x in [0,1] gives x|1 == 1 exactly; a [1, u64::MAX] here is the old unbounded result"
    );
    assert_eq!(
        prove_forall_refine(
            &[Iv::full()],
            &Prop::Le(Expr::var_at(0), Expr::c(1))
                .implies(Prop::Le(Expr::var_at(0).or(1), Expr::c(1))),
            64,
        ),
        SymVerdict::Proven,
        "the lifted form of `x | 1` must be as provable as the hand-written `OrE` form"
    );

    // SOUNDNESS, by EXHAUSTION. For every operand range and every mask in a small domain, the
    // computed interval must CONTAIN every value the expression really takes. Narrowing is the one
    // direction that manufactures a false proof, and this is the check that would catch it.
    for lo in 0u64..16 {
        for hi in lo..16 {
            for mask in 0u64..16 {
                let iv = interval_of(&[Iv::new(lo, hi)], &Expr::var_at(0).or(mask));
                for x in lo..=hi {
                    let real = x | mask;
                    assert!(
                        iv.contains(real),
                        "UNSOUND: x in [{lo},{hi}] | {mask:#x} -> real {real} outside {iv:?}"
                    );
                }
                // And it must agree with the two-interval form it now delegates to, since a
                // constant is a point interval and the delegation is exact rather than approximate.
                let twin = interval_of(
                    &[Iv::new(lo, hi), Iv::point(mask)],
                    &Expr::var_at(0).or_e(Expr::var_at(1)),
                );
                assert_eq!(iv, twin, "constant and variable OR disagree for [{lo},{hi}] | {mask:#x}");
            }
        }
    }
}

// A tiny local shim so this file needs no `alloc` import dance under either feature set.
mod alloc_vec {
    pub use std::vec;
    pub use std::vec::Vec;
}

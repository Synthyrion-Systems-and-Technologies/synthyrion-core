// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **The §16.11 sweep survivor in this crate, killed** — `src/symbolic.rs:897`, `if dhi <= 0`
//! inside `cmp_le_full`.
//!
//! # What the site actually does, versus its label
//!
//! Labelled `boundary-off-by-one`; the census confirms exactly ONE operator. The line is the
//! **affine relational rule** for `<=`: when the affine domain can bound `a - b` and that bound's
//! MAXIMUM is at most zero, `a <= b` holds everywhere in the domain, decided without enumerating
//! anything.
//!
//! # The counted fixture gap
//!
//! `synthyrion_verify` has 116 tests with `--features std` (and only 90 without — see §23.5). The
//! symbolic ones prove `<=` properties in quantity, but every one of them has **slack**: the
//! difference `a - b` is strictly negative over the domain, so `dhi < 0` and the boundary never
//! decides anything. **0 of 116 present a pair whose affine difference has a maximum of EXACTLY
//! zero** — which is the only input on which `<=` and `<` differ. The tightest case, the one where
//! the two sides touch, was the untested one.
//!
//! # Why the boundary is the rule's whole reason for existing
//!
//! `<= 0` is not an arbitrary bound: it is the definition of `a - b <= 0`, i.e. of `a <= b`. Read
//! as `< 0` the rule silently becomes the rule for `<`, and every property that is true *with
//! equality attainable* falls through to the interval fallback — which cannot see relational facts
//! at all. The engine then answers `Unknown` **for a property that is true**, and `Unknown` is not a
//! wrong answer so much as a mute one: the tier-5 engine stops proving the class of obligation it
//! was built for, silently, with no test failing anywhere.
//!
//! The comment three lines below the site says the same thing about its bitwise neighbour —
//! *"a relational fact the interval domain loses"*. This test is that sentence, executed.

use synthyrion_verify::symbolic::{prove_forall, Expr, Iv, Prop, SymVerdict};

/// `2*x` and `x + x` — the same value written two ways.
///
/// **A draft of this file used `2*x - x` against `x`, and the RUN refused it on the UNMUTATED
/// tree.** `to_affine` handles `Var`, `Const`, `Add`, linear `Mul` and `Shl`, and explicitly
/// declines `Sub` (*"Sub can go negative (u64 wrap)"*), so `2*x - x` never reaches the affine rule
/// at all and the engine answered `Unknown` for a correct reason. The code was right and the oracle
/// was wrong — the same shape §18.6 and §22.7 each recorded once. These two forms ARE inside the
/// affine fragment, and their difference is identically zero.
fn two_x() -> Expr {
    Expr::var().mul(Expr::c(2))
}
fn x_plus_x() -> Expr {
    Expr::var().add(Expr::var())
}

/// **The kill.** `2*x <= x + x` is true for every `x`, with equality EVERYWHERE — so the affine
/// difference is identically zero and `dhi == 0` is the only thing that can decide it.
///
/// Under `<=` -> `<` the affine rule declines, `bitwise_dominates` has no rule for `Mul` or `Add`,
/// and the interval fallback compares `[0,20]` against `[0,20]` and cannot decide. The verdict falls
/// `Proven` -> `Unknown`.
#[test]
fn an_affine_difference_whose_maximum_is_exactly_zero_is_still_proven() {
    let p = Prop::Le(two_x(), x_plus_x());
    assert_eq!(
        prove_forall(Iv::new(0, 10), &p),
        SymVerdict::Proven,
        "2*x <= x + x holds with equality everywhere; the affine rule must decide it"
    );
}

/// **The same boundary through `Ge`**, which reaches `cmp_le_full` with its arguments swapped
/// (`Prop::Ge(a, b) => cmp_le_full(b, a, doms)`). Without this the kill is a statement about one
/// `Prop` variant rather than about the comparison rule both variants share.
#[test]
fn the_same_boundary_decides_the_ge_direction_too() {
    let p = Prop::Ge(x_plus_x(), two_x());
    assert_eq!(
        prove_forall(Iv::new(0, 10), &p),
        SymVerdict::Proven,
        "x + x >= 2*x is the same fact read the other way round"
    );
}

/// **The other side of the boundary, so the test is not satisfied by a rule that proves everything.**
/// `2*x + 1 <= x + x` is FALSE — the affine difference has a minimum of `1` — and must be refuted
/// with a concrete witness, not merely left undecided.
///
/// Together with the two proofs above this pins the rule from both sides: at `dhi == 0` it decides
/// `True`, and one unit the other way it decides `False`. A `cmp_le_full` that returned `Tri::True`
/// unconditionally would pass the kills and fail here.
#[test]
fn one_unit_past_the_boundary_is_refuted_with_a_witness_not_left_unknown() {
    let p = Prop::Le(two_x().add(Expr::c(1)), x_plus_x());
    match prove_forall(Iv::new(0, 10), &p) {
        SymVerdict::Refuted { witness } => {
            assert_eq!(witness.len(), 1, "one variable, one witness value");
            assert!(witness[0] <= 10, "the witness must lie in the domain, got {}", witness[0]);
        }
        other => panic!("2*x + 1 <= x + x is false everywhere and must be refuted, got {other:?}"),
    }
}

/// **`Lt` must NOT be proven at the same point**, which is what makes `<=` and `<` different
/// operators rather than two spellings of one.
///
/// `2*x < x + x` is false (they are equal), so a `cmp_le_full` whose boundary had been widened
/// instead of narrowed — or a `cmp_lt_full` that had drifted onto the `<=` rule — is caught here.
/// Recorded as the companion of the kill: the defect the mutation models is the two rules
/// COLLAPSING INTO ONE, and that has two directions.
#[test]
fn strict_less_than_is_not_proven_where_the_difference_is_exactly_zero() {
    let p = Prop::Lt(two_x(), x_plus_x());
    assert_ne!(
        prove_forall(Iv::new(0, 10), &p),
        SymVerdict::Proven,
        "2*x < x + x is FALSE at every x; proving it would be unsound"
    );
}

// ═════════════════════════════════════════════════════════════════════════════════════════════
// THE INTERVAL DOMAIN'S SHIFT RULES — four survivors of the 2026-08-07 sweep, and two boundaries
// that are the reason the rules are written the way they are.
//
// `Iv::shl`, `Iv::shl_iv` and `Iv::shr_iv` are private, so every one of these goes through the
// public `interval_of`, which is how a caller reaches them. Each guard below decides between a
// PRECISE answer and the sound-but-blind `Iv::full()`, and the crate's existing proofs only ever
// approached them from far inside, where the two answers agree.
// ═════════════════════════════════════════════════════════════════════════════════════════════

/// **A shift of 64 or more is a shift by zero, and only `[0,0]` survives it exactly.**
///
/// `Iv::shl` widens to the full domain for any shift of 64 or more — except for the interval that
/// is exactly `[0, 0]`, where the answer is still exactly zero however far it is shifted. That
/// exception is guarded by `self.lo == 0 && self.hi == 0`, and no proof in this crate had ever
/// shifted a point-zero interval by 64 or more, so EITHER equality could be inverted and the whole
/// suite would stay green with the engine quietly answering `[0, u64::MAX]` for a value it knows
/// exactly.
#[test]
fn a_shift_of_sixty_four_or_more_keeps_point_zero_exact() {
    let z = synthyrion_verify::symbolic::interval_of(&[Iv::point(0)], &Expr::var().shl(64));
    assert_eq!(
        (z.lo, z.hi),
        (0, 0),
        "zero shifted by any amount is zero, and the abstraction knows it — this is the ONE case \
         the 64-or-more arm does not widen"
    );

    // The other side of the same guard: an interval that is NOT point-zero must widen, or the
    // assertion above is satisfied by a rule that never widens at all.
    let w = synthyrion_verify::symbolic::interval_of(&[Iv::new(1, 2)], &Expr::var().shl(64));
    assert_eq!(
        (w.lo, w.hi),
        (0, u64::MAX),
        "a non-zero interval shifted by 64 or more must widen — the exception is for point-zero only"
    );
}

/// **The shift-headroom bound is INCLUSIVE, and the value that sits exactly on it still shifts.**
///
/// `Iv::shl` keeps a precise answer while `self.hi <= (u64::MAX >> k)` — the largest value that can
/// be shifted left by `k` without losing a bit off the top. Every fixture in this crate shifts
/// values far below that ceiling, so `<=` could tighten to `<` and the single interval that sits
/// EXACTLY on the ceiling — the widest one that still fits — would be thrown away for `Iv::full()`.
#[test]
fn the_shift_headroom_bound_is_inclusive_at_the_widest_value_that_still_fits() {
    let ceiling = u64::MAX >> 1;
    let r = synthyrion_verify::symbolic::interval_of(&[Iv::new(0, ceiling)], &Expr::var().shl(1));
    assert_eq!(
        (r.lo, r.hi),
        (0, ceiling << 1),
        "{ceiling} is exactly the largest value that survives a left shift of 1 — losing it to \
         Iv::full() throws away the tightest answer the rule can give"
    );
    assert_eq!(ceiling << 1, u64::MAX - 1, "and no bit was lost off the top");

    // One past the ceiling MUST widen, or the assertion above is satisfied by a rule that never
    // widens at all.
    let over = synthyrion_verify::symbolic::interval_of(&[Iv::new(0, ceiling + 1)], &Expr::var().shl(1));
    assert_eq!((over.lo, over.hi), (0, u64::MAX));
}

/// **A variable shift that is PROVABLY zero leaves the value exactly where it was.**
///
/// `Iv::shl_iv` widens to the whole domain for any shift amount it cannot prove is zero — the one
/// exception being `k.lo == 0 && k.hi == 0`. No proof in this crate had ever shifted by a variable
/// amount pinned to a point-zero interval, so either equality could be inverted and the engine
/// would answer `[0, u64::MAX]` for a shift it can see does nothing.
#[test]
fn a_variable_shift_pinned_to_zero_is_the_identity_on_the_value() {
    let e = Expr::var_at(0).shl_e(Expr::var_at(1));
    let r = synthyrion_verify::symbolic::interval_of(&[Iv::new(3, 7), Iv::point(0)], &e);
    assert_eq!(
        (r.lo, r.hi),
        (3, 7),
        "shifting left by an amount known to be zero cannot move the value, and the abstraction \
         must not throw that away"
    );

    // A shift amount that MIGHT be one must widen — the exception is for a provable zero only.
    let maybe = synthyrion_verify::symbolic::interval_of(&[Iv::new(3, 7), Iv::new(0, 1)], &e);
    assert_eq!((maybe.lo, maybe.hi), (0, u64::MAX));
}

/// **A shift amount known exactly is used exactly — it is not widened to the whole legal range.**
///
/// `Iv::shr_iv` derives `(kmin, kmax)` and then guards the ordering: `if kmin <= kmax` keep them,
/// otherwise fall back to `(0, 63)`. When the amount is a single known value the two are EQUAL, and
/// that is precisely where `<=` and `<` disagree: under `<` every exactly-known shift amount is
/// discarded for the widest legal range, and a right shift by a constant stops being computed at
/// all. Nothing in this crate had ever right-shifted by a point-valued variable amount.
// `128 >> 0` below is `identity_op` to clippy and DELIBERATE here: the pair is written as
// `(lo >> k_max, hi >> k_min)` so it reads as the same shape as `(64 >> 5, 128 >> 5)` above, with the
// shift bounds visible. Folding it to the literal `128` would hide WHICH bound of `0..=63` produced
// the high end, which is the whole point of the assertion. The published crate's CI runs
// `clippy -D warnings`, so the exemption is stated rather than left to fail there.
#[allow(clippy::identity_op)]
#[test]
fn an_exactly_known_right_shift_amount_is_not_widened_to_the_whole_legal_range() {
    let e = Expr::var_at(0).shr_e(Expr::var_at(1));
    let r = synthyrion_verify::symbolic::interval_of(&[Iv::new(64, 128), Iv::point(5)], &e);
    assert_eq!(
        (r.lo, r.hi),
        (64 >> 5, 128 >> 5),
        "the shift amount is known to be exactly 5 — the answer is [2, 4], not the [0, 128] that \
         falling back to the whole legal range would give"
    );

    // The fallback itself must still be reachable, or the assertion above is satisfied by a rule
    // that never falls back. A spread of 63 or more means every masked amount 0..=63 is possible.
    let wide = synthyrion_verify::symbolic::interval_of(&[Iv::new(64, 128), Iv::new(0, 63)], &e);
    assert_eq!(
        (wide.lo, wide.hi),
        (64 >> 63, 128 >> 0),
        "when every legal shift amount is possible the answer spans from the smallest to the largest"
    );
}

// ═════════════════════════════════════════════════════════════════════════════════════════════
// TWO MUTANTS RULED EQUIVALENT — the argument was written BEFORE the driver was asked, and the
// FACT each argument rests on is pinned below, so the ruling cannot be silently inherited once
// that fact stops holding.
// ═════════════════════════════════════════════════════════════════════════════════════════════

/// **PIN for `symbolic.rs:54` — `Iv::new`'s `lo <= hi`, ruled EQUIVALENT.**
///
/// The argument, in full: `<=` and `<` differ on exactly one class of input, `lo == hi`. On that
/// input the then-branch builds `Iv { lo, hi }` and the else-branch builds `Iv { lo: hi, hi: lo }`
/// — with `lo == hi` those are the same two values in the same two fields, so the struct is
/// identical. `Iv` has exactly two fields and the else-branch is a pure SWAP, so there is nothing
/// else the two branches could set differently. **No input exists for which that operator changes
/// the result.**
///
/// The ruling rests on two facts and this test is both of them: the else-branch is a pure swap, and
/// `Iv` carries nothing a swap would not preserve. The day `Iv` gains a third field, or the
/// else-branch does anything besides exchange its arguments, this goes RED and the ruling must be
/// re-taken rather than inherited.
#[test]
fn iv_new_on_equal_endpoints_is_exactly_the_point_and_the_swap_is_pure() {
    for v in [0u64, 1, 2, 41, 1 << 32, u64::MAX - 1, u64::MAX] {
        let n = Iv::new(v, v);
        let p = Iv::point(v);
        assert_eq!(
            (n.lo, n.hi),
            (p.lo, p.hi),
            "Iv::new({v}, {v}) must be exactly Iv::point({v}) — this is the fact the equivalence \
             ruling on the `lo <= hi` guard rests on"
        );
    }
    // The else-branch is a pure swap: argument order cannot matter for ANY pair.
    for (a, b) in [(0u64, 0u64), (0, 1), (1, 0), (7, 7), (u64::MAX, 0), (0, u64::MAX)] {
        let x = Iv::new(a, b);
        let y = Iv::new(b, a);
        assert_eq!((x.lo, x.hi), (y.lo, y.hi), "Iv::new is not symmetric in ({a}, {b})");
        assert!(x.lo <= x.hi, "Iv::new must always normalise to lo <= hi");
    }
}

/// **PIN for `symbolic.rs:683` — `Affine::bounds`'s `if k >= 0`, ruled EQUIVALENT.**
///
/// The argument, in full: `>=` and `>` differ on exactly one input, `k == 0`. The pair the branch
/// selects is consumed ONLY through `k.checked_mul(klo)` and `k.checked_mul(khi)`. With `k == 0`,
/// `0i128.checked_mul(x)` is `Some(0)` for every `i128` — multiplication by zero cannot overflow —
/// so both contribute exactly `0` whichever of `dl`/`dh` they were bound to, neither `?` can
/// short-circuit, and nothing later reads either binding. **No input exists for which that operator
/// changes the result.**
///
/// The fact it rests on: a zero coefficient reaches nothing but `checked_mul`, and so contributes
/// nothing NO MATTER how wide its variable's domain is.
///
/// **`Expr::Sub` is deliberately NOT affine** — `to_affine` declines it because a `u64` subtraction
/// can wrap — so a zero coefficient is not reachable by writing `x - x`. It arises one level down,
/// inside `affine_diff`, which forms `a + (-b)`: when both sides carry the same coefficient for a
/// variable, that variable's coefficient in the difference is exactly zero. `x + 0 <= x` is the
/// smallest claim with that shape.
///
/// The domain below is pinned at the very top of the `u64` range, which is what makes this a pin
/// rather than a restatement: the variable's own bounds there are `u64::MAX`-sized, so if a zero
/// coefficient were ever read as anything other than a multiplier — added, or used to select a
/// bound that is then carried — the difference's maximum would be astronomically above zero, the
/// `dhi <= 0` rule would decline, and this would fall from `Proven` to `Unknown`.
#[test]
fn a_zero_coefficient_contributes_nothing_however_wide_its_domain() {
    let x = Expr::var_at(0);
    let claim = Prop::Le(x.clone().add(Expr::c(0)), x);
    let verdict =
        synthyrion_verify::symbolic::prove_forall_n(&[Iv::new(u64::MAX - 1, u64::MAX)], &claim);
    assert_eq!(
        verdict,
        SymVerdict::Proven,
        "x + 0 <= x holds with equality everywhere, and the affine difference that decides it \
         carries a coefficient of exactly ZERO for x. If that zero is ever read as anything but a \
         multiplier, a domain this wide makes the bound enormous and the answer degrades to Unknown"
    );
}

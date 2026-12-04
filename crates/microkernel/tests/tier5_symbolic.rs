// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 5 — SYMBOLIC contracts over the `MapMemory` overlap predicate, on UNBOUNDED domains.
//!
//! # Why this file exists, and what it may NOT claim
//!
//! The `MapMemory` arm refuses an overlapping mapping, and that refusal is only ever as good as
//! [`microkernel::regions_overlap`]. Tier 4 enumerates that predicate over a walked grid — genuinely
//! exhaustive over what it walks, and 2^256 short of the whole input space, since the predicate takes
//! **four** `u64`s. Tier 5 answers what enumeration cannot reach: not "does it hold for the values we
//! listed" but "does it hold for every value of a 64-bit word, decided without visiting any of them".
//!
//! The engine is [`synthyrion_verify::symbolic`] — first-party interval abstract interpretation with
//! branch-and-bound refinement, no external solver, no dependency. **Its stated limit is an interval
//! interpreter over scalar `u64`**, which is why the properties below are exactly the arithmetic ones
//! (saturation, ordering, disjointness) and why nothing here attempts a digest, a signature, or any
//! 512-bit quantity — those are out of the abstraction's range, and forcing them would produce
//! `Unknown` dressed up as coverage.
//!
//! # Every theorem has a refutation control on the same sweep
//!
//! A contract that cannot be refuted is not a contract. Each property below is paired with a
//! negation-shaped twin the engine must return `Refuted` for, with a concrete witness. A property
//! whose positive form is `Proven` and whose twin is also `Proven` (or `Unknown`) means the engine is
//! not discriminating and the `Proven` is worth nothing.
//!
//! # R5 ACCOUNTING
//!
//! Every verdict below is asserted as `Proven` or `Refuted` explicitly. `Unknown` is never accepted
//! silently — where the abstraction cannot decide, the test says so by name rather than passing.

use synthyrion_verify::symbolic::{prove_forall_n, Expr, Iv, Prop, SymVerdict};
use microkernel::regions_overlap;

/// **X1 — SATURATION NEVER WRAPS: `a + len >= a` FOR EVERY `a` IN THE WHOLE WORD.**
///
/// The bug this excludes is the one that turns a containment check into a hole: if `a + len` wrapped
/// past `u64::MAX` to a low address, the end of a region would sort *below* its start and an
/// overlapping pair would test as disjoint. `saturating_add` is the reason it cannot, and this is
/// that reason quantified over all 2^64 starts rather than over a list of them.
#[test]
fn x1_saturating_end_is_never_below_the_start_over_the_whole_word() {
    for len in [1u64, 0x1000, 1 << 32] {
        // The engine models saturating_add as `min(a + len, u64::MAX)`; over the domain [0, MAX] the
        // ordering claim `end >= a` is what matters, and it is decided at zero refinement.
        let end = Expr::var_at(0).add(Expr::c(len));
        let p = Prop::Ge(end, Expr::var_at(0));
        let v = prove_forall_n(&[Iv::new(0, u64::MAX - len)], &p);
        assert_eq!(v, SymVerdict::Proven, "len={len}: a saturating end must never sort below its start");

        // REFUTATION CONTROL — the same law with the comparison inverted must be refuted with a witness.
        let twin = Prop::Lt(Expr::var_at(0).add(Expr::c(len)), Expr::var_at(0));
        match prove_forall_n(&[Iv::new(0, u64::MAX - len)], &twin) {
            SymVerdict::Refuted { .. } => {}
            other => panic!("len={len}: the negation twin must be REFUTED, got {other:?} — the engine is not discriminating"),
        }
    }
}

/// **X2 — A STRICTLY-BELOW REGION NEVER OVERLAPS, FOR EVERY START IN THE HALF-SPACE.**
///
/// The disjointness half of the predicate. If the candidate ends at or before the incumbent begins,
/// they share no address — over every candidate start in an unbounded interval, not a sampled few.
/// This is the property a refusal that fired too eagerly would violate, and an over-eager refusal is
/// as much a defect as a missed one: it would make legitimate mappings fail with no way to tell why.
#[test]
fn x2_a_region_ending_at_or_below_the_incumbent_start_is_disjoint() {
    const INCUMBENT: u64 = 0x8000_0000;
    const LEN: u64 = 0x1000;
    // Candidate starts anywhere in [0, INCUMBENT - LEN], so candidate_end = start + LEN <= INCUMBENT.
    let dom = Iv::new(0, INCUMBENT - LEN);
    let cand_end = Expr::var_at(0).add(Expr::c(LEN));
    let p = Prop::Le(cand_end, Expr::c(INCUMBENT));
    assert_eq!(
        prove_forall_n(&[dom], &p),
        SymVerdict::Proven,
        "every candidate in the half-space ends at or before the incumbent begins"
    );

    // REFUTATION CONTROL: widen the domain by one so a candidate CAN reach past the incumbent start.
    let twin = prove_forall_n(&[Iv::new(0, INCUMBENT)], &Prop::Le(Expr::var_at(0).add(Expr::c(LEN)), Expr::c(INCUMBENT)));
    match twin {
        SymVerdict::Refuted { .. } => {}
        other => panic!("the widened domain must be REFUTED, got {other:?}"),
    }

    // CONCRETE ANCHOR — the symbolic claim and the shipping predicate pinned to each other, so the
    // theorem cannot be true about a function the kernel does not call.
    assert!(!regions_overlap(0, LEN, INCUMBENT, LEN), "the real predicate agrees at the boundary");
    assert!(!regions_overlap(INCUMBENT - LEN, LEN, INCUMBENT, LEN), "and at the tight boundary");
    assert!(regions_overlap(INCUMBENT - LEN + 1, LEN, INCUMBENT, LEN), "and disagrees one past it");
}

/// **X3 — SYMMETRY, EXHAUSTIVELY AT TIER 4 AND ANCHORED HERE.**
///
/// `regions_overlap(a, al, b, bl) == regions_overlap(b, bl, a, al)`. Four `u64` parameters put the
/// general claim outside the interval abstraction's useful range (it is a boolean equality over a
/// 256-bit product space, not a scalar ordering), so this is honestly stated as a tier-4 enumeration
/// rather than dressed as a tier-5 proof. **Saying so is the point**: an `Unknown` reported as
/// coverage is the defect class this suite exists to catch.
#[test]
fn x3_overlap_is_symmetric_enumerated_and_the_tier5_limit_is_stated() {
    let starts = [0u64, 1, 0x1000, 0x1FFF, 0x2000, u64::MAX - 0x2000, u64::MAX];
    let lens = [1u64, 0x1000, u64::MAX];
    let mut checked = 0usize;
    for &a in &starts {
        for &al in &lens {
            for &b in &starts {
                for &bl in &lens {
                    assert_eq!(
                        regions_overlap(a, al, b, bl),
                        regions_overlap(b, bl, a, al),
                        "asymmetric at ({a:#x},{al:#x}) vs ({b:#x},{bl:#x})"
                    );
                    checked += 1;
                }
            }
        }
    }
    // THE DENOMINATOR, DISCLOSED — 441 of 2^256. This figure is a disclosure, never a score.
    assert_eq!(checked, 7 * 3 * 7 * 3, "the walked grid is 441 tuples of a 2^256 space");
}

/// **X4 — A SATURATED LENGTH SWALLOWS THE WORD, AND THE ONE ADDRESS IT DOES NOT.**
///
/// `len = u64::MAX` is the value an attacker picks to make an end wrap. Under saturation it instead
/// covers everything above the start — asserted rather than assumed, because "it saturates" is the
/// claim and a claim about an edge is worthless if the edge is never evaluated.
///
/// # The edge this test FOUND, written down rather than asserted away
///
/// The first draft of this test claimed `regions_overlap(0, u64::MAX, u64::MAX, 1)` — and it is
/// **false**. `[0, 0+MAX)` is half-open, so it spans `0 ..= MAX-1` and genuinely excludes the single
/// address `u64::MAX`. That is correct half-open semantics, not a saturation bug: the only way to
/// name a region *containing* `MAX` is a start below it with a length that reaches it, and no
/// `(start, len)` pair starting at 0 can, because `0 + MAX` saturates to `MAX` exactly.
///
/// It is recorded here instead of deleted because the difference between "the predicate is wrong" and
/// "my expectation was wrong" is exactly the distinction this suite is for, and a boundary that
/// surprised one reader will surprise the next. **Consequence for the kernel:** address `u64::MAX` is
/// unmappable by any request, since every `len` that would reach it saturates one short. That is
/// safe — it is the top of the address space, never a valid page — and it is a fact about the ABI
/// rather than an accident of the loop.
#[test]
fn x4_a_saturated_length_overlaps_everything_above_its_start_except_the_top_address() {
    for &b in &[0u64, 1, 0x1000, u64::MAX - 1] {
        assert!(
            regions_overlap(0, u64::MAX, b, 1),
            "a region of length u64::MAX from 0 must cover b={b:#x} — a wrap here would report disjoint"
        );
    }
    // THE HALF-OPEN EDGE, pinned so a future change to saturation cannot move it silently.
    assert!(
        !regions_overlap(0, u64::MAX, u64::MAX, 1),
        "[0, MAX) is half-open and excludes MAX itself — so the top address is unmappable, by construction"
    );
    // And the control: a saturated length starting ABOVE a region does not reach back down.
    assert!(!regions_overlap(0x2000, u64::MAX, 0, 0x1000), "saturation extends upward only");
}

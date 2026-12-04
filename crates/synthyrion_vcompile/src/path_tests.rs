// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Proofs for [`super`] — the wire between control flow and values.
//!
//! # The one test that is the whole argument
//!
//! [`a_contradictory_guard_is_a_candidate_on_control_flow_and_a_proof_on_values`] runs the SAME
//! CFG through the OLD encoding and the NEW one and asserts they DISAGREE. Without a test of that
//! shape, every other test here would pass just as happily against a module that emitted no
//! clauses at all — which is the "measurement that cannot fail" this suite keeps catching.
//!
//! # The tests that keep it honest
//!
//! Making things UNSAT is easy; making them unsat FOR THE RIGHT REASON is the work. A bug that
//! over-constrained the formula would turn every `Possible` into `Unreachable` and read as a
//! triumph. So for each proof below there is a NEAR MISS: the same shape with a value that is
//! genuinely feasible, asserted to stay `Possible`.
//!
//! [`a_local_assigned_twice_is_refused_rather_than_pinned`] is the most important of those. It is
//! a CFG where the permissive rule produces a demonstrably FALSE proof — the local really does
//! hold two different values, and `x = 25` really does reach the block.

use super::*;
use crate::{can_reach, panic_free, Target};

use synthyrion_vmir::parse;

pub(super) fn cfg_of(mir: &str) -> Cfg {
    let cfgs = parse(mir);
    assert_eq!(cfgs.len(), 1, "fixture should hold exactly one function");
    let c = cfgs.into_iter().next().expect("checked");
    assert!(c.is_trustworthy(), "fixture must parse cleanly: {:?}", c.unparsed);
    c
}

/// `if x < 10 { if x >= 20 { unreachable!() } }`
///
/// Both edges exist in the graph. No `i32` takes both.
const CONTRADICTORY: &str = r#"
fn contradictory(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: bool;
    bb0: {
        _2 = Lt(copy _1, const 10_i32);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = Ge(copy _1, const 20_i32);
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

/// The same shape with `>= 5` instead of `>= 20`. `x = 7` takes both edges, so bb2 is genuinely
/// reachable and must STAY `Possible`.
const FEASIBLE: &str = r#"
fn feasible(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: bool;
    bb0: {
        _2 = Lt(copy _1, const 10_i32);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = Ge(copy _1, const 5_i32);
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

#[test]
fn a_contradictory_guard_is_a_candidate_on_control_flow_and_a_proof_on_values() {
    // ── THE PROBE. Everything this module claims to be worth rests on these two lines. ────────
    let c = cfg_of(CONTRADICTORY);

    let old = can_reach(&c, 2, Bound::default());
    assert!(
        matches!(old, Reachability::Possible { .. }),
        "OLD (control flow only) must MISS this: the edges bb0->bb1->bb2 all exist. got {old:?}"
    );

    let new = can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED);
    assert_eq!(
        new,
        Reachability::Unreachable,
        "NEW (values) must CATCH it: `x < 10` and `x >= 20` cannot both hold. got {new:?}"
    );
    assert!(new.is_proof(), "and it must be a proof, not merely a different word");
}

#[test]
fn the_same_shape_with_a_feasible_value_stays_a_candidate() {
    // The near miss. Without this, an over-constrained formula would pass the test above by
    // refuting EVERYTHING — the failure mode that reads as a triumph.
    let c = cfg_of(FEASIBLE);
    assert!(matches!(can_reach(&c, 2, Bound::default()), Reachability::Possible { .. }));
    let new = can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED);
    assert!(
        matches!(new, Reachability::Possible { .. }),
        "x = 7 satisfies `x < 10` AND `x >= 5`, so bb2 is genuinely reachable. got {new:?}"
    );
}

#[test]
fn panic_freedom_moves_with_it() {
    // The property `prove` actually runs. `can_reach` moving without `panic_free` moving would be
    // a wire to nowhere.
    let c = cfg_of(CONTRADICTORY);
    assert!(matches!(panic_free(&c, Bound::default()), Reachability::Possible { .. }));
    assert_eq!(panic_free_with_data(&c, Bound::default(), Target::UNSTATED), Reachability::Unreachable);

    let f = cfg_of(FEASIBLE);
    assert!(matches!(panic_free_with_data(&f, Bound::default(), Target::UNSTATED), Reachability::Possible { .. }));
}

/// `if x < 100u8 { if (x + 100u8) overflowed { unreachable!() } }`
///
/// The INTEGER OVERFLOW probe, in the shape rustc actually emits: `AddWithOverflow` into a pair,
/// then a read of the `.1` flag. `99 + 100 = 199 < 256`, so the flag can never be set.
const NO_OVERFLOW: &str = r#"
fn no_overflow(_1: u8) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: (u8, bool);
    let mut _4: bool;
    bb0: {
        _2 = Lt(copy _1, const 100_u8);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = AddWithOverflow(copy _1, const 100_u8);
        _4 = copy (_3.1: bool);
        switchInt(move _4) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

/// The same, with `+ 200`. `99 + 200 = 299 > 255`, so the flag CAN be set and bb2 is reachable.
const CAN_OVERFLOW: &str = r#"
fn can_overflow(_1: u8) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: (u8, bool);
    let mut _4: bool;
    bb0: {
        _2 = Lt(copy _1, const 100_u8);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = AddWithOverflow(copy _1, const 200_u8);
        _4 = copy (_3.1: bool);
        switchInt(move _4) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

#[test]
fn an_overflow_that_cannot_happen_is_proven_and_one_that_can_is_not() {
    // Both directions in one test, because either alone is passable by a broken encoding.
    let safe = cfg_of(NO_OVERFLOW);
    assert!(
        matches!(can_reach(&safe, 2, Bound::default()), Reachability::Possible { .. }),
        "control flow alone cannot see that the addition does not overflow"
    );
    assert_eq!(
        can_reach_with_data(&safe, 2, Bound::default(), Target::UNSTATED),
        Reachability::Unreachable,
        "x < 100 makes `x + 100` fit in a u8"
    );

    let risky = cfg_of(CAN_OVERFLOW);
    let r = can_reach_with_data(&risky, 2, Bound::default(), Target::UNSTATED);
    assert!(
        matches!(r, Reachability::Possible { .. }),
        "x = 99 makes `x + 200` overflow a u8, so bb2 is genuinely reachable. got {r:?}"
    );
}

/// `_2` is assigned in TWO blocks. Modelling it with one bitvector would force
/// `(x < 10) == (x >= 20)` and "prove" bb2 unreachable — while `x = 25` reaches it.
const TWICE: &str = r#"
fn twice(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    bb0: {
        _2 = Lt(copy _1, const 10_i32);
        goto -> bb1;
    }
    bb1: {
        _2 = Ge(copy _1, const 20_i32);
        switchInt(move _2) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

#[test]
fn a_local_assigned_twice_is_refused_rather_than_pinned() {
    // THE FALSE PROOF THIS FRAGMENT BOUNDARY EXISTS TO PREVENT. `x = 25` reaches bb2 — it fails
    // `x < 10` in bb0, which changes nothing because bb0 goes to bb1 unconditionally, and passes
    // `x >= 20` in bb1. Any encoding that reports bb2 unreachable here is WRONG.
    let c = cfg_of(TWICE);
    let r = can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED);
    assert!(
        matches!(r, Reachability::Possible { .. }),
        "x = 25 reaches bb2; reporting a proof here would be a FALSE PROOF. got {r:?}"
    );
    let dl = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic, trustworthy");
    assert!(
        !dl.coverage.complete,
        "a CFG with a twice-assigned local cannot be a complete encoding: {}",
        dl.coverage.disclose()
    );
    assert_eq!(
        dl.coverage.switches_constrained, 0,
        "the switch is on the twice-assigned local, so it must go unconstrained: {}",
        dl.coverage.disclose()
    );
}

/// `&mut _2` means something can write `_2` with no statement naming it.
const ADDRESS_TAKEN: &str = r#"
fn address_taken(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: &mut bool;
    bb0: {
        _2 = Lt(copy _1, const 10_i32);
        _3 = &mut _2;
        switchInt(move _2) -> [0: bb2, otherwise: bb1];
    }
    bb1: {
        return;
    }
    bb2: {
        return;
    }
}
"#;

#[test]
fn an_address_taken_local_earns_no_bitvector() {
    // `bv` has no memory model — its own header says so — so a local reachable through a pointer
    // is outside the fragment. Left free, which costs precision and never soundness.
    let c = cfg_of(ADDRESS_TAKEN);
    let dl = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    assert_eq!(
        dl.coverage.switches_constrained, 0,
        "the discriminant is address-taken: {}",
        dl.coverage.disclose()
    );
}

const LOOPY: &str = r#"
fn loopy(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    bb0: {
        goto -> bb1;
    }
    bb1: {
        _2 = Lt(copy _1, const 10_i32);
        switchInt(move _2) -> [0: bb2, otherwise: bb1];
    }
    bb2: {
        return;
    }
}
"#;

#[test]
fn a_cyclic_cfg_is_refused_and_says_why() {
    // `r_b` is "reached at some point". A local in a cycle holds a different value each iteration,
    // so pinning one value would refute a real execution. Refused, with the reason in the record —
    // an unexplained refusal cannot be worked on.
    let c = cfg_of(LOOPY);
    let dl = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("should lower");
    assert!(!dl.coverage.applicable, "a loop must switch data lowering off");
    let why = dl.coverage.refusal.clone().expect("a refusal must carry its reason");
    assert!(why.contains("loop"), "{why}");
    assert_eq!(dl.coverage.data_clauses, 0, "and emit nothing");
    // And the answer must be exactly what it was before this module existed.
    assert_eq!(
        can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED),
        can_reach(&c, 2, Bound::default()),
        "outside the fragment the two encodings must agree exactly"
    );
}

#[test]
fn data_lowering_never_loses_a_proof() {
    // The monotonicity claim in the module header, checked rather than asserted. Adding clauses
    // can only remove models, so every UNSAT the old encoding found must still be UNSAT.
    for mir in [CONTRADICTORY, FEASIBLE, NO_OVERFLOW, CAN_OVERFLOW, TWICE, LOOPY, ADDRESS_TAKEN] {
        let c = cfg_of(mir);
        for b in &c.blocks {
            let old = can_reach(&c, b.id, Bound::default());
            let new = can_reach_with_data(&c, b.id, Bound::default(), Target::UNSTATED);
            if old == Reachability::Unreachable {
                assert_eq!(
                    new,
                    Reachability::Unreachable,
                    "`{}` bb{}: a proof was LOST by adding data clauses",
                    c.name, b.id
                );
            }
            // And the reverse must never happen: data can refute, never un-refute.
            if new == Reachability::Unreachable {
                assert!(
                    matches!(old, Reachability::Possible { .. } | Reachability::Unreachable),
                    "`{}` bb{}: data turned {old:?} into a proof, which only Possible may become",
                    c.name, b.id
                );
            }
        }
    }
}

#[test]
fn the_entry_block_is_never_proven_unreachable() {
    // The vacuity canary. An over-constrained formula refutes everything, INCLUDING the entry —
    // which is asserted true by a unit clause and therefore cannot honestly be refuted.
    for mir in [CONTRADICTORY, FEASIBLE, NO_OVERFLOW, CAN_OVERFLOW, TWICE, ADDRESS_TAKEN] {
        let c = cfg_of(mir);
        let entry = c.entry().expect("fixture has an entry").id;
        assert!(
            matches!(can_reach_with_data(&c, entry, Bound::default(), Target::UNSTATED), Reachability::Possible { .. }),
            "`{}`: the entry block must stay reachable",
            c.name
        );
    }
}

#[test]
fn coverage_discloses_both_halves_of_every_population() {
    // A denominator is a disclosure, never a score. A line carrying only the numerator cannot
    // distinguish a complete encoding from a nearly empty one.
    let c = cfg_of(CONTRADICTORY);
    let dl = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    let line = dl.coverage.disclose();
    assert!(line.contains("statements 2/2"), "{line}");
    assert!(line.contains("switches 2/2"), "{line}");
    assert!(line.contains("locals "), "{line}");
    assert!(dl.coverage.data_clauses > 0, "{line}");
    assert!(dl.coverage.edges >= 4, "{line}");
}

#[test]
fn a_fully_modelled_cfg_reports_complete_and_a_partial_one_says_what_is_missing() {
    // `complete` is the field a caller would need before ever reading SAT as a counterexample. It
    // must be true when it should be and, more importantly, EXPLAIN itself when it is not.
    let full = cfg_of(CONTRADICTORY);
    let dl = lower_with_data(&full, Bound::default(), Target::UNSTATED).expect("acyclic");
    assert!(
        dl.coverage.complete,
        "every statement and switch is encoded here: {}",
        dl.coverage.disclose()
    );
    assert!(dl.coverage.incomplete_because.is_empty());

    let partial = cfg_of(WITH_CALL);
    let dp = lower_with_data(&partial, Bound::default(), Target::UNSTATED).expect("acyclic");
    assert!(!dp.coverage.complete, "a call writes a value nothing here can see");
    assert!(
        dp.coverage.incomplete_because.iter().any(|r| r.contains("call")),
        "the reason must name the call: {:?}",
        dp.coverage.incomplete_because
    );
}

const WITH_CALL: &str = r#"
fn with_call(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    bb0: {
        _2 = helper(copy _1) -> [return: bb1, unwind continue];
    }
    bb1: {
        switchInt(move _2) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        return;
    }
    bb3: {
        return;
    }
}
"#;

#[test]
fn a_call_destination_is_never_constrained() {
    // A call writes its destination with a value this module cannot compute. Constraining it from
    // whatever happened to be nearby would be inventing program behaviour.
    //
    // SUPERSEDED IN PLACE 2026-10-10 (KERNEL-MATH-4), the property kept: the destination now earns ONE
    // fresh, UNCONSTRAINED bitvector (a call writes it once, so every later read sees the same value --
    // which is what lets a guard on it and a check on it agree). The switch on it is therefore tied to
    // that one value, and the test's old proxy `switches_constrained == 0` no longer measures the
    // property. What it was protecting is asserted directly instead: nothing about the call's VALUE is
    // invented, so BOTH arms stay reachable.
    let c = cfg_of(WITH_CALL);
    let dl = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    for arm in [2, 3] {
        let r = can_reach_with_data(&c, arm, Bound::default(), Target::UNSTATED);
        assert!(
            matches!(r, Reachability::Possible { .. }),
            "bb{arm} must stay reachable -- the call may return either value: {r:?} ({})",
            dl.coverage.disclose()
        );
    }
}

#[test]
fn signedness_is_taken_from_the_type_and_not_guessed() {
    // `0xFF < 0x00` is FALSE unsigned and TRUE signed. Encoding an i8 comparison with the unsigned
    // circuit would silently answer a question about a different program.
    //
    // `x < 0i8` then `x > 100i8` is contradictory under SIGNED comparison. Under an unsigned
    // reading `x` would be 0..=255 and `x < 0` unsatisfiable, which would ALSO come back
    // Unreachable — so the discriminating case is the one that must stay POSSIBLE.
    let signed = cfg_of(SIGNED_NEGATIVE);
    let r = can_reach_with_data(&signed, 2, Bound::default(), Target::UNSTATED);
    assert!(
        matches!(r, Reachability::Possible { .. }),
        "x = -1i8 satisfies `x < 0` and `x != 5`; an unsigned circuit would wrongly refute it. got {r:?}"
    );
}

const SIGNED_NEGATIVE: &str = r#"
fn signed_negative(_1: i8) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: bool;
    bb0: {
        _2 = Lt(copy _1, const 0_i8);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = Eq(copy _1, const 5_i8);
        switchInt(move _3) -> [0: bb2, otherwise: bb3];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

#[test]
fn an_input_bitvector_is_kept_so_a_model_can_be_read_back_as_a_value() {
    // The counterexample channel. `Possible` carries a block path today; the parameters' bitvectors
    // are what a future `Refuted` would read concrete inputs from, and they are useless if the
    // mapping is thrown away at the end of lowering.
    let c = cfg_of(FEASIBLE);
    let dl = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    assert_eq!(dl.inputs.len(), 1, "one i32 parameter");
    assert_eq!(dl.inputs[0].0, 1, "it is _1");
    assert_eq!(dl.inputs[0].1.width().bits(), 32);
}

#[test]
fn an_unsupported_width_is_left_free_rather_than_narrowed() {
    // `usize` has no width in a MIR dump — it is a property of the target. A guessed 64 would
    // encode a different program on a 32-bit target and nothing downstream could tell.
    // Note WHERE the refusal lands, because it is not where a first guess puts it. The `switchInt`
    // discriminants are `bool`, which has a width, so both switches ARE constrained. What cannot be
    // encoded is the comparison that PRODUCES them — `Lt(_1: usize, const 10_usize)` — so `_2` and
    // `_3` stay free and the contradiction never materialises. Constraining a switch is worth
    // nothing when the thing it constrains is unconstrained; that is the honest reading of the
    // numbers and the reason both halves are reported.
    let c = cfg_of(USIZE_GUARD);
    let dl = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    assert_eq!(dl.coverage.switches_constrained, 2, "the discriminants are bool: {}", dl.coverage.disclose());
    assert_eq!(
        dl.coverage.statements_encoded, 0,
        "but a usize comparison has no determined width: {}",
        dl.coverage.disclose()
    );
    assert!(!dl.coverage.complete, "{}", dl.coverage.disclose());
    assert!(
        matches!(can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED), Reachability::Possible { .. }),
        "so the answer falls back to the control-flow one"
    );
}

const USIZE_GUARD: &str = r#"
fn usize_guard(_1: usize) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: bool;
    bb0: {
        _2 = Lt(copy _1, const 10_usize);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = Ge(copy _1, const 20_usize);
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

// ── THE TARGET PREMISE ───────────────────────────────────────────────────────────────────────
//
// Everything below is the argument that `Target` did something, and that what it did is a PREMISE
// rather than an assumption. Two probes, and neither is passable by a module that ignores the
// width it was handed:
//
//   1. the SAME CFG, refused with no width stated and PROVEN with 64 stated;
//   2. the SAME CFG answering DIFFERENTLY at 32 and at 64 — which is the whole reason a default
//      would be a lie, since one of the two answers would have been printed as "proven".

#[test]
fn the_same_usize_guard_is_refused_unstated_and_proven_once_a_width_is_stated() {
    // THE PROBE. `an_unsupported_width_is_left_free_rather_than_narrowed` above is the BEFORE half
    // and is deliberately left exactly as it was; this is the AFTER half on the identical fixture.
    let c = cfg_of(USIZE_GUARD);

    let unstated = can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED);
    assert!(
        matches!(unstated, Reachability::Possible { .. }),
        "with no width stated a usize comparison must stay unencoded. got {unstated:?}"
    );

    let stated = can_reach_with_data(&c, 2, Bound::default(), t(64));
    assert_eq!(
        stated,
        Reachability::Unreachable,
        "`x < 10` and `x >= 20` cannot both hold for a 64-bit usize. got {stated:?}"
    );
    assert!(stated.is_proof(), "and it is a proof — of a 64-bit-usize program, which is the point");

    // The refusal must MOVE, not merely stop being reported. Unstated: `_1` is refused for the
    // named reason. Stated: it is modelled.
    let un = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    let st = lower_with_data(&c, Bound::default(), t(64)).expect("acyclic");
    assert!(
        un.coverage.locals_refused.pointer_width_unstated > 0,
        "the unstated run must NAME the cause: {}",
        un.coverage.disclose()
    );
    assert_eq!(
        st.coverage.locals_refused.pointer_width_unstated, 0,
        "the stated run must have none of that cause left: {}",
        st.coverage.disclose()
    );
    assert!(
        st.coverage.locals_modelled > un.coverage.locals_modelled
            && st.coverage.statements_encoded > un.coverage.statements_encoded,
        "stating the width must model MORE, not merely re-label: {} vs {}",
        un.coverage.disclose(),
        st.coverage.disclose()
    );
}

/// `if x < 100usize { if (x + 4294967200usize) overflowed { unreachable!() } }`
///
/// **The fixture whose ANSWER depends on the target**, and therefore the argument that a default
/// would have been a false proof rather than a convenience:
///
/// ```text
///   32-bit usize : 99 + 4_294_967_200 = 4_294_967_299 > u32::MAX  ->  bb2 is REACHABLE
///   64-bit usize : nowhere near u64::MAX                          ->  bb2 is UNREACHABLE
/// ```
const USIZE_OVERFLOW: &str = r#"
fn usize_overflow(_1: usize) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: (usize, bool);
    let mut _4: bool;
    bb0: {
        _2 = Lt(copy _1, const 100_usize);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = AddWithOverflow(copy _1, const 4294967200_usize);
        _4 = copy (_3.1: bool);
        switchInt(move _4) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

#[test]
fn a_proof_that_holds_at_64_bits_and_fails_at_32_is_a_different_proof() {
    // **This is why there is no default.** One CFG, one question, and the answer genuinely differs
    // by target. A silent 64 would have printed `Unreachable` here — a proof that is FALSE for
    // every 32-bit build of the same source, with nothing in the output saying which machine was
    // meant. That is the failure this whole type exists to make impossible.
    let c = cfg_of(USIZE_OVERFLOW);

    assert_eq!(
        can_reach_with_data(&c, 2, Bound::default(), t(64)),
        Reachability::Unreachable,
        "a 64-bit usize cannot overflow on x < 100 plus 4_294_967_200"
    );

    let at32 = can_reach_with_data(&c, 2, Bound::default(), t(32));
    assert!(
        matches!(at32, Reachability::Possible { .. }),
        "a 32-bit usize DOES overflow at x = 99, so this must NOT be called proven. got {at32:?}"
    );

    // And with nothing stated, neither answer is claimed.
    assert!(matches!(
        can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED),
        Reachability::Possible { .. }
    ));
}

#[test]
fn the_stated_width_is_printed_with_the_verdict_it_licensed() {
    // A premise nobody can see is not a premise. `disclose` is what `prove` prints, so this asserts
    // on the exact string a reader gets rather than on the field behind it.
    let c = cfg_of(USIZE_GUARD);
    let st = lower_with_data(&c, Bound::default(), t(32)).expect("acyclic");
    assert!(
        st.coverage.disclose().contains("PREMISE target pointer width = 32 bits"),
        "{}",
        st.coverage.disclose()
    );
    let un = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    assert!(
        un.coverage.disclose().contains("NOT STATED"),
        "an unstated width must say so out loud: {}",
        un.coverage.disclose()
    );
}

#[test]
fn a_width_no_machine_has_is_refused_rather_than_rounded() {
    // `Target::pointer_bits` is the only way to build a stated target, and it is a gate. "Proven
    // for a 47-bit pointer" is not a fact about any machine.
    assert!(Target::pointer_bits(47).is_none());
    assert!(Target::pointer_bits(0).is_none());
    assert!(Target::pointer_bits(128).is_none());
    for b in [16u32, 32, 64] {
        assert_eq!(Target::pointer_bits(b).and_then(|t| t.bits()), Some(b));
    }
    assert_eq!(Target::default(), Target::UNSTATED, "the default must state NOTHING");
    assert_eq!(Target::UNSTATED.bits(), None);
}

#[test]
fn a_pointer_sized_local_is_counted_apart_from_a_local_that_is_not_an_integer_at_all() {
    // The bucket split. Before 2026-08-17 these three shared one `width-unknown` counter, which
    // read as "one cause: usize/isize" — and only ONE of them is closed by stating a target.
    let c = cfg_of(USIZE_GUARD);
    let un = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    let r = &un.coverage.locals_refused;
    assert!(r.pointer_width_unstated >= 1, "the usize parameter: {:?}", r.ranked());
    assert!(r.not_an_integer >= 1, "the `()` return local `_0`: {:?}", r.ranked());
    // And the accounting still reconciles, which is what makes the split checkable rather than
    // merely relabelled.
    assert_eq!(
        un.coverage.locals_modelled + r.total(),
        un.coverage.locals_total,
        "{}",
        un.coverage.disclose()
    );
}

// ── multiplication and shifts by a constant ─────────────────────────────────────────────────────
//
// Added 2026-08-18. THE CENSUS CAME FIRST: `ea75b6f3` reported `unencodable-rvalue 1651` and named
// its cause as "bv has no multiplier and no shifter". Split by the gate that actually fires, that
// is 27 of 15,716 refused statements — 0.17% — and the two dominant causes need a memory model no
// operator supplies. So what is built here is only the CHEAP half of the named lever: a literal
// second operand, which is a wire permutation for a shift and a shift-and-add for a multiply. The
// variable forms stay refused and are counted apart.

/// One CFG shaped `if x < 10 { if <expr on x> { unreachable!() } }`, parameterised on the guard.
fn guarded(op_line: &str, guard: &str) -> Cfg {
    cfg_of(&alloc::format!(
        r#"
fn guarded(_1: u32) -> () {{
    let mut _0: ();
    let mut _2: bool;
    let mut _3: u32;
    let mut _4: bool;
    bb0: {{
        _2 = Lt(copy _1, const 10_u32);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }}
    bb1: {{
        {op_line}
        _4 = {guard};
        switchInt(move _4) -> [0: bb3, otherwise: bb2];
    }}
    bb2: {{
        unreachable;
    }}
    bb3: {{
        return;
    }}
}}
"#
    ))
}

/// **THE MULTIPLY PROBE.** `x < 10` then `x * 7 >= 70` — unreachable, and unreachable ONLY if the
/// encoding can multiply. Asserted against the OLD encoding in the same test, because a probe that
/// does not show the two DISAGREEING proves nothing about which one did the work.
#[test]
fn a_product_that_cannot_reach_a_bound_is_proven_and_one_that_can_is_not() {
    let unreachable = guarded("_3 = Mul(copy _1, const 7_u32);", "Ge(copy _3, const 70_u32)");
    let old = can_reach(&unreachable, 2, Bound::default());
    assert!(
        matches!(old, Reachability::Possible { .. }),
        "OLD (control flow only) must MISS this — every edge exists. got {old:?}"
    );
    let new = can_reach_with_data(&unreachable, 2, Bound::default(), Target::UNSTATED);
    assert_eq!(
        new,
        Reachability::Unreachable,
        "x <= 9 makes x*7 <= 63, which is never >= 70. got {new:?}"
    );
    assert!(new.is_proof());

    // THE NEAR MISS, and it is the half that keeps the other half honest: an encoder that turned
    // everything unreachable would pass the assertion above and be worthless. `x = 9` gives exactly
    // 63, so this bound IS reached and must stay a candidate.
    let reachable = guarded("_3 = Mul(copy _1, const 7_u32);", "Ge(copy _3, const 63_u32)");
    let r = can_reach_with_data(&reachable, 2, Bound::default(), Target::UNSTATED);
    assert!(
        matches!(r, Reachability::Possible { .. }),
        "x = 9 gives 9*7 = 63, so the block is genuinely reachable. got {r:?}"
    );
}

/// **THE SHIFT PROBE**, same shape. `x <= 9` makes `x << 2 <= 36`, so `>= 40` cannot hold; `>= 36`
/// can, and must stay `Possible`.
#[test]
fn a_shifted_value_that_cannot_reach_a_bound_is_proven_and_one_that_can_is_not() {
    let unreachable = guarded("_3 = Shl(copy _1, const 2_i32);", "Ge(copy _3, const 40_u32)");
    assert!(matches!(
        can_reach(&unreachable, 2, Bound::default()),
        Reachability::Possible { .. }
    ));
    assert_eq!(
        can_reach_with_data(&unreachable, 2, Bound::default(), Target::UNSTATED),
        Reachability::Unreachable,
        "x <= 9 makes x<<2 <= 36, never >= 40"
    );

    let reachable = guarded("_3 = Shl(copy _1, const 2_i32);", "Ge(copy _3, const 36_u32)");
    let r = can_reach_with_data(&reachable, 2, Bound::default(), Target::UNSTATED);
    assert!(
        matches!(r, Reachability::Possible { .. }),
        "x = 9 gives 9<<2 = 36, so the block is genuinely reachable. got {r:?}"
    );
}

/// A right shift takes its ARITHMETIC or LOGICAL form from the operand's signedness.
///
/// `-8i32 >> 1` is `-4`; read logically it is `2147483644`. A single wrong choice here would make
/// every signed shift in the tree encode a different program, so both are pinned.
#[test]
fn a_right_shift_follows_the_operands_signedness() {
    let signed = cfg_of(
        r#"
fn ashr(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: i32;
    let mut _4: bool;
    bb0: {
        _2 = Lt(copy _1, const 0_i32);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = Shr(copy _1, const 1_i32);
        _4 = Ge(copy _3, const 0_i32);
        switchInt(move _4) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#,
    );
    // ARITHMETIC: a negative number shifted right stays negative, so `>= 0` is impossible. Encoded
    // LOGICALLY the top bit would clear and the result would be huge and positive — the test would
    // report `Possible` and the encoding would be silently wrong about every signed shift.
    assert_eq!(
        can_reach_with_data(&signed, 2, Bound::default(), Target::UNSTATED),
        Reachability::Unreachable,
        "x < 0 then x >> 1 >= 0 is impossible under ARITHMETIC shift"
    );
}

/// A shift by a literal amount at or beyond the width is REFUSED BY NAME, never wrapped.
///
/// Rust leaves `x << 32` on a `u32` undefined in release and PANICS on it in debug. Those are two
/// different programs. The encoder must pick NEITHER — and the statement must land in a bucket that
/// says so, rather than disappearing into a general one.
#[test]
fn a_shift_beyond_the_width_is_refused_by_name_and_not_wrapped() {
    let c = guarded("_3 = Shl(copy _1, const 32_i32);", "Ge(copy _3, const 40_u32)");
    let l = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    assert_eq!(
        l.coverage.statements_refused.rvalue_shift_out_of_range, 1,
        "the out-of-range shift must be counted under its OWN name: {:?}",
        l.coverage.statements_refused.ranked()
    );
    // And no clause about `_3` was emitted, so the block stays a candidate. An encoder that folded
    // `x << 32` to zero would report `Unreachable` here — a proof about a program that panics.
    assert!(matches!(
        can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED),
        Reachability::Possible { .. }
    ));
    assert_eq!(
        l.coverage.statements_encoded + l.coverage.statements_refused.total(),
        l.coverage.statements_total,
        "and the accounting still reconciles: {}",
        l.coverage.disclose()
    );
}

/// `MulWithOverflow` on an UNSIGNED operand: the flag is exact, so an overflow that cannot happen
/// is PROVEN and one that can is not.
#[test]
fn a_checked_multiply_that_cannot_overflow_is_proven_and_one_that_can_is_not() {
    let mul_overflow = |k: &str| {
        cfg_of(&alloc::format!(
            r#"
fn mul_overflow(_1: u8) -> () {{
    let mut _0: ();
    let mut _2: bool;
    let mut _3: (u8, bool);
    let mut _4: bool;
    bb0: {{
        _2 = Lt(copy _1, const 10_u8);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }}
    bb1: {{
        _3 = MulWithOverflow(copy _1, const {k}_u8);
        _4 = copy (_3.1: bool);
        switchInt(move _4) -> [0: bb3, otherwise: bb2];
    }}
    bb2: {{
        unreachable;
    }}
    bb3: {{
        return;
    }}
}}
"#
        ))
    };

    let safe = mul_overflow("7");
    assert!(matches!(can_reach(&safe, 2, Bound::default()), Reachability::Possible { .. }));
    assert_eq!(
        can_reach_with_data(&safe, 2, Bound::default(), Target::UNSTATED),
        Reachability::Unreachable,
        "x < 10 makes `x * 7` fit in a u8 (max 63)"
    );

    let risky = mul_overflow("30");
    let r = can_reach_with_data(&risky, 2, Bound::default(), Target::UNSTATED);
    assert!(
        matches!(r, Reachability::Possible { .. }),
        "x = 9 makes `9 * 30 = 270` overflow a u8, so bb2 is genuinely reachable. got {r:?}"
    );
}

/// The SIGNED checked multiply is REFUSED BY NAME rather than given an approximate flag.
///
/// This is the disclosure half of partial support. The wrapping value is encodable and the signed
/// overflow flag is not, so the statement is refused and says which of the two it was — a caller
/// reading `rvalue-mul-checked-signed` knows exactly what is missing and that nothing was guessed.
#[test]
fn a_signed_checked_multiply_is_refused_by_name() {
    let c = cfg_of(
        r#"
fn smul(_1: i8) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: (i8, bool);
    let mut _4: bool;
    bb0: {
        _2 = Lt(copy _1, const 10_i8);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = MulWithOverflow(copy _1, const 7_i8);
        _4 = copy (_3.1: bool);
        switchInt(move _4) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#,
    );
    let l = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    assert_eq!(
        l.coverage.statements_refused.rvalue_mul_checked_signed, 1,
        "a signed MulWithOverflow must be refused under its own name: {:?}",
        l.coverage.statements_refused.ranked()
    );
    // Refused means NOT PROVEN. `x < 10` does not bound `x` below, so `-100 * 7` really does
    // overflow an i8 and the block really is reachable — the honest answer for an unencoded flag.
    assert!(matches!(
        can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED),
        Reachability::Possible { .. }
    ));
}

/// A multiply or shift by a RUNTIME value stays refused, and is counted APART from the literal
/// forms — the two are different pieces of work and one bucket could not price either.
#[test]
fn a_variable_shift_stays_refused_and_a_variable_multiply_is_now_encoded() {
    let c = cfg_of(
        r#"
fn varmul(_1: u32, _2: u32) -> () {
    let mut _0: ();
    let mut _3: u32;
    let mut _4: u32;
    let mut _5: bool;
    bb0: {
        _3 = Mul(copy _1, copy _2);
        _4 = Shl(copy _1, copy _2);
        _5 = Ge(copy _3, const 70_u32);
        switchInt(move _5) -> [0: bb2, otherwise: bb1];
    }
    bb1: {
        unreachable;
    }
    bb2: {
        return;
    }
}
"#,
    );
    let l = lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("acyclic");
    let r = &l.coverage.statements_refused;
    // VALPARITY-15 (2026-10-16): the runtime multiplier is ENCODED now (`mul_var`, exact), so it is no longer refused.
    assert_eq!(r.rvalue_mul_variable, 0, "a runtime multiplier is encoded: {:?}", r.ranked());
    assert_eq!(r.rvalue_shift_variable, 1, "a runtime shift amount: {:?}", r.ranked());
    assert_eq!(r.rvalue_mul, 0, "and NEITHER may be counted as the cheap literal form");
    assert_eq!(r.rvalue_shift, 0);
}

/// A stated target, or a panic naming the width that was rejected. Tests only.
fn t(bits: u32) -> Target {
    Target::pointer_bits(bits).unwrap_or_else(|| panic!("{bits} is not a pointer width"))
}

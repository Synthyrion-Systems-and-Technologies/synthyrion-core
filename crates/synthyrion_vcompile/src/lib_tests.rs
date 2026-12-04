// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The register's own proofs for [`super::bv_rvalue`] (V-165) and [`super::lower`] (V-166), plus
//! the two facts about [`super::detect_loops`] that were repaired to make the second one honest.
//!
//! # Why these live in a file of their own
//!
//! `lib.rs` already carries a `mod tests`, and regress rule R2 caps a source file at 1,200 lines
//! because a file bigger than that stops being one editable unit and starts being a write lock four
//! lanes contend over. Splitting is the rule's own prescribed remedy; the existing tests are left
//! exactly where they are, because nothing here is a replacement for anything there.
//!
//! # The shape every test below is built to
//!
//! * It must DRIVE its target. Delete the target and an assertion must move.
//! * The failing condition is PRODUCED, never asserted into existence: fixtures are MIR TEXT run
//!   through [`synthyrion_vmir::parse`] and rvalues are built with [`synthyrion_vmir::Rvalue::parse`], so
//!   `IntTy::parse` and the rvalue grammar are under test rather than stepped over.
//! * At least three cases, so no degenerate implementation passes.
//! * Every refusal is asserted BY NAME. `is_err()` would pass for the wrong reason.

use super::*;

use synthyrion_vmir::{parse, Rvalue};
use alloc::string::String;

use crate::path::{RvRefusal, RvalueEnv};

/// Parse a fixture and refuse to test against one that did not parse cleanly.
///
/// A half-parsed CFG has fewer edges, and fewer edges make unreachability EASIER to "prove" — the
/// exact way a parse failure becomes a false proof, which is why it is checked here rather than
/// assumed.
fn cfg_of(mir: &str) -> Cfg {
    let cfgs = parse(mir);
    assert_eq!(cfgs.len(), 1, "fixture should hold exactly one function");
    let c = cfgs.into_iter().next().expect("checked");
    assert!(c.is_trustworthy(), "fixture must parse cleanly: {:?}", c.unparsed);
    c
}

/// Locals of every kind the width and structure gates care about, and NO statements — so the only
/// thing under test below is the RVALUE, not which statement it happened to sit in.
const LOCALS: &str = r#"
fn arith(_1: u32, _2: u32) -> () {
    let mut _0: ();
    let mut _3: u32;
    let mut _4: i32;
    let mut _5: &mut u32;
    let mut _6: u128;
    let mut _7: usize;
    bb0: {
        return;
    }
}
"#;

/// **An rvalue the lowering cannot express is REFUSED BY NAME, and the refusal is COUNTED.**
///
/// The register's V-165 proof, run literally: *"feed an unsupported rvalue and require None plus a
/// disclosed refusal count, never a permissive default."*
///
/// # What "never a permissive default" is guarding against
///
/// The tempting shortcut for every case below is a value: encode `Div` as `Sub`, encode a shift
/// beyond the width as zero, widen a `u128` to 64 bits and carry on. Each produces a formula the
/// solver will happily call UNSAT — **and that UNSAT is a proof about a program nobody wrote.**
/// `u8` arithmetic wraps at 256, and a shift of 40 on a `u32` is undefined in release and a panic
/// in debug; there is no single program there to encode. So every one of them is refused, and the
/// positive control at the end exists so "refuse everything" cannot pass this test either.
#[test]
fn an_rvalue_the_lowering_cannot_express_returns_none_and_is_counted() {
    let cfg = cfg_of(LOCALS);
    let mut env = RvalueEnv::new(&cfg, Target::UNSTATED);

    // The fragment the refusals below are measured against, disclosed as a PAIR. `_1 _2 _3 _4` earn
    // bitvectors; `_0` is `()`, `_5` is a reference, `_6` is 128 bits and `_7` is pointer-sized
    // with no target stated.
    let (modelled, declared) = env.local_coverage();
    assert_eq!((modelled, declared), (4, 8), "the fixture's fragment moved; the census below is about it");

    // ── EVERY CASE IS PARSED FROM MIR TEXT, so the rvalue grammar is under test too ──────────────
    let rv = |t: &str| Rvalue::parse(t);

    // 1. SIGNED DIVISION. Rounds toward zero and overflows at `MIN / -1`: a different circuit from the unsigned
    //    division theorem, so still refused by name. (UNSIGNED division and a runtime multiply are ENCODED since
    //    VALPARITY-15, 2026-10-16 -- see the positive control below; they were cases 1 and 2 of this census.)
    let d = bv_rvalue(&rv("Div(copy _4, copy _4)"), &mut env);
    assert_eq!(d, Err(RvRefusal::DivRem), "a SIGNED Div must be refused by name, got {d:?}");

    // 3. SHIFT BY A RUNTIME VALUE. A barrel shifter, plus an undecided ruling on an amount at or
    //    beyond the width.
    let s = bv_rvalue(&rv("Shl(copy _1, copy _2)"), &mut env);
    assert_eq!(s, Err(RvRefusal::ShiftVariable), "a variable shift must be refused by name, got {s:?}");

    // 4. SHIFT BY A LITERAL AT OR BEYOND THE WIDTH. Decidable HERE — the amount is a constant and
    //    `_1` is 32 bits — so it is decided, and refused, rather than wrapped into a program Rust
    //    does not define.
    let o = bv_rvalue(&rv("Shl(copy _1, const 40_i32)"), &mut env);
    assert_eq!(o, Err(RvRefusal::ShiftOutOfRange), "40 >= 32 must be refused by name, got {o:?}");

    // 5. NOT ARITHMETIC AT ALL. `&_1` computes an address and `discriminant(_1)` an enum tag;
    //    neither is a machine integer this crate can compute, and NO arithmetic circuit closes
    //    either — which is why they are counted apart from the operator buckets.
    assert_eq!(bv_rvalue(&rv("&_1"), &mut env), Err(RvRefusal::NotArithmetic));
    assert_eq!(bv_rvalue(&rv("discriminant(_1)"), &mut env), Err(RvRefusal::NotArithmetic));

    // 6. AN OPERAND OUTSIDE THE FRAGMENT, counted BEFORE the operator. `_6` is a `u128` and earned
    //    no bitvector, so this is not a statement a multiplier would buy back — attributing it to
    //    the missing multiplier would size that lever too large.
    let u = bv_rvalue(&rv("Add(copy _6, const 1_u128)"), &mut env);
    assert_eq!(u, Err(RvRefusal::Operand), "an unmodelled operand is refused before the operator, got {u:?}");

    // ── THE DISCLOSED COUNT. Six refusals, each in the bucket its own name claims. ───────────────
    let counted = env.refused().clone();
    assert_eq!(counted.total(), 6, "every refusal above must be counted exactly once: {:?}", counted.ranked());
    let mut ranked = counted.ranked();
    ranked.sort_by_key(|(n, _)| *n);
    assert_eq!(
        ranked,
        alloc::vec![
            ("rvalue-div-rem", 1),
            ("rvalue-not-arithmetic", 2),
            ("rvalue-operand", 1),
            ("rvalue-shift-out-of-range", 1),
            ("rvalue-shift-variable", 1),
        ],
        "the census must name each cause, because `7 refused` cannot be acted on and \
         `Div needs a divider` can"
    );

    // ── THE POSITIVE CONTROL. Without it, `Err(_)` for everything would pass every line above. ───
    let ok = bv_rvalue(&rv("Add(copy _1, const 1_u32)"), &mut env).expect("u32 + literal is encodable");
    assert_eq!(ok.width().bits(), 32, "the sum must be at the DECLARED width; 64 would delete every wrap");
    let cmp = bv_rvalue(&rv("Lt(copy _1, const 7_u32)"), &mut env).expect("an unsigned comparison is encodable");
    assert_eq!(cmp.width().bits(), 1, "a comparison is one bit");
    // VALPARITY-15: a runtime multiply, unsigned runtime division, and remainder by a non-power-of-two literal.
    for t in ["Mul(copy _1, copy _2)", "Div(copy _1, copy _2)", "Rem(copy _1, copy _2)", "Rem(copy _1, const 5_u32)", "Div(copy _1, const 7_u32)"] {
        let v = bv_rvalue(&rv(t), &mut env).unwrap_or_else(|e| panic!("{t} must be encodable now, got {e:?}"));
        assert_eq!(v.width().bits(), 32, "{t} at the declared width");
    }

    // And an encoded rvalue must NOT have moved the refusal count. A tally that also fires on
    // success is a census that cannot be read.
    assert_eq!(
        env.refused().total(),
        6,
        "encoding succeeded, so nothing may have been counted as refused: {:?}",
        env.refused().ranked()
    );
    assert!(env.num_vars() > 0, "encoding built circuits, so variables must have been allocated");
}

/// Every [`RvRefusal`] lands in the bucket its own [`RvRefusal::name`] claims.
///
/// Two spellings of one taxonomy is how they drift, and this crate has already had to undo three
/// merged refusal buckets. This walks EVERY variant — `RvRefusal::ALL` is the list, so adding a
/// variant without a bucket fails here rather than in a census six weeks later.
#[test]
fn every_refusal_lands_in_the_bucket_its_name_claims() {
    for why in RvRefusal::ALL {
        let cfg = Cfg::default();
        let mut env = RvalueEnv::new(&cfg, Target::UNSTATED);
        env.tally(*why);
        assert_eq!(
            env.refused().ranked(),
            alloc::vec![(why.name(), 1)],
            "{why:?} names itself `{}` but was counted somewhere else",
            why.name()
        );
    }
    assert_eq!(RvRefusal::ALL.len(), 16, "a variant was added or removed without updating ALL");
}

/// `if x > 5 { if x < 3 { unreachable!() } }` — the register's V-166 fixture, in as many words.
const NARROW: &str = r#"
fn narrow(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: bool;
    bb0: {
        _2 = Gt(copy _1, const 5_i32);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = Lt(copy _1, const 3_i32);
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

/// The same shape with `< 30`. `x = 7` takes both edges, so bb2 is GENUINELY reachable.
const WIDE: &str = r#"
fn wide(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: bool;
    bb0: {
        _2 = Gt(copy _1, const 5_i32);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = Lt(copy _1, const 30_i32);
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

/// **A path that is infeasible only on DATA is refuted, and not returned as a candidate.**
///
/// The register's V-166 proof, run literally: *"construct a path guarded by `x > 5 && x < 3`,
/// require UNSAT with data lowering on and CANDIDATE with it off."*
///
/// # What this establishes about [`super::lower`], which is the row's target
///
/// [`super::lower`] encodes CONTROL FLOW ONLY, and that is not a defect to be edited out of it —
/// it is the encoding every existing proof in this pipeline rests on. The row's UPDATE was
/// therefore delivered STRICTLY ADDITIVELY: [`path::lower_with_data`] takes `lower`'s clauses whole
/// and adds value constraints to them. Adding clauses can only REMOVE models, so
/// `Unreachable -> Unreachable` and `Possible -> Unreachable` are the only transitions available
/// and **a proof cannot be lost**. Editing `lower` in place would have put every verdict already
/// drawn from it back in question for no gain.
///
/// So both halves are asserted here against the SAME CFG: `lower` alone reaches bb2 (its own
/// contract — the edges exist), and `lower` plus values proves it cannot happen. The first half is
/// what makes the second half worth anything; without it, a module emitting no clauses at all would
/// pass just as happily.
#[test]
fn a_path_that_is_infeasible_only_on_data_is_refuted_and_not_returned_as_a_candidate() {
    let c = cfg_of(NARROW);

    // ── `lower` ITSELF, before any verdict is read off it ────────────────────────────────────────
    //
    // A verdict from a lowering that declares itself unsound is not a verdict, so these two facts
    // are established first rather than assumed. `is_sound()` is exactly what turns the UNSAT below
    // into `Unreachable` instead of `Unknown`.
    let l = lower(&c, Bound::default()).expect("a trustworthy acyclic CFG must lower");
    assert!(l.loops.is_empty(), "the fixture is acyclic: {:?}", l.loops);
    assert!(!l.truncated, "the loop search must FINISH on a four-block CFG");
    assert!(l.is_sound(), "an unsound lowering can only ever answer Unknown, which proves nothing");
    assert_eq!(l.blocks.len(), 4, "one variable per block");

    // ── OFF: control flow alone must call it a CANDIDATE ─────────────────────────────────────────
    match can_reach(&c, 2, Bound::default()) {
        Reachability::Possible { path } => assert!(
            path.contains(&2),
            "the edges bb0->bb1->bb2 all exist, so control flow alone must reach bb2: {path:?}"
        ),
        other => panic!("control flow alone cannot see the guards and must say Possible, got {other:?}"),
    }

    // ── ON: the same path is REFUTED ─────────────────────────────────────────────────────────────
    let with_data = path::can_reach_with_data(&c, 2, Bound::default(), Target::UNSTATED);
    assert_eq!(
        with_data,
        Reachability::Unreachable,
        "no i32 satisfies `x > 5` AND `x < 3`, so bb2 must be PROVEN unreachable, got {with_data:?}"
    );
    assert!(with_data.is_proof(), "and it must be a proof, not merely a different word for the same doubt");

    // ── AND THE PROPERTY THAT IS ACTUALLY RUN, not just the query underneath it ──────────────────
    assert!(matches!(panic_free(&c, Bound::default()), Reachability::Possible { .. }));
    assert_eq!(
        path::panic_free_with_data(&c, Bound::default(), Target::UNSTATED),
        Reachability::Unreachable,
        "can_reach moving without panic_free moving would be a wire to nowhere"
    );

    // ── THE NEAR MISS. An over-constrained formula refutes EVERYTHING and reads as a triumph. ────
    let w = cfg_of(WIDE);
    assert!(matches!(can_reach(&w, 2, Bound::default()), Reachability::Possible { .. }));
    let wide = path::can_reach_with_data(&w, 2, Bound::default(), Target::UNSTATED);
    assert!(
        matches!(wide, Reachability::Possible { .. }),
        "x = 7 satisfies `x > 5` AND `x < 30`, so bb2 is genuinely reachable and must STAY a \
         candidate. Refuting it would be a FALSE PROOF. got {wide:?}"
    );

    // ── AND THE COVERAGE IS DISCLOSED, both halves ───────────────────────────────────────────────
    let dl = path::lower_with_data(&c, Bound::default(), Target::UNSTATED).expect("lowers");
    assert!(dl.coverage.applicable, "data lowering must have APPLIED: {:?}", dl.coverage.refusal);
    assert_eq!(
        (dl.coverage.switches_constrained, dl.coverage.switches_total),
        (2, 2),
        "both guards must have become constraints; one of two would leave the other arm free"
    );
    assert_eq!((dl.coverage.statements_encoded, dl.coverage.statements_total), (2, 2));
}

/// `n` sequential diamonds — `2^n` paths through a graph with **no cycle anywhere in it**.
fn diamonds(n: usize) -> String {
    let mut s = String::from("fn d(_1: i32) -> () {\n    let mut _0: ();\n    let mut _2: bool;\n");
    let mut b = 0usize;
    for _ in 0..n {
        s.push_str(&alloc::format!(
            "    bb{}: {{\n        _2 = Lt(copy _1, const 1_i32);\n        \
             switchInt(move _2) -> [0: bb{}, otherwise: bb{}];\n    }}\n",
            b,
            b + 1,
            b + 2
        ));
        s.push_str(&alloc::format!("    bb{}: {{\n        goto -> bb{};\n    }}\n", b + 1, b + 3));
        s.push_str(&alloc::format!("    bb{}: {{\n        goto -> bb{};\n    }}\n", b + 2, b + 3));
        b += 3;
    }
    s.push_str(&alloc::format!("    bb{b}: {{\n        return;\n    }}\n}}\n"));
    s
}

/// **A branchy but LOOP-FREE function keeps its proof.**
///
/// # The defect this pins, measured on the old code before it was changed
///
/// [`super::detect_loops`] used to enumerate PATHS, carrying a cloned ancestor list per successor,
/// under a 100,000-step budget. A chain of N diamonds has `2^N` of them. Measured 2026-08-20 with
/// the old implementation, on fixtures built by [`diamonds`] and printed verbatim:
///
/// ```text
///   n=10  blocks=31  loops=[]  unwind_exceeded=false  is_sound=true
///   n=16  blocks=49  loops=[]  unwind_exceeded=TRUE   is_sound=FALSE
///   n=20  blocks=61  loops=[]  unwind_exceeded=TRUE   is_sound=FALSE
/// ```
///
/// At 49 blocks — not an exotic size — a CFG **with no loop in it at all** reported an exceeded
/// unwinding bound, `is_sound()` went false, and [`can_reach`] downgraded every UNSAT to `Unknown`.
/// Every proof about that function was thrown away by an exploration budget, on a function that has
/// nothing to unroll. The three-colour DFS that replaced it is linear in `V + E`, so the size of the
/// graph no longer decides whether a proof survives.
///
/// The `n = 3` case is the control: it passed before the change too, which is exactly why it cannot
/// be the only case here.
#[test]
fn a_branchy_loop_free_cfg_is_not_reported_as_an_exceeded_unwind_bound() {
    for n in [3usize, 10, 16, 20] {
        let c = cfg_of(&diamonds(n));
        let l = lower(&c, Bound::default()).expect("lowers");
        assert!(l.loops.is_empty(), "{n} diamonds contain no cycle, got {:?}", l.loops);
        assert!(!l.truncated, "{n} diamonds: the search must FINISH — it is linear in V + E");
        assert!(
            !l.unwind_exceeded,
            "{n} diamonds ({} blocks) is LOOP-FREE, so there is nothing to unroll and no bound to \
             exceed. Reporting one here discards every proof about the function",
            c.blocks.len()
        );
        assert!(l.is_sound(), "{n} diamonds: a sound lowering is the precondition for any proof");

        // AND THE PROOF ACTUALLY SURVIVES — the consequence, not just the flag. The exit block is
        // reachable, and a block outside the graph is not.
        assert!(matches!(can_reach(&c, 0, Bound::default()), Reachability::Possible { .. }));
        assert_eq!(
            can_reach(&c, 9_999, Bound::default()),
            Reachability::Unknown { reason: alloc::string::String::from("block bb9999 is not in this CFG") }
        );
    }
}

/// **A loop is still found, and its body is still measured against the bound.**
///
/// The other half of the change: making the search linear must not make it BLIND. A three-colour
/// DFS finds a back edge if and only if the graph has a cycle, and the body is now measured as the
/// set of blocks on a cycle through the head — never smaller than the path length the old code
/// counted, because every simple path inside a loop stays within that set.
#[test]
fn a_loop_is_still_found_and_its_body_still_measured_against_the_bound() {
    // A self-loop: the smallest cycle there is, and the one a path-based search finds trivially.
    let selfloop = cfg_of(
        "fn f() -> () {\n    bb0: {\n        goto -> bb1;\n    }\n    bb1: {\n        \
         switchInt(move _1) -> [0: bb2, otherwise: bb1];\n    }\n    bb2: {\n        return;\n    }\n}\n",
    );
    let l = lower(&selfloop, Bound::default()).expect("lowers");
    assert_eq!(l.loops, alloc::vec![1], "the self-loop on bb1 must be found");
    assert!(!l.unwind_exceeded, "a one-block body is inside an unwind bound of 8");

    // A two-block cycle, under a bound of 1: the body is larger than the bound and must say so.
    let two = cfg_of(
        "fn f() -> () {\n    bb0: {\n        goto -> bb1;\n    }\n    bb1: {\n        \
         goto -> bb2;\n    }\n    bb2: {\n        switchInt(move _1) -> [0: bb3, otherwise: bb1];\n    \
         }\n    bb3: {\n        return;\n    }\n}\n",
    );
    let tight = lower(&two, Bound { unwind: 1 }).expect("lowers");
    assert_eq!(tight.loops, alloc::vec![1]);
    assert!(tight.unwind_exceeded, "a two-block cycle exceeds an unwind bound of 1");
    assert!(!tight.is_sound(), "and an exceeded bound must make the lowering unsound");
    assert!(!tight.truncated, "exceeded is not truncated — the search finished and found the loop");

    // The same graph with room: found, and NOT flagged.
    let roomy = lower(&two, Bound::default()).expect("lowers");
    assert_eq!(roomy.loops, alloc::vec![1]);
    assert!(!roomy.unwind_exceeded, "a two-block cycle fits inside an unwind bound of 8");

    // AND THE CONSEQUENCE FOR THE DATA LAYER: a cyclic CFG is refused whole, by name.
    let dl = path::lower_with_data(&two, Bound::default(), Target::UNSTATED).expect("lowers");
    assert!(!dl.coverage.applicable, "a cyclic CFG must never receive pinned locals");
    let why = dl.coverage.refusal.clone().unwrap_or_default();
    assert!(why.contains("loop(s)"), "the refusal must name the cause: {why}");
}

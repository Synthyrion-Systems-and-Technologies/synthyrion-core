// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_vmir` tests — the MIR fixtures and their proofs, in their own file.
//!
//! Split out of `lib.rs` on 2026-08-13, when that file reached 1,291 lines and tripped this
//! project's own `regress` rule R2-file-size (ceiling 1,200). The growth was the `Assert` and
//! `Drop` terminators: real MIR writes `assert(..) -> [success: bbN, unwind: bbM]`, which
//! CONTINUES, and parsing it as `Diverge` had severed every real CFG at its first bounds check.
//!
//! Baselining was available and was not taken, for the reason R2 exists: a 1,200-line file is one
//! write surface, and a whole-file write is last-writer-wins — `8c7ff70e` is 11,317 lines and six
//! clobbers in one session. The fixtures here are large and change for reasons that have nothing
//! to do with the parser, which is exactly the split R2 asks for.

use super::*;

/// Real `rustc --emit=mir` output for a three-branch clamp.
const CLAMP: &str = r#"
// WARNING: This output format is intended for human consumers only
fn clamp(_1: i32) -> i32 {
debug x => _1;
let mut _0: i32;
let mut _2: bool;
let mut _3: bool;

bb0: {
    _2 = Lt(copy _1, const 0_i32);
    switchInt(move _2) -> [0: bb2, otherwise: bb1];
}

bb1: {
    _0 = const 0_i32;
    goto -> bb5;
}

bb2: {
    _3 = Gt(copy _1, const 100_i32);
    switchInt(move _3) -> [0: bb4, otherwise: bb3];
}

bb3: {
    _0 = const 100_i32;
    goto -> bb5;
}

bb4: {
    _0 = copy _1;
    goto -> bb5;
}

bb5: {
    return;
}
}
"#;

#[test]
fn real_rustc_output_parses_completely() {
    let cfgs = parse(CLAMP);
    assert_eq!(cfgs.len(), 1);
    let c = &cfgs[0];
    assert_eq!(c.name, "clamp");
    assert_eq!(c.params, alloc::vec![1]);
    assert_eq!(c.blocks.len(), 6);
    assert!(c.unparsed.is_empty(), "unparsed: {:?}", c.unparsed);
    assert!(c.is_trustworthy());
}

#[test]
fn the_control_flow_is_actually_recovered() {
    let c = &parse(CLAMP)[0];
    match &c.block(0).unwrap().terminator {
        Terminator::SwitchInt { on, on_place, targets, otherwise } => {
            assert_eq!(*on, 2);
            assert_eq!(*on_place, crate::SwitchOn::PlainLocal);
            assert_eq!(targets, &alloc::vec![(0i128, 2u32)]);
            assert_eq!(*otherwise, 1);
        }
        other => panic!("bb0 should switch, got {other:?}"),
    }
    assert_eq!(c.block(1).unwrap().terminator, Terminator::Goto(5));
    assert_eq!(c.block(5).unwrap().terminator, Terminator::Return);
}

#[test]
fn every_edge_resolves_and_nothing_is_stranded() {
    // A dangling edge means a jump was recorded to a block never parsed, and an unreachable block
    // often means a jump was MISSED. Both would quietly shrink the path set.
    let c = &parse(CLAMP)[0];
    assert!(c.edges_resolve());
    assert!(c.unreachable_blocks().is_empty(), "{:?}", c.unreachable_blocks());
}

#[test]
fn an_unknown_terminator_is_reported_rather_than_dropped() {
    // THE property. A terminator the parser did not understand, silently discarded, removes every
    // path through its block — and fewer paths are easier to refute, so a parse failure would
    // present itself as a stronger proof.
    let mir = "fn f() -> () {\n    bb0: {\n        somethingNew(_1) -> [ok: bb1];\n    }\n    bb1: {\n        return;\n    }\n}\n";
    let c = &parse(mir)[0];
    let t = &c.block(0).unwrap().terminator;
    assert!(
        matches!(t, Terminator::Unmodelled(_) | Terminator::Call { .. }),
        "an unknown terminator must be named, got {t:?}"
    );
}

#[test]
fn a_panic_block_is_distinguished_from_a_return() {
    // Reaching one IS the property being checked, so folding it into "no successors" alongside
    // Return would erase the question.
    //
    // This test used `assert(..)` as its example until 2026-08-13, and in doing so it ENCODED
    // THE BUG: an assert is not unconditionally divergent — it continues on success. The intent
    // was always right; the example was the one construct that disproves it. `unreachable` is a
    // real divergence and makes the same point without asserting something false.
    let mir = "fn f() -> () {\n    bb0: {\n        unreachable;\n    }\n    bb1: {\n        return;\n    }\n}\n";
    let c = &parse(mir)[0];
    assert!(c.block(0).unwrap().terminator.is_divergent());
    assert_eq!(c.divergent_blocks(), alloc::vec![0]);
    assert!(!c.block(1).unwrap().terminator.is_divergent());
}

#[test]
fn an_assert_continues_on_success_and_keeps_both_edges() {
    // THE REGRESSION THIS FIXES. Parsing `assert` as a divergence severed every real CFG at the
    // first bounds check — 40 of 45 blocks unreachable in a real `base64_decode`.
    let mir = "fn f() -> () {\n    bb0: {\n        assert(move _3, \"boom\", move _4) -> [success: bb1, unwind: bb2];\n    }\n    bb1: {\n        return;\n    }\n    bb2: {\n        resume;\n    }\n}\n";
    let c = &parse(mir)[0];
    let t = &c.block(0).unwrap().terminator;
    assert!(!t.is_divergent(), "an assert has a normal path and is not a divergence");
    assert_eq!(
        t.successors(),
        alloc::vec![1, 2],
        "BOTH edges — dropping the failure path is the vacuity this variant exists to avoid"
    );
    assert!(matches!(t, Terminator::Assert { cond: Some(3), success: 1, unwind: Some(2), .. }), "{t:?}");
}

#[test]
fn unwind_continue_is_an_absent_edge_not_a_missing_one() {
    let mir = "fn f() -> () {\n    bb0: {\n        assert(move _3, \"boom\") -> [success: bb1, unwind continue];\n    }\n    bb1: {\n        return;\n    }\n}\n";
    let c = &parse(mir)[0];
    let t = &c.block(0).unwrap().terminator;
    assert!(matches!(t, Terminator::Assert { unwind: None, success: 1, .. }), "{t:?}");
    assert_eq!(t.successors(), alloc::vec![1], "unwinding out of the function reaches no block HERE");
}

#[test]
fn an_assert_with_an_unreadable_target_must_not_become_a_silent_divergence() {
    // Falling back to Diverge would truncate the graph invisibly — the original defect. It must
    // land in Unmodelled, which marks the whole CFG untrustworthy.
    let mir = "fn f() -> () {\n    bb0: {\n        assert(move _3, \"boom\") -> [something unreadable];\n    }\n}\n";
    let c = &parse(mir)[0];
    assert!(!c.is_trustworthy(), "an unreadable assert must poison the CFG, not shrink it");
}

#[test]
fn a_cleanup_annotated_block_header_is_a_block_not_a_mystery() {
    // `bb45 (cleanup): {` -- splitting on ':' yielded "45 (cleanup)", which does not parse, so
    // the whole block was dropped. Cleanup blocks are exactly the unwind targets `assert` and
    // `drop` name, so losing them left dangling edges into blocks never recorded.
    let mir = "fn f() -> () {
bb0: {
    goto -> bb1;
}
bb1 (cleanup): {
    resume;
}
}
";
    let c = &parse(mir)[0];
    assert_eq!(c.blocks.len(), 2, "unparsed: {:?}", c.unparsed);
    assert!(c.block(1).is_some(), "the cleanup block must exist");
    assert!(c.is_trustworthy(), "unparsed: {:?}", c.unparsed);
}

#[test]
fn a_drop_continues_and_keeps_both_edges() {
    let mir = "fn f() -> () {
bb0: {
    drop(_2) -> [return: bb1, unwind: bb2];
}
bb1: {
    return;
}
bb2 (cleanup): {
    resume;
}
}
";
    let c = &parse(mir)[0];
    let t = &c.block(0).unwrap().terminator;
    assert!(matches!(t, Terminator::Drop { place: Some(2), target: 1, unwind: Some(2) }), "{t:?}");
    assert_eq!(t.successors(), alloc::vec![1, 2]);
    assert!(t.may_panic(), "a user Drop impl may panic; over-reporting panic sites is the safe direction");
    assert!(!t.is_divergent(), "a drop continues normally");
}

#[test]
fn unwind_terminate_names_no_block_here() {
    let mir = "fn f() -> () {
bb0: {
    drop(_2) -> [return: bb1, unwind terminate(cleanup)];
}
bb1: {
    return;
}
}
";
    let c = &parse(mir)[0];
    assert!(matches!(c.block(0).unwrap().terminator, Terminator::Drop { unwind: None, .. }));
    assert!(c.is_trustworthy(), "unparsed: {:?}", c.unparsed);
}

#[test]
fn resume_is_a_divergence_and_terminates_a_cleanup_block() {
    // Without it every cleanup block closed "with no terminator" and poisoned the whole CFG.
    let mir = "fn f() -> () {
bb0: {
    resume;
}
}
";
    let c = &parse(mir)[0];
    assert!(c.block(0).unwrap().terminator.is_divergent());
    assert!(c.is_trustworthy(), "unparsed: {:?}", c.unparsed);
}

/// **A real, explicit `panic!()` is invisible to `may_panic()` — measured against actual rustc
/// output, not invented syntax.**
///
/// `rustc --edition 2021 --emit=mir --crate-type=lib` on
/// `if cond { panic!("invariant violated") }` produces, verbatim (captured 2026-09-03 from a real
/// probe file, only block numbers kept as rustc emitted them):
///
/// ```text
/// bb4: {
///     _9 = Arguments::<'_>::from_str(const "invariant violated") -> [return: bb6, unwind continue];
/// }
/// bb6: {
///     _8 = std::rt::panic_fmt(move _9) -> unwind continue;
/// }
/// ```
///
/// `bb6`'s terminator has NO `return:` edge — only `unwind continue` — which is exactly how rustc
/// marks a callee that never returns normally. That is a `Terminator::Call { target: None, .. }`,
/// and `may_panic()`'s match arms are `Diverge | Assert | Drop`. `Call` is not one of them, so this
/// block reads as an ORDINARY block that merely has no successors, not as a panic site — and
/// `Cfg::divergent_blocks` (the prover's own target list, built by filtering on `may_panic()`)
/// never offers it to `synthyrion_vcompile::panic_free` at all. A property that is never a *target* is
/// never *unreachable* by omission, so `panic_free` would report this function PROVEN panic-free —
/// a false proof through the exact channel `synthyrion_prover`'s own docs warn about ("under-reporting
/// produces a FALSE proof").
///
/// This is the control for [`a_diverging_call_is_a_panic_site`]: it proves the gap exists on rustc's
/// OWN emitted shape before the sibling test proves the fix closes it.
#[test]
fn a_diverging_call_with_no_return_edge_is_a_panic_site() {
    let mir = "fn f() -> () {\n    bb0: {\n        _8 = std::rt::panic_fmt(move _9) -> unwind continue;\n    }\n}\n";
    let c = &parse(mir)[0];
    let t = &c.block(0).unwrap().terminator;
    assert!(
        matches!(t, Terminator::Call { target: None, .. }),
        "the fixture no longer parses to a target-less Call, so this test no longer exercises the \
         gap it names: {t:?}"
    );
    assert!(t.successors().is_empty(), "a diverging call has no normal successor");
    assert!(
        t.may_panic(),
        "a Call terminator with NO return edge is rustc's own signal that the callee never returns \
         — the same signal an explicit panic!()/unreachable!()/process::abort() produces — and \
         `may_panic` must count it or a real user panic is invisible to the panic-freedom prover"
    );
}

/// The paired negative control: a Call that DOES return must stay unaffected. Without this, the fix
/// above could be satisfied by making every `Call` count as a panic site — which would make the
/// prover unable to certify ANY function that calls anything, the opposite failure from a check
/// that cannot fail.
#[test]
fn a_call_with_a_return_edge_is_not_a_panic_site() {
    let mir = "fn f() -> () {\n    bb0: {\n        _4 = helper(move _1) -> [return: bb1, unwind continue];\n    }\n    bb1: {\n        return;\n    }\n}\n";
    let c = &parse(mir)[0];
    let t = &c.block(0).unwrap().terminator;
    assert!(matches!(t, Terminator::Call { target: Some(1), .. }), "{t:?}");
    assert_eq!(t.successors(), alloc::vec![1]);
    assert!(!t.may_panic(), "an ordinary returning call must not be treated as a panic site: {t:?}");
}

#[test]
fn a_compound_condition_reports_no_local_rather_than_inventing_one() {
    let mir = "fn f() -> () {\n    bb0: {\n        assert(!move (_6.1: bool), \"overflow\") -> [success: bb1, unwind continue];\n    }\n    bb1: {\n        return;\n    }\n}\n";
    let c = &parse(mir)[0];
    assert!(matches!(c.block(0).unwrap().terminator, Terminator::Assert { cond: None, .. }));
}

/// KERNEL-MATH-4 (C10): the condition is recorded WITH its polarity. `!` means the check passes on
/// `false`; no `!` means it passes on `true`; the projection of a checked pair is kept as a
/// projection, never reduced to its base local.
#[test]
fn an_assert_records_its_condition_and_which_value_means_ok() {
    let one = |cond: &str| {
        let mir = alloc::format!(
            "fn f() -> () {{\n    bb0: {{\n        assert({cond}, \"x\") -> [success: bb1, unwind continue];\n    }}\n    bb1: {{\n        return;\n    }}\n}}\n"
        );
        parse(&mir)[0].block(0).unwrap().terminator.clone()
    };
    match one("!move (_6.1: bool)") {
        Terminator::Assert { check: Some((Operand::Projection { place, .. }, false)), .. } => {
            assert_eq!((place.base, place.field), (Some(6), Some(1)));
        }
        other => panic!("overflow flag, expected false: {other:?}"),
    }
    let t = one("move _9");
    assert!(matches!(t, Terminator::Assert { check: Some((Operand::Move(9), true)), .. }), "{t:?}");
    let t = one("!move _5");
    assert!(matches!(t, Terminator::Assert { check: Some((Operand::Move(5), false)), .. }), "{t:?}");
    let t = one("something odd");
    assert!(matches!(t, Terminator::Assert { check: None, .. }), "an unreadable condition is None, never guessed: {t:?}");
}

#[test]
fn a_truncated_dump_is_never_trustworthy() {
    // A file cut short parses into a smaller CFG that looks perfectly well-formed. It must not.
    let c = &parse("fn f() -> () {\n    bb0: {\n        goto -> bb1;\n")[0];
    assert!(!c.is_trustworthy());
    assert!(!c.unparsed.is_empty());
}

#[test]
fn a_block_with_no_terminator_is_recorded() {
    let mir = "fn f() -> () {\n    bb0: {\n        _1 = const 1_i32;\n    }\n    bb1: {\n        return;\n    }\n}\n";
    let c = &parse(mir)[0];
    assert!(!c.is_trustworthy(), "a block with no exit removes every path through it");
}

#[test]
fn parsing_nothing_yields_nothing_rather_than_a_trustworthy_emptiness() {
    // An empty CFG has no paths, and no paths refute trivially. is_trustworthy must say no.
    assert!(parse("").is_empty());
    let c = Cfg::default();
    assert!(!c.is_trustworthy());
}

#[test]
fn several_functions_in_one_dump_are_separated() {
    let two = alloc::format!("{CLAMP}\nfn other(_1: u8) -> u8 {{\n    bb0: {{\n        return;\n    }}\n}}\n");
    let cfgs = parse(&two);
    assert_eq!(cfgs.len(), 2);
    assert_eq!(cfgs[1].name, "other");
    assert!(cfgs.iter().all(|c| c.is_trustworthy()), "{:?}", cfgs);
}

/// Real `rustc --emit=mir -O` output, verbatim — including the multi-line `scope` blocks the
/// original fixture happened not to have.
const SCOPED: &str = r#"
// WARNING: This output format is intended for human consumers only
fn clamp_add(_1: u32, _2: u32) -> u32 {
debug x => _1;
debug cap => _2;
let mut _0: u32;
let mut _3: bool;
scope 1 {
    debug y => _0;
}
scope 2 (inlined core::num::<impl u32>::wrapping_add) {
}

bb0: {
    _0 = Add(copy _1, const 1_u32);
    StorageLive(_3);
    _3 = Gt(copy _0, copy _2);
    switchInt(move _3) -> [0: bb2, otherwise: bb1];
}

bb1: {
    _0 = copy _2;
    goto -> bb3;
}

bb2: {
    goto -> bb3;
}

bb3: {
    StorageDead(_3);
    return;
}
}
"#;

#[test]
fn a_multi_line_scope_does_not_end_the_function() {
    // THE bug this fixture exists for. Real MIR wraps `debug` lines in `scope N { ... }`
    // blocks; without scope tracking, the scope's closing brace read as the end of the
    // function and every basic block after it was silently dropped. An empty CFG at least
    // failed is_trustworthy() — but the function was reported unverifiable when it was
    // perfectly verifiable, on ALL real rustc output with local variables.
    let cfgs = parse(SCOPED);
    assert_eq!(cfgs.len(), 1);
    let c = &cfgs[0];
    assert_eq!(c.blocks.len(), 4, "all four blocks, not zero: {:?}", c.blocks);
    assert!(c.unparsed.is_empty(), "unparsed: {:?}", c.unparsed);
    assert!(c.is_trustworthy());
}

#[test]
fn declarations_survive_with_types_and_names_merged() {
    // `let` and `debug` arrive as separate lines for the same local. The flowmap reports on
    // variables the author wrote, not on anonymous locals, so both halves must be kept and
    // joined — including the `debug y => _0` that lives INSIDE a scope block.
    let c = &parse(SCOPED)[0];
    let x = c.decls.iter().find(|d| d.local == 1).expect("_1 declared");
    assert_eq!(x.name.as_deref(), Some("x"));
    assert_eq!(x.ty.as_deref(), Some("u32"), "a parameter's type is declared ONLY in the signature");
    let y = c.decls.iter().find(|d| d.local == 0).expect("_0 declared");
    assert_eq!(y.name.as_deref(), Some("y"), "the debug inside `scope 1` names _0");
    assert_eq!(y.ty.as_deref(), Some("u32"));
    let t = c.decls.iter().find(|d| d.local == 3).expect("_3 declared");
    assert_eq!(t.ty.as_deref(), Some("bool"));
    assert_eq!(t.name, None, "compiler temporaries have no source name — inventing one would lie");
}

#[test]
fn a_call_keeps_its_destination_and_positional_arguments() {
    let mir = "fn f(_1: u32) -> u32 {\n    bb0: {\n        _2 = helper(const 7_u32, move _1) -> [return: bb1, unwind continue];\n    }\n    bb1: {\n        return;\n    }\n}\n";
    let c = &parse(mir)[0];
    match &c.block(0).unwrap().terminator {
        Terminator::Call { func, args, dest, target } => {
            assert_eq!(func, "helper");
            // Position 0 is a constant and must OCCUPY its slot: collapsing it would shift
            // `_1` onto the wrong parameter, and the flowmap would connect the wrong variables
            // while looking plausible.
            assert_eq!(args, &alloc::vec![None, Some(1u32)]);
            assert_eq!(*dest, Some(2));
            assert_eq!(*target, Some(1));
        }
        other => panic!("expected a call, got {other:?}"),
    }
}

#[test]
fn a_projected_write_keeps_its_base_but_not_a_whole_local_claim() {
    // `(_2.0: u32) = ...` writes PART of _2. The prover must not see a whole-local overwrite
    // (constraints on the rest of _2 still hold), and the flowmap must not lose the write
    // (a field with a writer and no reader is the defect class it exists to catch).
    let mir = "fn f(_1: u32) -> u32 {\n    bb0: {\n        (_2.0: u32) = copy _1;\n        _0 = copy _1;\n        return;\n    }\n}\n";
    let c = &parse(mir)[0];
    let s = &c.block(0).unwrap().statements[0];
    assert_eq!(s.place, None, "a field write is not a whole-local write");
    assert_eq!(s.place_base, Some(2), "but the write to _2 is real and must be kept");
}

#[test]
fn a_paren_in_the_return_type_does_not_swallow_the_parameter_list() {
    // The `rfind(')')` defect. `-> ()` and `-> (A, B)` are extremely common, and on every one of
    // them the "closing" paren found belonged to the RETURN type, so the last parameter's type
    // came out as `&Finding) -> (`. It refused for a plausible-looking reason and therefore hid.
    let ps = parse_params("fn f(_1: &Finding) -> () {");
    assert_eq!(ps, alloc::vec![(1u32, "&Finding".to_string())]);

    let ps = parse_params("fn g(_1: &mut Foo, _2: u32) -> (u64, u64) {");
    assert_eq!(
        ps,
        alloc::vec![(1u32, "&mut Foo".to_string()), (2u32, "u32".to_string())]
    );

    // And the case that already worked must keep working — a return type with NO paren.
    let ps = parse_params("fn h(_1: i32, _2: Foo<A, B>) -> i32 {");
    assert_eq!(
        ps,
        alloc::vec![(1u32, "i32".to_string()), (2u32, "Foo<A, B>".to_string())]
    );

    // A parameter type that itself contains parens (a fn pointer) must still balance.
    let ps = parse_params("fn k(_1: fn(u32) -> u32, _2: u8) -> () {");
    assert_eq!(ps.len(), 2, "{ps:?}");
    assert_eq!(ps[1], (2u32, "u8".to_string()));
}

#[test]
fn a_place_keeps_its_text_so_a_projection_stays_readable() {
    // `place`/`place_base` collapse a projected write to "local 3 was partially written". The
    // projection ITSELF is not recoverable from those two, and synthyrion_vlift's memory model needs it.
    let mir = "fn f(_1: u32) -> u32 {\n    bb0: {\n        (_2.0: u32) = copy _1;\n        _0 = copy _1;\n        return;\n    }\n}\n";
    let c = &parse(mir)[0];
    let sts = &c.block(0).unwrap().statements;
    assert_eq!(sts[0].place_text, "(_2.0: u32)");
    assert_eq!(sts[1].place_text, "_0");
    assert_eq!(sts[0].place, None, "still not a whole-local write");
}

#[test]
fn a_const_suffix_is_not_a_local() {
    // `const 1_u32` contains `_u32`; a naive `_N` scan reads local 32 out of it and invents a
    // dataflow edge from a variable that does not exist.
    assert_eq!(first_local_in("const 1_u32"), None);
    assert_eq!(first_local_in("move _12"), Some(12));
    assert_eq!(first_local_in("Add(copy _1, const 1_u32)"), Some(1));
}

#[test]
fn statements_keep_their_rvalue_for_the_next_stage() {
    // synthyrion_vcompile lowers these, and the TEXT is what makes the lowering auditable — rustc states
    // this format changes without notice, so an interpretation with no source beside it could not
    // be checked.
    //
    // This test used to add that parsing the rvalue into a tree HERE would put MIR syntax knowledge
    // in two crates. The conclusion of that argument still holds — there is still exactly ONE crate
    // that understands MIR syntax — but the crate it names changed. `synthyrion_vcompile::bv` bit-blasts
    // machine integers and cannot be handed a `String`, so the tree is built here (see
    // `Statement::rv`) and `synthyrion_vcompile` consumes it. Building it there would have made it two.
    let c = &parse(CLAMP)[0];
    let s = &c.block(0).unwrap().statements[0];
    assert_eq!(s.place, Some(2));
    assert!(s.rvalue.contains("Lt("), "{}", s.rvalue);
    // And the typed tree sits beside the text rather than replacing it.
    assert!(matches!(s.rv, Rvalue::BinaryOp(BinOp::Lt, Operand::Copy(1), _)), "{:?}", s.rv);
}

#[test]
fn every_rvalue_in_the_clamp_fixture_is_typed_and_the_gate_agrees() {
    // The whole-CFG view of the same claim, on the fixture the crate header uses as its example.
    let c = &parse(CLAMP)[0];
    let counts = c.rvalue_counts();
    assert_eq!(counts.unmodelled, 0, "{:?}", c.unmodelled_rvalues());
    assert_eq!(counts.modelled_untyped, 0);
    assert_eq!(counts.typed, 5, "two comparisons and three writes to _0");
    assert!(c.data_is_trustworthy(), "a fully-typed, fully-parsed CFG must pass BOTH gates");
    // And the widths that `bv` will refuse a mismatch on come from the declarations.
    assert_eq!(c.local_ty(1), IntTy::I32);
    assert_eq!(c.local_ty(2), IntTy::Bool);
}

/// 2026-10-25: a callee whose type text contains an arrow (a fn-pointer type argument) keeps its whole name and its `return:` edge. The old parse split at the FIRST arrow, cut the name at
/// `for<'a> fn(&'a X)` and found no `bb` after it, so the call became "diverging".
#[test]
fn a_callee_with_a_fn_pointer_type_argument_keeps_its_name_and_its_return_edge() {
    let call = "Option::<&CnEntry>::map::<bool, for<'a> fn(&'a CnEntry) -> bool {CnEntry::is_ok}>";
    let mir = format!("fn f(_1: u32) -> () {{\n    bb0: {{\n        _5 = {call}(move _6, const CnEntry::is_ok) -> [return: bb2, unwind continue];\n    }}\n    bb2: {{\n        return;\n    }}\n}}\n");
    let c = &parse(&mir)[0];
    match &c.block(0).unwrap().terminator {
        Terminator::Call { func, target, .. } => {
            assert_eq!(func, call, "the callee name is whole");
            assert_eq!(*target, Some(2), "the return edge survives");
        }
        t => panic!("not a call: {t:?}"),
    }
    // two arrows in the callee, and a result with a unit-closure style name
    let call2 = "Result::<(ObjKind, u64), CsError>::map_err::<SlotRetypeError, fn(CsError) -> SlotRetypeError {conv}>";
    let mir2 = format!("fn f() -> () {{\n    bb0: {{\n        _3 = {call2}(move _4, const conv) -> [return: bb7, unwind: bb9];\n    }}\n}}\n");
    match &parse(&mir2)[0].block(0).unwrap().terminator {
        Terminator::Call { func, target, .. } => {
            assert_eq!(func, call2);
            assert_eq!(*target, Some(7));
        }
        t => panic!("not a call: {t:?}"),
    }
    // an argument that is a string constant containing ` -> `
    let mir3 = "fn f() -> () {\n    bb0: {\n        _3 = log(const \"a -> b\") -> [return: bb1, unwind continue];\n    }\n}\n";
    match &parse(mir3)[0].block(0).unwrap().terminator {
        Terminator::Call { func, target, .. } => {
            assert_eq!(func, "log");
            assert_eq!(*target, Some(1));
        }
        t => panic!("not a call: {t:?}"),
    }
}

/// CONTROL for the test above: the genuinely diverging call (`-> unwind continue`, no `return:` edge) STILL has no target, so it stays a panic site, even when its callee text has an arrow.
#[test]
fn a_genuinely_diverging_call_still_has_no_return_edge_even_with_an_arrow_in_its_callee() {
    let plain = "fn f() -> () {\n    bb0: {\n        _8 = std::rt::panic_fmt(move _9) -> unwind continue;\n    }\n}\n";
    assert!(matches!(&parse(plain)[0].block(0).unwrap().terminator, Terminator::Call { target: None, .. }));
    let arrow = "fn f() -> () {\n    bb0: {\n        _8 = diverge::<fn(u8) -> u8 {k}>(move _9) -> unwind continue;\n    }\n}\n";
    match &parse(arrow)[0].block(0).unwrap().terminator {
        Terminator::Call { func, target: None, .. } => assert_eq!(func, "diverge::<fn(u8) -> u8 {k}>"),
        t => panic!("a never-returning call must keep target None: {t:?}"),
    }
}

/// A terminator line whose last `->` lies BEFORE its first ` = ` used to slice `line[eq + 3..arrow]` backwards and panic the whole census draft. It is `Unmodelled` now, and an ordinary call is still a call.
#[test]
fn a_line_with_its_last_arrow_before_its_first_assignment_is_unmodelled_not_a_panic() {
    let hostile = "x -> y = z(";
    assert!(matches!(parse_terminator(hostile), Some(Terminator::Unmodelled(_))), "the backwards slice must be refused by name");
    let ordinary = "_4 = foo(const 1_u32, move _2) -> [return: bb3, unwind continue];";
    assert!(matches!(parse_terminator(ordinary), Some(Terminator::Call { .. })), "an ordinary call stays a call");
}

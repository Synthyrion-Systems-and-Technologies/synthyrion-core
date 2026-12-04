// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_vmir::rvalue` tests — in their own file for the reason `tests.rs` is (regress rule
//! R2-file-size: a large file is one write surface and a whole-file write is last-writer-wins).
//!
//! The fixtures here are all VERBATIM lines lifted from `cargo rustc --emit=mir` output in this
//! tree, not invented shapes. The whole-artefact measurement lives in
//! `tests/real_mir_rvalue_proofs.rs`; these pin the individual claims so a regression says WHICH
//! form broke rather than "the count moved".

use super::*;
use crate::{parse, Cfg};

// ── the shapes real MIR actually writes ──────────────────────────────────────────────────────────

#[test]
fn a_comparison_becomes_an_operator_and_two_operands() {
    // The exact line from the crate header's own example, and the one the whole data half exists
    // for: until now nothing could consume it.
    let rv = Rvalue::parse("Lt(copy _1, const 0_i32)");
    assert_eq!(
        rv,
        Rvalue::BinaryOp(
            BinOp::Lt,
            Operand::Copy(1),
            Operand::Const(ConstValue::Int { value: 0, ty: IntTy::I32 })
        )
    );
    assert!(rv.is_fully_typed());
    assert_eq!(rv.reads(), alloc::vec![1]);
}

#[test]
fn checked_arithmetic_is_not_folded_into_plain_arithmetic() {
    // `MulWithOverflow` is `Mul` with a DIFFERENT RESULT SHAPE — a (value, did_overflow) pair.
    // Collapsing the two would drop the overflow flag, which is the half a panic-freedom proof is
    // actually about: `assert(!move (_6.1: bool), "...which would overflow")`.
    let rv = Rvalue::parse("MulWithOverflow(copy _4, const 4_usize)");
    assert_eq!(
        rv,
        Rvalue::CheckedBinaryOp(
            BinOp::Mul,
            Operand::Copy(4),
            Operand::Const(ConstValue::Int { value: 4, ty: IntTy::Usize })
        )
    );
    assert_ne!(rv, Rvalue::parse("Mul(copy _4, const 4_usize)"));
    for (text, want) in [
        ("AddWithOverflow(copy _13, const 26_u8)", BinOp::Add),
        ("SubWithOverflow(copy _8, const 1_usize)", BinOp::Sub),
    ] {
        assert!(
            matches!(Rvalue::parse(text), Rvalue::CheckedBinaryOp(op, _, _) if op == want),
            "{text}"
        );
    }
}

#[test]
fn the_two_halves_of_a_checked_result_are_told_apart_by_their_field_index() {
    // `_3 = move (_6.0: usize)` reads the VALUE; `(_6.1: bool)` reads the OVERFLOW FLAG. Without
    // the index they are the same read of `_6`, and the flag would be indistinguishable from the
    // sum — which is how an overflow check would come back proven while never having been encoded.
    let value = Rvalue::parse("move (_6.0: usize)");
    let Rvalue::Use(Operand::Projection { moved, place }) = &value else {
        panic!("expected a projected use, got {value:?}");
    };
    assert!(*moved);
    assert_eq!(place.base, Some(6));
    assert_eq!(place.field, Some(0));
    assert_eq!(place.text, "(_6.0: usize)");

    let flag = Rvalue::parse("move (_6.1: bool)");
    let Rvalue::Use(Operand::Projection { place: fp, .. }) = &flag else {
        panic!("expected a projected use, got {flag:?}");
    };
    assert_eq!(fp.field, Some(1));
    assert_ne!(place.field, fp.field, "the value and the flag must not be the same read");
}

#[test]
fn a_projection_is_never_reduced_to_its_base_local() {
    // THE property for operands. `copy (*_13)[_16]` reads one ELEMENT; reporting `Copy(13)` would
    // model a read of the whole slice and hand `bv` a value the program never loaded.
    let rv = Rvalue::parse("copy (*_13)[_16]");
    let Rvalue::Use(o) = &rv else { panic!("{rv:?}") };
    assert_eq!(o.local(), None, "a projection reads no plain local, and must not claim to");
    assert!(!o.is_typed(), "and it is therefore not something bv can be handed");
    assert!(rv.is_modelled(), "but the SHAPE is understood — that is real information");
    // Both locals are still reachable: an index is a read too.
    assert_eq!(rv.reads(), alloc::vec![13, 16]);
}

#[test]
fn an_enum_payload_read_is_not_reported_as_a_tuple_field() {
    // `((_10 as Some).0: &[u8])` is field 0 of a VARIANT. Reporting `field: Some(0)` would make it
    // indistinguishable from `(_10.0: T)`, and a checked-arithmetic overflow flag is exactly a
    // `.1` — so the confusion has a wrong-proof shape, not merely an untidy one.
    let rv = Rvalue::parse("copy ((_10 as Some).0: &[u8])");
    let Rvalue::Use(Operand::Projection { place, .. }) = &rv else { panic!("{rv:?}") };
    assert_eq!(place.base, Some(10));
    assert_eq!(place.field, None, "a downcast field is not a local's field");
}

#[test]
fn a_cast_keeps_its_kind_and_its_target_type() {
    let rv = Rvalue::parse("move _15 as u32 (IntToInt)");
    assert_eq!(
        rv,
        Rvalue::Cast {
            kind: CastKind::IntToInt,
            operand: Operand::Move(15),
            to: IntTy::U32,
            to_text: "u32".to_string(),
        }
    );
    assert!(rv.is_fully_typed());
}

#[test]
fn an_as_inside_a_projection_is_not_a_cast() {
    // `copy ((_10 as Some).0: &[u8])` contains ` as `. Read as a cast it would become a conversion
    // to `Some).0: &[u8]` — a type that does not exist, on a program that performs no conversion.
    // The ` as ` must be at nesting depth ZERO.
    assert!(
        !matches!(Rvalue::parse("copy ((_10 as Some).0: &[u8])"), Rvalue::Cast { .. }),
        "a nested `as` must not be read as a cast"
    );
    // And a cast whose TARGET carries parens still parses — the kind is the final balanced group.
    let rv = Rvalue::parse("copy _1 as *const u8 (PointerCoercion(Unsize, AsCast))");
    let Rvalue::Cast { kind, to, to_text, .. } = &rv else { panic!("{rv:?}") };
    assert_eq!(*kind, CastKind::PointerCoercion);
    assert_eq!(to_text, "*const u8");
    assert_eq!(*to, IntTy::Unknown, "a pointer is not a machine integer");
}

#[test]
fn unary_operators_and_pointer_metadata_are_named() {
    assert_eq!(Rvalue::parse("Not(move _3)"), Rvalue::UnaryOp(UnOp::Not, Operand::Move(3)));
    assert_eq!(Rvalue::parse("Neg(copy _1)"), Rvalue::UnaryOp(UnOp::Neg, Operand::Copy(1)));
    // The source of every `Lt(idx, len)` bounds check in real MIR.
    assert_eq!(
        Rvalue::parse("PtrMetadata(copy _1)"),
        Rvalue::UnaryOp(UnOp::PtrMetadata, Operand::Copy(1))
    );
}

#[test]
fn references_and_discriminants_are_modelled_but_carry_no_scalar() {
    let r = Rvalue::parse("&mut _9");
    let Rvalue::Ref { mutable, raw, place } = &r else { panic!("{r:?}") };
    assert!(*mutable && !*raw);
    assert_eq!(place.base, Some(9));

    let raw_ref = Rvalue::parse("&raw const _5");
    assert!(matches!(raw_ref, Rvalue::Ref { mutable: false, raw: true, .. }), "{raw_ref:?}");

    let d = Rvalue::parse("discriminant(_10)");
    let Rvalue::Discriminant(p) = &d else { panic!("{d:?}") };
    assert_eq!(p.base, Some(10));

    // Both are recognised shapes, and neither is a value bv can encode. Those are two different
    // facts and the counter keeps them apart.
    for rv in [&r, &d] {
        assert!(rv.is_modelled());
        assert!(!rv.is_fully_typed());
    }
}

#[test]
fn an_aggregate_is_reported_by_its_text_rather_than_guessed_at() {
    // A silently-dropped rvalue makes a CFG look simpler than it is, and simpler means easier to
    // prove unreachable. These are the commonest forms this parser does NOT model, and every one
    // of them must arrive carrying its own text.
    for text in [
        "(move _1, move _2)",
        "[const 0_u8; 4]",
        "Option::<u32>::Some(move _8)",
        "core::ops::Range::<usize> { start: const 0_usize, end: move _4 }",
        "{closure@crates/x/src/lib.rs:1:1: 1:2}",
    ] {
        let rv = Rvalue::parse(text);
        assert_eq!(rv, Rvalue::Unmodelled(text.to_string()), "must be named, not guessed: {text}");
        assert!(!rv.is_modelled());
        assert!(!rv.is_fully_typed());
    }
}

#[test]
fn a_storage_marker_is_not_an_assignment_and_is_not_in_the_denominator() {
    // Counting a storage marker as "parsed" would inflate the numerator with lines that carry no
    // value at all — a silently WIDENED numerator, the mirror of a silently narrowed denominator.
    let mut c = RvalueCounts::default();
    for text in ["StorageLive(_3)", "StorageDead(_3)", "nop"] {
        let rv = Rvalue::parse(text);
        assert!(rv.is_marker(), "{text}");
        c.add(&rv);
    }
    assert_eq!(c.markers, 3);
    assert_eq!(c.assignments(), 0, "markers must not enter the denominator");
}

// ── constants ───────────────────────────────────────────────────────────────────────────────────

#[test]
fn integer_constants_carry_the_type_rustc_wrote_on_them() {
    for (text, value, ty) in [
        ("const 0_i32", 0i128, IntTy::I32),
        ("const 63_usize", 63, IntTy::Usize),
        ("const 61_u8", 61, IntTy::U8),
        ("const -1_i32", -1, IntTy::I32),
        ("const 4294967295_u32", 4_294_967_295, IntTy::U32),
        ("const 18_i32", 18, IntTy::I32),
    ] {
        assert_eq!(
            Rvalue::parse(text),
            Rvalue::Use(Operand::Const(ConstValue::Int { value, ty })),
            "{text}"
        );
    }
    assert_eq!(
        Rvalue::parse("const true"),
        Rvalue::Use(Operand::Const(ConstValue::Bool(true)))
    );
}

#[test]
fn a_constant_of_unknown_value_is_not_a_constant_of_value_zero() {
    // `const ALPHABET` and `const f::promoted[1]` have values this parser cannot see. Reducing
    // either to 0 would be a literal the program does not contain, and nothing downstream could
    // tell — the constant would simply be wrong and the proof would be about a different program.
    for text in [
        "const ALPHABET",
        "const base64_encode::promoted[1]",
        "const 1f64",
        "const 'a'",
        "const b\"AB\"",
    ] {
        let rv = Rvalue::parse(text);
        let Rvalue::Use(Operand::Const(ConstValue::Opaque(t))) = &rv else {
            panic!("{text} must be opaque, got {rv:?}");
        };
        assert_eq!(t, text.trim_start_matches("const ").trim());
        assert!(!rv.is_fully_typed(), "an opaque constant is not a typed operand");
    }
}

#[test]
fn a_const_suffix_is_still_not_a_local_here() {
    // `const 1_u32` contains `_u32`. The typed layer must not read local 32 out of it either.
    let rv = Rvalue::parse("Add(copy _1, const 1_u32)");
    assert_eq!(rv.reads(), alloc::vec![1], "the suffix must not become a read");
}

// ── widths and signedness ───────────────────────────────────────────────────────────────────────

#[test]
fn an_unknown_type_is_spelled_unknown_and_never_defaulted() {
    // THE requirement. `bv` refuses a width mismatch by design; that refusal is worth nothing if
    // the widths reaching it were invented. A silently-assumed i32 encodes a different program.
    for t in ["&[u8]", "alloc::vec::Vec<u8>", "core::option::Option<&u8>", "()", "f64", "char", ""]
    {
        assert_eq!(IntTy::parse(t), IntTy::Unknown, "{t:?}");
        assert_eq!(IntTy::Unknown.bits(), None);
        assert_eq!(IntTy::Unknown.is_signed(), None);
        assert!(!IntTy::Unknown.is_fully_determined());
    }
    // And a real one is not Unknown, so the check above cannot be passing vacuously.
    assert_eq!(IntTy::parse("u32"), IntTy::U32);
    assert_eq!(IntTy::U32.bits(), Some(32));
    assert_eq!(IntTy::U32.is_signed(), Some(false));
    assert_eq!(IntTy::I32.is_signed(), Some(true));
}

#[test]
fn usize_knows_its_signedness_and_admits_it_does_not_know_its_width() {
    // The honest middle case. The name states the signedness; the width is a property of the
    // TARGET and appears nowhere in a MIR dump. Reporting 64 would be a guess about the machine.
    for t in [IntTy::Usize, IntTy::Isize] {
        assert_eq!(t.bits(), None, "a target-dependent width is not in the text");
        assert!(t.is_signed().is_some(), "but the signedness is");
        assert!(!t.is_fully_determined());
    }
    assert_eq!(IntTy::Usize.is_signed(), Some(false));
    assert_eq!(IntTy::Isize.is_signed(), Some(true));
    // bool is one bit, which is what a comparison result and a switchInt discriminant need.
    assert_eq!(IntTy::Bool.bits(), Some(1));
}

#[test]
fn a_locals_width_comes_from_its_declaration_and_is_unknown_when_undeclared() {
    let mir = "fn f(_1: i32) -> i32 {\n\
               let mut _0: i32;\n\
               let mut _2: bool;\n\
               let mut _3: alloc::vec::Vec<u8>;\n\
               bb0: {\n\
                   _2 = Lt(copy _1, const 0_i32);\n\
                   return;\n\
               }\n\
               }\n";
    let c = &parse(mir)[0];
    assert_eq!(c.local_ty(1), IntTy::I32, "a parameter's type is declared only in the signature");
    assert_eq!(c.local_ty(2), IntTy::Bool);
    assert_eq!(c.local_ty(3), IntTy::Unknown, "a Vec is not a machine integer");
    assert_eq!(c.local_ty(99), IntTy::Unknown, "a local with no declaration at all");
}

// ── the honesty channel, and that it is a SECOND gate ────────────────────────────────────────────

#[test]
fn an_unmodelled_rvalue_is_visible_and_fails_the_data_gate() {
    // The probe. Plant an rvalue this parser does not model in an otherwise perfect CFG and
    // confirm the data gate REPORTS it. Without this the gate could be a constant `true`.
    let mir = "fn f(_1: u32) -> u32 {\n\
               let mut _0: u32;\n\
               let mut _2: (u32, u32);\n\
               bb0: {\n\
                   _2 = (copy _1, copy _1);\n\
                   _0 = copy _1;\n\
                   return;\n\
               }\n\
               }\n";
    let c = &parse(mir)[0];
    assert!(c.is_trustworthy(), "the CONTROL FLOW is complete: {:?}", c.unparsed);
    assert_eq!(
        c.unmodelled_rvalues(),
        alloc::vec!["(copy _1, copy _1)"],
        "the text must be reported, not merely a count"
    );
    assert!(!c.data_is_trustworthy(), "an unmodelled rvalue must fail the DATA gate");
    let counts = c.rvalue_counts();
    assert_eq!(counts.unmodelled, 1);
    assert_eq!(counts.typed, 1, "and the `_0 = copy _1` beside it must still count as typed");
}

#[test]
fn removing_the_unmodelled_rvalue_makes_the_data_gate_pass() {
    // The other half of the probe: the gate must be able to say YES, or "it failed" proves nothing.
    let mir = "fn f(_1: u32) -> u32 {\n\
               let mut _0: u32;\n\
               bb0: {\n\
                   _0 = copy _1;\n\
                   return;\n\
               }\n\
               }\n";
    let c = &parse(mir)[0];
    assert!(c.data_is_trustworthy(), "unmodelled: {:?}", c.unmodelled_rvalues());
    assert_eq!(c.rvalue_counts().typed, 1);
}

#[test]
fn the_data_gate_does_not_change_the_control_gate() {
    // `synthyrion_prover` and `synthyrion_verify` stand on `is_trustworthy`'s current meaning. A CFG whose
    // paths are complete must stay trustworthy no matter how much of its DATA is unmodelled —
    // otherwise every proof already produced would be invalidated by a measurement of something
    // else entirely.
    let mir = "fn f(_1: u32) -> u32 {\n\
               let mut _0: u32;\n\
               let mut _2: (u32, u32);\n\
               let mut _3: core::ops::Range<usize>;\n\
               bb0: {\n\
                   _2 = (copy _1, copy _1);\n\
                   _3 = core::ops::Range::<usize> { start: const 0_usize, end: const 4_usize };\n\
                   _0 = copy _1;\n\
                   return;\n\
               }\n\
               }\n";
    let c = &parse(mir)[0];
    assert!(c.is_trustworthy(), "unparsed: {:?}", c.unparsed);
    assert!(c.unparsed.is_empty(), "and nothing went into the CONTROL-flow channel");
    assert_eq!(c.unmodelled_rvalues().len(), 2, "while the DATA channel names both");
    assert!(!c.data_is_trustworthy());
}

#[test]
fn a_projection_fails_the_data_gate_without_being_unmodelled() {
    // The middle band exists and is reported as its own thing. `move (_6.0: usize)` is understood
    // and is still not something bv can be handed; calling that "unmodelled" would overstate the
    // gap and calling it "typed" would understate it.
    let mir = "fn f(_1: usize) -> usize {\n\
               let mut _0: usize;\n\
               let mut _6: (usize, bool);\n\
               bb0: {\n\
                   _6 = AddWithOverflow(copy _1, const 1_usize);\n\
                   _0 = move (_6.0: usize);\n\
                   return;\n\
               }\n\
               }\n";
    let c = &parse(mir)[0];
    let counts = c.rvalue_counts();
    assert_eq!(counts.unmodelled, 0, "both shapes ARE understood: {:?}", c.unmodelled_rvalues());
    assert_eq!(counts.typed, 1, "the AddWithOverflow");
    assert_eq!(counts.modelled_untyped, 1, "the projected read of its .0");
    assert!(!c.data_is_trustworthy());
}

#[test]
fn the_original_string_survives_beside_the_tree() {
    // Requirement 3, and the thing that makes everything above auditable: an interpretation with
    // no source to check it against cannot be reviewed, and rustc changes this format without
    // notice.
    let mir = "fn f(_1: i32) -> i32 {\n\
               let mut _0: i32;\n\
               let mut _2: bool;\n\
               bb0: {\n\
                   _2 = Lt(copy _1, const 0_i32);\n\
                   return;\n\
               }\n\
               }\n";
    let c = &parse(mir)[0];
    let s = &c.block(0).unwrap().statements[0];
    assert_eq!(s.rvalue, "Lt(copy _1, const 0_i32)");
    assert!(matches!(s.rv, Rvalue::BinaryOp(BinOp::Lt, _, _)));
}

#[test]
fn an_empty_cfg_does_not_pass_the_data_gate_by_having_nothing_to_check() {
    // No rvalues means no unmodelled rvalues, and "nothing failed" must never read as "everything
    // passed". `is_trustworthy` already refuses an empty CFG; the data gate inherits that refusal
    // rather than re-deriving it.
    let c = Cfg::default();
    assert_eq!(c.rvalue_counts(), RvalueCounts::default());
    assert!(!c.data_is_trustworthy(), "an empty CFG has no paths, and no paths refute trivially");
}

#[test]
fn a_pointer_width_arrives_from_the_caller_and_is_never_invented_here() {
    // THE PARSER'S REFUSAL IS UNCHANGED, and that is half the point of `bits_for_target`. `bits()`
    // still answers `None` for `usize`/`isize`; `bits_for_target(None)` is the same function; and
    // only an explicitly supplied width produces one. If a default ever creeps in, the first two
    // assertions in each pair go red.
    for t in [IntTy::Usize, IntTy::Isize] {
        assert_eq!(t.bits(), None, "{t:?}: the dump does not state a pointer width");
        assert_eq!(t.bits_for_target(None), None, "{t:?}: no width supplied is no width");
        assert!(t.is_pointer_sized());
        assert_eq!(t.bits_for_target(Some(32)), Some(32));
        assert_eq!(t.bits_for_target(Some(64)), Some(64));
        // Signedness was never target-dependent and must not become so.
        assert!(t.is_signed().is_some());
    }
    // Every OTHER type ignores the supplied width entirely — a target cannot re-size a `u8`.
    for t in [IntTy::Bool, IntTy::I8, IntTy::U16, IntTy::I32, IntTy::U64, IntTy::I128] {
        assert!(!t.is_pointer_sized(), "{t:?}");
        assert_eq!(t.bits_for_target(Some(32)), t.bits(), "{t:?} must ignore the target");
        assert_eq!(t.bits_for_target(None), t.bits(), "{t:?}");
    }
    // And an unknown type stays unknown at every width. Nothing about a pointer size makes a
    // `&str` into an integer.
    assert_eq!(IntTy::Unknown.bits_for_target(Some(64)), None);
    assert!(!IntTy::Unknown.is_pointer_sized());
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-6: the two encoder facilities the versioned (SSA) cut graph leans on, tested where they live
//! -- an EXACT phi (`_d = phi bbP=_a bbQ=_b`) and ONE bitvector per slice-reference local for `PtrMetadata`.
//! Each proof has its conviction beside it.

use super::*;
use super::path_assert_tests::panics;
use super::path_tests::cfg_of as one;


/// A join of two masked definitions: `i = a & 3` or `i = a & 1`, then the check `i < 4`.
const JOIN: &str = r#"
fn f(_1: usize, _2: bool) -> usize {
    debug a => _1;
    debug c => _2;
    let mut _0: usize;
    let mut _3: usize;
    let mut _4: usize;
    let mut _5: usize;
    let mut _6: bool;

    bb0: {
        switchInt(copy _2) -> [0: bb2, otherwise: bb1];
    }

    bb1: {
        _3 = BitAnd(copy _1, const 3_usize);
        goto -> bb3;
    }

    bb2: {
        _4 = BitAnd(copy _1, const MASK_usize);
        goto -> bb3;
    }

    bb3: {
        _5 = phi bb1=_3 bb2=_4;
        _6 = Lt(copy _5, const 4_usize);
        assert(move _6, "check", copy _5) -> [success: bb4, unwind continue];
    }

    bb4: {
        _0 = copy _5;
        return;
    }
}
"#;

#[test]
fn a_phi_of_two_bounded_definitions_keeps_the_bound() {
    let ok = JOIN.replace("MASK", "1");
    assert!(panics(&ok) == Reachability::Unreachable, "{:?}", panics(&ok));

    // V-580's target, driven by name: `Encoder::encode_phis` itself, over the same join. Each incoming
    // pair (`bb1=_3`, `bb2=_4`) must add exactly one clause guarded by that predecessor's edge variable
    // (`e(P -> bb3) -> _5 == _a`); with no edge variables a pair adds nothing (the destination stays
    // free: sound, merely less precise).
    let cfg = one(&ok);
    let edge = |p: BlockId, b: BlockId| -> Option<Var> { Some(1 + p * 10 + b) };
    let mut enc = Encoder::new(&cfg, 1000, Target::host(), &NO_FACTS);
    enc.allocate_locals();
    enc.encode_phis(&edge);
    for (p, name) in [(1u32, "bb1=_3"), (2u32, "bb2=_4")] {
        let guarded = enc.bb.clauses().iter().filter(|c| c.contains(&synthyrion_vsat::Lit::negative(edge(p, 3).unwrap()))).count();
        assert_eq!(guarded, 1, "the phi pair {name} must add exactly one edge-guarded clause");
    }
    let none = |_: BlockId, _: BlockId| -> Option<Var> { None };
    let mut bare = Encoder::new(&cfg, 1000, Target::host(), &NO_FACTS);
    bare.allocate_locals();
    let before = bare.bb.num_clauses();
    bare.encode_phis(&none);
    assert_eq!(bare.bb.num_clauses(), before, "a pair with no edge variable adds nothing");
}

/// CONVICTION: one incoming definition is wider than the check, so the join is not bounded by it.
#[test]
fn a_join_with_a_wider_definition_is_not_bounded() {
    let bad = JOIN.replace("MASK", "7");
    assert!(matches!(panics(&bad), Reachability::Possible { .. }), "{:?}", panics(&bad));
}

/// The guard and the check each read the length of the SAME slice reference: one bitvector, so the guard discharges the check.
const SLICE_TWICE: &str = r#"
fn nth(_1: &[u8], _2: usize) -> usize {
    debug d => _1;
    debug i => _2;
    let mut _0: usize;
    let mut _3: usize;
    let mut _4: bool;
    let mut _5: usize;
    let mut _6: bool;

    bb0: {
        _3 = PtrMetadata(copy _1);
        _4 = Lt(copy _2, copy _3);
        switchInt(move _4) -> [0: bb3, otherwise: bb1];
    }

    bb1: {
        _5 = PtrMetadata(copy _1);
        _6 = Lt(copy _2, copy _5);
        assert(move _6, "check", copy _2) -> [success: bb2, unwind continue];
    }

    bb2: {
        _0 = copy _2;
        goto -> bb4;
    }

    bb3: {
        _0 = const 0_usize;
        goto -> bb4;
    }

    bb4: {
        return;
    }
}
"#;

#[test]
fn a_slice_length_read_twice_is_one_value() {
    assert!(panics(SLICE_TWICE) == Reachability::Unreachable, "{:?}", panics(SLICE_TWICE));

    // V-581's target, driven by name: `Encoder::slice_len` itself. Two reads of the SAME slice
    // reference are ONE bitvector; a non-slice local has no length; a second slice reference gets its
    // own value (the conviction below, asked of the encoder rather than of the verdict).
    let cfg = one(SLICE_TWICE);
    let mut enc = Encoder::new(&cfg, 0, Target::host(), &NO_FACTS);
    let first = enc.slice_len(&synthyrion_vmir::Operand::Copy(1)).expect("a slice parameter has a length");
    let again = enc.slice_len(&synthyrion_vmir::Operand::Copy(1)).expect("and it is still there on the second read");
    assert_eq!(first, again, "two reads of one slice reference must be one bitvector");
    assert!(enc.slice_len(&synthyrion_vmir::Operand::Copy(2)).is_none(), "a `usize` local is not a slice and has no length");
    let two = SLICE_TWICE.replace("fn nth(_1: &[u8], _2: usize)", "fn nth(_1: &[u8], _2: usize, _7: &[u8])");
    let cfg2 = one(&two);
    let mut enc2 = Encoder::new(&cfg2, 0, Target::host(), &NO_FACTS);
    let a = enc2.slice_len(&synthyrion_vmir::Operand::Copy(1)).expect("slice 1");
    let b = enc2.slice_len(&synthyrion_vmir::Operand::Copy(7)).expect("slice 7");
    assert_ne!(a, b, "another slice's length is another value");
}

/// CONVICTION: the guard is on a DIFFERENT slice than the check, so nothing ties the two lengths.
#[test]
fn the_length_of_another_slice_is_another_value() {
    let other = SLICE_TWICE.replace("fn nth(_1: &[u8], _2: usize)", "fn nth(_1: &[u8], _2: usize, _7: &[u8])").replace("_5 = PtrMetadata(copy _1)", "_5 = PtrMetadata(copy _7)");
    assert!(matches!(panics(&other), Reachability::Possible { .. }), "{:?}", panics(&other));
}

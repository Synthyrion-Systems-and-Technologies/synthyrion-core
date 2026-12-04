// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **ASSERTS JUDGED ON THEIR CONDITION** (KERNEL-MATH-4, C10, 2026-10-10) -- each proof with its conviction.
//!
//! The front end now records which value of an `assert`'s condition means "continue"
//! (`synthyrion_vmir::assert_cond`), and [`super::lower_with_data`] encodes it: the success edge implies the
//! expected value, the unwind edge its negation, the block's forward clauses are weakened to "... or it
//! failed", and [`super::can_panic_at_with_data`] asks "reached AND failed". A lever that turns checks into
//! proofs is exactly the kind that can manufacture them, so every proof below has its CONVICTION beside it:
//! the same shape with the guard missing, which must stay `Possible`. The fixtures are real
//! `rustc --emit=mir` output (rustc 2024-era, debug MIR), copied verbatim.
//!
//! [`an_unguarded_index_is_still_a_candidate`] is the one that matters most: the first draft of this
//! change proved `v[i]` safe, because the block's own "a reached block continues" clause forced the success
//! edge -- and with it the expected value -- on every execution that reached the check.

use super::*;
use crate::Target;

// The fixture reader `path_tests` already has, reused rather than copied.
use super::path_tests::cfg_of as one;

pub(super) fn panics(mir: &str) -> Reachability {
    panic_free_with_data(&one(mir), Bound::default(), Target::host())
}

const SLICE_INDEX: &str = r#"
fn nth(_1: &[i32], _2: usize) -> i32 {
    debug v => _1;
    debug i => _2;
    let mut _0: i32;
    let mut _3: usize;
    let mut _4: bool;

    bb0: {
        _3 = PtrMetadata(copy _1);
        _4 = Lt(copy _2, copy _3);
        assert(move _4, "index out of bounds: the length is {} but the index is {}", move _3, copy _2) -> [success: bb1, unwind continue];
    }

    bb1: {
        _0 = copy (*_1)[_2];
        return;
    }
}
"#;

const MASKED_INDEX: &str = r#"
fn at(_1: &[u64; 512], _2: usize) -> u64 {
    debug t => _1;
    debug i => _2;
    let mut _0: u64;
    let _3: usize;
    let mut _4: bool;

    bb0: {
        _3 = BitAnd(copy _2, const 511_usize);
        _4 = Lt(copy _3, const 512_usize);
        assert(move _4, "index out of bounds: the length is {} but the index is {}", const 512_usize, copy _3) -> [success: bb1, unwind continue];
    }

    bb1: {
        _0 = copy (*_1)[_3];
        return;
    }
}
"#;

const RAW_INDEX: &str = r#"
fn at_raw(_1: &[u64; 512], _2: usize) -> u64 {
    debug t => _1;
    debug i => _2;
    let mut _0: u64;
    let mut _3: bool;

    bb0: {
        _3 = Lt(copy _2, const 512_usize);
        assert(move _3, "index out of bounds: the length is {} but the index is {}", const 512_usize, copy _2) -> [success: bb1, unwind continue];
    }

    bb1: {
        _0 = copy (*_1)[_2];
        return;
    }
}
"#;

const ADD: &str = r#"
fn add(_1: u64, _2: u64) -> u64 {
    debug a => _1;
    debug b => _2;
    let mut _0: u64;
    let mut _3: (u64, bool);

    bb0: {
        _3 = AddWithOverflow(copy _1, copy _2);
        assert(!move (_3.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _1, copy _2) -> [success: bb1, unwind continue];
    }

    bb1: {
        _0 = move (_3.0: u64);
        return;
    }
}
"#;

const GUARDED_DEC: &str = r#"
fn dec(_1: u64) -> u64 {
    debug a => _1;
    let mut _0: u64;
    let mut _2: bool;
    let mut _3: (u64, bool);

    bb0: {
        _2 = Gt(copy _1, const 0_u64);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }

    bb1: {
        _3 = SubWithOverflow(copy _1, const 1_u64);
        assert(!move (_3.1: bool), "attempt to compute `{} - {}`, which would overflow", copy _1, const 1_u64) -> [success: bb2, unwind continue];
    }

    bb2: {
        _0 = move (_3.0: u64);
        goto -> bb4;
    }

    bb3: {
        _0 = const 0_u64;
        goto -> bb4;
    }

    bb4: {
        return;
    }
}
"#;

/// `fn k(mut x: u8) -> u8 { let y = x; x = 0; let z = y + 1; z + x }` -- `y` is the CALLER's `x`; the
/// body's later `x = 0` must not pin it.
const REASSIGNED_PARAM: &str = r#"
fn k(_1: u8) -> u8 {
    debug x => _1;
    let mut _0: u8;
    let _2: u8;
    let mut _4: (u8, bool);
    let mut _5: u8;
    let mut _6: (u8, bool);
    scope 1 {
        debug y => _2;
        let _3: u8;
        scope 2 {
            debug z => _3;
        }
    }

    bb0: {
        _2 = copy _1;
        _1 = const 0_u8;
        _4 = AddWithOverflow(copy _2, const 1_u8);
        assert(!move (_4.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _2, const 1_u8) -> [success: bb1, unwind continue];
    }

    bb1: {
        _3 = move (_4.0: u8);
        _5 = copy _1;
        _6 = AddWithOverflow(copy _3, copy _5);
        assert(!move (_6.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _3, move _5) -> [success: bb2, unwind continue];
    }

    bb2: {
        _0 = move (_6.0: u8);
        return;
    }
}
"#;

const GUARDED_CALL: &str = r#"
fn lz(_1: u32) -> u32 {
    debug c => _1;
    let mut _0: u32;
    let _2: u32;
    let mut _3: bool;
    let mut _4: (u32, bool);
    scope 1 {
        debug n => _2;
    }

    bb0: {
        _2 = core::num::<impl u32>::leading_zeros(copy _1) -> [return: bb1, unwind continue];
    }

    bb1: {
        _3 = Lt(copy _2, const 32_u32);
        switchInt(move _3) -> [0: bb4, otherwise: bb2];
    }

    bb2: {
        _4 = SubWithOverflow(const 31_u32, copy _2);
        assert(!move (_4.1: bool), "attempt to compute `{} - {}`, which would overflow", const 31_u32, copy _2) -> [success: bb3, unwind continue];
    }

    bb3: {
        _0 = move (_4.0: u32);
        goto -> bb5;
    }

    bb4: {
        _0 = const 0_u32;
        goto -> bb5;
    }

    bb5: {
        return;
    }
}
"#;

const UNGUARDED_CALL: &str = r#"
fn lz2(_1: u32) -> u32 {
    debug c => _1;
    let mut _0: u32;
    let mut _2: u32;
    let mut _3: (u32, bool);

    bb0: {
        _2 = core::num::<impl u32>::leading_zeros(copy _1) -> [return: bb1, unwind continue];
    }

    bb1: {
        _3 = SubWithOverflow(const 31_u32, copy _2);
        assert(!move (_3.1: bool), "attempt to compute `{} - {}`, which would overflow", const 31_u32, move _2) -> [success: bb2, unwind continue];
    }

    bb2: {
        _0 = move (_3.0: u32);
        return;
    }
}
"#;

/// The row's test: proofs where the program's own data rules a check out, convictions where it does not.
#[test]
fn an_assert_panics_only_when_its_condition_differs_from_what_it_expects() {
    // PROOFS -- each check is ruled out by the data on the path to it.
    assert_eq!(panics(MASKED_INDEX), Reachability::Unreachable, "i & 511 < 512");
    assert_eq!(panics(GUARDED_DEC), Reachability::Unreachable, "a > 0 makes a - 1 safe");
    assert_eq!(panics(GUARDED_CALL), Reachability::Unreachable, "n < 32 makes 31 - n safe, with n a call's result");
    // CONVICTIONS -- the same shapes with the guard gone are real panics and must stay candidates.
    assert!(matches!(panics(RAW_INDEX), Reachability::Possible { .. }), "t[i] with i unbounded");
    assert!(matches!(panics(ADD), Reachability::Possible { .. }), "a + b can overflow");
    assert!(matches!(panics(UNGUARDED_CALL), Reachability::Possible { .. }), "31 - leading_zeros(0) = 31 - 32");
    an_unguarded_index_is_still_a_candidate();
    a_reassigned_parameter_is_two_values();
}

/// The bound is a slice length the encoding cannot see, so `v[i]` must stay a candidate under every target.
#[test]
fn an_unguarded_index_is_still_a_candidate() {
    for t in [Target::UNSTATED, Target::host()] {
        let r = panic_free_with_data(&one(SLICE_INDEX), Bound::default(), t);
        assert!(matches!(r, Reachability::Possible { .. }), "v[i] read as safe under {}: {r:?}", t.premise());
    }
}

/// x = 255 makes `y + 1` overflow; pinning the parameter to its later value `0` would prove it cannot.
#[test]
fn a_reassigned_parameter_is_two_values() {
    let r = panics(REASSIGNED_PARAM);
    assert!(matches!(r, Reachability::Possible { .. }), "the caller's x = 255 overflows y + 1: {r:?}");
}

/// The front end's polarity reaches the encoder: flip it in the fixture text and the proof becomes a
/// conviction (the check "passes" on overflow), so the expected value is really what is being read.
#[test]
fn the_expected_value_is_what_is_read() {
    let flipped = GUARDED_DEC.replace("assert(!move (_3.1: bool)", "assert(move (_3.1: bool)");
    assert!(matches!(panics(&flipped), Reachability::Possible { .. }), "with the polarity inverted the check fails on every non-overflowing run");
}

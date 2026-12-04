// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `bv` proofs — the bit-blasting operations checked against Rust's own integer semantics.
//!
//! Split out of `bv.rs` on 2026-08-15 for the reason `regress` rule R2-file-size gates on: the
//! encoding and its proofs together were 1,548 lines, over the 1,200 ceiling. Baselining was
//! available and was not taken — this crate's data layer is the single highest-value work in the
//! stack, and a file two agents cannot edit at once is exactly the bottleneck the rule names.
//!
//! The seam is the one the file already had, and it is a real one. `bv.rs` is edited when an
//! OPERATION's encoding changes — a new gate, a tighter clause set, a refusal. This file is edited
//! when a proof is added or a REFERENCE SEMANTIC is pinned: the exhaustive small-width sweeps that
//! check each operation against Rust's own arithmetic in both directions. Different reasons, so a
//! separate write-lock rather than one shared one.
//!
//! Declared from `bv.rs` rather than `lib.rs` so that `super::super::*` below reaches `bv`'s
//! private items (`Width`'s field, `same_width`) — a sibling module could not construct `Width(4)`.

#[cfg(test)]
mod tests {
    // `super` is this file's own wrapper module (`bv::proofs`), so the encoding being proven is one
    // level further up, in `bv` itself. `use super::*` would resolve to an EMPTY module and every
    // proof below would stop seeing the operation it exists to pin.
    use super::super::*;
    // Solve, requiring a model: one copy, in `bv_div.rs`.
    use super::super::div::model_of;

    extern crate std;
    use std::println;

    const W4: Width = Width(4);

    /// Wrap a `u64` to `w` bits.
    fn wrap(v: u64, w: Width) -> u64 {
        v & w.mask()
    }

    /// Sign-extend the low `w` bits of `v` into an `i64`.
    fn as_signed(v: u64, w: Width) -> i64 {
        let v = wrap(v, w);
        if (v >> (w.bits() - 1)) & 1 == 1 {
            (v | !w.mask()) as i64
        } else {
            v as i64
        }
    }

    /// A fully-constrained pair of symbolic inputs.
    ///
    /// Deliberately `fresh` + unit clauses rather than `constant`: constants FOLD, so encoding the
    /// operands as constants would collapse every gate and the test would prove the folder rather
    /// than the circuit. This is the difference between a real exhaustive proof and one that cannot
    /// fail.
    fn inputs(b: &mut BitBlaster, w: Width, x: u64, y: u64) -> (BitVec, BitVec) {
        let a = b.fresh(w);
        let c = b.fresh(w);
        b.assert_const(&a, wrap(x, w)).expect("fits");
        b.assert_const(&c, wrap(y, w)).expect("fits");
        (a, c)
    }

    // ── the harness's own credibility ───────────────────────────────────────────────────────────

    #[test]
    fn the_operands_in_these_tests_are_symbolic_and_the_gates_are_really_built() {
        // If the operands folded, the "exhaustive" tests below would exercise arithmetic done in
        // Rust and never reach the solver — a measurement that cannot fail. This pins that they do
        // not: a symbolic 8-bit add allocates variables and clauses well beyond the operands.
        let mut b = BitBlaster::new();
        let (x, y) = inputs(&mut b, Width::W8, 0, 0);
        let before_vars = b.num_vars();
        let s = b.add(&x, &y).expect("same width");
        assert!(
            b.num_vars() > before_vars + 8,
            "an 8-bit adder must allocate real gate variables, added only {}",
            b.num_vars() - before_vars
        );
        assert!(b.num_clauses() > 40, "and real clauses, got {}", b.num_clauses());
        // And the constant path really does fold to nothing.
        let mut c = BitBlaster::new();
        let k1 = c.constant(0xAB, Width::W8).expect("fits");
        let k2 = c.constant(0x11, Width::W8).expect("fits");
        let vars_before_const_add = c.num_vars();
        let cs = c.add(&k1, &k2).expect("same width");
        assert_eq!(
            c.num_vars(),
            vars_before_const_add,
            "two constants must fold with no new variables"
        );
        let m = model_of(&c);
        assert_eq!(value_of(&cs.value, &m), 0xBC);
        let _ = s;
    }

    #[test]
    fn the_exhaustive_harness_can_actually_fail() {
        // The probe. Run the same check with a DELIBERATELY WRONG reference and confirm it reports
        // a mismatch. Without this, every green below could be green because nothing is compared.
        let w = W4;
        let mut disagreements = 0usize;
        for x in 0..16u64 {
            for y in 0..16u64 {
                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, x, y);
                let s = b.add(&bx, &by).expect("same width");
                let m = model_of(&b);
                let got = value_of(&s.value, &m);
                let wrong_reference = wrap(x.wrapping_add(y).wrapping_add(1), w);
                if got != wrong_reference {
                    disagreements += 1;
                }
            }
        }
        assert_eq!(
            disagreements, 256,
            "a wrong reference must disagree on every one of 256 pairs; \
             if it did not, the comparison is not happening"
        );
        println!("harness falsifiability probe: 256/256 pairs disagreed with a wrong reference");
    }

    // ── add ─────────────────────────────────────────────────────────────────────────────────────

    #[test]
    fn add_is_exhaustively_correct_at_4_bits_in_both_directions() {
        // BOTH directions per pair:
        //   1. the model carries the right sum, carry and overflow flags;
        //   2. asserting ANY other sum is UNSAT — which is what proves the output was FORCED
        //      rather than merely permitted. A missing clause passes direction 1 by luck.
        let w = W4;
        let mut checked = 0usize;
        let mut refuted = 0usize;
        for x in 0..16u64 {
            for y in 0..16u64 {
                let expect = wrap(x + y, w);
                let expect_carry = (x + y) > w.mask();
                let sx = as_signed(x, w);
                let sy = as_signed(y, w);
                let expect_sov = (sx + sy) < w.signed_min() || (sx + sy) > w.signed_max();

                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, x, y);
                let s = b.add(&bx, &by).expect("same width");
                let m = model_of(&b);
                assert_eq!(value_of(&s.value, &m), expect, "{x} + {y} at {} bits", w.bits());
                assert_eq!(lit_value(s.carry_out, &m), expect_carry, "carry of {x} + {y}");
                assert_eq!(
                    lit_value(s.unsigned_overflow, &m),
                    expect_carry,
                    "unsigned overflow of {x} + {y}"
                );
                assert_eq!(
                    lit_value(s.signed_overflow, &m),
                    expect_sov,
                    "signed overflow of {sx} + {sy}"
                );
                checked += 1;

                // Direction 2: forbid the right answer, expect a refutation.
                let mut b2 = BitBlaster::new();
                let (cx, cy) = inputs(&mut b2, w, x, y);
                let s2 = b2.add(&cx, &cy).expect("same width");
                let k = b2.constant(expect, w).expect("fits");
                let differs = b2.ne(&s2.value, &k).expect("same width");
                b2.assert_true(differs);
                assert_eq!(
                    b2.solve(),
                    Answer::Unsat,
                    "the sum of {x} + {y} must be FORCED to {expect}, not merely permitted"
                );
                refuted += 1;
            }
        }
        assert_eq!(checked, 256);
        assert_eq!(refuted, 256);
        println!(
            "add @4 bits: 256/256 input pairs matched wrapping_add + carry + signed overflow, \
             and 256/256 alternative sums were refuted UNSAT"
        );
    }

    #[test]
    fn add_is_exhaustively_correct_at_8_bits() {
        // The full 8-bit table: 65 536 pairs, compared against Rust's own u8/i8 semantics.
        let w = Width::W8;
        let mut checked = 0usize;
        let mut refuted = 0usize;
        for x in 0..=255u32 {
            for y in 0..=255u32 {
                let (rx, ry) = (x as u8, y as u8);
                let expect = rx.wrapping_add(ry);
                let expect_carry = rx.checked_add(ry).is_none();
                let expect_sov = (rx as i8).checked_add(ry as i8).is_none();

                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, x as u64, y as u64);
                let s = b.add(&bx, &by).expect("same width");
                let m = model_of(&b);
                assert_eq!(value_of(&s.value, &m) as u8, expect, "{rx} + {ry}");
                assert_eq!(lit_value(s.unsigned_overflow, &m), expect_carry, "carry {rx} + {ry}");
                assert_eq!(
                    lit_value(s.signed_overflow, &m),
                    expect_sov,
                    "signed overflow {} + {}",
                    rx as i8,
                    ry as i8
                );
                checked += 1;

                // And the forcing direction, at the full width too: no model of these clauses
                // carries any OTHER sum.
                let mut b2 = BitBlaster::new();
                let (cx, cy) = inputs(&mut b2, w, x as u64, y as u64);
                let s2 = b2.add(&cx, &cy).expect("same width");
                let k = b2.constant(expect as u64, w).expect("fits");
                let differs = b2.ne(&s2.value, &k).expect("same width");
                b2.assert_true(differs);
                assert_eq!(b2.solve(), Answer::Unsat, "{rx} + {ry} must be FORCED to {expect}");
                refuted += 1;
            }
        }
        assert_eq!(checked, 65_536);
        assert_eq!(refuted, 65_536);
        println!(
            "add @8 bits: 65536/65536 input pairs matched u8::wrapping_add, \
             u8 carry and i8 signed overflow, and 65536/65536 alternative sums were refuted UNSAT"
        );
    }

    // ── sub ─────────────────────────────────────────────────────────────────────────────────────

    #[test]
    fn sub_is_exhaustively_correct_at_4_bits_in_both_directions() {
        let w = W4;
        let mut checked = 0usize;
        for x in 0..16u64 {
            for y in 0..16u64 {
                let expect = wrap(x.wrapping_sub(y), w);
                let expect_borrow = x < y;
                let sx = as_signed(x, w);
                let sy = as_signed(y, w);
                let expect_sov = (sx - sy) < w.signed_min() || (sx - sy) > w.signed_max();

                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, x, y);
                let s = b.sub(&bx, &by).expect("same width");
                let m = model_of(&b);
                assert_eq!(value_of(&s.value, &m), expect, "{x} - {y}");
                assert_eq!(
                    lit_value(s.unsigned_overflow, &m),
                    expect_borrow,
                    "borrow of {x} - {y}"
                );
                // The adder's own carry is the COMPLEMENT of the borrow. Pinned, because a caller
                // reading it as underflow would have the sense exactly backwards.
                assert_eq!(lit_value(s.carry_out, &m), !expect_borrow, "carry of {x} - {y}");
                assert_eq!(
                    lit_value(s.signed_overflow, &m),
                    expect_sov,
                    "signed overflow of {sx} - {sy}"
                );
                checked += 1;

                let mut b2 = BitBlaster::new();
                let (cx, cy) = inputs(&mut b2, w, x, y);
                let s2 = b2.sub(&cx, &cy).expect("same width");
                let k = b2.constant(expect, w).expect("fits");
                let differs = b2.ne(&s2.value, &k).expect("same width");
                b2.assert_true(differs);
                assert_eq!(b2.solve(), Answer::Unsat, "{x} - {y} must be FORCED to {expect}");
            }
        }
        assert_eq!(checked, 256);
        println!(
            "sub @4 bits: 256/256 input pairs matched wrapping_sub + borrow + signed overflow, \
             and 256/256 alternative differences were refuted UNSAT"
        );
    }

    #[test]
    fn sub_is_exhaustively_correct_at_8_bits() {
        let w = Width::W8;
        let mut checked = 0usize;
        let mut refuted = 0usize;
        for x in 0..=255u32 {
            for y in 0..=255u32 {
                let (rx, ry) = (x as u8, y as u8);
                let expect = rx.wrapping_sub(ry);
                let expect_borrow = rx.checked_sub(ry).is_none();
                let expect_sov = (rx as i8).checked_sub(ry as i8).is_none();

                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, x as u64, y as u64);
                let s = b.sub(&bx, &by).expect("same width");
                let m = model_of(&b);
                assert_eq!(value_of(&s.value, &m) as u8, expect, "{rx} - {ry}");
                assert_eq!(lit_value(s.unsigned_overflow, &m), expect_borrow, "borrow {rx} - {ry}");
                assert_eq!(
                    lit_value(s.signed_overflow, &m),
                    expect_sov,
                    "signed overflow {} - {}",
                    rx as i8,
                    ry as i8
                );
                checked += 1;

                let mut b2 = BitBlaster::new();
                let (cx, cy) = inputs(&mut b2, w, x as u64, y as u64);
                let s2 = b2.sub(&cx, &cy).expect("same width");
                let k = b2.constant(expect as u64, w).expect("fits");
                let differs = b2.ne(&s2.value, &k).expect("same width");
                b2.assert_true(differs);
                assert_eq!(b2.solve(), Answer::Unsat, "{rx} - {ry} must be FORCED to {expect}");
                refuted += 1;
            }
        }
        assert_eq!(checked, 65_536);
        assert_eq!(refuted, 65_536);
        println!(
            "sub @8 bits: 65536/65536 input pairs matched u8::wrapping_sub, \
             u8 borrow and i8 signed overflow, and 65536/65536 alternative differences were \
             refuted UNSAT"
        );
    }

    // ── comparisons ─────────────────────────────────────────────────────────────────────────────

    #[test]
    fn unsigned_and_signed_comparison_are_exhaustively_correct_at_8_bits_and_are_not_the_same() {
        // One pass over the whole 8-bit table checking eq / ne / ult / ule / slt / sle against
        // Rust's u8 and i8, AND counting where signed and unsigned disagree.
        //
        // The disagreement count is the point: conflating signed with unsigned is the classic
        // soundness bug here, and a test that only checks `ult` would pass with `slt = ult`.
        let w = Width::W8;
        let mut checked = 0usize;
        let mut refuted = 0usize;
        let mut disagreements = 0usize;
        for x in 0..=255u32 {
            for y in 0..=255u32 {
                let (ux, uy) = (x as u8, y as u8);
                let (ix, iy) = (x as u8 as i8, y as u8 as i8);

                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, x as u64, y as u64);
                let eq = b.eq(&bx, &by).expect("same width");
                let ne = b.ne(&bx, &by).expect("same width");
                let ult = b.ult(&bx, &by).expect("same width");
                let ule = b.ule(&bx, &by).expect("same width");
                let slt = b.slt(&bx, &by).expect("same width");
                let sle = b.sle(&bx, &by).expect("same width");
                let m = model_of(&b);

                assert_eq!(lit_value(eq, &m), ux == uy, "{ux} == {uy}");
                assert_eq!(lit_value(ne, &m), ux != uy, "{ux} != {uy}");
                assert_eq!(lit_value(ult, &m), ux < uy, "{ux} <u {uy}");
                assert_eq!(lit_value(ule, &m), ux <= uy, "{ux} <=u {uy}");
                assert_eq!(lit_value(slt, &m), ix < iy, "{ix} <s {iy}");
                assert_eq!(lit_value(sle, &m), ix <= iy, "{ix} <=s {iy}");
                if (ux < uy) != (ix < iy) {
                    disagreements += 1;
                }
                checked += 1;

                // The forcing direction for the two that differ. Separate solves ON PURPOSE:
                // asserting both wrong answers in one formula would be UNSAT as soon as EITHER
                // comparator is right, so a broken `slt` would hide behind a correct `ult`.
                for (want, signed) in [(ux < uy, false), (ix < iy, true)] {
                    let mut b2 = BitBlaster::new();
                    let (cx, cy) = inputs(&mut b2, w, x as u64, y as u64);
                    let l = if signed {
                        b2.slt(&cx, &cy).expect("same width")
                    } else {
                        b2.ult(&cx, &cy).expect("same width")
                    };
                    if want {
                        b2.assert_false(l);
                    } else {
                        b2.assert_true(l);
                    }
                    assert_eq!(
                        b2.solve(),
                        Answer::Unsat,
                        "{}({x},{y}) must be FORCED to {want}",
                        if signed { "slt" } else { "ult" }
                    );
                    refuted += 1;
                }
            }
        }
        assert_eq!(checked, 65_536);
        assert_eq!(refuted, 131_072);
        // Exactly the pairs where one operand has the high bit set and the other does not, and
        // they are not equal: 128 * 128 * 2 = 32768.
        assert_eq!(
            disagreements, 32_768,
            "signed and unsigned less-than must differ on exactly the mixed-sign pairs; \
             an equal count would mean one is encoded as the other"
        );
        println!(
            "eq/ne/ult/ule/slt/sle @8 bits: 65536/65536 input pairs matched u8 and i8 semantics; \
             131072/131072 wrong ult/slt truth values refuted UNSAT; \
             slt and ult disagreed on 32768/65536 pairs (signed is NOT unsigned)"
        );
    }

    #[test]
    fn signed_comparison_is_right_on_the_sign_boundary() {
        // The named cases where a naive encoding is wrong. Kept as their own test with their own
        // names so a regression says WHICH boundary broke rather than "one of 65536".
        let w = Width::W8;
        let cases: &[(i64, i64, bool, &str)] = &[
            (-1, 0, true, "-1 < 0"),
            (0, -1, false, "0 < -1 is false"),
            (i8::MIN as i64, i8::MAX as i64, true, "i8::MIN < i8::MAX"),
            (i8::MAX as i64, i8::MIN as i64, false, "i8::MAX < i8::MIN is false"),
            (-128, -1, true, "-128 < -1"),
            (-1, -128, false, "-1 < -128 is false"),
            (-1, -1, false, "-1 < -1 is false"),
            (127, -128, false, "127 < -128 is false — the pair unsigned gets backwards"),
            (-128, 127, true, "-128 < 127 — likewise"),
            (0, 1, true, "0 < 1"),
            (-2, -1, true, "-2 < -1"),
        ];
        for (a, bb, want, name) in cases {
            let mut b = BitBlaster::new();
            let x = b.fresh(w);
            let y = b.fresh(w);
            let ka = b.constant_signed(*a, w).expect("in range");
            let kb = b.constant_signed(*bb, w).expect("in range");
            let ea = b.eq(&x, &ka).expect("same width");
            let eb = b.eq(&y, &kb).expect("same width");
            b.assert_true(ea);
            b.assert_true(eb);
            let slt = b.slt(&x, &y).expect("same width");
            let m = model_of(&b);
            assert_eq!(lit_value(slt, &m), *want, "{name}");

            // And prove it is forced, not permitted: asserting the opposite must be UNSAT.
            let mut b2 = BitBlaster::new();
            let x2 = b2.fresh(w);
            let y2 = b2.fresh(w);
            let ka2 = b2.constant_signed(*a, w).expect("in range");
            let kb2 = b2.constant_signed(*bb, w).expect("in range");
            b2.assert_const(&x2, value_of(&ka2, &m) & w.mask()).expect("fits");
            b2.assert_const(&y2, value_of(&kb2, &m) & w.mask()).expect("fits");
            let slt2 = b2.slt(&x2, &y2).expect("same width");
            if *want {
                b2.assert_false(slt2);
            } else {
                b2.assert_true(slt2);
            }
            assert_eq!(b2.solve(), Answer::Unsat, "{name} must be FORCED");
        }
        println!(
            "slt sign boundary: 11/11 named cases matched i8 semantics, \
             and 11/11 opposite claims were refuted UNSAT"
        );
    }

    #[test]
    fn comparisons_are_exhaustively_correct_at_4_bits_in_both_directions() {
        // The refutation direction for the comparators, at a width where doing it for every pair is
        // cheap: asserting the wrong truth value must be UNSAT.
        let w = W4;
        let mut refuted = 0usize;
        for x in 0..16u64 {
            for y in 0..16u64 {
                let want_ult = x < y;
                let want_slt = as_signed(x, w) < as_signed(y, w);
                let want_eq = x == y;
                for (which, want) in [(0u8, want_ult), (1, want_slt), (2, want_eq)] {
                    let mut b = BitBlaster::new();
                    let (bx, by) = inputs(&mut b, w, x, y);
                    let l = match which {
                        0 => b.ult(&bx, &by).expect("same width"),
                        1 => b.slt(&bx, &by).expect("same width"),
                        _ => b.eq(&bx, &by).expect("same width"),
                    };
                    if want {
                        b.assert_false(l);
                    } else {
                        b.assert_true(l);
                    }
                    assert_eq!(
                        b.solve(),
                        Answer::Unsat,
                        "op {which} on ({x},{y}) must be forced to {want}"
                    );
                    refuted += 1;
                }
            }
        }
        assert_eq!(refuted, 768);
        println!(
            "ult/slt/eq @4 bits: 768/768 (256 pairs x 3 relations) wrong truth values refuted UNSAT"
        );
    }

    // ── ite ─────────────────────────────────────────────────────────────────────────────────────

    #[test]
    fn ite_is_exhaustively_correct_at_4_bits_for_both_conditions() {
        // The mux a phi node will lower to. Both branches, every value pair.
        let w = W4;
        let mut checked = 0usize;
        for cond in [false, true] {
            for x in 0..16u64 {
                for y in 0..16u64 {
                    let mut b = BitBlaster::new();
                    let (bx, by) = inputs(&mut b, w, x, y);
                    let c = Lit::positive(b.fresh_var());
                    if cond {
                        b.assert_true(c);
                    } else {
                        b.assert_false(c);
                    }
                    let sel = b.ite(c, &bx, &by).expect("same width");
                    let m = model_of(&b);
                    let expect = if cond { x } else { y };
                    assert_eq!(value_of(&sel, &m), expect, "ite({cond}, {x}, {y})");
                    checked += 1;
                }
            }
        }
        assert_eq!(checked, 512);
        println!("ite @4 bits: 512/512 (2 conditions x 256 value pairs) matched the selected input");
    }

    #[test]
    fn ite_with_a_symbolic_condition_can_only_produce_one_of_its_two_inputs() {
        // With the condition left FREE the mux must still be exact: no third value is reachable.
        // A loose encoding shows up here and nowhere else.
        let w = W4;
        for x in 0..16u64 {
            for y in 0..16u64 {
                if x == y {
                    continue;
                }
                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, x, y);
                let c = Lit::positive(b.fresh_var());
                let sel = b.ite(c, &bx, &by).expect("same width");
                let kx = b.constant(x, w).expect("fits");
                let ky = b.constant(y, w).expect("fits");
                let nx = b.ne(&sel, &kx).expect("same width");
                let ny = b.ne(&sel, &ky).expect("same width");
                b.assert_true(nx);
                b.assert_true(ny);
                assert_eq!(
                    b.solve(),
                    Answer::Unsat,
                    "ite(?, {x}, {y}) must be one of them and nothing else"
                );
            }
        }
        println!("ite exactness: 240/240 distinct 4-bit pairs — no third value is satisfiable");
    }

    // ── bitwise and width changes ───────────────────────────────────────────────────────────────

    #[test]
    fn bitwise_operations_are_exhaustively_correct_at_4_bits() {
        let w = W4;
        let mut checked = 0usize;
        for x in 0..16u64 {
            for y in 0..16u64 {
                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, x, y);
                let and = b.bitand(&bx, &by).expect("same width");
                let or = b.bitor(&bx, &by).expect("same width");
                let xor = b.bitxor(&bx, &by).expect("same width");
                let not = b.bitnot(&bx);
                let m = model_of(&b);
                assert_eq!(value_of(&and, &m), x & y, "{x} & {y}");
                assert_eq!(value_of(&or, &m), x | y, "{x} | {y}");
                assert_eq!(value_of(&xor, &m), x ^ y, "{x} ^ {y}");
                assert_eq!(value_of(&not, &m), wrap(!x, w), "!{x}");
                checked += 1;
            }
        }
        assert_eq!(checked, 256);
        println!("bitand/bitor/bitxor/bitnot @4 bits: 256/256 input pairs matched Rust's operators");
    }

    #[test]
    fn extending_4_bits_to_8_is_exhaustively_correct_for_both_signednesses() {
        let from = W4;
        let to = Width::W8;
        let mut checked = 0usize;
        for x in 0..16u64 {
            let mut b = BitBlaster::new();
            let v = b.fresh(from);
            b.assert_const(&v, x).expect("fits");
            let z = b.zero_extend(&v, to).expect("wider");
            let s = b.sign_extend(&v, to).expect("wider");
            let t = b.truncate(&z, from).expect("narrower");
            let m = model_of(&b);
            assert_eq!(value_of(&z, &m), x, "zero-extend {x}");
            assert_eq!(value_of(&s, &m) as u8 as i8 as i64, as_signed(x, from), "sign-extend {x}");
            assert_eq!(value_of(&t, &m), x, "truncate back to 4 bits");
            checked += 1;
        }
        assert_eq!(checked, 16);
        println!("zero_extend/sign_extend/truncate 4->8: 16/16 values matched");
    }

    // ── wider widths ────────────────────────────────────────────────────────────────────────────

    #[test]
    fn the_wide_widths_carry_and_wrap_where_the_machine_does() {
        // 16/32/64 cannot be enumerated, so these are the boundary values — the places a width bug
        // lives. The 64-bit case is also the one where a `1 << 64` in the mask would show up.
        for w in [Width::W16, Width::W32, Width::W64] {
            let maxv = w.mask();
            // max + 1 wraps to 0 and carries.
            let mut b = BitBlaster::new();
            let (x, y) = inputs(&mut b, w, maxv, 1);
            let s = b.add(&x, &y).expect("same width");
            let m = model_of(&b);
            assert_eq!(value_of(&s.value, &m), 0, "{}-bit max + 1 must wrap to 0", w.bits());
            assert!(lit_value(s.unsigned_overflow, &m), "{}-bit max + 1 must carry", w.bits());
            assert!(
                !lit_value(s.signed_overflow, &m),
                "{}-bit -1 + 1 is 0, which does NOT signed-overflow",
                w.bits()
            );

            // signed max + 1 signed-overflows but does not carry.
            let smax = w.signed_max() as u64;
            let mut b2 = BitBlaster::new();
            let (x2, y2) = inputs(&mut b2, w, smax, 1);
            let s2 = b2.add(&x2, &y2).expect("same width");
            let m2 = model_of(&b2);
            assert_eq!(value_of(&s2.value, &m2), smax + 1);
            assert!(!lit_value(s2.unsigned_overflow, &m2), "{}-bit smax + 1 does not carry", w.bits());
            assert!(lit_value(s2.signed_overflow, &m2), "{}-bit smax + 1 signed-overflows", w.bits());
            assert_eq!(signed_value_of(&s2.value, &m2), w.signed_min());

            // 0 - 1 borrows and is -1.
            let mut b3 = BitBlaster::new();
            let (x3, y3) = inputs(&mut b3, w, 0, 1);
            let s3 = b3.sub(&x3, &y3).expect("same width");
            let m3 = model_of(&b3);
            assert_eq!(value_of(&s3.value, &m3), maxv);
            assert_eq!(signed_value_of(&s3.value, &m3), -1);
            assert!(lit_value(s3.unsigned_overflow, &m3), "{}-bit 0 - 1 borrows", w.bits());
            assert!(!lit_value(s3.signed_overflow, &m3), "{}-bit 0 - 1 is representable", w.bits());
        }
        println!("wide widths: 16/32/64 bits — 3 boundary identities each, 9/9 held");
    }

    #[test]
    fn negating_the_minimum_signed_value_reports_overflow() {
        // The one value whose negation does not exist in two's complement. A layer that returned
        // MIN silently would make `-x > 0` provable for a value where it is false.
        for w in [W4, Width::W8, Width::W16] {
            let mut b = BitBlaster::new();
            let v = b.fresh(w);
            b.assert_const(&v, (w.signed_min() as u64) & w.mask()).expect("fits");
            let n = b.neg(&v).expect("same width");
            let m = model_of(&b);
            assert_eq!(signed_value_of(&n.value, &m), w.signed_min(), "-MIN wraps back to MIN");
            assert!(lit_value(n.signed_overflow, &m), "and MUST be flagged as signed overflow");

            // While negating anything else does not.
            let mut b2 = BitBlaster::new();
            let v2 = b2.fresh(w);
            b2.assert_const(&v2, 1).expect("fits");
            let n2 = b2.neg(&v2).expect("same width");
            let m2 = model_of(&b2);
            assert_eq!(signed_value_of(&n2.value, &m2), -1);
            assert!(!lit_value(n2.signed_overflow, &m2));
        }
        println!("neg: 3 widths x (MIN overflows, 1 does not) — 6/6 held");
    }

    // ── symbolic reasoning, which is the point of the whole layer ───────────────────────────────

    #[test]
    fn an_impossible_arithmetic_fact_is_refuted_over_all_inputs_at_once() {
        // This is what the layer is FOR: not evaluating a known pair, but proving a statement about
        // every possible pair in one solve. Here: no 8-bit x satisfies `x + 1 == x`.
        let w = Width::W8;
        let mut b = BitBlaster::new();
        let x = b.fresh(w);
        let one = b.constant(1, w).expect("fits");
        let s = b.add(&x, &one).expect("same width");
        let same = b.eq(&s.value, &x).expect("same width");
        b.assert_true(same);
        assert_eq!(b.solve(), Answer::Unsat, "x + 1 == x has no 8-bit solution");
    }

    #[test]
    fn a_possible_arithmetic_fact_is_satisfied_with_a_witness_that_checks_out() {
        // And the other direction, with the witness verified in Rust — a solver that returns a
        // model nobody can reproduce is worse than one that fails.
        let w = Width::W8;
        let mut b = BitBlaster::new();
        let x = b.fresh(w);
        let y = b.fresh(w);
        let s = b.add(&x, &y).expect("same width");
        let target = b.constant(200, w).expect("fits");
        let hit = b.eq(&s.value, &target).expect("same width");
        b.assert_true(hit);
        // ...and make it interesting: require x < y unsigned.
        let lt = b.ult(&x, &y).expect("same width");
        b.assert_true(lt);
        let m = model_of(&b);
        let (vx, vy) = (value_of(&x, &m) as u8, value_of(&y, &m) as u8);
        assert_eq!(vx.wrapping_add(vy), 200, "the witness must actually add to 200");
        assert!(vx < vy, "and must actually satisfy x < y");
    }

    #[test]
    fn wrapping_is_modelled_not_mathematical_integers() {
        // The reason to bit-blast rather than reason over integers: on the machine there IS an
        // 8-bit x with x + 1 < x. A mathematical-integer encoding calls this unsatisfiable, and
        // would "prove" the absence of a real overflow bug.
        let w = Width::W8;
        let mut b = BitBlaster::new();
        let x = b.fresh(w);
        let one = b.constant(1, w).expect("fits");
        let s = b.add(&x, &one).expect("same width");
        let wrapped = b.ult(&s.value, &x).expect("same width");
        b.assert_true(wrapped);
        let m = model_of(&b);
        let vx = value_of(&x, &m) as u8;
        assert_eq!(vx, 255, "the only 8-bit x with x + 1 < x is 255");
        assert!(vx.wrapping_add(1) < vx);
    }

    // ── refusals ────────────────────────────────────────────────────────────────────────────────

    #[test]
    fn a_width_mismatch_is_refused_rather_than_coerced() {
        // Silently extending one side would encode a different program than the one asked about.
        let mut b = BitBlaster::new();
        let a = b.fresh(Width::W8);
        let c = b.fresh(Width::W16);
        assert_eq!(b.add(&a, &c), Err(BvError::WidthMismatch { left: 8, right: 16 }));
        assert_eq!(b.sub(&a, &c), Err(BvError::WidthMismatch { left: 8, right: 16 }));
        assert_eq!(b.eq(&a, &c), Err(BvError::WidthMismatch { left: 8, right: 16 }));
        assert_eq!(b.ult(&a, &c), Err(BvError::WidthMismatch { left: 8, right: 16 }));
        assert_eq!(b.slt(&a, &c), Err(BvError::WidthMismatch { left: 8, right: 16 }));
        assert!(b.ite(Lit::positive(0), &a, &c).is_err());
        assert!(b.bitand(&a, &c).is_err());
    }

    #[test]
    fn a_constant_that_does_not_fit_is_refused_rather_than_truncated() {
        let b = BitBlaster::new();
        assert_eq!(b.constant(256, Width::W8), Err(BvError::ConstantTooWide { value: 256, bits: 8 }));
        assert!(b.constant(255, Width::W8).is_ok());
        assert_eq!(
            b.constant_signed(128, Width::W8),
            Err(BvError::SignedConstantOutOfRange { value: 128, bits: 8 })
        );
        assert_eq!(
            b.constant_signed(-129, Width::W8),
            Err(BvError::SignedConstantOutOfRange { value: -129, bits: 8 })
        );
        assert!(b.constant_signed(-128, Width::W8).is_ok());
        assert!(b.constant_signed(127, Width::W8).is_ok());
    }

    #[test]
    fn a_width_outside_the_supported_range_is_refused() {
        assert!(Width::new(0).is_none());
        assert!(Width::new(65).is_none());
        assert!(Width::new(1).is_some());
        assert!(Width::new(64).is_some());
        // And the 64-bit mask is not the `1 << 64` overflow.
        assert_eq!(Width::W64.mask(), u64::MAX);
        assert_eq!(Width::W8.mask(), 0xFF);
    }

    // ── shifts and multiplication by a constant ─────────────────────────────────────────────────

    /// `x << k` against `u8::wrapping_shl`, for EVERY `x` and EVERY legal `k`, both directions.
    #[test]
    fn shl_by_a_constant_matches_rust_for_every_input_and_is_forced() {
        let w = Width::W8;
        let mut checked = 0usize;
        for x in 0..=255u32 {
            for k in 0..8u32 {
                let expect = (x as u8) << k;

                let mut b = BitBlaster::new();
                let (bx, _) = inputs(&mut b, w, x as u64, 0);
                let v = b.shl_const(&bx, k).expect("k < width");
                let m = model_of(&b);
                assert_eq!(value_of(&v, &m) as u8, expect, "{x} << {k}");

                // FORCED, not merely permitted: no model carries any other answer. A shift built
                // from the wrong wires still produces a model, and that model is often right by
                // luck; only refuting every other answer proves the bits were pinned.
                let mut b2 = BitBlaster::new();
                let (cx, _) = inputs(&mut b2, w, x as u64, 0);
                let v2 = b2.shl_const(&cx, k).expect("k < width");
                let kk = b2.constant(expect as u64, w).expect("fits");
                let differs = b2.ne(&v2, &kk).expect("same width");
                b2.assert_true(differs);
                assert_eq!(b2.solve(), Answer::Unsat, "{x} << {k} must be FORCED to {expect}");
                checked += 1;
            }
        }
        assert_eq!(checked, 2048);
        println!("shl_const @8 bits: 2048/2048 (x,k) pairs matched `u8 << k`, both directions");
    }

    /// `x >> k` against BOTH Rust semantics: logical for `u8`, arithmetic for `i8`.
    ///
    /// The two are different circuits and the choice belongs to the operand's SIGNEDNESS. Checking
    /// only one would leave the other free to be wrong in exactly the way that is hardest to see:
    /// `-8i8 >> 1` is `-4`, and a logical shift makes it `124`.
    #[test]
    fn shr_by_a_constant_matches_rust_logical_and_arithmetic_for_every_input() {
        let w = Width::W8;
        let mut checked = 0usize;
        for x in 0..=255u32 {
            for k in 0..8u32 {
                let expect_l = (x as u8) >> k;
                let expect_a = (x as u8 as i8) >> k;

                let mut b = BitBlaster::new();
                let (bx, _) = inputs(&mut b, w, x as u64, 0);
                let l = b.lshr_const(&bx, k).expect("k < width");
                let a = b.ashr_const(&bx, k).expect("k < width");
                let m = model_of(&b);
                assert_eq!(value_of(&l, &m) as u8, expect_l, "{x}u8 >> {k}");
                assert_eq!(signed_value_of(&a, &m) as i8, expect_a, "{}i8 >> {k}", x as u8 as i8);

                let mut b2 = BitBlaster::new();
                let (cx, _) = inputs(&mut b2, w, x as u64, 0);
                let a2 = b2.ashr_const(&cx, k).expect("k < width");
                let kk = b2.constant(expect_a as u8 as u64, w).expect("fits");
                let differs = b2.ne(&a2, &kk).expect("same width");
                b2.assert_true(differs);
                assert_eq!(b2.solve(), Answer::Unsat, "{x} >>a {k} must be FORCED");
                checked += 1;
            }
        }
        assert_eq!(checked, 2048);
        println!(
            "shr_const @8 bits: 2048/2048 (x,k) pairs matched `u8 >> k` AND `i8 >> k`, \
             arithmetic forced"
        );
    }

    /// A shift at or beyond the width is REFUSED, never wrapped and never folded to zero.
    ///
    /// This is the semantic trap in this operation: Rust leaves `x << 8u8` undefined in release and
    /// PANICS on it in debug. Those are two different programs, and an encoder that silently picked
    /// either would prove a theorem about a program the caller did not name.
    #[test]
    fn a_shift_at_or_beyond_the_width_is_refused_by_name() {
        let mut b = BitBlaster::new();
        let x = b.fresh(Width::W8);
        for k in [8u32, 9, 64, 255] {
            assert_eq!(
                b.shl_const(&x, k),
                Err(BvError::ShiftAmountAtOrBeyondWidth { amount: k, bits: 8 }),
                "shl by {k} at 8 bits must be refused"
            );
            assert_eq!(
                b.lshr_const(&x, k),
                Err(BvError::ShiftAmountAtOrBeyondWidth { amount: k, bits: 8 })
            );
            assert_eq!(
                b.ashr_const(&x, k),
                Err(BvError::ShiftAmountAtOrBeyondWidth { amount: k, bits: 8 })
            );
        }
        // And the last legal amount is legal, so the boundary is at the right place rather than
        // one out — an off-by-one here refuses a legal program or admits an undefined one.
        assert!(b.shl_const(&x, 7).is_ok());
        assert!(b.ashr_const(&x, 7).is_ok());
    }

    /// `x * k` against `u8::wrapping_mul` AND `u8::checked_mul`, for EVERY `x` and EVERY `k`.
    ///
    /// 65,536 pairs, the value and the unsigned overflow flag, plus the forcing direction on the
    /// value. This is the whole claim the encoding makes; the SIGNED flag is not claimed and is
    /// refused by name in `crate::path` rather than approximated.
    #[test]
    fn mul_by_a_constant_matches_rust_wrapping_and_checked_for_every_input() {
        let w = Width::W8;
        let mut checked = 0usize;
        let mut overflows = 0usize;
        for x in 0..=255u32 {
            for k in 0..=255u32 {
                let (rx, rk) = (x as u8, k as u8);
                let expect = rx.wrapping_mul(rk);
                let expect_of = rx.checked_mul(rk).is_none();

                let mut b = BitBlaster::new();
                let (bx, _) = inputs(&mut b, w, x as u64, 0);
                let p = b.mul_const(&bx, k as u64).expect("k fits the width");
                let m = model_of(&b);
                assert_eq!(value_of(&p.value, &m) as u8, expect, "{rx} * {rk}");
                assert_eq!(
                    lit_value(p.unsigned_overflow, &m),
                    expect_of,
                    "unsigned overflow {rx} * {rk}"
                );
                if expect_of {
                    overflows += 1;
                }
                checked += 1;
            }
        }
        assert_eq!(checked, 65_536);
        // The flag must be able to be BOTH. A flag that is always false passes every equality above
        // in the 58% of cases where nothing overflows and discloses nothing about the rest.
        assert!(overflows > 1000, "only {overflows} of 65536 pairs overflowed — check the sweep");
        println!(
            "mul_const @8 bits: 65536/65536 (x,k) pairs matched u8::wrapping_mul and \
             u8::checked_mul ({overflows} overflowing)"
        );
    }

    /// The forcing direction for the product, at a width where every pair can be refuted cheaply.
    #[test]
    fn mul_by_a_constant_forces_its_product_and_no_other() {
        let w = W4;
        let mut refuted = 0usize;
        for x in 0..16u64 {
            for k in 0..16u64 {
                let expect = (x * k) & 0xF;
                let mut b = BitBlaster::new();
                let (bx, _) = inputs(&mut b, w, x, 0);
                let p = b.mul_const(&bx, k).expect("k fits");
                let kk = b.constant(expect, w).expect("fits");
                let differs = b.ne(&p.value, &kk).expect("same width");
                b.assert_true(differs);
                assert_eq!(b.solve(), Answer::Unsat, "{x} * {k} must be FORCED to {expect}");
                refuted += 1;
            }
        }
        assert_eq!(refuted, 256);
        println!("mul_const @4 bits: 256/256 products FORCED — no other value has a model");
    }

    /// The LOW bits of a two's-complement product do not depend on signedness, which is why one
    /// circuit serves both readings — asserted rather than assumed, because the whole reason
    /// `mul_const` returns no signed flag is that only the FLAG differs.
    #[test]
    fn the_product_is_the_same_bits_signed_or_unsigned() {
        let w = Width::W8;
        for x in [0u8, 1, 127, 128, 200, 255] {
            for k in [0u8, 1, 3, 7, 128, 255] {
                let mut b = BitBlaster::new();
                let (bx, _) = inputs(&mut b, w, x as u64, 0);
                let p = b.mul_const(&bx, k as u64).expect("fits");
                let m = model_of(&b);
                assert_eq!(value_of(&p.value, &m) as u8, x.wrapping_mul(k));
                assert_eq!(
                    signed_value_of(&p.value, &m) as i8,
                    (x as i8).wrapping_mul(k as i8),
                    "{} * {} signed",
                    x as i8,
                    k as i8
                );
            }
        }
    }

    /// **The COST claim, measured rather than asserted.** A constant shift must build NOTHING, and a
    /// constant multiply must cost a few adders — not the N×N array the crate header refused.
    #[test]
    fn a_constant_shift_costs_nothing_and_a_constant_multiply_costs_adders_not_an_array() {
        let mut b = BitBlaster::new();
        let x = b.fresh(Width::W64);
        let (v0, c0) = (b.num_vars(), b.num_clauses());
        for k in 0..64u32 {
            b.shl_const(&x, k).expect("legal");
            b.lshr_const(&x, k).expect("legal");
            b.ashr_const(&x, k).expect("legal");
        }
        assert_eq!(b.num_vars(), v0, "192 constant shifts at 64 bits must allocate NO variable");
        assert_eq!(b.num_clauses(), c0, "and emit NO clause — they are a renaming of wires");

        // A 64-bit multiply by 7 is two adders. An N×N array multiplier would be 64 of them, and
        // the header's cost objection is about that shape, not this one.
        let mut m = BitBlaster::new();
        let y = m.fresh(Width::W64);
        let before = m.num_clauses();
        m.mul_const(&y, 7).expect("fits");
        let seven = m.num_clauses() - before;

        let mut a = BitBlaster::new();
        let z = a.fresh(Width::W64);
        let b0 = a.num_clauses();
        let z2 = a.fresh(Width::W64);
        a.add(&z, &z2).expect("same width");
        let one_adder = a.num_clauses() - b0;
        assert!(
            seven < 4 * one_adder,
            "x*7 at 64 bits cost {seven} clauses, more than 4 adders ({one_adder} each) — that is \
             not a shift-and-add"
        );
        println!(
            "COST @64 bits: 192 constant shifts = 0 clauses; x*7 = {seven} clauses \
             (one adder = {one_adder})"
        );
    }

    /// A multiplier that does not fit the operand's width is refused, exactly as `constant` is.
    #[test]
    fn a_multiplier_too_wide_for_the_operand_is_refused() {
        let mut b = BitBlaster::new();
        let x = b.fresh(Width::W8);
        assert_eq!(b.mul_const(&x, 256), Err(BvError::ConstantTooWide { value: 256, bits: 8 }));
        assert!(b.mul_const(&x, 255).is_ok());
    }

    // ══ THE BARREL SHIFTER — shifts by a RUNTIME amount ═════════════════════════════════════════
    //
    // # The ground truth here is RUST's, and it is not this encoder
    //
    // Every expectation below comes from `u8::checked_shl` / `u8::checked_shr` / `i8::checked_shr`
    // — the standard library's own answer, computed in Rust, outside the blaster and outside the
    // SAT solver. `checked_*` returns `None` at exactly the amounts SMT-LIB defines as overshift,
    // so `.unwrap_or(saturated)` IS the SMT-LIB function, written from the standard's definition
    // rather than from the circuit's shape. A sweep that compared the circuit against another
    // encoding of the same circuit would be worthless; this compares it against `rustc`.
    //
    // # And the semantics boundary is itself under test
    //
    // Three separate claims, because they can fail independently:
    //
    // 1. For every amount BELOW the width, `*_var` and `*_const` produce the same bits
    //    (`variable_and_constant_shifts_agree_on_every_in_range_amount`).
    // 2. For every amount AT OR BEYOND the width, `*_var` produces SMT-LIB's saturated answer
    //    (the sweeps below, where 96.9% of the 65,536 pairs are overshift at 8 bits).
    // 3. `*_const` STILL REFUSES at or beyond the width — the Rust semantics was not quietly
    //    replaced by the SMT one while the new code was going in
    //    (`the_constant_shifts_still_refuse_after_the_variable_ones_arrived`).

    /// SMT-LIB 2 `bvshl` at 8 bits, from Rust's own `checked_shl`.
    fn smt_shl8(x: u8, k: u8) -> u8 {
        x.checked_shl(u32::from(k)).unwrap_or(0)
    }

    /// SMT-LIB 2 `bvlshr` at 8 bits, from Rust's own `checked_shr` on `u8`.
    fn smt_lshr8(x: u8, k: u8) -> u8 {
        x.checked_shr(u32::from(k)).unwrap_or(0)
    }

    /// SMT-LIB 2 `bvashr` at 8 bits, from Rust's own `checked_shr` on `i8`.
    ///
    /// The saturated answer is ALL SIGN BITS — `-1` for a negative operand, `0` otherwise — which
    /// is the single place this operation differs from the other two and the easiest to get wrong.
    fn smt_ashr8(x: u8, k: u8) -> u8 {
        let s = x as i8;
        s.checked_shr(u32::from(k)).unwrap_or(if s < 0 { -1 } else { 0 }) as u8
    }

    #[test]
    fn the_variable_shift_harness_can_actually_fail() {
        // THE POSITIVE AND NEGATIVE CONTROL FOR THE SWEEP BELOW. Run the identical comparison with
        // a deliberately wrong reference and confirm it disagrees on the cases it must, and agrees
        // on the ones where the wrong reference happens to coincide. Without this, "0 mismatches"
        // over 65,536 pairs could mean the sweep never compared anything.
        let w = Width::W8;
        let mut wrong_disagreed = 0usize;
        let mut right_agreed = 0usize;
        for x in [0u8, 1, 0x0F, 0x80, 0xFF] {
            for k in 0..=255u8 {
                let mut b = BitBlaster::new();
                let (bx, bk) = inputs(&mut b, w, u64::from(x), u64::from(k));
                let s = b.shl_var(&bx, &bk).expect("same width");
                let m = model_of(&b);
                let got = value_of(&s.value, &m) as u8;
                // The classic wrong shifter: no overshift handling at all, amount taken mod 8 the
                // way an x86 `shl` instruction does it. Right for k < 8, wrong above.
                let wrong = x.wrapping_shl(u32::from(k));
                if got != wrong {
                    wrong_disagreed += 1;
                }
                if got == smt_shl8(x, k) {
                    right_agreed += 1;
                }
            }
        }
        // 5 operands x 248 overshift amounts, minus the cases where `x << (k mod 8)` happens to
        // equal 0 anyway (x = 0 always, and x = 0x80 or 0x0F or 0xFF for some k).
        assert!(
            wrong_disagreed > 500,
            "the mod-8 shifter must be caught on most overshift amounts, caught only \
             {wrong_disagreed} of 1280"
        );
        assert_eq!(right_agreed, 1280, "and the RIGHT reference must agree on every one");
        println!(
            "barrel-shifter harness: the mod-8 (x86) reference was convicted on {wrong_disagreed} \
             of 1280 pairs and the SMT-LIB reference matched 1280/1280"
        );
    }

    /// **All three shifts, all 65,536 (value, amount) pairs, against Rust — value AND overshift.**
    ///
    /// 248 of the 256 amounts are overshift at this width, so this sweep is dominated by exactly
    /// the case the const forms refuse and the one an encoder is most likely to get wrong.
    #[test]
    fn variable_shifts_are_exhaustively_correct_at_8_bits_including_every_overshift_amount() {
        let w = Width::W8;
        let mut checked = 0usize;
        let mut overshifts = 0usize;
        for x in 0..=255u8 {
            for k in 0..=255u8 {
                let mut b = BitBlaster::new();
                let (bx, bk) = inputs(&mut b, w, u64::from(x), u64::from(k));
                let l = b.shl_var(&bx, &bk).expect("same width");
                let r = b.lshr_var(&bx, &bk).expect("same width");
                let a = b.ashr_var(&bx, &bk).expect("same width");
                let m = model_of(&b);

                assert_eq!(value_of(&l.value, &m) as u8, smt_shl8(x, k), "bvshl {x:#04x} {k}");
                assert_eq!(value_of(&r.value, &m) as u8, smt_lshr8(x, k), "bvlshr {x:#04x} {k}");
                assert_eq!(value_of(&a.value, &m) as u8, smt_ashr8(x, k), "bvashr {x:#04x} {k}");

                // The Rust-UB canary, on all three, against the same predicate the `*_const` forms
                // refuse on.
                let expect_over = k >= 8;
                assert_eq!(lit_value(l.overshift, &m), expect_over, "shl overshift {x} {k}");
                assert_eq!(lit_value(r.overshift, &m), expect_over, "lshr overshift {x} {k}");
                assert_eq!(lit_value(a.overshift, &m), expect_over, "ashr overshift {x} {k}");
                if expect_over {
                    overshifts += 1;
                }
                checked += 1;
            }
        }
        assert_eq!(checked, 65_536);
        assert_eq!(overshifts, 256 * 248, "the overshift half of the table must really be there");
        println!(
            "shl_var/lshr_var/ashr_var @8 bits: 65536/65536 (x,k) pairs matched u8::checked_shl, \
             u8::checked_shr and i8::checked_shr with SMT-LIB saturation ({overshifts} of them \
             overshift), and the overshift literal matched k>=8 on all three"
        );
    }

    /// The FORCING direction: no model of these clauses carries any other answer.
    ///
    /// At 4 bits, exhaustively — 16 operands x 16 amounts x 3 operations, every one refuted against
    /// its own correct answer. A loose encoding still produces a model and that model is often
    /// right by luck; only refuting every alternative proves the bits were pinned. 12 of the 16
    /// amounts are overshift here, so the saturated answer is forced too, not merely permitted.
    #[test]
    fn variable_shifts_force_their_result_and_no_other_at_4_bits() {
        let w = W4;
        let mut refuted = 0usize;
        for x in 0..16u64 {
            for k in 0..16u64 {
                let shift = |k: u64| -> Option<u32> { if k < 4 { Some(k as u32) } else { None } };
                let xl = x as u32;
                let expect_shl = shift(k).map(|s| (xl << s) & 0xF).unwrap_or(0);
                let expect_lshr = shift(k).map(|s| xl >> s).unwrap_or(0);
                let sx = as_signed(x, w);
                let expect_ashr = (shift(k).map(|s| sx >> s).unwrap_or(if sx < 0 { -1 } else { 0 })
                    as u64)
                    & w.mask();

                for (name, want) in [
                    ("bvshl", u64::from(expect_shl)),
                    ("bvlshr", u64::from(expect_lshr)),
                    ("bvashr", expect_ashr),
                ] {
                    let mut b = BitBlaster::new();
                    let (bx, bk) = inputs(&mut b, w, x, k);
                    let s = match name {
                        "bvshl" => b.shl_var(&bx, &bk),
                        "bvlshr" => b.lshr_var(&bx, &bk),
                        _ => b.ashr_var(&bx, &bk),
                    }
                    .expect("same width");
                    let kk = b.constant(want, w).expect("fits");
                    let differs = b.ne(&s.value, &kk).expect("same width");
                    b.assert_true(differs);
                    assert_eq!(
                        b.solve(),
                        Answer::Unsat,
                        "{name} {x} {k} must be FORCED to {want}"
                    );
                    refuted += 1;
                }
            }
        }
        assert_eq!(refuted, 768);
        println!(
            "variable shifts @4 bits: 768/768 alternative answers refuted UNSAT \
             (16 operands x 16 amounts x 3 operations, 12 of the 16 amounts overshift)"
        );
    }

    /// **CLAIM 1 OF THE SEMANTICS BOUNDARY: below the width the two forms are the same circuit's
    /// answer.** Circuit against circuit, not either against Rust — a divergence here would mean
    /// the barrel shifter had quietly redefined the in-range case while nobody was looking at it.
    #[test]
    fn variable_and_constant_shifts_agree_on_every_in_range_amount() {
        let w = Width::W8;
        let mut agreed = 0usize;
        for x in 0..=255u8 {
            for k in 0..8u32 {
                let mut b = BitBlaster::new();
                let (bx, bk) = inputs(&mut b, w, u64::from(x), u64::from(k));
                let vl = b.shl_var(&bx, &bk).expect("same width");
                let vr = b.lshr_var(&bx, &bk).expect("same width");
                let va = b.ashr_var(&bx, &bk).expect("same width");
                let cl = b.shl_const(&bx, k).expect("k < width");
                let cr = b.lshr_const(&bx, k).expect("k < width");
                let ca = b.ashr_const(&bx, k).expect("k < width");
                let m = model_of(&b);
                assert_eq!(value_of(&vl.value, &m), value_of(&cl, &m), "shl {x} {k}");
                assert_eq!(value_of(&vr.value, &m), value_of(&cr, &m), "lshr {x} {k}");
                assert_eq!(value_of(&va.value, &m), value_of(&ca, &m), "ashr {x} {k}");
                assert!(!lit_value(vl.overshift, &m), "k<8 is never an overshift");
                agreed += 1;
            }
        }
        assert_eq!(agreed, 2048);
        println!(
            "boundary claim 1: 2048/2048 in-range (x,k) pairs — shl_var/lshr_var/ashr_var are \
             bit-identical to shl_const/lshr_const/ashr_const"
        );
    }

    /// **CLAIM 3 OF THE SEMANTICS BOUNDARY: the constant forms still hold RUST's semantics.**
    ///
    /// The failure this exists to catch is the tempting one — "we know what an overshift means
    /// now, so let the const form return zero too". That would silently convert every Rust `<<`
    /// this module encodes from a refusal into an answer about a DIFFERENT program, and every
    /// existing proof built on the refusal would still be green.
    #[test]
    fn the_constant_shifts_still_refuse_after_the_variable_ones_arrived() {
        let mut b = BitBlaster::new();
        let x = b.fresh(Width::W8);
        for k in [8u32, 9, 64, 255] {
            assert_eq!(
                b.shl_const(&x, k),
                Err(BvError::ShiftAmountAtOrBeyondWidth { amount: k, bits: 8 }),
                "shl_const must STILL refuse {k} at 8 bits — SMT totality is `shl_var`'s, not its"
            );
            assert_eq!(
                b.lshr_const(&x, k),
                Err(BvError::ShiftAmountAtOrBeyondWidth { amount: k, bits: 8 })
            );
            assert_eq!(
                b.ashr_const(&x, k),
                Err(BvError::ShiftAmountAtOrBeyondWidth { amount: k, bits: 8 })
            );
        }
        // And the variable form does NOT refuse the same amount — it answers. Both halves have to
        // be pinned or "refuses" and "is total" could drift onto the same code path.
        let k = b.constant(200, Width::W8).expect("fits");
        let s = b.shl_var(&x, &k).expect("a runtime amount is never refused");
        b.assert_const(&x, 0xFF).expect("fits");
        let m = model_of(&b);
        assert_eq!(value_of(&s.value, &m), 0, "bvshl #xFF #xC8 is 0 under SMT-LIB, not a refusal");
        assert!(lit_value(s.overshift, &m), "and the Rust-UB canary is raised on it");
    }

    /// The canary is USABLE, not merely present: asserting it FALSE recovers the Rust program.
    ///
    /// This is the whole reason `Shift::overshift` is a literal rather than a doc sentence — a
    /// consumer whose source language is Rust constrains it and gets `shl_const`'s domain back,
    /// with the amount still symbolic.
    #[test]
    fn asserting_the_overshift_canary_false_recovers_the_rust_domain() {
        let w = Width::W8;
        let mut b = BitBlaster::new();
        let x = b.fresh(w);
        let k = b.fresh(w);
        let s = b.shl_var(&x, &k).expect("same width");
        b.assert_false(s.overshift);
        // With the canary refuted, the amount is provably below the width: asking for k >= 8 is
        // now UNSAT over ALL inputs at once, which is a fact about the constraint and not about
        // any one model.
        let eight = b.constant(8, w).expect("fits");
        let big = b.ule(&eight, &k).expect("same width");
        b.assert_true(big);
        assert_eq!(
            b.solve(),
            Answer::Unsat,
            "!overshift must FORCE the amount below the width, over every input"
        );

        // And the other direction: asserting it TRUE finds the UB, which is what a search for the
        // undefined case looks like.
        let mut c = BitBlaster::new();
        let x2 = c.fresh(w);
        let k2 = c.fresh(w);
        let s2 = c.shl_var(&x2, &k2).expect("same width");
        c.assert_true(s2.overshift);
        let m = model_of(&c);
        assert!(value_of(&k2, &m) >= 8, "a witness for the UB case must really be out of range");
        assert_eq!(value_of(&s2.value, &m), 0, "and SMT-LIB's answer there is zero");
    }

    /// The network is LOG-DEPTH, which is the reason it is shippable at all.
    #[test]
    fn a_barrel_shifter_costs_log_stages_and_not_a_full_mux_tree() {
        let mut b = BitBlaster::new();
        let x = b.fresh(Width::W64);
        let k = b.fresh(Width::W64);
        let before = b.num_clauses();
        b.shl_var(&x, &k).expect("same width");
        let cost = b.num_clauses() - before;
        // 6 stages x 64 muxes x 4 clauses = 1,536, plus a 64-bit comparator and one final mux.
        // A 64-way one-hot selector would be 64 x 64 muxes = 16,384 muxes, ~65,000 clauses.
        assert!(
            cost < 4_000,
            "a 64-bit barrel shifter cost {cost} clauses — that is not a log-depth network"
        );
        assert!(cost > 1_000, "and it must really be built, got only {cost} clauses");
        println!("COST @64 bits: shl_var = {cost} clauses (6 mux stages + one range comparator)");
    }

    #[test]
    fn a_variable_shift_of_mismatched_widths_is_refused_rather_than_coerced() {
        let mut b = BitBlaster::new();
        let x = b.fresh(Width::W8);
        let k = b.fresh(Width::W16);
        assert_eq!(b.shl_var(&x, &k), Err(BvError::WidthMismatch { left: 8, right: 16 }));
        assert_eq!(b.lshr_var(&x, &k), Err(BvError::WidthMismatch { left: 8, right: 16 }));
        assert_eq!(b.ashr_var(&x, &k), Err(BvError::WidthMismatch { left: 8, right: 16 }));
        assert_eq!(b.mul_var(&x, &k), Err(BvError::WidthMismatch { left: 8, right: 16 }));
    }

    /// The two properties `shift_var` depends on, over EVERY supported width rather than the four
    /// convenient ones — an off-by-one in `shift_stages` at width 33 or 65 would otherwise surface
    /// as a refusal from `shl_const` deep inside an encoding.
    #[test]
    fn the_stage_count_is_in_range_for_every_width_this_module_supports() {
        for n in 1..=64u32 {
            let k = shift_stages(n);
            assert!(k <= n, "width {n} needs {k} stages but has only {n} amount bits");
            for j in 0..k {
                assert!(
                    (1u64 << j) < u64::from(n),
                    "width {n} stage {j} shifts by {} which is not below the width",
                    1u64 << j
                );
            }
            assert!(
                (1u64 << k) >= u64::from(n),
                "width {n} needs more than {k} stages to reach amount {}",
                n - 1
            );
        }
        // A shift at every width really encodes, which is the property the above is a proxy for.
        for n in 1..=64u32 {
            let w = Width::new(n).expect("in range");
            let mut b = BitBlaster::new();
            let x = b.fresh(w);
            let k = b.fresh(w);
            assert!(b.shl_var(&x, &k).is_ok(), "width {n}");
            assert!(b.ashr_var(&x, &k).is_ok(), "width {n}");
        }
    }

    /// **WIDTH 1: ZERO mux stages, so the whole answer comes from the range mux.**
    ///
    /// The degenerate end of the network and a genuinely different code path — `shift_stages(1)` is
    /// 0, so the loop body never runs and `acc` is `a` untouched. Exhaustive: 2 operands x 2
    /// amounts x 3 operations, and the arithmetic case is the one with a non-obvious answer, since
    /// at one bit the sign bit IS the value, so `bvashr a 1` is `a` rather than zero.
    #[test]
    fn a_one_bit_shift_is_correct_even_though_the_network_has_no_stages() {
        let w = Width::new(1).expect("in range");
        assert_eq!(shift_stages(1), 0, "one bit has exactly one legal amount and needs no stage");
        let mut checked = 0usize;
        for x in 0..2u64 {
            for k in 0..2u64 {
                let mut b = BitBlaster::new();
                let (bx, bk) = inputs(&mut b, w, x, k);
                let l = b.shl_var(&bx, &bk).expect("same width");
                let r = b.lshr_var(&bx, &bk).expect("same width");
                let a = b.ashr_var(&bx, &bk).expect("same width");
                let m = model_of(&b);
                // Amount 0 is the identity; amount 1 is at the width, so it saturates.
                assert_eq!(value_of(&l.value, &m), if k == 0 { x } else { 0 }, "1-bit shl {x} {k}");
                assert_eq!(value_of(&r.value, &m), if k == 0 { x } else { 0 }, "1-bit lshr {x} {k}");
                assert_eq!(value_of(&a.value, &m), x, "1-bit ashr {x} {k} is always {x}");
                assert_eq!(lit_value(l.overshift, &m), k == 1, "1-bit overshift {k}");
                checked += 1;
            }
        }
        assert_eq!(checked, 4);
        println!("width 1: 4/4 (x,k) pairs correct with ZERO mux stages");
    }

    /// **WIDTH 64: the widest network, and the width where the amount operand can name amounts
    /// astronomically past the width.**
    ///
    /// Not exhaustive — 2^128 pairs — so this drives the cases where an error would live: the last
    /// legal amount, the first illegal one, the sign-fill at the top, and `u64::MAX` as an amount.
    #[test]
    fn a_sixty_four_bit_shift_is_correct_at_the_top_and_past_it() {
        let w = Width::W64;
        for (x, k) in [
            (1u64, 0u64),
            (1, 63),
            (1, 64),
            (1, u64::MAX),
            (u64::MAX, 1),
            (u64::MAX, 63),
            (u64::MAX, 64),
            (0x8000_0000_0000_0000, 63),
            (0x8000_0000_0000_0000, 64),
        ] {
            let mut b = BitBlaster::new();
            let (bx, bk) = inputs(&mut b, w, x, k);
            let l = b.shl_var(&bx, &bk).expect("same width");
            let r = b.lshr_var(&bx, &bk).expect("same width");
            let a = b.ashr_var(&bx, &bk).expect("same width");
            let m = model_of(&b);
            let ku = u32::try_from(k).ok();
            assert_eq!(
                value_of(&l.value, &m),
                ku.and_then(|k| x.checked_shl(k)).unwrap_or(0),
                "{x:#x} << {k}"
            );
            assert_eq!(
                value_of(&r.value, &m),
                ku.and_then(|k| x.checked_shr(k)).unwrap_or(0),
                "{x:#x} >>l {k}"
            );
            let s = x as i64;
            assert_eq!(
                signed_value_of(&a.value, &m),
                ku.and_then(|k| s.checked_shr(k)).unwrap_or(if s < 0 { -1 } else { 0 }),
                "{s} >>a {k}"
            );
            assert_eq!(lit_value(l.overshift, &m), k >= 64, "overshift {k}");
        }
        println!("width 64: 9 boundary (x,k) pairs matched u64/i64 checked_shl/checked_shr");
    }

    /// Odd widths, where `2^stages` exceeds the width and the network can walk past the end.
    ///
    /// At width 5 the three stages reach amount 7, so amounts 5, 6 and 7 are produced by the
    /// network AND are overshift. Getting the final range mux wrong would show up here and nowhere
    /// in a power-of-two sweep.
    #[test]
    fn a_non_power_of_two_width_saturates_where_the_network_would_have_kept_going() {
        let w = Width::new(5).expect("in range");
        let mut checked = 0usize;
        for x in 0..32u64 {
            for k in 0..32u64 {
                let mut b = BitBlaster::new();
                let (bx, bk) = inputs(&mut b, w, x, k);
                let l = b.shl_var(&bx, &bk).expect("same width");
                let a = b.ashr_var(&bx, &bk).expect("same width");
                let m = model_of(&b);
                let expect_l = if k < 5 { (x << k) & w.mask() } else { 0 };
                let sx = as_signed(x, w);
                let expect_a =
                    (if k < 5 { sx >> k } else if sx < 0 { -1i64 } else { 0 }) as u64 & w.mask();
                assert_eq!(value_of(&l.value, &m), expect_l, "5-bit bvshl {x} {k}");
                assert_eq!(value_of(&a.value, &m), expect_a, "5-bit bvashr {x} {k}");
                assert_eq!(lit_value(l.overshift, &m), k >= 5, "5-bit overshift {k}");
                checked += 1;
            }
        }
        assert_eq!(checked, 1024);
        println!(
            "width 5 (network reaches amount 7, width is 5): 1024/1024 pairs saturated correctly"
        );
    }

    // ══ THE VARIABLE MULTIPLIER ═════════════════════════════════════════════════════════════════

    /// `x * y` for two RUNTIME operands, against `u8::wrapping_mul` AND `u8::checked_mul`, for
    /// every one of the 65,536 pairs — the value and the unsigned overflow flag.
    #[test]
    fn mul_var_matches_rust_wrapping_and_checked_for_every_input_pair() {
        let w = Width::W8;
        let mut checked = 0usize;
        let mut overflows = 0usize;
        for x in 0..=255u8 {
            for y in 0..=255u8 {
                let expect = x.wrapping_mul(y);
                let expect_of = x.checked_mul(y).is_none();

                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, u64::from(x), u64::from(y));
                let p = b.mul_var(&bx, &by).expect("same width");
                let m = model_of(&b);
                assert_eq!(value_of(&p.value, &m) as u8, expect, "{x} * {y}");
                assert_eq!(lit_value(p.unsigned_overflow, &m), expect_of, "overflow {x} * {y}");
                if expect_of {
                    overflows += 1;
                }
                checked += 1;
            }
        }
        assert_eq!(checked, 65_536);
        // A flag that is always false would pass every equality above on the majority of pairs and
        // disclose nothing about the rest.
        assert!(overflows > 1000, "only {overflows} of 65536 pairs overflowed — check the sweep");
        println!(
            "mul_var @8 bits: 65536/65536 (x,y) pairs matched u8::wrapping_mul and u8::checked_mul \
             ({overflows} overflowing)"
        );
    }

    /// The forcing direction for the variable product, exhaustively at 4 bits.
    #[test]
    fn mul_var_forces_its_product_and_no_other_at_4_bits() {
        let w = W4;
        let mut refuted = 0usize;
        for x in 0..16u64 {
            for y in 0..16u64 {
                let expect = wrap(x.wrapping_mul(y), w);
                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, w, x, y);
                let p = b.mul_var(&bx, &by).expect("same width");
                let kk = b.constant(expect, w).expect("fits");
                let differs = b.ne(&p.value, &kk).expect("same width");
                b.assert_true(differs);
                assert_eq!(b.solve(), Answer::Unsat, "{x} * {y} must be FORCED to {expect}");
                refuted += 1;
            }
        }
        assert_eq!(refuted, 256);
        println!("mul_var @4 bits: 256/256 alternative products refuted UNSAT");
    }

    /// `mul_var` against `mul_const` — circuit against circuit, for every literal at 8 bits.
    ///
    /// Both the value and the overflow flag, because the two circuits derive the flag by different
    /// routes (`mul_const` drops the unselected partial products at encode time; `mul_var` gates
    /// them on a bit of the operand) and a disagreement would mean one of the two arguments for
    /// exactness is wrong.
    #[test]
    fn the_variable_and_constant_multipliers_agree_for_every_literal() {
        let w = Width::W8;
        let mut agreed = 0usize;
        for x in [0u8, 1, 3, 0x0F, 0x55, 0x80, 0xAA, 0xFF] {
            for k in 0..=255u8 {
                let mut b = BitBlaster::new();
                let (bx, bk) = inputs(&mut b, w, u64::from(x), u64::from(k));
                let pv = b.mul_var(&bx, &bk).expect("same width");
                let pc = b.mul_const(&bx, u64::from(k)).expect("k fits");
                let m = model_of(&b);
                assert_eq!(value_of(&pv.value, &m), value_of(&pc.value, &m), "{x} * {k} value");
                assert_eq!(
                    lit_value(pv.unsigned_overflow, &m),
                    lit_value(pc.unsigned_overflow, &m),
                    "{x} * {k} overflow flag"
                );
                agreed += 1;
            }
        }
        assert_eq!(agreed, 2048);
        println!("mul_var vs mul_const @8 bits: 2048/2048 pairs agreed on value AND overflow flag");
    }

    /// The product is the same bits read signed or unsigned — as it is for the constant form.
    #[test]
    fn the_variable_product_is_the_same_bits_signed_or_unsigned() {
        let w = Width::W8;
        for (x, y) in [(0xFFu8, 0x02u8), (0x80, 0x02), (0x7F, 0x7F), (0x80, 0x80), (0xAA, 0x33)] {
            let mut b = BitBlaster::new();
            let (bx, by) = inputs(&mut b, w, u64::from(x), u64::from(y));
            let p = b.mul_var(&bx, &by).expect("same width");
            let m = model_of(&b);
            assert_eq!(value_of(&p.value, &m) as u8, x.wrapping_mul(y));
            assert_eq!(signed_value_of(&p.value, &m) as i8, (x as i8).wrapping_mul(y as i8));
        }
    }

    /// The variable multiplier really is QUADRATIC, and the constant one really is not.
    ///
    /// Stated as a measured ratio rather than a warning in prose, because the whole reason this
    /// operation was withheld for weeks was its cost and a caller deciding between the two forms
    /// needs the number.
    #[test]
    fn a_variable_multiply_costs_an_array_where_a_constant_one_costs_two_adders() {
        let mut b = BitBlaster::new();
        let x = b.fresh(Width::W64);
        let y = b.fresh(Width::W64);
        let before = b.num_clauses();
        b.mul_var(&x, &y).expect("same width");
        let variable = b.num_clauses() - before;

        let mut c = BitBlaster::new();
        let z = c.fresh(Width::W64);
        let before_c = c.num_clauses();
        c.mul_const(&z, 7).expect("fits");
        let constant = c.num_clauses() - before_c;

        assert!(
            variable > 20 * constant,
            "x*y cost {variable} clauses and x*7 cost {constant} — if those are within an order of \
             magnitude, one of the two circuits is not what its documentation says"
        );
        println!(
            "COST @64 bits: mul_var = {variable} clauses, mul_const(7) = {constant} \
             ({}x)",
            variable / constant.max(1)
        );
    }

    #[test]
    fn a_blaster_can_start_above_another_encoders_variables() {
        // Two encoders each numbering from 0 into one solver would alias two unrelated facts onto
        // one variable — a soundness bug with no symptom until a proof comes back wrong. This is
        // the seam that lets the CFG encoding and this one share a solver.
        let mut b = BitBlaster::starting_at(100);
        let v = b.fresh(Width::W8);
        assert!(v.bits().iter().all(|l| l.var() >= 100), "must not touch the low variables");
        assert!(b.num_vars() > 100);
        b.assert_const(&v, 42).expect("fits");
        let m = model_of(&b);
        assert_eq!(value_of(&v, &m), 42);
    }
}

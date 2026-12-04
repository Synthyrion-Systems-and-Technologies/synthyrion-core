// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `bv` division: UNSIGNED quotient and remainder by the division theorem (lane VALPARITY-15, 2026-10-16;
//! VALIDATOR-SUPERIOR-1 row 1, the Kani-parity gap "`%` by a non-power-of-two literal, `/` and `%` by a runtime value").
//!
//! A file of its own because `bv.rs` sits at the R2 1,200-line ceiling; declared from `bv.rs` as a CHILD module so it
//! builds on the same `BitBlaster` and its proofs can construct `Width(4)`.
//!
//! **No divider circuit.** Two fresh vectors `q`, `r` and the theorem's four conditions -- `q * b` does not overflow,
//! `q * b + r` does not carry, `q * b + r == a`, `r < b`. For `b != 0` exactly one pair satisfies them (Euclid), so `q`
//! and `r` are FORCED to `a / b` and `a % b`: proven below exhaustively at 8 bits (value) and 4 bits (forcing).
//!
//! **Division by zero is left FREE, deliberately.** For a runtime divisor every condition is guarded by `b == 0 OR ...`.
//! Rust checks the divisor before dividing (its own `assert(!Eq(b, 0))` panic site in MIR), so no execution that uses
//! the quotient has `b == 0`. An UNguarded constraint would make `b == 0` unsatisfiable everywhere in the function and
//! so HIDE the divide-by-zero panic -- the false proof this design exists to refuse; a test below pins that.
//!
//! Signed division (rounding toward zero, `MIN / -1` overflow) is a different circuit and stays refused by the encoder.
use super::*;

impl BitBlaster {
    /// UNSIGNED `(a / b, a % b)` for two RUNTIME operands of one width. See the module doc for the encoding and why a
    /// zero divisor is left free. Cost: one `mul_var` (about `6n^2` gates), an adder and two comparators.
    pub fn udivrem(&mut self, a: &BitVec, b: &BitVec) -> Result<(BitVec, BitVec), BvError> {
        if a.width() != b.width() {
            return Err(BvError::WidthMismatch { left: a.width().bits(), right: b.width().bits() });
        }
        let w = a.width();
        let q = self.fresh(w);
        let r = self.fresh(w);
        let zero = self.constant(0, w)?;
        let b_is_zero = self.eq(b, &zero)?;
        let p = self.mul_var(&q, b)?;
        let s = self.add(&p.value, &r)?;
        let sum_is_a = self.eq(&s.value, a)?;
        let r_below_b = self.ult(&r, b)?;
        for must in [p.unsigned_overflow.negate(), s.unsigned_overflow.negate(), sum_is_a, r_below_b] {
            self.clause(&[b_is_zero, must]);
        }
        Ok((q, r))
    }

    /// UNSIGNED `(a / k, a % k)` for a nonzero CONSTANT `k`: the same theorem with `mul_const` (linear in the literal's
    /// popcount, not quadratic) and unguarded, because `k != 0`. A zero or too-wide literal is REFUSED, never encoded.
    pub fn udivrem_const(&mut self, a: &BitVec, k: u64) -> Result<(BitVec, BitVec), BvError> {
        let w = a.width();
        if k == 0 || k & !w.mask() != 0 {
            return Err(BvError::ConstantTooWide { value: k, bits: w.bits() });
        }
        let q = self.fresh(w);
        let r = self.fresh(w);
        let p = self.mul_const(&q, k)?;
        let s = self.add(&p.value, &r)?;
        let kk = self.constant(k, w)?;
        let sum_is_a = self.eq(&s.value, a)?;
        let r_below_k = self.ult(&r, &kk)?;
        self.assert_false(p.unsigned_overflow);
        self.assert_false(s.unsigned_overflow);
        self.assert_true(sum_is_a);
        self.assert_true(r_below_k);
        Ok((q, r))
    }
}

/// Solve, requiring a model; an undecided answer is a test failure, never a result. ONE copy for every `bv` proof file (`bv_tests.rs` imports it).
#[cfg(test)]
pub(super) fn model_of(b: &BitBlaster) -> Model {
    match b.solve() {
        Answer::Sat(m) => m,
        other => panic!("expected a model, got {other:?}"),
    }
}

#[cfg(test)]
mod div_tests {
    use super::*;
    extern crate std;
    use std::println;

    /// Symbolic (fresh + unit clauses) operands, never folded constants: a folded operand would prove the folder.
    fn inputs(b: &mut BitBlaster, w: Width, x: u64, y: u64) -> (BitVec, BitVec) {
        let a = b.fresh(w);
        let c = b.fresh(w);
        b.assert_const(&a, x & w.mask()).expect("fits");
        b.assert_const(&c, y & w.mask()).expect("fits");
        (a, c)
    }

    #[test]
    fn udivrem_matches_rust_division_for_every_input_pair_at_8_bits() {
        let mut checked = 0usize;
        for x in 0..=255u8 {
            for y in 1..=255u8 {
                let mut b = BitBlaster::new();
                let (bx, by) = inputs(&mut b, Width::W8, u64::from(x), u64::from(y));
                let (q, r) = b.udivrem(&bx, &by).expect("same width");
                let m = model_of(&b);
                assert_eq!(value_of(&q, &m) as u8, x / y, "{x} / {y}");
                assert_eq!(value_of(&r, &m) as u8, x % y, "{x} % {y}");
                checked += 1;
            }
        }
        assert_eq!(checked, 65_280);
        println!("udivrem @8 bits: 65280/65280 (x, y != 0) pairs matched u8 / and %");
    }

    #[test]
    fn udivrem_forces_its_quotient_and_remainder_and_no_other_at_4_bits() {
        let w = Width(4);
        let mut refuted = 0usize;
        for x in 0..16u64 {
            for y in 1..16u64 {
                for (which, expect) in [(0, x / y), (1, x % y)] {
                    let mut b = BitBlaster::new();
                    let (bx, by) = inputs(&mut b, w, x, y);
                    let (q, r) = b.udivrem(&bx, &by).expect("same width");
                    let kk = b.constant(expect, w).expect("fits");
                    let differs = b.ne(if which == 0 { &q } else { &r }, &kk).expect("same width");
                    b.assert_true(differs);
                    assert_eq!(b.solve(), Answer::Unsat, "{x} / {y}: part {which} must be FORCED to {expect}");
                    refuted += 1;
                }
            }
        }
        assert_eq!(refuted, 480);
        println!("udivrem @4 bits: 480/480 alternative quotients/remainders refuted UNSAT");
    }

    #[test]
    fn a_zero_divisor_stays_satisfiable_so_the_divide_by_zero_panic_is_never_hidden() {
        for x in 0..16u64 {
            let mut b = BitBlaster::new();
            let (bx, by) = inputs(&mut b, Width(4), x, 0);
            let _ = b.udivrem(&bx, &by).expect("same width");
            assert!(matches!(b.solve(), Answer::Sat(_)), "{x} / 0 must stay satisfiable");
        }
    }

    #[test]
    fn udivrem_const_matches_rust_division_for_every_literal_at_8_bits() {
        let mut checked = 0usize;
        for k in 1..=255u8 {
            for x in [0u8, 1, 2, 7, 0x55, 0x80, 0xAA, 0xFE, 0xFF, k, k.wrapping_sub(1), k.wrapping_add(1)] {
                let mut b = BitBlaster::new();
                let bx = b.fresh(Width::W8);
                b.assert_const(&bx, u64::from(x)).expect("fits");
                let (q, r) = b.udivrem_const(&bx, u64::from(k)).expect("nonzero literal");
                let m = model_of(&b);
                assert_eq!(value_of(&q, &m) as u8, x / k, "{x} / {k}");
                assert_eq!(value_of(&r, &m) as u8, x % k, "{x} % {k}");
                checked += 1;
            }
        }
        assert_eq!(checked, 255 * 12);
        let mut b = BitBlaster::new();
        let bx = b.fresh(Width::W8);
        assert!(b.udivrem_const(&bx, 0).is_err(), "a zero literal divisor is refused, never encoded");
        assert!(b.udivrem_const(&bx, 256).is_err(), "a literal wider than the operand is refused");
    }
}

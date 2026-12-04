// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — **bit-blasting**: machine integers as SAT variables. The DATA half of the encoding.
//!
//! [`crate`] encodes CONTROL FLOW. This module encodes the VALUES that control flow branches on. It
//! is the layer whose absence is stated in the crate header as the reason `SAT` is only a candidate:
//! a `switchInt` can take any arm because nothing here yet knows what the discriminant is.
//!
//! # What bit-blasting is
//!
//! An N-bit integer becomes N boolean variables, one per bit. An operation on integers becomes a
//! CIRCUIT over those variables — a ripple-carry adder is literally the gate-level adder — and each
//! gate becomes a handful of CNF clauses via the Tseitin transformation. The solver then reasons
//! about `a + b == 7` with the same machinery it uses for `x ∨ ¬y`.
//!
//! The reason to do it this way rather than with an arithmetic theory: it is EXACT. Two's-complement
//! wraparound, carry, and the difference between signed and unsigned comparison are not modelled
//! approximately, they fall out of the circuit. A verifier that reasons over mathematical integers
//! reports `i32::MAX + 1 > i32::MAX` as true, which is not what the machine does.
//!
//! ```text
//!   a: 4 bits  ->  vars  v3 v4 v5 v6      (LSB first)
//!   b: 4 bits  ->  vars  v7 v8 v9 v10
//!   a + b      ->  a ripple-carry adder: 5 gates per bit, ~15 clauses per bit,
//!                  plus carry_out and signed_overflow as NAMED literals
//! ```
//!
//! # SOUNDNESS: this layer is EXACT, which the layer above it is not
//!
//! Every operation here is a *bidirectional* encoding — the clauses force the output bits, they do
//! not merely permit them. So a model of these clauses is a real assignment of real machine
//! integers, and UNSAT over them is a real impossibility. That is stronger than [`crate::lower`],
//! and it is the property the tests in this file exist to establish rather than assert: each
//! operation is checked against the Rust reference semantics over EVERY input pair at small widths,
//! in BOTH directions (the model carries the right answer, and asserting any other answer is UNSAT).
//!
//! The second direction is the one that matters. A loose encoding — one missing clause — still
//! produces a satisfying model, and that model is often right by luck. Only refuting the wrong
//! answer proves the output was FORCED.
//!
//! # WHAT THIS LAYER DOES NOT DO — read before trusting it with a program
//!
//! This is a foundation, not a model checker. It deliberately does not yet have:
//!
//! * **No memory model.** No heap, no stack, no arrays, no `Place`/`Local` mapping. There is no
//!   notion of a location that can be written twice. Modelling a program's memory is a separate
//!   piece of work and pretending otherwise here would be the worst kind of gap.
//! * **No pointers, no aliasing, no provenance.** A `&mut` and a raw pointer are equally invisible.
//! * **No division or remainder.** Division needs division-by-zero as a first-class verdict, not a
//!   silent value.
//! * **Multiplication and shifts, BY A CONSTANT AND BY A RUNTIME VALUE.** `x * 7` is a
//!   shift-and-add over the literal's set bits — two adders — and `x << 3` is a renaming of wires
//!   costing no variable and no clause. Both are measured as such in `bv_tests`.
//!
//!   The VARIABLE forms were absent until 2026-09-07 and are now present, priced apart from the
//!   constant forms because they are not the same work: [`BitBlaster::shl_var`] and its two
//!   siblings are a log-depth barrel shifter (`ceil(log2(N))` stages of N muxes) and
//!   [`BitBlaster::mul_var`] is a gated shift-and-add, quadratic in clause count. [`crate::path`]
//!   still counts them apart from the constant forms, and still REFUSES them on the MIR side —
//!   see [`Shift`] for why that refusal is now about a semantic ruling rather than a missing
//!   circuit.
//!
//!   🚨 **`shl_var`/`lshr_var`/`ashr_var` hold SMT-LIB 2 TOTAL semantics and the `*_const` forms
//!   hold Rust's REFUSAL.** That is not an inconsistency that slipped in; it is a boundary, it is
//!   the only shape the two can both be exact in, and [`Shift`] is the type that makes it explicit
//!   at every call site. Read that type's documentation before using either.
//!
//!   [`BitBlaster::mul_const`] and [`BitBlaster::mul_var`] produce the UNSIGNED overflow flag only.
//!   The signed flag needs the full 2N-bit product, which no width here can hold at N = 64; a
//!   caller needing it is refused by name rather than given a second, differently-derived notion of
//!   overflow.
//! * **No rotates.**
//! * **No floating point.** IEEE-754 is its own bit-blasting project.
//! * **No path constraints, and no connection to [`crate::lower`].** Nothing in this module is
//!   called by the CFG encoding yet. `lower()` is untouched, so the crate's control-flow claims are
//!   exactly what they were. Wiring the two together is the NEXT step, not this one.
//! * **No structural hashing / gate caching.** Encoding the same subexpression twice allocates
//!   twice. Correct, and wasteful; a real concern only once formulas get large.
//!
//! # Widths and refusals
//!
//! Widths are 1..=64 bits. Every binary operation REFUSES a width mismatch rather than extending or
//! truncating one side, and [`BitBlaster::constant`] refuses a value that does not fit. Both of
//! those would be silent semantic changes: encoding a different program than the one asked about is
//! how a verifier proves the wrong theorem.

use alloc::vec::Vec;

use synthyrion_vsat::{Answer, Lit, Model, Solver, Var};

/// The ways an encoding request is malformed.
///
/// Every one of these is a case where "do something reasonable" would mean silently encoding a
/// DIFFERENT program. A verifier that proves a theorem about a program nobody asked about is worse
/// than one that refuses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvError {
    /// Two operands of different widths. Never coerced — `u8 + u32` is a cast in the source and the
    /// cast must be encoded explicitly, so that it is visible.
    WidthMismatch { left: u32, right: u32 },
    /// A width outside 1..=64.
    UnsupportedWidth { bits: u32 },
    /// A constant whose value does not fit the requested width. Truncating it would encode a
    /// different literal than the program contains.
    ConstantTooWide { value: u64, bits: u32 },
    /// A signed constant outside the two's-complement range of the requested width.
    SignedConstantOutOfRange { value: i64, bits: u32 },
    /// A shift by an amount at or beyond the width.
    ///
    /// **This is a REFUSAL and never a wrap.** In Rust `x << n` with `n >= bits` is undefined
    /// behaviour in release and PANICS in debug — two different programs — so an encoder that
    /// picked one would be proving a theorem about a program the caller did not name. There is no
    /// third answer that is both, so the request is refused and counted under its own name.
    ShiftAmountAtOrBeyondWidth { amount: u32, bits: u32 },
}

/// A bitvector width, in bits. Constrained to 1..=64 because the reference semantics are Rust's own
/// integer types and the model-reading helpers return `u64`/`i64`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Width(u32);

impl Width {
    pub const W8: Width = Width(8);
    pub const W16: Width = Width(16);
    pub const W32: Width = Width(32);
    pub const W64: Width = Width(64);

    /// A width, or `None` outside 1..=64.
    pub fn new(bits: u32) -> Option<Width> {
        if (1..=64).contains(&bits) {
            Some(Width(bits))
        } else {
            None
        }
    }

    pub fn bits(self) -> u32 {
        self.0
    }

    /// Mask of the representable range. Written to avoid the `1 << 64` overflow that is the classic
    /// bug in exactly this function.
    pub fn mask(self) -> u64 {
        if self.0 >= 64 {
            u64::MAX
        } else {
            (1u64 << self.0) - 1
        }
    }

    /// The most negative value at this width.
    ///
    /// Special-cased at 64 because `-(1i64 << 63)` overflows — the same class of bug as `1 << 64`
    /// in [`Width::mask`], and it fired in test the first time this was written.
    pub fn signed_min(self) -> i64 {
        if self.0 >= 64 {
            i64::MIN
        } else {
            -(1i64 << (self.0 - 1))
        }
    }

    /// The most positive signed value at this width.
    pub fn signed_max(self) -> i64 {
        if self.0 >= 64 {
            i64::MAX
        } else {
            (1i64 << (self.0 - 1)) - 1
        }
    }
}

/// An N-bit integer as N literals, **least significant bit first**.
///
/// Bits are `Lit` rather than `Var` on purpose: that lets a constant bit be the fixed TRUE/FALSE
/// literal and lets a negation be free, so `constant()` and `bitnot()` allocate nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitVec {
    /// LSB first. Length is the width, and is always 1..=64 by construction.
    bits: Vec<Lit>,
}

impl BitVec {
    /// A bitvector built directly from literals, LSB first. Refuses a width outside 1..=64.
    ///
    /// The bridge a consumer outside this module needs: a comparison result and an overflow flag
    /// are each ONE literal, and every operation here takes a [`BitVec`]. Without this they could
    /// not be lifted into the type, because [`BitVec::bits`] is private — and it is private so that
    /// no caller can construct a width this module's own invariants say cannot exist.
    pub fn from_bits(bits: &[Lit]) -> Result<BitVec, BvError> {
        match u32::try_from(bits.len()).ok().and_then(Width::new) {
            Some(_) => Ok(BitVec { bits: bits.to_vec() }),
            None => Err(BvError::UnsupportedWidth { bits: bits.len() as u32 }),
        }
    }

    pub fn width(&self) -> Width {
        Width(self.bits.len() as u32)
    }

    pub fn bits(&self) -> &[Lit] {
        &self.bits
    }

    /// Bit `i`, LSB first.
    pub fn bit(&self, i: usize) -> Lit {
        self.bits[i]
    }

    /// The sign bit.
    pub fn msb(&self) -> Lit {
        self.bits[self.bits.len() - 1]
    }
}

/// The result of an addition or a subtraction, with the overflow information NAMED.
///
/// Overflow is a separate output rather than something a caller re-derives. `synthyrion_verify`'s
/// overflow canary exists because a proof run with overflow checks OFF is a proof about a different
/// program — so the bit that says "this wrapped" is part of the result here, not an afterthought.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sum {
    /// The wrapping result: exactly `a.wrapping_add(b)` / `a.wrapping_sub(b)` at this width.
    pub value: BitVec,
    /// The carry out of the most significant bit position, as the ADDER computed it.
    ///
    /// For a subtraction this is the complement of the borrow, because `a - b` is encoded as
    /// `a + !b + 1`. Use [`Sum::unsigned_overflow`] unless you specifically want the adder's own
    /// carry: that field already accounts for the difference.
    pub carry_out: Lit,
    /// TRUE exactly when the mathematical result does not fit the width **unsigned**.
    ///
    /// Addition: `a + b >= 2^n`. Subtraction: `a < b`, i.e. the borrow.
    pub unsigned_overflow: Lit,
    /// TRUE exactly when the mathematical result does not fit the width **signed** (two's
    /// complement). Computed as `carry_out XOR carry_into_msb`, which is the standard and is
    /// checked exhaustively in this file rather than trusted because it is standard.
    pub signed_overflow: Lit,
}

/// The result of a shift by a **RUNTIME** amount — and **THE PLACE THE TWO SHIFT SEMANTICS MEET.**
///
/// # The problem this type exists to make impossible to ignore
///
/// There are two incompatible answers to "what is `x << y` when `y >= width`", and this module
/// holds instances of both:
///
/// * **Rust** leaves it UNDEFINED in release and PANICS on it in debug — two different programs, so
///   [`BitBlaster::shl_const`] REFUSES it by name ([`BvError::ShiftAmountAtOrBeyondWidth`]) rather
///   than picking one. That refusal is unchanged and is still the right answer for a constant
///   amount, because a constant amount makes the question decidable at encode time.
/// * **SMT-LIB 2** makes `bvshl`/`bvlshr`/`bvashr` TOTAL: shifting by `bv2nat(t) >= width` yields
///   zero, or all sign bits for `bvashr`. That is not a convention this module may decline — it is
///   the definition of the function the benchmark file is asking about.
///
/// **A runtime amount cannot be refused.** Refusal is an encode-time verdict and the amount is not
/// known at encode time; the circuit must produce SOME bits for every one of the `2^n` values `y`
/// can take. So the choice is not "refuse or define" — it is "define, or define wrongly by
/// accident". [`Shift::value`] therefore carries the SMT-LIB total semantics, stated once, here.
///
/// # And the Rust reading is not thrown away — it is NAMED
///
/// [`Shift::overshift`] is TRUE exactly when the amount was at or beyond the width, which is
/// exactly the case [`BitBlaster::shl_const`] refuses. A consumer whose source language is Rust
/// asserts it FALSE and gets the Rust program back — the shift is then defined and
/// [`Shift::value`] is `wrapping_shl`'s answer — or asserts it TRUE to search for the input that
/// reaches the undefined case. A consumer whose source language is SMT-LIB ignores it and reads
/// [`Shift::value`], which is already total.
///
/// This is the same rule [`Sum`] follows for overflow: the bit that says "this left the defined
/// region" is a NAMED output of the circuit, not something a caller re-derives from the value —
/// because from the value alone it cannot be re-derived at all (`0xFF << 8` and `0xFF << 0xFF` and
/// a genuine `0x00 << 1` are the same bits).
///
/// **`crate::path` still refuses a runtime shift on the MIR side, and deliberately so.** The
/// circuit is no longer the gap; the missing piece there is a RULING on what a Rust program that
/// reaches [`Shift::overshift`] should be proved about, and that is a policy question this type
/// hands to a caller rather than answering on its behalf.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shift {
    /// The result under **SMT-LIB 2 total semantics**: `a` shifted by the unsigned value of the
    /// amount operand, and zero (or all sign bits, for an arithmetic right shift) when that value
    /// is at or beyond the width.
    ///
    /// For every amount BELOW the width this is bit-identical to the corresponding `*_const` form,
    /// which is proved by exhaustive sweep rather than asserted.
    pub value: BitVec,
    /// TRUE exactly when the shift amount was at or beyond the width — the case
    /// [`BvError::ShiftAmountAtOrBeyondWidth`] names, lifted from an encode-time refusal to a
    /// literal the solver can reason about. **This is the Rust-UB canary.**
    pub overshift: Lit,
}

/// Which of the three shifts a barrel network is being built for. Private: the public entry points
/// are the three named methods, so no caller can pass a fourth thing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ShiftKind {
    Left,
    /// Logical right — zero-filled.
    Logical,
    /// Arithmetic right — sign-filled.
    Arith,
}

/// The result of a multiplication by a constant.
///
/// Deliberately NOT a [`Sum`]: a `Sum` names a `carry_out` and a `signed_overflow`, and neither
/// exists for this circuit. Reusing the type would have meant filling two fields with something —
/// and a field filled with something plausible is worse than a field that is absent, because a
/// caller cannot tell the difference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Product {
    /// The wrapping result: exactly `a.wrapping_mul(k)` at this width, signed or unsigned.
    pub value: BitVec,
    /// TRUE exactly when the mathematical product does not fit the width **unsigned**, i.e. when
    /// `a.checked_mul(k)` is `None` for unsigned `a`.
    pub unsigned_overflow: Lit,
}

/// Allocates variables, emits clauses, and builds the circuits.
///
/// It owns its own variable counter. [`BitBlaster::starting_at`] exists so this can eventually share
/// a variable space with [`crate::lower`], which numbers block variables from 0 — two encoders each
/// numbering from 0 into one solver would silently alias two unrelated facts onto one variable,
/// which is a soundness bug with no symptom until a proof comes back wrong.
#[derive(Clone, Debug)]
pub struct BitBlaster {
    next: Var,
    /// A variable pinned TRUE by a unit clause. Every constant bit is this variable or its negation,
    /// so a constant needs no new variables and constant folding is a literal comparison.
    one: Var,
    clauses: Vec<Vec<Lit>>,
}

impl Default for BitBlaster {
    fn default() -> Self {
        Self::new()
    }
}

impl BitBlaster {
    /// A blaster numbering its variables from 0.
    pub fn new() -> Self {
        Self::starting_at(0)
    }

    /// A blaster numbering its variables from `first`.
    ///
    /// For composing with another encoder that already owns variables `0..first`.
    pub fn starting_at(first: Var) -> Self {
        let mut b = Self { next: first, one: first, clauses: Vec::new() };
        b.one = b.fresh_var();
        b.clauses.push(alloc::vec![Lit::positive(b.one)]);
        b
    }

    /// A brand-new, unconstrained variable.
    pub fn fresh_var(&mut self) -> Var {
        let v = self.next;
        self.next += 1;
        v
    }

    /// The number of variables allocated, counting from 0 — what [`Solver::new`] wants.
    pub fn num_vars(&self) -> usize {
        self.next as usize
    }

    pub fn clauses(&self) -> &[Vec<Lit>] {
        &self.clauses
    }

    pub fn into_clauses(self) -> Vec<Vec<Lit>> {
        self.clauses
    }

    pub fn num_clauses(&self) -> usize {
        self.clauses.len()
    }

    /// The literal that is always true.
    pub fn lit_true(&self) -> Lit {
        Lit::positive(self.one)
    }

    /// The literal that is always false.
    pub fn lit_false(&self) -> Lit {
        Lit::negative(self.one)
    }

    pub fn is_const_true(&self, l: Lit) -> bool {
        l == self.lit_true()
    }

    pub fn is_const_false(&self, l: Lit) -> bool {
        l == self.lit_false()
    }

    /// Emit a raw clause.
    pub fn clause(&mut self, lits: &[Lit]) {
        self.clauses.push(lits.to_vec());
    }

    /// Constrain a literal to be true.
    pub fn assert_true(&mut self, l: Lit) {
        self.clause(&[l]);
    }

    /// Constrain a literal to be false.
    pub fn assert_false(&mut self, l: Lit) {
        self.clause(&[l.negate()]);
    }

    // ── values ──────────────────────────────────────────────────────────────────────────────────

    /// A fresh symbolic N-bit integer: N unconstrained variables.
    pub fn fresh(&mut self, w: Width) -> BitVec {
        let mut bits = Vec::with_capacity(w.bits() as usize);
        for _ in 0..w.bits() {
            let v = self.fresh_var();
            bits.push(Lit::positive(v));
        }
        BitVec { bits }
    }

    /// A known constant, folded to fixed literals. **Allocates no variables.**
    ///
    /// Refuses a value that does not fit `w`. Truncating instead would encode a different literal
    /// than the program contains, and nothing downstream could tell.
    pub fn constant(&self, value: u64, w: Width) -> Result<BitVec, BvError> {
        if value & !w.mask() != 0 {
            return Err(BvError::ConstantTooWide { value, bits: w.bits() });
        }
        let t = self.lit_true();
        let f = self.lit_false();
        let mut bits = Vec::with_capacity(w.bits() as usize);
        for i in 0..w.bits() {
            bits.push(if (value >> i) & 1 == 1 { t } else { f });
        }
        Ok(BitVec { bits })
    }

    /// A known SIGNED constant, as its two's-complement pattern.
    ///
    /// Separate from [`BitBlaster::constant`] because `-1i8` and `255u8` are the same bits but not
    /// the same range check, and accepting `-1` as a `u64` would accept `u64::MAX` for an 8-bit
    /// value.
    pub fn constant_signed(&self, value: i64, w: Width) -> Result<BitVec, BvError> {
        if value < w.signed_min() || value > w.signed_max() {
            return Err(BvError::SignedConstantOutOfRange { value, bits: w.bits() });
        }
        self.constant((value as u64) & w.mask(), w)
    }

    /// Pin every bit of `bv` to a constant, with unit clauses.
    ///
    /// The way a test or a caller says "this input IS this value". Cheaper than `eq` against a
    /// constant, and it drives unit propagation directly.
    pub fn assert_const(&mut self, bv: &BitVec, value: u64) -> Result<(), BvError> {
        let w = bv.width();
        if value & !w.mask() != 0 {
            return Err(BvError::ConstantTooWide { value, bits: w.bits() });
        }
        for i in 0..bv.bits.len() {
            let want = (value >> i) & 1 == 1;
            let l = bv.bit(i);
            if want {
                self.assert_true(l);
            } else {
                self.assert_false(l);
            }
        }
        Ok(())
    }

    // ── gates (Tseitin, with constant folding) ──────────────────────────────────────────────────

    /// `y <-> a ∧ b`.
    pub fn and2(&mut self, a: Lit, b: Lit) -> Lit {
        if self.is_const_false(a) || self.is_const_false(b) {
            return self.lit_false();
        }
        if self.is_const_true(a) {
            return b;
        }
        if self.is_const_true(b) {
            return a;
        }
        if a == b {
            return a;
        }
        if a == b.negate() {
            return self.lit_false();
        }
        let y = Lit::positive(self.fresh_var());
        self.clause(&[y.negate(), a]);
        self.clause(&[y.negate(), b]);
        self.clause(&[y, a.negate(), b.negate()]);
        y
    }

    /// `y <-> a ∨ b`.
    pub fn or2(&mut self, a: Lit, b: Lit) -> Lit {
        if self.is_const_true(a) || self.is_const_true(b) {
            return self.lit_true();
        }
        if self.is_const_false(a) {
            return b;
        }
        if self.is_const_false(b) {
            return a;
        }
        if a == b {
            return a;
        }
        if a == b.negate() {
            return self.lit_true();
        }
        let y = Lit::positive(self.fresh_var());
        self.clause(&[y, a.negate()]);
        self.clause(&[y, b.negate()]);
        self.clause(&[y.negate(), a, b]);
        y
    }

    /// `y <-> a ⊕ b`.
    pub fn xor2(&mut self, a: Lit, b: Lit) -> Lit {
        if self.is_const_false(a) {
            return b;
        }
        if self.is_const_false(b) {
            return a;
        }
        if self.is_const_true(a) {
            return b.negate();
        }
        if self.is_const_true(b) {
            return a.negate();
        }
        if a == b {
            return self.lit_false();
        }
        if a == b.negate() {
            return self.lit_true();
        }
        let y = Lit::positive(self.fresh_var());
        self.clause(&[y.negate(), a, b]);
        self.clause(&[y.negate(), a.negate(), b.negate()]);
        self.clause(&[y, a.negate(), b]);
        self.clause(&[y, a, b.negate()]);
        y
    }

    /// `y <-> ¬a`. Free: a negated literal is the same variable.
    pub fn not(&self, a: Lit) -> Lit {
        a.negate()
    }

    /// `y <-> (c ? t : e)` on single literals.
    pub fn ite_lit(&mut self, c: Lit, t: Lit, e: Lit) -> Lit {
        if self.is_const_true(c) {
            return t;
        }
        if self.is_const_false(c) {
            return e;
        }
        if t == e {
            return t;
        }
        let y = Lit::positive(self.fresh_var());
        // c -> (y <-> t)
        self.clause(&[c.negate(), t.negate(), y]);
        self.clause(&[c.negate(), t, y.negate()]);
        // !c -> (y <-> e)
        self.clause(&[c, e.negate(), y]);
        self.clause(&[c, e, y.negate()]);
        y
    }

    /// `y <-> ∧ lits`. The empty conjunction is TRUE, which is the right answer and not a special
    /// case worth an error.
    pub fn and_all(&mut self, lits: &[Lit]) -> Lit {
        let mut kept: Vec<Lit> = Vec::with_capacity(lits.len());
        for l in lits {
            if self.is_const_false(*l) {
                return self.lit_false();
            }
            if self.is_const_true(*l) {
                continue;
            }
            if kept.contains(&l.negate()) {
                return self.lit_false();
            }
            if !kept.contains(l) {
                kept.push(*l);
            }
        }
        match kept.len() {
            0 => self.lit_true(),
            1 => kept[0],
            _ => {
                let y = Lit::positive(self.fresh_var());
                for l in &kept {
                    self.clause(&[y.negate(), *l]);
                }
                let mut big = alloc::vec![y];
                for l in &kept {
                    big.push(l.negate());
                }
                self.clause(&big);
                y
            }
        }
    }

    // ── bitwise ─────────────────────────────────────────────────────────────────────────────────

    /// Bitwise NOT. Allocates nothing.
    pub fn bitnot(&self, a: &BitVec) -> BitVec {
        BitVec { bits: a.bits.iter().map(|l| l.negate()).collect() }
    }

    pub fn bitand(&mut self, a: &BitVec, b: &BitVec) -> Result<BitVec, BvError> {
        let n = same_width(a, b)?;
        let mut bits = Vec::with_capacity(n);
        for i in 0..n {
            let l = self.and2(a.bit(i), b.bit(i));
            bits.push(l);
        }
        Ok(BitVec { bits })
    }

    pub fn bitor(&mut self, a: &BitVec, b: &BitVec) -> Result<BitVec, BvError> {
        let n = same_width(a, b)?;
        let mut bits = Vec::with_capacity(n);
        for i in 0..n {
            let l = self.or2(a.bit(i), b.bit(i));
            bits.push(l);
        }
        Ok(BitVec { bits })
    }

    pub fn bitxor(&mut self, a: &BitVec, b: &BitVec) -> Result<BitVec, BvError> {
        let n = same_width(a, b)?;
        let mut bits = Vec::with_capacity(n);
        for i in 0..n {
            let l = self.xor2(a.bit(i), b.bit(i));
            bits.push(l);
        }
        Ok(BitVec { bits })
    }

    // ── width changes ───────────────────────────────────────────────────────────────────────────

    /// Widen with zeroes (`as` on an unsigned source). Narrowing is refused here — that is a
    /// truncation and belongs in its own named operation so it is visible.
    pub fn zero_extend(&self, a: &BitVec, to: Width) -> Result<BitVec, BvError> {
        if to.bits() < a.width().bits() {
            return Err(BvError::UnsupportedWidth { bits: to.bits() });
        }
        let f = self.lit_false();
        let mut bits = a.bits.clone();
        while (bits.len() as u32) < to.bits() {
            bits.push(f);
        }
        Ok(BitVec { bits })
    }

    /// Widen by replicating the sign bit (`as` on a signed source).
    pub fn sign_extend(&self, a: &BitVec, to: Width) -> Result<BitVec, BvError> {
        if to.bits() < a.width().bits() {
            return Err(BvError::UnsupportedWidth { bits: to.bits() });
        }
        let s = a.msb();
        let mut bits = a.bits.clone();
        while (bits.len() as u32) < to.bits() {
            bits.push(s);
        }
        Ok(BitVec { bits })
    }

    /// Keep the low `to` bits. Named, because a silent truncation is a semantic change.
    pub fn truncate(&self, a: &BitVec, to: Width) -> Result<BitVec, BvError> {
        if to.bits() > a.width().bits() {
            return Err(BvError::UnsupportedWidth { bits: to.bits() });
        }
        Ok(BitVec { bits: a.bits[..to.bits() as usize].to_vec() })
    }

    // ── arithmetic ──────────────────────────────────────────────────────────────────────────────

    /// One full adder: `(sum, carry_out)`.
    fn full_adder(&mut self, a: Lit, b: Lit, cin: Lit) -> (Lit, Lit) {
        let axb = self.xor2(a, b);
        let sum = self.xor2(axb, cin);
        let ab = self.and2(a, b);
        let cx = self.and2(axb, cin);
        let cout = self.or2(ab, cx);
        (sum, cout)
    }

    /// The shared ripple: returns the sum, the carry out of the top bit, and the carry INTO the top
    /// bit. Signed overflow is the xor of those two carries, and needs both.
    fn ripple(&mut self, a: &BitVec, b: &BitVec, cin: Lit) -> Result<(BitVec, Lit, Lit), BvError> {
        let n = same_width(a, b)?;
        let mut bits = Vec::with_capacity(n);
        let mut carry = cin;
        // For a 1-bit vector the carry INTO the msb is the carry in, which is what this initialises
        // to and is correct rather than a degenerate case.
        let mut carry_into_msb = cin;
        for i in 0..n {
            if i == n - 1 {
                carry_into_msb = carry;
            }
            let (s, c) = self.full_adder(a.bit(i), b.bit(i), carry);
            bits.push(s);
            carry = c;
        }
        Ok((BitVec { bits }, carry, carry_into_msb))
    }

    /// `a + b`, wrapping, with carry and both overflow flags.
    pub fn add(&mut self, a: &BitVec, b: &BitVec) -> Result<Sum, BvError> {
        let cin = self.lit_false();
        let (value, cout, cmsb) = self.ripple(a, b, cin)?;
        let signed_overflow = self.xor2(cout, cmsb);
        Ok(Sum { value, carry_out: cout, unsigned_overflow: cout, signed_overflow })
    }

    /// `a - b`, wrapping, with borrow and both overflow flags.
    ///
    /// Encoded as `a + ¬b + 1`, so the adder's carry out is the complement of the borrow. That
    /// inversion is done HERE and reflected in `unsigned_overflow`, because a caller reading
    /// `carry_out` on a subtraction and calling it "underflow" would have the sense backwards —
    /// which is a wrong answer that looks like a right one.
    pub fn sub(&mut self, a: &BitVec, b: &BitVec) -> Result<Sum, BvError> {
        same_width(a, b)?;
        let nb = self.bitnot(b);
        let cin = self.lit_true();
        let (value, cout, cmsb) = self.ripple(a, &nb, cin)?;
        let signed_overflow = self.xor2(cout, cmsb);
        Ok(Sum {
            value,
            carry_out: cout,
            // No carry out of `a + ¬b + 1` means `a < b`: the subtraction borrowed.
            unsigned_overflow: cout.negate(),
            signed_overflow,
        })
    }

    /// `-a`, i.e. `0 - a`. Overflows signed exactly at the minimum value, which the flags report.
    pub fn neg(&mut self, a: &BitVec) -> Result<Sum, BvError> {
        let zero = self.constant(0, a.width())?;
        self.sub(&zero, a)
    }

    // ── shifts and multiplication, BY A CONSTANT ONLY ───────────────────────────────────────────
    //
    // Added 2026-08-18. The crate header said "no multiplication, no shifts" and gave the cost as
    // the reason: an N×N array multiplier and a barrel shifter are both expensive, and a model
    // checker too slow to run is a model checker nobody runs.
    //
    // A CONSTANT second operand removes that cost entirely. `x << 3` is a renaming of wires — zero
    // gates, zero variables, zero clauses. `x * 7` is two adders, because 7 has two set bits above
    // the low one. Neither is a barrel shifter and neither is an array multiplier, so neither
    // carries the cost the header refused to pay.
    //
    // The variable forms are still refused, and are counted apart from these in
    // `crate::path::Refusals` so the two are never priced as one thing. Measured over `prove`'s
    // 1,669 functions on 2026-08-18: 10 shifts and 2 multiplications by a literal, against 11 and 4
    // by a runtime value.

    /// `a << k` for a CONSTANT `k`. A wire permutation: **no variables, no clauses, no gates.**
    ///
    /// Refuses `k >= width` rather than choosing between the release semantics (undefined) and the
    /// debug semantics (panic) — see [`BvError::ShiftAmountAtOrBeyondWidth`].
    pub fn shl_const(&self, a: &BitVec, k: u32) -> Result<BitVec, BvError> {
        let n = a.bits.len() as u32;
        if k >= n {
            return Err(BvError::ShiftAmountAtOrBeyondWidth { amount: k, bits: n });
        }
        let f = self.lit_false();
        let k = k as usize;
        let mut bits = alloc::vec![f; k];
        bits.extend_from_slice(&a.bits[..a.bits.len() - k]);
        Ok(BitVec { bits })
    }

    /// `a >> k` LOGICAL (zero-filled), for a CONSTANT `k`. The `>>` of an UNSIGNED Rust integer.
    ///
    /// Which of this and [`BitBlaster::ashr_const`] a caller wants is decided by the SIGNEDNESS OF
    /// THE OPERAND, exactly as `slt` versus `ult` is. Picking the wrong one makes `-8i8 >> 1` come
    /// out as `124` instead of `-4`.
    pub fn lshr_const(&self, a: &BitVec, k: u32) -> Result<BitVec, BvError> {
        self.shr_const(a, k, self.lit_false())
    }

    /// `a >> k` ARITHMETIC (sign-filled), for a CONSTANT `k`. The `>>` of a SIGNED Rust integer.
    pub fn ashr_const(&self, a: &BitVec, k: u32) -> Result<BitVec, BvError> {
        self.shr_const(a, k, a.msb())
    }

    fn shr_const(&self, a: &BitVec, k: u32, fill: Lit) -> Result<BitVec, BvError> {
        let n = a.bits.len() as u32;
        if k >= n {
            return Err(BvError::ShiftAmountAtOrBeyondWidth { amount: k, bits: n });
        }
        let k = k as usize;
        let mut bits = a.bits[k..].to_vec();
        bits.resize(a.bits.len(), fill);
        Ok(BitVec { bits })
    }

    // ── shifts by a RUNTIME amount: the barrel shifter ──────────────────────────────────────────
    //
    // # The network, and why it is log-depth rather than a 2^n-way mux
    //
    // A shift by a runtime `b` is a mux over the `n` possible results — but written that way it is
    // an n-way selector costing n^2 gates and needing a one-hot decode of `b`. The standard
    // construction instead decomposes the amount into its own BITS: shifting by `b` is shifting by
    // 1 if `b0`, then by 2 if `b1`, then by 4 if `b2`, and so on. Each stage is a CONSTANT shift
    // (free — a wire permutation) followed by one `ite` per bit, so the whole network is
    // `ceil(log2(n))` stages of `n` muxes: 6 x 64 = 384 muxes at the widest width, against 4,096.
    //
    // Composition is exact because constant shifts compose exactly: `(x << i) << j == x << (i+j)`
    // at a fixed width, since a bit shifted off the end early is a bit that was going off the end
    // anyway. The same holds for `lshr` and — the case worth checking rather than assuming — for
    // `ashr`, whose fill bit is the sign bit and whose sign bit is preserved by each stage.
    //
    // # The OVERSHIFT case is handled OUTSIDE the network, on purpose
    //
    // `ceil(log2(n))` stages cover amounts `0..2^k`, which for a non-power-of-two width is MORE
    // than the legal range (a 5-bit shift by 7 walks through stages 1+2+4). And the amount operand
    // is `n` bits wide, so it can name amounts far beyond `2^k` as well. Rather than try to make
    // the network itself saturate — which would mean reasoning about partially-out-of-range
    // intermediate states, exactly the kind of cleverness that produces an unsound instrument — the
    // range test is ONE comparison against the width using this module's already-exhaustively-
    // proved `ult`, and the out-of-range answer is selected by ONE final mux. The network's output
    // in the out-of-range case is garbage and is discarded; nothing downstream ever sees it.
    //
    // See [`Shift`] for WHICH semantics `value` holds and why the choice is not this module's to
    // make in the runtime case.

    /// `a << b` for a RUNTIME `b`, under **SMT-LIB 2 total semantics** — read [`Shift`] first.
    ///
    /// Both operands must be the SAME width, which is what SMT-LIB's own `bvshl` signature
    /// requires; a width mismatch is refused rather than coerced, as everywhere else here.
    pub fn shl_var(&mut self, a: &BitVec, b: &BitVec) -> Result<Shift, BvError> {
        self.shift_var(a, b, ShiftKind::Left)
    }

    /// `a >> b` LOGICAL (zero-filled) for a RUNTIME `b`, under SMT-LIB 2 total semantics.
    pub fn lshr_var(&mut self, a: &BitVec, b: &BitVec) -> Result<Shift, BvError> {
        self.shift_var(a, b, ShiftKind::Logical)
    }

    /// `a >> b` ARITHMETIC (sign-filled) for a RUNTIME `b`, under SMT-LIB 2 total semantics.
    ///
    /// The overshift answer here is ALL SIGN BITS, not zero — `bvashr` of a negative value by a
    /// huge amount is `-1`. Filling with zero instead would be the single most plausible-looking
    /// way to get this circuit wrong, so it is swept exhaustively against `i8`'s own `>>`
    /// saturated by hand, in both directions.
    pub fn ashr_var(&mut self, a: &BitVec, b: &BitVec) -> Result<Shift, BvError> {
        self.shift_var(a, b, ShiftKind::Arith)
    }

    fn shift_var(&mut self, a: &BitVec, b: &BitVec, kind: ShiftKind) -> Result<Shift, BvError> {
        let n = same_width(a, b)?;
        let w = a.width();
        let nbits = w.bits();

        // `nbits` always fits `nbits` bits (1 <= 1, 2 <= 3, ... 64 <= 2^64-1), so this cannot fail
        // — but it is a `?` rather than an `expect` because a panic in an encoder is not a verdict.
        let limit = self.constant(u64::from(nbits), w)?;
        let in_range = self.ult(b, &limit)?;

        let mut acc = a.clone();
        for j in 0..shift_stages(nbits) {
            // `2^j < nbits` for every stage: `shift_stages` returns the SMALLEST k with
            // `2^k >= nbits`, so `2^(k-1) < nbits` and every j <= k-1 is below it. The `?` below
            // can therefore never be the out-of-range refusal.
            let amount = 1u32 << j;
            let shifted = match kind {
                ShiftKind::Left => self.shl_const(&acc, amount)?,
                ShiftKind::Logical => self.lshr_const(&acc, amount)?,
                ShiftKind::Arith => self.ashr_const(&acc, amount)?,
            };
            let next = self.ite(b.bit(j as usize), &shifted, &acc)?;
            acc = next;
        }

        let fill = match kind {
            ShiftKind::Arith => a.msb(),
            ShiftKind::Left | ShiftKind::Logical => self.lit_false(),
        };
        let saturated = BitVec { bits: alloc::vec![fill; n] };
        let value = self.ite(in_range, &acc, &saturated)?;
        Ok(Shift { value, overshift: in_range.negate() })
    }

    /// `a * b` for two RUNTIME operands, wrapping, with the UNSIGNED overflow flag.
    ///
    /// Shift-and-add, exactly as [`BitBlaster::mul_const`] is — the only difference being that each
    /// partial product is GATED on a bit of `b` instead of being included or omitted at encode
    /// time. That gate is what makes this quadratic where the constant form is linear in the
    /// literal's popcount: `n` partial products and `n-1` adders, about `6n^2` gates.
    ///
    /// **The cost is real and is the reason this was omitted for a long time**, so it is stated
    /// rather than buried: at 64 bits this is roughly 4,000 muxes and 63 ripple-carry adders,
    /// tens of thousands of clauses from ONE source-level `*`. A caller that can use
    /// [`BitBlaster::mul_const`] should.
    ///
    /// # The overflow flag is exact, and here is the argument
    ///
    /// Every term is non-negative and nothing is ever subtracted, so the true `2n`-bit product is
    /// at or above `2^n` **iff** either (a) some SELECTED partial product had a set bit pushed past
    /// the top — collected as `b_i AND a_j` for every `j` a shift by `i` would lose — or (b) some
    /// partial sum carried out of the width. Neither can be cancelled by a later term. That is the
    /// same argument [`BitBlaster::mul_const`] makes, and like it, it is checked against
    /// `u8::checked_mul` over all 65,536 pairs rather than trusted.
    ///
    /// The SIGNED overflow flag is NOT produced, for [`BitBlaster::mul_const`]'s reason exactly: it
    /// needs the full `2n`-bit product, which no width here can hold at `n = 64`.
    pub fn mul_var(&mut self, a: &BitVec, b: &BitVec) -> Result<Product, BvError> {
        let n = same_width(a, b)?;
        let w = a.width();
        let nbits = w.bits();
        let zero = self.constant(0, w)?;

        let mut lost: Vec<Lit> = Vec::new();
        let mut acc: Option<BitVec> = None;
        for i in 0..nbits {
            let sel = b.bit(i as usize);
            // The bits a shift by `i` pushes off the top are bits of the true product the width
            // cannot hold — but ONLY when this partial product is actually selected, which is the
            // one thing that differs from the constant form.
            for j in (nbits - i) as usize..n {
                let l = self.and2(sel, a.bit(j));
                lost.push(l);
            }
            let shifted = self.shl_const(a, i)?;
            let term = self.ite(sel, &shifted, &zero)?;
            acc = match acc {
                None => Some(term),
                Some(prev) => {
                    let s = self.add(&prev, &term)?;
                    lost.push(s.unsigned_overflow);
                    Some(s.value)
                }
            };
        }
        // `nbits >= 1` by `Width`'s own invariant, so the loop ran at least once.
        let value = acc.unwrap_or(zero);
        let mut any = self.lit_false();
        for l in lost {
            any = self.or2(any, l);
        }
        Ok(Product { value, unsigned_overflow: any })
    }

    /// `a * k` for a CONSTANT `k`, wrapping, with the UNSIGNED overflow flag.
    ///
    /// Shift-and-add over the set bits of `k`: `a * 7 == (a<<2) + (a<<1) + a`. Two adders, not an
    /// N×N array of them.
    ///
    /// # The value is signed-agnostic; the FLAG is not
    ///
    /// Two's-complement multiplication's low N bits are identical for signed and unsigned operands,
    /// so [`Product::value`] is `a.wrapping_mul(k)` under either reading and one circuit serves
    /// both. **The overflow flag is not**, and only the unsigned one is produced here.
    ///
    /// A signed overflow flag would need the full 2N-bit product, which this module cannot hold at
    /// N = 64 — the widths that matter most. Rather than derive it a second, different way (two
    /// encodings of overflow is how a prover comes to prove two contradictory things), a caller that
    /// needs the signed flag is REFUSED by name in [`crate::path`]. What is here is exact; what is
    /// not here is absent rather than approximated.
    pub fn mul_const(&mut self, a: &BitVec, k: u64) -> Result<Product, BvError> {
        let w = a.width();
        let n = a.bits.len() as u32;
        let f = self.lit_false();

        // `k` is taken at the operand's width, exactly as `constant` would take it: a multiplier
        // that does not fit is a different literal than the program contains.
        if k & !w.mask() != 0 {
            return Err(BvError::ConstantTooWide { value: k, bits: n });
        }
        if k == 0 {
            let zero = self.constant(0, w)?;
            return Ok(Product { value: zero, unsigned_overflow: f });
        }

        // Every bit that a partial-product shift pushes off the top is a bit of the true product
        // that the width cannot hold — that IS unsigned overflow, and it is collected here rather
        // than re-derived from the result, which could not distinguish it from a wrapped value.
        let mut lost: Vec<Lit> = Vec::new();
        let mut acc: Option<BitVec> = None;
        for i in 0..n {
            if k >> i & 1 == 0 {
                continue;
            }
            for b in &a.bits[(n - i) as usize..] {
                lost.push(*b);
            }
            let term = self.shl_const(a, i)?;
            acc = match acc {
                None => Some(term),
                Some(prev) => {
                    let s = self.add(&prev, &term)?;
                    // A carry out of any partial sum is likewise a bit the width cannot hold.
                    lost.push(s.unsigned_overflow);
                    Some(s.value)
                }
            };
        }
        // `k != 0` guarantees at least one set bit, so `acc` is always populated here.
        let value = acc.ok_or(BvError::ConstantTooWide { value: k, bits: n })?;
        let mut any = f;
        for l in lost {
            any = self.or2(any, l);
        }
        Ok(Product { value, unsigned_overflow: any })
    }

    // ── relations ───────────────────────────────────────────────────────────────────────────────

    /// `a == b`.
    pub fn eq(&mut self, a: &BitVec, b: &BitVec) -> Result<Lit, BvError> {
        let n = same_width(a, b)?;
        let mut same = Vec::with_capacity(n);
        for i in 0..n {
            // XNOR: the bits agree.
            let x = self.xor2(a.bit(i), b.bit(i));
            same.push(x.negate());
        }
        Ok(self.and_all(&same))
    }

    /// `a != b`.
    pub fn ne(&mut self, a: &BitVec, b: &BitVec) -> Result<Lit, BvError> {
        Ok(self.eq(a, b)?.negate())
    }

    /// `a < b`, **UNSIGNED**.
    ///
    /// A ripple comparator from the LSB up: at each bit, either this bit decides it, or the bits
    /// agree and the decision is whatever the lower bits said.
    pub fn ult(&mut self, a: &BitVec, b: &BitVec) -> Result<Lit, BvError> {
        let n = same_width(a, b)?;
        let mut lt = self.lit_false();
        for i in 0..n {
            let ai = a.bit(i);
            let bi = b.bit(i);
            let this_bit_decides = self.and2(ai.negate(), bi);
            let agree = self.xor2(ai, bi).negate();
            let carried = self.and2(agree, lt);
            lt = self.or2(this_bit_decides, carried);
        }
        Ok(lt)
    }

    /// `a <= b`, unsigned.
    pub fn ule(&mut self, a: &BitVec, b: &BitVec) -> Result<Lit, BvError> {
        Ok(self.ult(b, a)?.negate())
    }

    /// `a < b`, **SIGNED** (two's complement).
    ///
    /// NOT the same function as [`BitBlaster::ult`], and conflating them is the classic soundness
    /// bug in a bitvector layer: on 8 bits, `0xFF < 0x00` is FALSE unsigned (255 < 0) and TRUE
    /// signed (-1 < 0). Encoded by splitting on the sign bits — if they differ, the negative one is
    /// smaller; if they agree, the unsigned order is already correct.
    pub fn slt(&mut self, a: &BitVec, b: &BitVec) -> Result<Lit, BvError> {
        same_width(a, b)?;
        let sa = a.msb();
        let sb = b.msb();
        let signs_differ = self.xor2(sa, sb);
        let unsigned = self.ult(a, b)?;
        Ok(self.ite_lit(signs_differ, sa, unsigned))
    }

    /// `a <= b`, signed.
    pub fn sle(&mut self, a: &BitVec, b: &BitVec) -> Result<Lit, BvError> {
        Ok(self.slt(b, a)?.negate())
    }

    // ── selection ───────────────────────────────────────────────────────────────────────────────

    /// `c ? t : e`, bit by bit.
    ///
    /// The primitive a phi node lowers to: at a merge point, the value of a variable is a mux over
    /// the incoming edges, selected by which edge was taken.
    pub fn ite(&mut self, c: Lit, t: &BitVec, e: &BitVec) -> Result<BitVec, BvError> {
        let n = same_width(t, e)?;
        let mut bits = Vec::with_capacity(n);
        for i in 0..n {
            let l = self.ite_lit(c, t.bit(i), e.bit(i));
            bits.push(l);
        }
        Ok(BitVec { bits })
    }

    // ── solving and reading back ────────────────────────────────────────────────────────────────

    /// A solver loaded with every clause emitted so far.
    pub fn to_solver(&self) -> Solver {
        let mut s = Solver::new(self.num_vars());
        for c in &self.clauses {
            s.add_clause(c);
        }
        s
    }

    /// Solve everything emitted so far.
    pub fn solve(&self) -> Answer {
        self.to_solver().solve()
    }
}

/// The concrete unsigned value of a bitvector under a model.
pub fn value_of(bv: &BitVec, model: &Model) -> u64 {
    let mut v = 0u64;
    for (i, l) in bv.bits().iter().enumerate() {
        if model.get(l.var()) == l.wants() {
            v |= 1u64 << i;
        }
    }
    v
}

/// The concrete signed (two's-complement) value of a bitvector under a model.
pub fn signed_value_of(bv: &BitVec, model: &Model) -> i64 {
    let w = bv.width();
    let u = value_of(bv, model);
    if w.bits() == 64 {
        u as i64
    } else if (u >> (w.bits() - 1)) & 1 == 1 {
        (u | !w.mask()) as i64
    } else {
        u as i64
    }
}

/// The concrete value of a single literal under a model.
pub fn lit_value(l: Lit, model: &Model) -> bool {
    model.get(l.var()) == l.wants()
}

/// How many mux stages a barrel shifter at width `n` needs: the SMALLEST `k` with `2^k >= n`.
///
/// Two properties the shifter depends on, both of which the tests pin rather than assume:
///
/// * `2^j < n` for every stage `j < k`, so no stage can trip [`BitBlaster::shl_const`]'s
///   at-or-beyond-the-width refusal. (From minimality: `2^(k-1) < n`.)
/// * `k <= n`, so every stage has a bit of the amount operand to read.
///
/// `n = 1` gives `k = 0` — a 1-bit value has exactly one legal shift amount, zero, so there is
/// nothing to select and the whole answer comes from the range mux.
fn shift_stages(n: u32) -> u32 {
    let mut k = 0u32;
    while (1u64 << k) < u64::from(n) {
        k += 1;
    }
    k
}

fn same_width(a: &BitVec, b: &BitVec) -> Result<usize, BvError> {
    if a.bits.len() != b.bits.len() {
        return Err(BvError::WidthMismatch {
            left: a.bits.len() as u32,
            right: b.bits.len() as u32,
        });
    }
    Ok(a.bits.len())
}

// The encoding proofs live in their own file so this one stays under `regress` rule R2-file-size
// (ceiling 1,200). Declared here rather than in `lib.rs` because `super::super::*` in that file has
// to reach `bv`'s PRIVATE items — `Width`'s field and `same_width` — which a sibling module of `bv`
// could not name. Same reason `regress.rs` declares `regress_tests.rs` this way.
#[cfg(test)]
#[path = "bv_tests.rs"]
mod proofs;

// VALPARITY-15 (2026-10-16): unsigned division by the division theorem, in its own file (this one is at the R2 ceiling).
#[path = "bv_div.rs"]
mod div;

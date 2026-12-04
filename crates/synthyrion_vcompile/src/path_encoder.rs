// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — the value encoder for [`super`]: one CFG's locals, statements and switches turned
//! into [`crate::bv`] circuits.
//!
//! # Why this is a file of its own
//!
//! Split out of `path.rs` on 2026-08-20 under regress rule R2, which caps a source file at 1,200
//! lines. `path.rs` stood at 1,587 and had been over the cap at 1,444 since `ea75b6f3` — the rule
//! was already firing on it and NOT baselined, so this closes a standing regression rather than
//! merely making room. The rule's own reason is contention, not tidiness: a file too large to patch
//! gets rewritten wholesale by whoever touches it, and a whole-file write is last-writer-wins in the
//! working tree, before git has anything to conflict over.
//!
//! **Nothing here changed in the move.** The encoder is byte-for-byte what `path.rs` held, with
//! visibility widened from private-to-the-module to `pub(super)` so its one parent can still reach
//! it. It is not public: [`super::RvalueEnv`] and [`super::lower_with_data`] are the two doors, and
//! a third would be a second spelling of the same encoding.

use alloc::string::String;
use alloc::vec::Vec;

use synthyrion_vmir::{BinOp, BlockId, CastKind, Cfg, ConstValue, IntTy, Local, Operand, Rvalue, UnOp};
use synthyrion_vsat::{Lit, Var};

use crate::bv::{BitBlaster, BitVec, Width};
use crate::Target;

use super::{is_literal, literal_value, CallFacts, RvRefusal, Refusals, SwitchShape};

// ── the encoder ──────────────────────────────────────────────────────────────────────────────

/// Builds the value constraints for one CFG.
pub(super) struct Encoder<'a> {
    pub(super) cfg: &'a Cfg,
    /// The caller's stated target. [`Target::UNSTATED`] refuses `usize`/`isize`, which is the
    /// behaviour that existed before this field and is what a caller who states nothing gets.
    pub(super) target: Target,
    pub(super) bb: BitBlaster,
    /// Locals that earned a bitvector.
    pub(super) vals: Vec<(Local, BitVec)>,
    /// `CheckedBinaryOp` destinations: `(local, value, overflow)`. Read back through `.0` / `.1`.
    pub(super) pairs: Vec<(Local, BitVec, Lit)>,
    /// `CheckedBinaryOp` destinations that earned NO pair, and WHY. Written where the refusal
    /// happens so the statement tally below reports the gate that actually fired rather than one
    /// re-derived after the fact.
    pub(super) pair_refused: Vec<(Local, RvRefusal)>,
    /// Locals that earned NO bitvector, and WHY. `no-destination` was 9,286 of 15,716 refused
    /// statements — 59% under a name that describes the SYMPTOM. The cause is always one of the
    /// local refusals, and it is recorded here so the statement tally can name it.
    pub(super) local_refused: Vec<(Local, RvRefusal)>,
    pub(super) statements_encoded: usize,
    pub(super) switches_constrained: usize,
    pub(super) locals_refused: Refusals,
    pub(super) statements_refused: Refusals,
    /// Facts carried across calls (KERNEL-MATH-4).
    pub(super) facts: &'a CallFacts,
    /// Tuple-valued locals: `(local, field bitvectors)`, a field `None` when outside the fragment.
    pub(super) tuples: Vec<(Local, Vec<Option<BitVec>>)>,
    /// KERNEL-MATH-6: the length of each slice-reference local, ONE bitvector per local (every `PtrMetadata(copy _l)` reads the same value).
    pub(super) lens: Vec<(Local, BitVec)>,
}

impl<'a> Encoder<'a> {
    pub(super) fn new(cfg: &'a Cfg, first_var: Var, target: Target, facts: &'a CallFacts) -> Self {
        Self {
            cfg,
            target,
            bb: BitBlaster::starting_at(first_var),
            vals: Vec::new(),
            pairs: Vec::new(),
            pair_refused: Vec::new(),
            local_refused: Vec::new(),
            statements_encoded: 0,
            switches_constrained: 0,
            locals_refused: Refusals::default(),
            statements_refused: Refusals::default(),
            facts,
            tuples: Vec::new(),
            lens: Vec::new(),
        }
    }

    /// The width of a type under THIS encoder's stated target, or `None`.
    ///
    /// The single place a width is resolved, so the premise cannot apply to locals and quietly fail
    /// to apply to constants. With [`Target::UNSTATED`] this is [`synthyrion_vmir::IntTy::bits`] exactly.
    pub(super) fn width_of(&self, ty: IntTy) -> Option<Width> {
        Width::new(ty.bits_for_target(self.target.bits())?)
    }

    pub(super) fn value(&self, l: Local) -> Option<&BitVec> {
        self.vals.iter().find(|(k, _)| *k == l).map(|(_, v)| v)
    }

    /// Whether a local may stand for exactly one value across the whole function.
    ///
    /// Every clause below rests on this. Getting it wrong in the permissive direction pins two
    /// runtime values to one bitvector and refutes a real execution — a FALSE PROOF — so each
    /// condition is a refusal rather than a heuristic.
    pub(super) fn is_single_valued(&self, l: Local) -> bool {
        // A PARAMETER is written once before the body runs -- by the caller. Counting that write is
        // what makes a reassigned parameter two values (KERNEL-MATH-4, 2026-10-10): `let y = x; x = 0;
        // y + 1` used to pin `x` to 0 and with it `y`, and once asserts were discharged on their data
        // that became a FALSE proof that `y + 1` cannot overflow (`path_assert_tests` keeps it out).
        let entry = usize::from(self.cfg.params.contains(&l));
        let mut whole = entry;
        let mut any = entry;
        for b in &self.cfg.blocks {
            for s in &b.statements {
                if s.rv.is_marker() {
                    continue;
                }
                if s.place == Some(l) {
                    whole += 1;
                }
                if s.place_base == Some(l) {
                    any += 1;
                }
            }
            match &b.terminator {
                // A call writes its destination with a value nothing here can see -- ONE write, of an
                // unconstrained value, which is exactly what a fresh bitvector with no clause about it
                // is (KERNEL-MATH-4: `let n = c.leading_zeros(); if n < 32 { 31 - n }` -- the guard and
                // the check now read the SAME `n`). A second write of any kind refuses it below.
                synthyrion_vmir::Terminator::Call { dest: Some(d), .. } if *d == l => {
                    whole += 1;
                    any += 1;
                }
                _ => {}
            }
        }
        // A projected write (`(_3.0: u32) = …`, `(*_2) = …`) is a write this module cannot model,
        // so a local that has one is out even if it also has a whole-local assignment.
        if any != whole || whole > 1 {
            return false;
        }
        // ADDRESS TAKEN. `&mut _5` — or `&_5`, which can be reborrowed — means something may write
        // `_5` with no statement naming it. `bv` has no memory model; this is where that shows.
        for b in &self.cfg.blocks {
            for s in &b.statements {
                if let Rvalue::Ref { place, .. } = &s.rv {
                    if place.locals().contains(&l) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Give every eligible local a fresh unconstrained bitvector.
    ///
    /// Unconstrained is the SAFE state: a local with no clauses about it can hold anything, which
    /// is exactly the over-approximation [`crate::lower`] already was. Constraints are added below
    /// only where the program's own semantics supply them.
    pub(super) fn allocate_locals(&mut self) {
        let decls: Vec<Local> = self.cfg.decls.iter().map(|d| d.local).collect();
        for l in decls {
            let ty = self.cfg.local_ty(l);
            // THE THREE WIDTH REFUSALS, counted apart. They used to share one `width-unknown`
            // counter holding 3,175 of 4,883 refused locals, described as "one cause:
            // usize/isize". It was three, and only the first is closed by a caller stating a
            // target — so merging them overstated the lever and hid what the lever cannot reach.
            let not_an_integer = ty == IntTy::Unknown || ty.is_signed().is_none();
            let unstated_pointer = ty.is_pointer_sized() && self.target.bits().is_none();
            let w = if not_an_integer || unstated_pointer { None } else { self.width_of(ty) };
            let Some(w) = w else {
                let why = if not_an_integer {
                    RvRefusal::NotAnInteger
                } else if unstated_pointer {
                    // THE HONEST REFUSAL, and never a default: a guessed 64 is a proof about a
                    // machine that may not be the one this code runs on.
                    RvRefusal::PointerWidthUnstated
                } else {
                    RvRefusal::WiderThan64
                };
                why.tally(&mut self.locals_refused);
                self.local_refused.push((l, why));
                continue;
            };
            if self.is_address_taken(l) {
                self.locals_refused.address_taken += 1;
                self.local_refused.push((l, RvRefusal::AddressTaken));
                continue;
            }
            if !self.is_single_valued(l) {
                self.locals_refused.multi_assigned += 1;
                self.local_refused.push((l, RvRefusal::NotSingleValued));
                continue;
            }
            if self.vals.iter().any(|(k, _)| *k == l) {
                continue;
            }
            let v = self.bb.fresh(w);
            self.vals.push((l, v));
        }
    }

    /// Whether `&_l` or `&mut _l` appears anywhere in the function.
    ///
    /// Split out of [`Encoder::is_single_valued`] so the two causes can be counted apart: they are
    /// entirely different pieces of future work — one wants SSA, the other wants a memory model.
    pub(super) fn is_address_taken(&self, l: Local) -> bool {
        self.cfg.blocks.iter().flat_map(|b| &b.statements).any(|s| match &s.rv {
            Rvalue::Ref { place, .. } => place.locals().contains(&l),
            _ => false,
        })
    }

    /// The declared type of an operand, or `IntTy::Unknown`.
    pub(super) fn operand_ty(&self, o: &Operand) -> IntTy {
        match o {
            Operand::Copy(l) | Operand::Move(l) => self.cfg.local_ty(*l),
            Operand::Const(ConstValue::Int { ty, .. }) => *ty,
            Operand::Const(ConstValue::Bool(_)) => IntTy::Bool,
            _ => IntTy::Unknown,
        }
    }

    /// An operand as a bitvector, or `None` when it is outside the fragment.
    ///
    /// `None` is never an error: it means no constraint is emitted, and no constraint is sound.
    pub(super) fn operand(&mut self, o: &Operand) -> Option<BitVec> {
        match o {
            Operand::Copy(l) | Operand::Move(l) => self.value(*l).cloned(),
            Operand::Const(ConstValue::Bool(b)) => {
                self.bb.constant(u64::from(*b), Width::new(1)?).ok()
            }
            Operand::Const(ConstValue::Int { value, ty }) => {
                // Through `width_of`, so a `const 8_usize` is admitted or refused on exactly the
                // same premise as a `usize` local. A constant resolving its width by a rule the
                // locals did not use would pin a value the locals are free to contradict.
                let w = self.width_of(*ty)?;
                self.const_of(*value, w)
            }
            // A projection of a checked-arithmetic result: `(_6.0: u32)` is the wrapping value and
            // `(_6.1: bool)` is the overflow flag. Any other projection reads memory, which this
            // module cannot model, and is refused rather than approximated by its base local.
            Operand::Projection { place, .. } => {
                // A field of a struct with a PROVEN invariant: a fresh value, bounded (KERNEL-MATH-4).
                if let Some(v) = self.field_read(&place.text) {
                    return Some(v);
                }
                let base = place.base?;
                let field = place.field?;
                let Some((_, v, of)) = self.pairs.iter().find(|(l, _, _)| *l == base) else {
                    // A tuple-valued local (a summarised call's result, or an aggregate of locals).
                    return self.tuples.iter().find(|(l, _)| *l == base)?.1.get(field as usize)?.clone();
                };
                match field {
                    0 => Some(v.clone()),
                    1 => {
                        let of = *of;
                        BitVec::from_bits(&[of]).ok()
                    }
                    _ => None,
                }
            }
            Operand::Unmodelled(_) | Operand::Const(ConstValue::Opaque(_)) => None,
        }
    }

    // ── KERNEL-MATH-4 (C10): facts carried across a call ─────────────────────────────────────────

    /// `v <= k` as a unit clause. A bound at or above the width's maximum says nothing and emits nothing.
    fn bound_above(&mut self, v: &BitVec, k: u128) {
        if k >= u128::from(v.width().mask()) {
            return;
        }
        let Ok(c) = self.bb.constant(k as u64, v.width()) else { return };
        if let Ok(le) = self.bb.ule(v, &c) {
            self.bb.assert_true(le);
        }
    }

    /// Apply the caller-supplied [`CallFacts`]: (1) a PRECONDITION on this function's own parameters,
    /// assumed (the caller of this module has proven it at every call site); (2) a POSTCONDITION on the
    /// destination of each call to a summarised callee, which the caller of this module proved from the
    /// callee's own body. An integer result is bounded in its bitvector; a TUPLE result gets one fresh
    /// bitvector per field, bounded, readable through `(_d.i)`. A destination written more than once, or
    /// whose address is taken, gets nothing: the fact would describe only one of its values.
    pub(super) fn apply_facts(&mut self) {
        let facts = self.facts;
        for &(l, k) in &facts.param_max {
            if let Some(v) = self.value(l).cloned() {
                self.bound_above(&v, k);
            }
        }
        let calls: Vec<(String, Local)> = self
            .cfg
            .blocks
            .iter()
            .filter_map(|b| match &b.terminator {
                synthyrion_vmir::Terminator::Call { func, dest: Some(d), .. } => Some((func.clone(), *d)),
                _ => None,
            })
            .collect();
        for (func, d) in calls {
            let Some(f) = facts.results.iter().find(|r| r.callee == func) else { continue };
            if !self.is_single_valued(d) || self.is_address_taken(d) {
                continue;
            }
            if !f.tuple {
                if let (Some(v), Some(Some(k))) = (self.value(d).cloned(), f.fields.first()) {
                    self.bound_above(&v, *k);
                }
                continue;
            }
            let ty = self.cfg.decls.iter().find(|x| x.local == d).and_then(|x| x.ty.clone()).unwrap_or_default();
            let tys = tuple_field_types(&ty);
            if tys.len() != f.fields.len() {
                continue;
            }
            let mut fields: Vec<Option<BitVec>> = Vec::new();
            for (t, bound) in tys.iter().zip(f.fields.iter()) {
                let it = IntTy::parse(t);
                let w = if it == IntTy::Unknown || it.is_signed().is_none() { None } else { self.width_of(it) };
                match w {
                    Some(w) => {
                        let v = self.bb.fresh(w);
                        if let Some(k) = bound {
                            self.bound_above(&v, *k);
                        }
                        fields.push(Some(v));
                    }
                    None => fields.push(None),
                }
            }
            self.tuples.push((d, fields));
        }
    }

    /// `_l = (move _a, move _b, ..)`: a tuple of single-valued integer locals. Each field IS that local's
    /// bitvector (a single-valued local holds one value for the whole run, so the alias is exact).
    pub(super) fn encode_tuples(&mut self) {
        let mut found: Vec<(Local, Vec<Local>)> = Vec::new();
        for b in &self.cfg.blocks {
            for s in &b.statements {
                if let (Some(l), Rvalue::Unmodelled(text)) = (s.place, &s.rv) {
                    if let Some(ls) = tuple_of_locals(text) {
                        found.push((l, ls));
                    }
                }
            }
        }
        for (l, ls) in found {
            if self.tuples.iter().any(|(k, _)| *k == l)
                || !self.is_single_valued(l)
                || self.is_address_taken(l)
            {
                continue;
            }
            let fields = ls.iter().map(|x| self.value(*x).cloned()).collect();
            self.tuples.push((l, fields));
        }
    }

    /// A read `((*_N).K: T)` / `(_N.K: T)` of field `K` of a local whose type has a [`FieldFact`]: a FRESH
    /// bitvector on every read (a field may be rewritten between two reads, so two reads are two values),
    /// bounded by the proven invariant. `None` when no fact applies -- the old, unmodelled answer.
    pub(super) fn field_read(&mut self, text: &str) -> Option<BitVec> {
        if self.facts.field_max.is_empty() {
            return None;
        }
        let inner = text.trim().strip_prefix('(')?.strip_suffix(')')?;
        let (place, ty) = inner.rsplit_once(": ")?;
        let (deref, rest) = match place.strip_prefix("(*_") {
            Some(r) => (true, r),
            None => (false, place.strip_prefix('_')?),
        };
        let (lnum, fnum) = if deref {
            let (l, f) = rest.split_once(").")?;
            (l, f)
        } else {
            rest.split_once('.')?
        };
        let local: Local = lnum.parse().ok()?;
        let field: u32 = fnum.parse().ok()?;
        let lty = self.cfg.decls.iter().find(|d| d.local == local)?.ty.clone()?;
        let lty: String = lty.trim().trim_start_matches("&mut ").trim_start_matches('&').trim().into();
        let max = self.facts.field_max.iter().find(|f| f.ty == lty && f.field == field)?.max;
        let it = IntTy::parse(ty.trim());
        if it.is_signed() != Some(false) || it == IntTy::Bool {
            return None;
        }
        let w = self.width_of(it)?;
        let v = self.bb.fresh(w);
        self.bound_above(&v, max);
        Some(v)
    }

    /// **THE LENGTH OF A SLICE REFERENCE** (KERNEL-MATH-6). `PtrMetadata(copy _l)` for a local `_l: &[T]` / `&mut [T]` that is written at most
    /// once as a whole (its parameter write, or one assignment) and never has its own address taken: ONE bitvector per local, so the
    /// guard `i < s.len()` and the bounds check `s[i]` read the same value. Writes THROUGH the reference (`(*_l)[i] = ..`) do not change
    /// the length and are not counted. Counted premise: a valid slice is at most `isize::MAX` bytes long, so the length is bounded by it.
    pub(super) fn slice_len(&mut self, o: &Operand) -> Option<BitVec> {
        let l = o.local()?;
        let ty = self.cfg.decls.iter().find(|d| d.local == l)?.ty.clone()?;
        let ty = ty.trim();
        if !(ty.starts_with("&[") || ty.starts_with("&mut [")) {
            return None;
        }
        // whole writes: the entry write of a parameter plus every whole assignment / call destination
        let mut whole = usize::from(self.cfg.params.contains(&l));
        for b in &self.cfg.blocks {
            for st in &b.statements {
                if st.rv.is_marker() {
                    continue;
                }
                if st.place == Some(l) {
                    whole += 1;
                }
                if let Rvalue::Ref { place, .. } = &st.rv {
                    if place.text.trim() == alloc::format!("_{l}") {
                        return None; // the reference VARIABLE's own address is taken
                    }
                }
            }
            if let synthyrion_vmir::Terminator::Call { dest: Some(d), .. } = &b.terminator {
                if *d == l {
                    whole += 1;
                }
            }
        }
        if whole > 1 {
            return None;
        }
        if let Some((_, v)) = self.lens.iter().find(|(k, _)| *k == l) {
            return Some(v.clone());
        }
        let w = self.width_of(IntTy::Usize)?;
        // VALPARITY-15 (2026-10-16): an array's length is a COMPILE-TIME fact. When the slice reference's one whole
        // write is the unsizing coercion of a reference to `[T; N]` (`_5 = move _6 as &[u8] (PointerCoercion(Unsize,
        // ..))` with `_6: &[u8; 4]`), its metadata is exactly `N` -- read from the declared type, never guessed. Any
        // other shape keeps the bounded free length below (sound, less precise).
        if let Some(n) = self.unsized_array_len(l) {
            if let Some(v) = self.const_of(i128::from(n), w) {
                self.lens.push((l, v.clone()));
                return Some(v);
            }
        }
        let v = self.bb.fresh(w);
        self.bound_above(&v, i64::MAX as u128);
        self.lens.push((l, v.clone()));
        Some(v)
    }

    /// `N` when local `l` is written (exactly once, checked by the caller) by a pointer coercion of a local whose declared
    /// type is `&[T; N]` or `&mut [T; N]`. `None` for every other shape.
    fn unsized_array_len(&self, l: Local) -> Option<u64> {
        let src = self.cfg.blocks.iter().flat_map(|b| b.statements.iter()).find_map(|st| match (&st.place, &st.rv) {
            (Some(p), Rvalue::Cast { kind: synthyrion_vmir::CastKind::PointerCoercion, operand, .. }) if *p == l => operand.local(),
            _ => None,
        })?;
        let ty = self.cfg.decls.iter().find(|d| d.local == src)?.ty.clone()?;
        array_ref_len(&ty)
    }

    /// **EXACT PHI** (KERNEL-MATH-6): a statement `_d = phi bbP=_a bbQ=_b ..` (carried as an unmodelled rvalue with that text, written by
    /// `synthyrion_kmath::ssa`) says `_d` is the version that comes in over the edge actually taken. For each pair the clause is
    /// `e(P -> block) -> (_d == _a)`; a pair whose predecessor edge or version has no bitvector adds nothing (the destination stays free:
    /// sound, merely less precise).
    pub(super) fn encode_phis(&mut self, edge_var: &dyn Fn(BlockId, BlockId) -> Option<Var>) {
        let mut work: Vec<(BlockId, Local, String)> = Vec::new();
        for b in &self.cfg.blocks {
            for s in &b.statements {
                if let (Some(d), Rvalue::Unmodelled(text)) = (s.place, &s.rv) {
                    if text.starts_with("phi ") {
                        work.push((b.id, d, text.clone()));
                    }
                }
            }
        }
        for (b, d, text) in work {
            let Some(dv) = self.value(d).cloned() else { continue };
            for tok in text["phi ".len()..].split_whitespace() {
                let Some((p, l)) = tok.split_once("=_") else { continue };
                let (Some(p), Ok(l)) = (p.strip_prefix("bb").and_then(|x| x.parse::<BlockId>().ok()), l.parse::<Local>()) else { continue };
                let (Some(src), Some(e)) = (self.value(l).cloned(), edge_var(p, b)) else { continue };
                if src.width() != dv.width() {
                    continue;
                }
                let Ok(same) = self.bb.eq(&dv, &src) else { continue };
                self.bb.clause(&[Lit::negative(e), same]);
            }
        }
    }

    /// Field `i` of local `l`'s tuple value, or the scalar itself when `i` is `None`.
    pub(super) fn probe_value(&self, l: Local, i: Option<usize>) -> Option<BitVec> {
        match i {
            None => self.value(l).cloned(),
            Some(i) => self.tuples.iter().find(|(k, _)| *k == l)?.1.get(i)?.clone(),
        }
    }
    /// A MIR integer literal as a bitvector at a given width.
    ///
    /// Signed and unsigned go to DIFFERENT constructors on purpose: `-1i8` and `255u8` are the same
    /// bits but not the same range check, and accepting one for the other would silently widen what
    /// the program is allowed to contain.
    pub(super) fn const_of(&self, value: i128, w: Width) -> Option<BitVec> {
        if value >= 0 {
            let v = u64::try_from(value).ok()?;
            self.bb.constant(v, w).ok()
        } else {
            let v = i64::try_from(value).ok()?;
            self.bb.constant_signed(v, w).ok()
        }
    }

    /// Encode every `AddWithOverflow`-shaped statement first, so `(_6.0)` and `(_6.1)` reads
    /// resolve when the ordinary statements are encoded below.
    pub(super) fn encode_pairs(&mut self) {
        let mut found: Vec<(Local, BinOp, Operand, Operand)> = Vec::new();
        for b in &self.cfg.blocks {
            for s in &b.statements {
                if let (Some(l), Rvalue::CheckedBinaryOp(op, a, c)) = (s.place, &s.rv) {
                    found.push((l, *op, a.clone(), c.clone()));
                }
            }
        }
        for (l, op, a, c) in found {
            // Multiplication is commutative, and so is its unsigned overflow flag: `4 * port` is the circuit
            // `port * 4`. rustc writes the literal first for `4 * x`, which used to read as a runtime product
            // (KERNEL-MATH-4: `synthyrion_usb::ohci::rh_port_status`).
            let (a, c) = if op == BinOp::Mul && is_literal(&a) && !is_literal(&c) { (c, a) } else { (a, c) };
            if !self.is_single_valued(l) || self.pairs.iter().any(|(k, _, _)| *k == l) {
                self.pair_refused.push((l, RvRefusal::NotSingleValued));
                continue;
            }
            // Operands and signedness BEFORE the operator, for the same reason as `encode_rvalue`:
            // a `MulWithOverflow` on operands that are outside the fragment is not a statement a
            // multiplier would buy back, and counting it against the multiplier oversizes the lever.
            let signed = self.operand_ty(&a).is_signed();
            let (Some(x), Some(y)) = (self.operand(&a), self.operand(&c)) else {
                self.pair_refused.push((l, RvRefusal::Operand));
                continue;
            };
            let Some(signed) = signed else {
                self.pair_refused.push((l, RvRefusal::Operand));
                continue;
            };
            // `MulWithOverflow` by a literal, on an UNSIGNED operand. The value and the unsigned
            // overflow flag are both exact — `mul_const` is checked against `u8::checked_mul` over
            // all 65,536 pairs — and the flag is the half a panic-freedom proof is about.
            //
            // The SIGNED case is refused by name. Its wrapping value is encodable, but its overflow
            // flag needs the full 2N-bit product; deriving it some other way would put a second
            // encoding of overflow next to the adder's, and two encodings of overflow is how a
            // prover comes to prove two contradictory things.
            if op == BinOp::Mul {
                let why = match (literal_value(&c), signed) {
                    // VALPARITY-15 (2026-10-16): an UNSIGNED runtime product. `mul_var`'s value and its unsigned
                    // overflow flag are both exact (checked against `u8::checked_mul` over all 65,536 pairs in
                    // `bv_tests.rs`). The signed flag needs the full 2N-bit product and stays refused, as for a literal.
                    (None, false) => match self.bb.mul_var(&x, &y) {
                        Ok(p) => {
                            self.pairs.push((l, p.value, p.unsigned_overflow));
                            continue;
                        }
                        Err(_) => RvRefusal::WidthMismatch,
                    },
                    (None, true) => RvRefusal::MulVariable,
                    (Some(_), true) => RvRefusal::MulCheckedSigned,
                    (Some(k), false) => match self.mul_by_literal(&x, k) {
                        Ok(p) => {
                            self.pairs.push((l, p.value, p.unsigned_overflow));
                            continue;
                        }
                        Err(e) => e,
                    },
                };
                self.pair_refused.push((l, why));
                continue;
            }
            let sum = match op {
                BinOp::Add => self.bb.add(&x, &y),
                BinOp::Sub => self.bb.sub(&x, &y),
                // A checked operator `bv` has no circuit for. Refused, not approximated, and
                // recorded under the operator's OWN name.
                _ => {
                    self.pair_refused.push((l, RvRefusal::for_op(op, is_literal(&c))));
                    continue;
                }
            };
            let Ok(sum) = sum else {
                self.pair_refused.push((l, RvRefusal::WidthMismatch));
                continue;
            };
            // The flag rustc's `assert` reads is the one for the OPERAND's signedness. Picking the
            // wrong one reports overflow for `250u8 + 10` and not for `120i8 + 10`, or the reverse.
            let of = if signed { sum.signed_overflow } else { sum.unsigned_overflow };
            self.pairs.push((l, sum.value, of));
        }
    }

    /// `r_b -> (dest == encode(rvalue))`, for every assignment inside the fragment.
    ///
    /// Gated on the DEFINING BLOCK being reached, which is exactly the program's own semantics: if
    /// the block runs, the assignment happened. Ungated would also be sound for a single-assignment
    /// local, but gating is strictly weaker and there is no reason to take the stronger form.
    pub(super) fn encode_statements(&mut self, idx: &dyn Fn(BlockId) -> Option<Var>) {
        let work: Vec<(BlockId, Option<Local>, Rvalue)> = self
            .cfg
            .blocks
            .iter()
            .flat_map(|b| {
                b.statements
                    .iter()
                    .filter(|s| !s.rv.is_marker())
                    .map(move |s| (b.id, s.place, s.rv.clone()))
            })
            .collect();

        for (bid, place, rv) in work {
            // A checked binop's clauses were emitted by `encode_pairs`; count it as encoded here so
            // the denominator counts each assignment exactly once.
            if matches!(rv, Rvalue::CheckedBinaryOp(..)) {
                match place {
                    Some(l) if self.pairs.iter().any(|(k, _, _)| *k == l) => {
                        self.statements_encoded += 1;
                    }
                    // A checked operator `bv` has no circuit for, an operand outside the fragment,
                    // or a destination that is not single-valued — with the reason carried from
                    // `encode_pairs`, which is the only place that knows which gate fired. Tallied
                    // rather than silently skipped: an untallied `continue` is exactly the gap that
                    // stops the populations adding up, and a total that does not reconcile cannot
                    // be trusted in either half.
                    Some(l) => {
                        let why = self
                            .pair_refused
                            .iter()
                            .find(|(k, _)| *k == l)
                            .map_or(RvRefusal::Operand, |(_, w)| *w);
                        why.tally(&mut self.statements_refused);
                    }
                    None => self.statements_refused.projected_write += 1,
                }
                continue;
            }
            let Some(l) = place else {
                // A projected assignment: `(_3.0: u32) = …`, `(*_2) = …`. Needs a memory model.
                self.statements_refused.projected_write += 1;
                continue;
            };
            let Some(dest) = self.value(l).cloned() else {
                // NOT `no-destination`. That name held 9,286 statements and described the symptom;
                // the CAUSE is whichever local refusal fired in `allocate_locals`, carried here so
                // the ranked list names a piece of work rather than a shrug.
                let why = self
                    .local_refused
                    .iter()
                    .find(|(k, _)| *k == l)
                    .map_or(RvRefusal::NotAnInteger, |(_, w)| *w);
                why.tally(&mut self.statements_refused);
                continue;
            };
            let Some(bvv) = idx(bid) else {
                // The only remaining reading of the old name: the defining BLOCK is outside the
                // control-flow encoding, so there is no literal to gate the assignment on.
                self.statements_refused.no_destination += 1;
                continue;
            };
            let v = match self.encode_rvalue(&rv) {
                Ok(v) => v,
                Err(why) => {
                    why.tally(&mut self.statements_refused);
                    continue;
                }
            };
            if v.width() != dest.width() {
                // `bv` REFUSES a width mismatch and so does this. Coercing would encode a different
                // program than the one being verified, and nothing downstream could tell.
                self.statements_refused.width_mismatch += 1;
                continue;
            }
            let Ok(same) = self.bb.eq(&dest, &v) else {
                self.statements_refused.width_mismatch += 1;
                continue;
            };
            self.bb.clause(&[Lit::negative(bvv), same]);
            self.statements_encoded += 1;
        }
    }

    /// `x * k` for a literal `k`, at `x`'s width.
    ///
    /// A negative literal becomes its two's-complement bits, which is the same multiplier the
    /// machine uses: the low N bits of the product do not depend on how the operands are read.
    pub(super) fn mul_by_literal(&mut self, x: &BitVec, k: i128) -> Result<crate::bv::Product, RvRefusal> {
        let w = x.width();
        let bits = if k >= 0 {
            u64::try_from(k).ok().filter(|v| v & !w.mask() == 0)
        } else {
            i64::try_from(k).ok().map(|v| v as u64 & w.mask())
        };
        // A literal that does not fit the operand's own width is not a multiplier this program
        // contains; refused rather than truncated into a different one.
        let bits = bits.ok_or(RvRefusal::Operand)?;
        self.bb.mul_const(x, bits).map_err(|_| RvRefusal::WidthMismatch)
    }

    /// `x << k` or `x >> k` for a literal `k`.
    ///
    /// **Two decisions, both made from a declared fact rather than a default.** Which right shift
    /// is a property of the OPERAND's signedness, exactly as `slt` versus `ult` is. And an amount at
    /// or beyond the width is REFUSED — Rust leaves it undefined in release and panics on it in
    /// debug, so there is no single program to encode, and a literal amount makes that decidable
    /// here rather than something to model.
    pub(super) fn shift_by_literal(
        &mut self,
        x: &BitVec,
        op: BinOp,
        k: i128,
        signed: bool,
    ) -> Result<BitVec, RvRefusal> {
        let k = u32::try_from(k).map_err(|_| RvRefusal::ShiftOutOfRange)?;
        let r = match op {
            BinOp::Shl => self.bb.shl_const(x, k),
            _ if signed => self.bb.ashr_const(x, k),
            _ => self.bb.lshr_const(x, k),
        };
        r.map_err(|_| RvRefusal::ShiftOutOfRange)
    }

    /// One rvalue as a bitvector, or the REASON it is outside what [`crate::bv`] can encode.
    ///
    /// The error is not decoration: it is the only place that knows which gate fired, and every
    /// refusal bucket downstream is built from it.
    pub(super) fn encode_rvalue(&mut self, rv: &Rvalue) -> Result<BitVec, RvRefusal> {
        match rv {
            Rvalue::Use(o) => self.operand(o).ok_or(RvRefusal::Operand),
            Rvalue::UnaryOp(UnOp::PtrMetadata, o) => self.slice_len(o).ok_or(RvRefusal::NotArithmetic),
            Rvalue::UnaryOp(op, o) => {
                let a = self.operand(o).ok_or(RvRefusal::Operand)?;
                match op {
                    // For `bool` this is the logical not and for an integer the bitwise one; at the
                    // bit level they are the same circuit, which is why one arm serves both.
                    UnOp::Not => Ok(self.bb.bitnot(&a)),
                    UnOp::Neg => {
                        self.bb.neg(&a).map(|s| s.value).map_err(|_| RvRefusal::WidthMismatch)
                    }
                    // The length of a slice. Not arithmetic, and inventing a value for it would
                    // make every bounds check answerable from thin air.
                    UnOp::PtrMetadata => Err(RvRefusal::NotArithmetic),
                }
            }
            Rvalue::BinaryOp(op, a, b) => {
                // `lit * x` is `x * lit` (commutative, KERNEL-MATH-4).
                let (a, b) = if *op == BinOp::Mul && is_literal(a) && !is_literal(b) { (b, a) } else { (a, b) };
                // Operands FIRST, operator second, and the order is load-bearing: a `Mul` whose
                // operands are already outside the fragment is NOT a statement a multiplier would
                // buy, so it must not be counted against the multiplier.
                let signed = self.operand_ty(a).is_signed().ok_or(RvRefusal::Operand)?;
                let x = self.operand(a).ok_or(RvRefusal::Operand)?;
                // A LITERAL second operand, taken before the general operand path. `Mul`, `Shl` and
                // `Shr` by a literal are cheap circuits — a shift is a renaming of wires and a
                // multiply is a shift-and-add of the literal's set bits — where the same operators
                // on a runtime value are a barrel shifter and an N×N array, which stay refused.
                if let Some(k) = literal_value(b) {
                    match op {
                        BinOp::Mul => return self.mul_by_literal(&x, k).map(|p| p.value),
                        BinOp::Shl | BinOp::Shr => {
                            return self.shift_by_literal(&x, *op, k, signed)
                        }
                        // KERNEL-MATH-4 (C10): UNSIGNED division and remainder by a literal POWER OF
                        // TWO below the width are exactly a logical right shift and a mask -- the
                        // same wires, no divider. `x / 2^n == x >> n` and `x % 2^n == x & (2^n - 1)`
                        // hold for every unsigned `x`; the literal is nonzero, so no zero divisor
                        // exists to encode. Signed operands (which round toward zero) and every
                        // other divisor stay refused, under their own operator's name, below.
                        BinOp::Div | BinOp::Rem if !signed && k > 0 && (k & (k - 1)) == 0 => {
                            let n = k.trailing_zeros();
                            if n < x.width().bits() {
                                if *op == BinOp::Div {
                                    return self.shift_by_literal(&x, BinOp::Shr, i128::from(n), false);
                                }
                                let mask = self.const_of(k - 1, x.width()).ok_or(RvRefusal::WidthMismatch)?;
                                return self.bb.bitand(&x, &mask).map_err(|_| RvRefusal::WidthMismatch);
                            }
                        }
                        // VALPARITY-15 (2026-10-16): UNSIGNED division and remainder by ANY other nonzero literal,
                        // by the division theorem (`bv_div.rs`: forced quotient and remainder, proven exhaustively at
                        // 8 bits). A literal divisor is nonzero, so no divide-by-zero path exists to model.
                        BinOp::Div | BinOp::Rem if !signed && k > 0 => {
                            if let Ok(kv) = u64::try_from(k) {
                                if kv & !x.width().mask() == 0 {
                                    let (q, r) = self.bb.udivrem_const(&x, kv).map_err(|_| RvRefusal::WidthMismatch)?;
                                    return Ok(if *op == BinOp::Div { q } else { r });
                                }
                            }
                        }
                        _ => {}
                    }
                }
                let y = self.operand(b).ok_or(RvRefusal::Operand)?;
                let w = RvRefusal::WidthMismatch;
                // VALPARITY-15 (2026-10-16): a RUNTIME multiply (wrapping value; the same low N bits signed or unsigned,
                // so one circuit serves both) and UNSIGNED runtime division/remainder. The divisor's zero case is left
                // FREE by `udivrem` (rustc's own `assert(!Eq(b, 0))` is the panic site that must stay reachable).
                match op {
                    BinOp::Mul => return self.bb.mul_var(&x, &y).map(|p| p.value).map_err(|_| w),
                    BinOp::Div | BinOp::Rem if !signed => {
                        let (q, r) = self.bb.udivrem(&x, &y).map_err(|_| w)?;
                        return Ok(if *op == BinOp::Div { q } else { r });
                    }
                    _ => {}
                }
                let lit = match op {
                    BinOp::Add => return self.bb.add(&x, &y).map(|s| s.value).map_err(|_| w),
                    BinOp::Sub => return self.bb.sub(&x, &y).map(|s| s.value).map_err(|_| w),
                    BinOp::BitAnd => return self.bb.bitand(&x, &y).map_err(|_| w),
                    BinOp::BitOr => return self.bb.bitor(&x, &y).map_err(|_| w),
                    BinOp::BitXor => return self.bb.bitxor(&x, &y).map_err(|_| w),
                    BinOp::Eq => self.bb.eq(&x, &y).map_err(|_| w)?,
                    BinOp::Ne => self.bb.ne(&x, &y).map_err(|_| w)?,
                    // Signed and unsigned comparison are DIFFERENT circuits — `0xFF < 0x00` is
                    // false unsigned and true signed — so the signedness comes from the declared
                    // type and a local that does not state one is refused above.
                    BinOp::Lt => {
                        if signed {
                            self.bb.slt(&x, &y).map_err(|_| w)?
                        } else {
                            self.bb.ult(&x, &y).map_err(|_| w)?
                        }
                    }
                    BinOp::Le => {
                        if signed {
                            self.bb.sle(&x, &y).map_err(|_| w)?
                        } else {
                            self.bb.ule(&x, &y).map_err(|_| w)?
                        }
                    }
                    BinOp::Gt => {
                        if signed {
                            self.bb.slt(&y, &x).map_err(|_| w)?
                        } else {
                            self.bb.ult(&y, &x).map_err(|_| w)?
                        }
                    }
                    BinOp::Ge => {
                        if signed {
                            self.bb.sle(&y, &x).map_err(|_| w)?
                        } else {
                            self.bb.ule(&y, &x).map_err(|_| w)?
                        }
                    }
                    // Division, remainder and pointer offset. `bv` omits them deliberately —
                    // division needs divide-by-zero as a first-class verdict and `Offset` is not
                    // integer arithmetic at all — so they are refused here rather than approximated
                    // into something that would prove the wrong theorem. Each is counted under its
                    // OWN name so the size of each remaining lever is read rather than guessed.
                    BinOp::Mul
                    | BinOp::Div
                    | BinOp::Rem
                    | BinOp::Shl
                    | BinOp::Shr
                    | BinOp::Offset => return Err(RvRefusal::for_op(*op, is_literal(b))),
                };
                BitVec::from_bits(&[lit]).map_err(|_| w)
            }
            Rvalue::Cast { kind: CastKind::IntToInt, operand, to, .. } => {
                let from_ty = self.operand_ty(operand);
                let from_bits =
                    from_ty.bits_for_target(self.target.bits()).ok_or(RvRefusal::Operand)?;
                let from_signed = from_ty.is_signed().ok_or(RvRefusal::Operand)?;
                let to_w = self.width_of(*to).ok_or(RvRefusal::Operand)?;
                let a = self.operand(operand).ok_or(RvRefusal::Operand)?;
                if to_w.bits() == from_bits {
                    Ok(a)
                } else if to_w.bits() > from_bits {
                    // WHICH extension is a property of the SOURCE type, not the target: `-1i8as u32`
                    // is `0xFFFFFFFF` and `255u8 as u32` is `0x000000FF`. Choosing by the target
                    // would get one of them wrong every time.
                    if from_signed {
                        self.bb.sign_extend(&a, to_w).map_err(|_| RvRefusal::WidthMismatch)
                    } else {
                        self.bb.zero_extend(&a, to_w).map_err(|_| RvRefusal::WidthMismatch)
                    }
                } else {
                    self.bb.truncate(&a, to_w).map_err(|_| RvRefusal::WidthMismatch)
                }
            }
            // A float cast, a pointer cast, a transmute, a reference, a discriminant, an aggregate.
            // Each is a real rvalue carrying a value this module cannot compute; leaving the
            // destination free is the honest encoding. **No arithmetic circuit closes any of
            // these**, which is exactly why they are counted apart from the operator buckets.
            _ => Err(RvRefusal::NotArithmetic),
        }
    }

    /// `e(b->arm) -> (discriminant == arm value)`, and the otherwise arm against every named value.
    ///
    /// **This is the clause that does the work.** Without it a `switchInt` lets control take any
    /// arm, which is precisely why the crate header says SAT is only a candidate.
    pub(super) fn encode_switches(&mut self, edge_var: &dyn Fn(BlockId, BlockId) -> Option<Var>) {
        let switches: Vec<SwitchShape> = self
            .cfg
            .blocks
            .iter()
            .filter_map(|b| match &b.terminator {
                // `on_place.is_the_value()` or nothing. `synthyrion_vmir` recovers the successors of
                // `switchInt(copy (_5.0: bool))`, but `on` is then the place's BASE — `_5`, the
                // whole struct — and the branch compares a FIELD of it against the arm values.
                // Constraining `_5 == 0` here would encode a different program while every
                // coverage number said the switch was handled. Refused instead: the block stays in
                // `switches_total` and out of `switches_constrained`, so `disclose()` prints it as
                // an unconstrained switch, which is exactly what it is.
                synthyrion_vmir::Terminator::SwitchInt { on, on_place, targets, otherwise }
                    if on_place.is_the_value() =>
                {
                    Some((b.id, *on, targets.clone(), *otherwise))
                }
                _ => None,
            })
            .collect();

        for (bid, on, targets, otherwise) in switches {
            let Some(d) = self.value(on).cloned() else { continue };
            let w = d.width();
            // Build every arm's constant FIRST. A switch whose values do not all fit the
            // discriminant's width is refused whole rather than in part: constraining some arms and
            // not others would leave the unconstrained ones free while the encoding looked complete.
            let mut consts: Vec<(BitVec, BlockId)> = Vec::with_capacity(targets.len());
            let mut all_fit = true;
            for (v, t) in &targets {
                match self.const_of(*v, w) {
                    Some(c) => consts.push((c, *t)),
                    None => {
                        all_fit = false;
                        break;
                    }
                }
            }
            if !all_fit {
                continue;
            }

            let mut emitted = true;
            let mut pending: Vec<Vec<Lit>> = Vec::new();
            for (c, t) in &consts {
                let Some(e) = edge_var(bid, *t) else {
                    emitted = false;
                    break;
                };
                let Ok(same) = self.bb.eq(&d, c) else {
                    emitted = false;
                    break;
                };
                pending.push(alloc::vec![Lit::negative(e), same]);
            }
            // The fallthrough arm: the discriminant is none of the named values.
            if emitted {
                if let Some(e) = edge_var(bid, otherwise) {
                    for (c, _) in &consts {
                        match self.bb.ne(&d, c) {
                            Ok(diff) => pending.push(alloc::vec![Lit::negative(e), diff]),
                            Err(_) => {
                                emitted = false;
                                break;
                            }
                        }
                    }
                } else {
                    emitted = false;
                }
            }
            if !emitted {
                continue;
            }
            for c in pending {
                self.bb.clause(&c);
            }
            self.switches_constrained += 1;
        }
    }
}


/// The field types of a tuple type text: `(usize, u64)` -> `["usize", "u64"]`. Empty for anything that is
/// not a flat tuple (a nested or generic field makes the whole text refused, never guessed).
fn tuple_field_types(ty: &str) -> Vec<alloc::string::String> {
    let t = ty.trim();
    let Some(inner) = t.strip_prefix('(').and_then(|r| r.strip_suffix(')')) else { return Vec::new() };
    if inner.contains(['(', '<', '[', '&']) || inner.trim().is_empty() {
        return Vec::new();
    }
    inner.split(',').map(|x| alloc::string::String::from(x.trim())).filter(|x| !x.is_empty()).collect()
}

/// `(move _2, copy _3)` -> `[2, 3]`; `None` unless EVERY element is a bare `move _N` / `copy _N` and there
/// are at least two (a one-element parenthesis is not a tuple aggregate).
fn tuple_of_locals(text: &str) -> Option<Vec<Local>> {
    let t = text.trim();
    let inner = t.strip_prefix('(')?.strip_suffix(')')?;
    let mut out = Vec::new();
    for part in inner.split(',') {
        let p = part.trim();
        let p = p.strip_prefix("move ").or_else(|| p.strip_prefix("copy "))?;
        let n = p.trim().strip_prefix('_')?;
        out.push(n.parse::<Local>().ok()?);
    }
    (out.len() >= 2).then_some(out)
}

/// `N` for a declared type `&[T; N]` or `&mut [T; N]` (the OUTER array: `&[[u8; 2]; 3]` is 3); `None` for anything
/// else, including a slice `&[T]` and a length that is not a plain decimal literal (VALPARITY-15).
pub(super) fn array_ref_len(ty: &str) -> Option<u64> {
    let t = ty.trim().strip_prefix('&')?;
    let t = t.strip_prefix("mut ").unwrap_or(t).trim();
    let inner = t.strip_prefix('[')?.strip_suffix(']')?;
    let mut depth = 0i32;
    let mut split = None;
    for (i, c) in inner.char_indices() {
        match c {
            '[' | '(' | '<' => depth += 1,
            ']' | ')' | '>' => depth -= 1,
            ';' if depth == 0 => split = Some(i),
            _ => {}
        }
    }
    let n = inner[split? + 1..].trim();
    n.strip_suffix("_usize").unwrap_or(n).parse::<u64>().ok()
}

#[cfg(test)]
mod array_len_tests {
    use super::array_ref_len;

    #[test]
    fn only_a_reference_to_a_fixed_array_has_a_length_known_from_its_type() {
        assert_eq!(array_ref_len("&[u8; 4]"), Some(4));
        assert_eq!(array_ref_len("&mut [u32; 512]"), Some(512));
        assert_eq!(array_ref_len("&[[u8; 2]; 3]"), Some(3), "the OUTER length");
        assert_eq!(array_ref_len("&[(u8, [u16; 7]); 9]"), Some(9));
        assert_eq!(array_ref_len("&[u8]"), None, "a slice's length is a runtime value");
        assert_eq!(array_ref_len("[u8; 4]"), None, "not a reference");
        assert_eq!(array_ref_len("&[u8; N]"), None, "a const generic is not a literal");
        assert_eq!(array_ref_len("&Vec<u8>"), None);
    }
}

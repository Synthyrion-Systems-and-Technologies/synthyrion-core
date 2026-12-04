// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE BIT-BLASTER** -- terms to CNF. TRUSTED (with `term.rs`, `cert.rs` and `synthyrion_vsat::drup`).
//!
//! An [`Unroller`] lays a [`System`] out over time steps `0, 1, 2, ...` and turns the boolean terms asserted
//! about those steps into clauses. Step `t`'s state variables are fresh SAT variables allocated on first use;
//! `Nxt(i)` at step `t` IS `Cur(i)` at step `t + 1`, so a trace is a chain of shared variables, not a pair of
//! copies tied by equalities.
//!
//! The numbering is DETERMINISTIC (variables are handed out in the order terms are first needed, terms are
//! walked in a fixed order), because a certificate's proof is a list of clauses over these numbers and the
//! checker must rebuild the same formula the prover refuted.
//!
//! Why this file is small enough to trust: each operator has one short, textbook circuit (ripple adder,
//! borrow-chain comparator, barrel shifter, per-bit mux) and `ind_tests` checks every one of them against the
//! reference semantics in `term.rs` -- exhaustively at small widths and on thousands of random 64- and
//! 128-bit operands -- and a planted fault in each gate is caught by that test.

use std::collections::HashMap;

use synthyrion_vsat::{Lit, Var};

use super::term::{apply, mask, Op, System, T};

#[cfg(test)]
thread_local! {
    /// Planted blaster faults (tests only): 0 = none. `ind_tests` requires the differential test to convict each.
    pub static FAULT: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}
#[cfg(test)]
fn fault(n: u8) -> bool {
    FAULT.with(|f| f.get() == n)
}
#[cfg(not(test))]
fn fault(_n: u8) -> bool {
    false
}

/// A formula in clausal form.
#[derive(Clone, Debug)]
pub struct Cnf {
    pub nvars: usize,
    pub clauses: Vec<Vec<Lit>>,
}

/// Lays a system out over time and blasts asserted terms.
pub struct Unroller<'a> {
    sys: &'a System,
    nvars: u32,
    clauses: Vec<Vec<Lit>>,
    tr: Lit,
    cur: HashMap<(usize, u32), Vec<Lit>>,
    inp: HashMap<(usize, u32), Vec<Lit>>,
    memo: HashMap<(T, usize), Vec<Lit>>,
    /// inputs fixed to a constant by a case split
    fixed: HashMap<(usize, u32), u128>,
    /// gate hash-consing: identical gates over identical literals are ONE gate (their output is a function of their inputs)
    and_memo: HashMap<(Lit, Lit), Lit>,
    xor_memo: HashMap<(Lit, Lit), Lit>,
    mux_memo: HashMap<(Lit, Lit, Lit), Lit>,
    cv_memo: HashMap<(T, usize), Option<u128>>,
    nxt_memo: HashMap<T, bool>,
    /// the unit clauses that ASSUME an invariant conjunct: `(index into clauses, the literal)`. The prover may leave some out of the
    /// formula it searches (a refutation of fewer clauses refutes the full formula); the checker never does.
    hyps: Vec<(usize, Lit)>,
}

impl<'a> Unroller<'a> {
    pub fn new(sys: &'a System) -> Self {
        let mut u = Unroller {
            sys,
            nvars: 0,
            clauses: Vec::new(),
            tr: Lit::positive(0),
            cur: HashMap::new(),
            inp: HashMap::new(),
            memo: HashMap::new(),
            fixed: HashMap::new(),
            and_memo: HashMap::new(),
            xor_memo: HashMap::new(),
            mux_memo: HashMap::new(),
            cv_memo: HashMap::new(),
            nxt_memo: HashMap::new(),
            hyps: Vec::new(),
        };
        let v = u.fresh_var();
        u.tr = Lit::positive(v);
        u.clauses.push(vec![u.tr]);
        u
    }

    fn fresh_var(&mut self) -> Var {
        let v = self.nvars;
        self.nvars += 1;
        v
    }
    fn fresh(&mut self) -> Lit {
        let v = self.fresh_var();
        Lit::positive(v)
    }
    fn fl(&self) -> Lit {
        self.tr.negate()
    }

    // ---- gates (with constant folding; every folded case is a tautology about the gate) ----
    fn and2(&mut self, a: Lit, b: Lit) -> Lit {
        let (t, f) = (self.tr, self.fl());
        if a == f || b == f || a == b.negate() {
            return f;
        }
        if a == t || a == b {
            return b;
        }
        if b == t {
            return a;
        }
        let key = if fault(8) { (a, a) } else if a <= b { (a, b) } else { (b, a) };
        if let Some(&o) = self.and_memo.get(&key) {
            return o;
        }
        let o = self.fresh();
        self.clauses.push(vec![o.negate(), a]);
        self.clauses.push(vec![o.negate(), b]);
        self.clauses.push(vec![o, a.negate(), b.negate()]);
        self.and_memo.insert(key, o);
        o
    }
    fn or2(&mut self, a: Lit, b: Lit) -> Lit {
        self.and2(a.negate(), b.negate()).negate()
    }
    fn xor2(&mut self, a: Lit, b: Lit) -> Lit {
        let (t, f) = (self.tr, self.fl());
        if a == f {
            return b;
        }
        if b == f {
            return a;
        }
        if a == t {
            return b.negate();
        }
        if b == t {
            return a.negate();
        }
        if a == b {
            return f;
        }
        if a == b.negate() {
            return t;
        }
        // xor(~a, b) = ~xor(a, b): hash on the positive forms and carry the parity
        let flip = a.is_negated() ^ b.is_negated();
        let (pa, pb) = (if a.is_negated() { a.negate() } else { a }, if b.is_negated() { b.negate() } else { b });
        let key = if pa <= pb { (pa, pb) } else { (pb, pa) };
        let o = if let Some(&o) = self.xor_memo.get(&key) {
            o
        } else {
            let o = self.fresh();
            self.clauses.push(vec![pa.negate(), pb.negate(), o.negate()]);
            self.clauses.push(vec![pa, pb, o.negate()]);
            self.clauses.push(vec![pa, pb.negate(), o]);
            self.clauses.push(vec![pa.negate(), pb, o]);
            self.xor_memo.insert(key, o);
            o
        };
        if flip {
            o.negate()
        } else {
            o
        }
    }
    fn mux(&mut self, c: Lit, a: Lit, b: Lit) -> Lit {
        let (t, f) = (self.tr, self.fl());
        if c == t {
            return a;
        }
        if c == f {
            return b;
        }
        if a == b {
            return a;
        }
        let (a, b) = if fault(4) { (b, a) } else { (a, b) };
        // mux(~c, a, b) = mux(c, b, a)
        let (c, a, b) = if c.is_negated() { (c.negate(), b, a) } else { (c, a, b) };
        let key = (c, a, b);
        if let Some(&o) = self.mux_memo.get(&key) {
            return o;
        }
        let o = self.fresh();
        self.clauses.push(vec![c.negate(), a.negate(), o]);
        self.clauses.push(vec![c.negate(), a, o.negate()]);
        self.clauses.push(vec![c, b.negate(), o]);
        self.clauses.push(vec![c, b, o.negate()]);
        self.mux_memo.insert(key, o);
        o
    }

    // ---- leaves ----
    fn leaf(&mut self, is_cur: bool, step: usize, i: u32, w: u32) -> Vec<Lit> {
        let key = (step, i);
        let have = if is_cur { self.cur.get(&key) } else { self.inp.get(&key) };
        if let Some(v) = have {
            return v.clone();
        }
        let bits: Vec<Lit> = (0..w).map(|_| self.fresh()).collect();
        if is_cur {
            self.cur.insert(key, bits.clone());
        } else {
            self.inp.insert(key, bits.clone());
        }
        bits
    }

    /// The literals (LSB first) of `t` evaluated at `step`. `Nxt` reads step + 1.
    pub fn bits(&mut self, t: T, step: usize) -> Vec<Lit> {
        if let Some(v) = self.memo.get(&(t, step)) {
            return v.clone();
        }
        // Children always have smaller ids than their parent (the arena is append-only), so collecting the
        // reachable set and walking it in increasing id order visits every child first -- no recursion.
        let mut need: Vec<T> = Vec::new();
        let mut stack = vec![t];
        let mut seen: std::collections::HashSet<T> = std::collections::HashSet::new();
        while let Some(x) = stack.pop() {
            if self.memo.contains_key(&(x, step)) || !seen.insert(x) {
                continue;
            }
            need.push(x);
            match self.sys.ctx.node(x).op {
                Op::Const(_) | Op::Cur(_) | Op::Nxt(_) | Op::In(_) => {}
                Op::Not(a) | Op::Ext(a, _, _) => stack.push(a),
                Op::And(a, b) | Op::Or(a, b) | Op::Xor(a, b) | Op::Add(a, b) | Op::Sub(a, b) | Op::Eq(a, b) | Op::Ult(a, b) | Op::Cat(a, b) | Op::Shl(a, b) | Op::Lshr(a, b) | Op::Udiv(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                Op::Ite(c, a, b) => {
                    stack.push(c);
                    stack.push(a);
                    stack.push(b);
                }
            }
        }
        need.sort_unstable();
        for x in need {
            let v = self.node(x, step);
            self.memo.insert((x, step), v);
        }
        self.memo[&(t, step)].clone()
    }

    fn get(&self, t: T, step: usize) -> &Vec<Lit> {
        &self.memo[&(t, step)]
    }

    fn node(&mut self, x: T, step: usize) -> Vec<Lit> {
        let n = self.sys.ctx.node(x).clone();
        let w = n.w as usize;
        match n.op {
            Op::Const(v) => (0..w).map(|i| if (v >> i) & 1 == 1 { self.tr } else { self.fl() }).collect(),
            Op::Cur(i) => self.leaf(true, step, i, n.w),
            Op::Nxt(i) => self.leaf(true, step + 1, i, n.w),
            Op::In(i) => self.leaf(false, step, i, n.w),
            Op::Not(a) => self.get(a, step).iter().map(|l| l.negate()).collect(),
            Op::And(a, b) => {
                let (x, y) = (self.get(a, step).clone(), self.get(b, step).clone());
                x.iter().zip(&y).map(|(&p, &q)| self.and2(p, q)).collect()
            }
            Op::Or(a, b) => {
                let (x, y) = (self.get(a, step).clone(), self.get(b, step).clone());
                x.iter().zip(&y).map(|(&p, &q)| self.or2(p, q)).collect()
            }
            Op::Xor(a, b) => {
                let (x, y) = (self.get(a, step).clone(), self.get(b, step).clone());
                x.iter().zip(&y).map(|(&p, &q)| self.xor2(p, q)).collect()
            }
            Op::Add(a, b) => {
                let (x, y) = (self.get(a, step).clone(), self.get(b, step).clone());
                let f = self.fl();
                self.adder(&x, &y, f)
            }
            Op::Sub(a, b) => {
                let (x, y) = (self.get(a, step).clone(), self.get(b, step).clone());
                let ny: Vec<Lit> = y.iter().map(|l| l.negate()).collect();
                let t = self.tr;
                self.adder(&x, &ny, t)
            }
            Op::Eq(a, b) => {
                let (x, y) = (self.get(a, step).clone(), self.get(b, step).clone());
                let mut acc = self.tr;
                let skip = usize::from(fault(5) && x.len() > 1);
                for (&p, &q) in x.iter().zip(&y).take(x.len() - skip) {
                    let d = self.xor2(p, q);
                    acc = self.and2(acc, d.negate());
                }
                vec![acc]
            }
            Op::Ult(a, b) => {
                let (x, y) = (self.get(a, step).clone(), self.get(b, step).clone());
                let mut lt = self.fl();
                for (&p, &q) in x.iter().zip(&y) {
                    // a < b over bits [0..=i]: this bit decides if they differ, else the lower bits do.
                    let here = if fault(2) { self.and2(p, q.negate()) } else { self.and2(p.negate(), q) };
                    let d = self.xor2(p, q);
                    let keep = self.and2(d.negate(), lt);
                    lt = self.or2(here, keep);
                }
                vec![lt]
            }
            Op::Ite(c, a, b) => {
                let cl = self.get(c, step)[0];
                let (x, y) = (self.get(a, step).clone(), self.get(b, step).clone());
                x.iter().zip(&y).map(|(&p, &q)| self.mux(cl, p, q)).collect()
            }
            Op::Ext(a, hi, lo) => self.get(a, step)[lo as usize..=hi as usize].to_vec(),
            Op::Cat(a, b) => {
                let mut v = self.get(b, step).clone();
                v.extend(self.get(a, step).iter().copied());
                v
            }
            Op::Shl(a, s) => {
                let (x, amt) = (self.get(a, step).clone(), self.get(s, step).clone());
                self.shifter(&x, &amt, true)
            }
            Op::Lshr(a, s) => {
                let (x, amt) = (self.get(a, step).clone(), self.get(s, step).clone());
                self.shifter(&x, &amt, false)
            }
            Op::Udiv(a, b) => {
                let (x, y) = (self.get(a, step).clone(), self.get(b, step).clone());
                self.divider(&x, &y)
            }
        }
    }

    /// Restoring divider. Stage `i` (from the top bit down) shifts the next dividend bit into a `w+1`-bit
    /// remainder and subtracts the divisor when it fits; the quotient bit is whether it fitted. Division by zero
    /// always "fits", giving the all-ones quotient the reference semantics define.
    fn divider(&mut self, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        let w = a.len();
        let mut bext: Vec<Lit> = b.to_vec();
        bext.push(self.fl());
        let mut rem: Vec<Lit> = vec![self.fl(); w + 1];
        let mut q = vec![self.fl(); w];
        for i in (0..w).rev() {
            let mut shifted = Vec::with_capacity(w + 1);
            shifted.push(a[i]);
            shifted.extend_from_slice(&rem[..w]);
            // shifted < bext ?
            let mut lt = self.fl();
            for (&p, &r) in shifted.iter().zip(&bext) {
                let here = self.and2(p.negate(), r);
                let d = self.xor2(p, r);
                let keep = self.and2(d.negate(), lt);
                lt = self.or2(here, keep);
            }
            let fits = if fault(6) { self.and2(lt.negate(), shifted[0]) } else { lt.negate() };
            let nb: Vec<Lit> = bext.iter().map(|l| l.negate()).collect();
            let t = self.tr;
            let diff = self.adder(&shifted, &nb, t);
            rem = shifted.iter().zip(&diff).map(|(&s, &d)| self.mux(fits, d, s)).collect();
            q[i] = fits;
        }
        q
    }

    fn adder(&mut self, x: &[Lit], y: &[Lit], cin: Lit) -> Vec<Lit> {
        let mut carry = cin;
        let mut out = Vec::with_capacity(x.len());
        for (&p, &q) in x.iter().zip(y) {
            let pq = self.xor2(p, q);
            out.push(self.xor2(pq, carry));
            let g = self.and2(p, q);
            let pr = self.and2(pq, carry);
            carry = if fault(1) { g } else { self.or2(g, pr) };
        }
        out
    }

    /// Barrel shifter. Stage `s` shifts by `2^s` when amount bit `s` is set. Stages cover `ceil(log2 w)`
    /// bits, so any amount below `2^stages` that is `>= w` has already shifted every bit out; amount bits
    /// above the stages force the result to zero.
    fn shifter(&mut self, x: &[Lit], amt: &[Lit], left: bool) -> Vec<Lit> {
        let w = x.len();
        let mut stages = 0usize;
        while (1usize << stages) < w {
            stages += 1;
        }
        let mut cur: Vec<Lit> = x.to_vec();
        #[allow(clippy::needless_range_loop)] // the index is used to address several parallel arrays at once
        for s in 0..stages.min(amt.len()) {
            let by = 1usize << s;
            let sel = amt[s];
            let mut next = Vec::with_capacity(w);
            for j in 0..w {
                let moved = if left {
                    if j >= by {
                        cur[j - by]
                    } else {
                        self.fl()
                    }
                } else if j + by < w {
                    cur[j + by]
                } else {
                    self.fl()
                };
                next.push(self.mux(sel, moved, cur[j]));
            }
            cur = next;
        }
        let mut high = self.fl();
        for (s, &b) in amt.iter().enumerate() {
            if s >= stages {
                high = self.or2(high, b);
            }
        }
        if fault(3) {
            return cur;
        }
        cur.iter().map(|&b| self.and2(b, high.negate())).collect()
    }

    // ---- assertions ----
    /// Assert the boolean term `t` holds at `step`.
    pub fn assert_true(&mut self, t: T, step: usize) {
        let l = self.bits(t, step)[0];
        self.clauses.push(vec![l]);
    }
    /// Assert `t` at `step` as an ASSUMPTION (identical to [`Unroller::assert_true`] in the formula; recorded so a search may strip it).
    pub fn assume(&mut self, t: T, step: usize) {
        let l = self.bits(t, step)[0];
        self.hyps.push((self.clauses.len(), l));
        self.clauses.push(vec![l]);
    }
    /// How many assumptions were recorded.
    pub fn hyp_count(&self) -> usize {
        self.hyps.len()
    }
    /// The literal of assumption `i`.
    pub fn hyp_lit(&self, i: usize) -> Lit {
        self.hyps[i].1
    }
    /// The formula WITHOUT the assumptions flagged in `skip` (one flag per assumption). Every clause of it is a clause of [`Unroller::cnf`].
    pub fn cnf_skipping(&self, skip: &[bool]) -> Cnf {
        let mut drop = vec![false; self.clauses.len()];
        for (i, &(ci, _)) in self.hyps.iter().enumerate() {
            if skip[i] {
                drop[ci] = true;
            }
        }
        let clauses: Vec<Vec<Lit>> = self.clauses.iter().enumerate().filter(|(i, _)| !drop[*i]).map(|(_, c)| c.clone()).collect();
        Cnf { nvars: self.nvars as usize, clauses }
    }

    /// Assert the boolean term `t` is false at `step`.
    pub fn assert_false(&mut self, t: T, step: usize) {
        let l = self.bits(t, step)[0];
        self.clauses.push(vec![l.negate()]);
    }

    /// The formula built so far.
    pub fn finish(self) -> Cnf {
        Cnf { nvars: self.nvars as usize, clauses: self.clauses }
    }

    /// Fix input `i` of step `step` to the constant `value` (before anything mentions it): every gate that reads it folds away.
    /// Used for CASE SPLITS: the obligations for all values of a small input cover the original obligation.
    pub fn fix_input(&mut self, step: usize, i: u32, value: u128) {
        let w = self.sys.ctx.inputs[i as usize].1;
        let bits: Vec<Lit> = (0..w).map(|b| if (value >> b) & 1 == 1 { self.tr } else { self.fl() }).collect();
        self.inp.insert((step, i), bits);
        self.fixed.insert((step, i), value & mask(w));
    }

    // ---- transitions: partial evaluation under fixed inputs, and next-state ALIASING ----

    /// The operands of a non-leaf operation.
    fn operands(op: &Op) -> Vec<T> {
        match *op {
            Op::Const(_) | Op::Cur(_) | Op::Nxt(_) | Op::In(_) => vec![],
            Op::Not(a) | Op::Ext(a, _, _) => vec![a],
            Op::And(a, b) | Op::Or(a, b) | Op::Xor(a, b) | Op::Add(a, b) | Op::Sub(a, b) | Op::Eq(a, b) | Op::Ult(a, b) | Op::Cat(a, b) | Op::Shl(a, b) | Op::Lshr(a, b) | Op::Udiv(a, b) => vec![a, b],
            Op::Ite(c, a, b) => vec![c, a, b],
        }
    }

    /// The value of `t` at `step` if it is determined by constants and FIXED inputs alone (no state, no free input), else `None`.
    /// `And` with a zero, `Or` with all ones and `Ite` with a known condition short-circuit: they are determined whatever the
    /// other operand is. Uses the same [`apply`] as the reference evaluator.
    fn cv(&mut self, t: T, step: usize) -> Option<u128> {
        if let Some(&r) = self.cv_memo.get(&(t, step)) {
            return r;
        }
        let n = self.sys.ctx.node(t).clone();
        let m = mask(n.w);
        let r = match n.op {
            Op::Const(v) => Some(v),
            Op::Cur(_) | Op::Nxt(_) => None,
            Op::In(i) => self.fixed.get(&(step, i)).copied(),
            Op::And(a, b) => {
                let (x, y) = (self.cv(a, step), self.cv(b, step));
                if x == Some(0) || y == Some(0) {
                    Some(0)
                } else if let (Some(x), Some(y)) = (x, y) {
                    Some(x & y)
                } else {
                    None
                }
            }
            Op::Or(a, b) => {
                let (x, y) = (self.cv(a, step), self.cv(b, step));
                if x == Some(m) || y == Some(m) {
                    Some(m)
                } else if let (Some(x), Some(y)) = (x, y) {
                    Some(x | y)
                } else {
                    None
                }
            }
            Op::Ite(c, a, b) => match self.cv(c, step) {
                Some(cc) => {
                    if cc & 1 == 1 {
                        self.cv(a, step)
                    } else {
                        self.cv(b, step)
                    }
                }
                None => None,
            },
            ref op => {
                let kids = Self::operands(op);
                let mut vals: HashMap<T, u128> = HashMap::new();
                let mut all = true;
                for k in kids {
                    match self.cv(k, step) {
                        Some(v) => {
                            vals.insert(k, v);
                        }
                        None => all = false,
                    }
                }
                if all {
                    Some(apply(&self.sys.ctx, op, n.w, &|x: T| vals[&x]) & m)
                } else {
                    None
                }
            }
        };
        self.cv_memo.insert((t, step), r);
        r
    }

    fn mentions_nxt(&mut self, t: T) -> bool {
        if let Some(&r) = self.nxt_memo.get(&t) {
            return r;
        }
        let op = self.sys.ctx.node(t).op.clone();
        let r = match op {
            Op::Nxt(_) => true,
            ref o => Self::operands(o).into_iter().any(|k| self.mentions_nxt(k)),
        };
        self.nxt_memo.insert(t, r);
        r
    }

    /// Split a 1-bit term asserted TRUE at `step` into conjuncts, dropping every disjunct that fixed inputs make false (the
    /// operations a case split disables) and every conjunct that is already true.
    fn flatten(&mut self, t: T, step: usize, out: &mut Vec<T>) {
        let n = self.sys.ctx.node(t).clone();
        if n.w != 1 {
            out.push(t);
            return;
        }
        match n.op {
            Op::Const(1) => {}
            Op::And(a, b) => {
                self.flatten(a, step, out);
                self.flatten(b, step, out);
            }
            Op::Or(a, b) => {
                let (x, y) = (self.cv(a, step), self.cv(b, step));
                if x == Some(1) || y == Some(1) {
                    // a true disjunct: the whole term is true
                } else if x == Some(0) {
                    self.flatten(b, step, out);
                } else if y == Some(0) {
                    self.flatten(a, step, out);
                } else {
                    out.push(t);
                }
            }
            _ => out.push(t),
        }
    }

    /// Assert the transition term `t` between `step` and `step + 1`. A conjunct `Nxt(v) == X` (with `X` free of the next
    /// state) is not asserted as an equation: variable `v` at `step + 1` IS the bits of `X` at `step` (the symbolic
    /// simulation of the step). That is exact -- the equation holds by construction -- and it is what lets a step that
    /// leaves a quantity alone share its circuit with the previous state's, so an invariant over it is refuted at once.
    pub fn assert_trans(&mut self, t: T, step: usize) {
        let mut conj = Vec::new();
        self.flatten(t, step, &mut conj);
        for c in conj {
            let node = self.sys.ctx.node(c).clone();
            if let Op::Eq(a, b) = node.op {
                let (na, nb) = (self.sys.ctx.node(a).op.clone(), self.sys.ctx.node(b).op.clone());
                let def = match (na, nb) {
                    (Op::Nxt(v), _) => Some((v, b)),
                    (_, Op::Nxt(v)) => Some((v, a)),
                    _ => None,
                };
                if let Some((v, x)) = def {
                    if !self.mentions_nxt(x) && !self.cur.contains_key(&(step + 1, v)) {
                        let bits = self.bits(x, step);
                        let bits = if fault(7) { self.leaf(true, step, v, bits.len() as u32) } else { bits };
                        self.cur.insert((step + 1, v), bits);
                        continue;
                    }
                }
            }
            self.assert_true(c, step);
        }
    }

    /// The literals of state variable `v` at `step` (allocated on first use), for tests that constrain a successor.
    pub fn state_lits(&mut self, step: usize, v: u32) -> Vec<Lit> {
        let w = self.sys.ctx.vars[v as usize].1;
        self.leaf(true, step, v, w)
    }
    /// A copy of the formula built so far (the unroller stays usable for reading models).
    pub fn cnf(&self) -> Cnf {
        Cnf { nvars: self.nvars as usize, clauses: self.clauses.clone() }
    }
    /// The literal of the boolean term `t` at `step`.
    pub fn lit_of(&mut self, t: T, step: usize) -> Lit {
        self.bits(t, step)[0]
    }
    /// The value of term `t` at `step` under a model (it must already have been blasted or is blasted now).
    pub fn value(&mut self, t: T, step: usize, m: &[bool]) -> u128 {
        let bits = self.bits(t, step);
        let mut v = 0u128;
        for (i, l) in bits.iter().enumerate() {
            if m[l.var() as usize] ^ l.is_negated() {
                v |= 1u128 << i;
            }
        }
        v
    }
    /// Add a clause.
    pub fn add_clause(&mut self, c: Vec<Lit>) {
        self.clauses.push(c);
    }

    /// Read the state at `step` out of a satisfying model (a variable the formula never mentioned reads 0).
    pub fn state_at(&self, m: &[bool], step: usize) -> Vec<u128> {
        (0..self.sys.ctx.vars.len() as u32).map(|i| self.read(m, self.cur.get(&(step, i)))).collect()
    }
    /// Read the inputs of `step` out of a model.
    pub fn inputs_at(&self, m: &[bool], step: usize) -> Vec<u128> {
        (0..self.sys.ctx.inputs.len() as u32).map(|i| self.read(m, self.inp.get(&(step, i)))).collect()
    }
    fn read(&self, m: &[bool], bits: Option<&Vec<Lit>>) -> u128 {
        let Some(bits) = bits else { return 0 };
        let mut v = 0u128;
        for (i, l) in bits.iter().enumerate() {
            let val = m.get(l.var() as usize).copied().unwrap_or(false) ^ l.is_negated();
            if val {
                v |= 1u128 << i;
            }
        }
        v
    }
}

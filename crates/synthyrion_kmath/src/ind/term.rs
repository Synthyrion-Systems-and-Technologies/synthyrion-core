// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **TERMS, SYSTEMS, AND THE REFERENCE SEMANTICS** of the unbounded proof mode (PROOF-FIRSTPARTY, 2026-10-19).
//!
//! A [`Ctx`] is a hash-consed arena of fixed-width bit-vector terms (width 1 is a boolean, widths up to 128).
//! A [`System`] is a transition system over bit-vector state variables:
//!
//! * `init` -- a boolean term over the CURRENT state ([`Op::Cur`]);
//! * `trans` -- a boolean term over the current state, the per-step free inputs ([`Op::In`]) and the NEXT state
//!   ([`Op::Nxt`]). A relation, not a function: nondeterminism is how a refusal, a choice of frame, or an
//!   adversarial caller is written.
//!
//! Every value ranges over ALL of its machine width (a `u64` ranges over 2^64 values). Nothing here enumerates
//! states, which is what makes a proof built on it UNBOUNDED in the data -- as opposed to `synthyrion_kmath`'s other
//! checkers, which sweep a small finite domain. What stays finite is stated by each model, never implied.
//!
//! [`eval`] is the REFERENCE semantics: the blaster in [`crate::ind::blast`] is tested against it
//! gate-for-gate. This file is part of the trusted base (it DEFINES what a term means).

use std::collections::HashMap;

/// A term handle (index into its [`Ctx`]).
pub type T = u32;

/// Widest supported vector.
pub const MAX_W: u32 = 128;

/// One operation. Operand widths are checked by the [`Ctx`] builders.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Const(u128),
    /// State variable `i`, now.
    Cur(u32),
    /// State variable `i`, after the step.
    Nxt(u32),
    /// Free input `i` of the step.
    In(u32),
    Not(T),
    And(T, T),
    Or(T, T),
    Xor(T, T),
    /// Wrapping add / subtract.
    Add(T, T),
    Sub(T, T),
    /// 1-bit result.
    Eq(T, T),
    /// Unsigned less-than, 1-bit result.
    Ult(T, T),
    /// `Ite(c, a, b)`: `c` is 1 bit.
    Ite(T, T, T),
    /// Bits `hi..=lo`.
    Ext(T, u32, u32),
    /// Concatenation, first operand is the HIGH part.
    Cat(T, T),
    /// Logical shifts by a variable amount; an amount >= the width gives 0.
    Shl(T, T),
    Lshr(T, T),
    /// Unsigned division; division by zero gives all ones (the SMT-LIB convention).
    Udiv(T, T),
}

#[derive(Clone, Debug)]
pub struct Node {
    pub op: Op,
    pub w: u32,
}

/// The term arena plus the declared state variables and inputs.
#[derive(Clone, Debug, Default)]
pub struct Ctx {
    nodes: Vec<Node>,
    memo: HashMap<(Op, u32), T>,
    /// `(name, width)` of each state variable.
    pub vars: Vec<(String, u32)>,
    /// `(name, width)` of each per-step input.
    pub inputs: Vec<(String, u32)>,
}

/// A mask of the low `w` bits.
pub fn mask(w: u32) -> u128 {
    if w >= 128 {
        u128::MAX
    } else {
        (1u128 << w) - 1
    }
}

impl Ctx {
    pub fn new() -> Ctx {
        Ctx::default()
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
    pub fn node(&self, t: T) -> &Node {
        &self.nodes[t as usize]
    }
    pub fn width(&self, t: T) -> u32 {
        self.nodes[t as usize].w
    }

    /// Declare a state variable; returns its index.
    pub fn var(&mut self, name: &str, w: u32) -> u32 {
        assert!((1..=MAX_W).contains(&w));
        self.vars.push((name.to_string(), w));
        (self.vars.len() - 1) as u32
    }
    /// Declare a per-step input; returns its index.
    pub fn input(&mut self, name: &str, w: u32) -> u32 {
        assert!((1..=MAX_W).contains(&w));
        self.inputs.push((name.to_string(), w));
        (self.inputs.len() - 1) as u32
    }

    fn mk(&mut self, op: Op, w: u32) -> T {
        if let Some(&t) = self.memo.get(&(op.clone(), w)) {
            return t;
        }
        let t = self.nodes.len() as T;
        self.nodes.push(Node { op: op.clone(), w });
        self.memo.insert((op, w), t);
        t
    }

    pub fn konst(&mut self, w: u32, v: u128) -> T {
        assert!((1..=MAX_W).contains(&w));
        self.mk(Op::Const(v & mask(w)), w)
    }
    pub fn tru(&mut self) -> T {
        self.konst(1, 1)
    }
    pub fn fls(&mut self) -> T {
        self.konst(1, 0)
    }
    pub fn cur(&mut self, i: u32) -> T {
        let w = self.vars[i as usize].1;
        self.mk(Op::Cur(i), w)
    }
    pub fn nxt(&mut self, i: u32) -> T {
        let w = self.vars[i as usize].1;
        self.mk(Op::Nxt(i), w)
    }
    pub fn inp(&mut self, i: u32) -> T {
        let w = self.inputs[i as usize].1;
        self.mk(Op::In(i), w)
    }
    pub fn not(&mut self, a: T) -> T {
        let w = self.width(a);
        self.mk(Op::Not(a), w)
    }
    fn same(&self, a: T, b: T) -> u32 {
        let (x, y) = (self.width(a), self.width(b));
        assert_eq!(x, y, "operand widths differ ({x} vs {y})");
        x
    }
    pub fn and(&mut self, a: T, b: T) -> T {
        let w = self.same(a, b);
        self.mk(Op::And(a, b), w)
    }
    pub fn or(&mut self, a: T, b: T) -> T {
        let w = self.same(a, b);
        self.mk(Op::Or(a, b), w)
    }
    pub fn xor(&mut self, a: T, b: T) -> T {
        let w = self.same(a, b);
        self.mk(Op::Xor(a, b), w)
    }
    pub fn add(&mut self, a: T, b: T) -> T {
        let w = self.same(a, b);
        self.mk(Op::Add(a, b), w)
    }
    pub fn sub(&mut self, a: T, b: T) -> T {
        let w = self.same(a, b);
        self.mk(Op::Sub(a, b), w)
    }
    pub fn eq(&mut self, a: T, b: T) -> T {
        self.same(a, b);
        self.mk(Op::Eq(a, b), 1)
    }
    pub fn ult(&mut self, a: T, b: T) -> T {
        self.same(a, b);
        self.mk(Op::Ult(a, b), 1)
    }
    pub fn ite(&mut self, c: T, a: T, b: T) -> T {
        assert_eq!(self.width(c), 1, "ite condition must be 1 bit");
        let w = self.same(a, b);
        self.mk(Op::Ite(c, a, b), w)
    }
    pub fn ext(&mut self, a: T, hi: u32, lo: u32) -> T {
        assert!(lo <= hi && hi < self.width(a));
        self.mk(Op::Ext(a, hi, lo), hi - lo + 1)
    }
    pub fn cat(&mut self, hi: T, lo: T) -> T {
        let w = self.width(hi) + self.width(lo);
        assert!(w <= MAX_W);
        self.mk(Op::Cat(hi, lo), w)
    }
    pub fn shl(&mut self, a: T, amt: T) -> T {
        let w = self.width(a);
        self.mk(Op::Shl(a, amt), w)
    }
    pub fn lshr(&mut self, a: T, amt: T) -> T {
        let w = self.width(a);
        self.mk(Op::Lshr(a, amt), w)
    }
    pub fn udiv(&mut self, a: T, b: T) -> T {
        let w = self.same(a, b);
        self.mk(Op::Udiv(a, b), w)
    }

    // ---- derived builders (no new semantics: each is defined by the primitives above) ----
    pub fn ne(&mut self, a: T, b: T) -> T {
        let e = self.eq(a, b);
        self.not(e)
    }
    pub fn ule(&mut self, a: T, b: T) -> T {
        let l = self.ult(b, a);
        self.not(l)
    }
    pub fn implies(&mut self, a: T, b: T) -> T {
        let na = self.not(a);
        self.or(na, b)
    }
    pub fn and_all(&mut self, ts: &[T]) -> T {
        let mut acc = self.tru();
        for &t in ts {
            acc = self.and(acc, t);
        }
        acc
    }
    pub fn or_all(&mut self, ts: &[T]) -> T {
        let mut acc = self.fls();
        for &t in ts {
            acc = self.or(acc, t);
        }
        acc
    }
    pub fn zext(&mut self, a: T, w: u32) -> T {
        let aw = self.width(a);
        assert!(w >= aw);
        if w == aw {
            return a;
        }
        let z = self.konst(w - aw, 0);
        self.cat(z, a)
    }
    pub fn bit(&mut self, a: T, i: u32) -> T {
        self.ext(a, i, i)
    }
    /// Population count of `a`, as a vector of `rw` bits (`rw` must hold `width(a)`).
    pub fn popcount(&mut self, a: T, rw: u32) -> T {
        let w = self.width(a);
        let mut acc = self.konst(rw, 0);
        for i in 0..w {
            let b = self.bit(a, i);
            let bz = self.zext(b, rw);
            acc = self.add(acc, bz);
        }
        acc
    }
    /// Index of the first 0 bit of `a` (`width(a)` if all ones), as `rw` bits. A chain of `ite`, so it needs
    /// no primitive of its own: lower indices are applied last and override higher ones.
    pub fn trailing_ones(&mut self, a: T, rw: u32) -> T {
        let w = self.width(a);
        let mut acc = self.konst(rw, w as u128);
        for i in (0..w).rev() {
            let b = self.bit(a, i);
            let c = self.konst(rw, i as u128);
            let nb = self.not(b);
            acc = self.ite(nb, c, acc);
        }
        acc
    }
}

/// A property of a [`System`].
#[derive(Clone, Debug)]
pub enum Prop {
    /// A boolean over the current state that must hold in every reachable state.
    State(T),
    /// A boolean over current state, inputs and next state that must hold on every reachable step.
    Step(T),
}

/// A transition system.
#[derive(Clone, Debug)]
pub struct System {
    pub name: String,
    pub ctx: Ctx,
    pub init: T,
    pub trans: T,
}

impl System {
    /// Structural sanity: `init`/`trans` are booleans, `init` mentions no `Nxt`/`In`.
    pub fn well_formed(&self) -> Result<(), String> {
        if self.ctx.width(self.init) != 1 || self.ctx.width(self.trans) != 1 {
            return Err("init and trans must be 1-bit terms".into());
        }
        let mut seen = HashMap::new();
        if uses_nxt_or_in(&self.ctx, self.init, &mut seen) {
            return Err("init may only mention the current state".into());
        }
        Ok(())
    }
}

/// Does `t` mention any `Nxt` or `In` leaf?
pub fn uses_nxt_or_in(c: &Ctx, t: T, seen: &mut HashMap<T, bool>) -> bool {
    if let Some(&r) = seen.get(&t) {
        return r;
    }
    let r = match c.node(t).op {
        Op::Const(_) | Op::Cur(_) => false,
        Op::Nxt(_) | Op::In(_) => true,
        Op::Not(a) | Op::Ext(a, _, _) => uses_nxt_or_in(c, a, seen),
        Op::And(a, b) | Op::Or(a, b) | Op::Xor(a, b) | Op::Add(a, b) | Op::Sub(a, b) | Op::Eq(a, b) | Op::Ult(a, b) | Op::Cat(a, b) | Op::Shl(a, b) | Op::Lshr(a, b) | Op::Udiv(a, b) => {
            uses_nxt_or_in(c, a, seen) || uses_nxt_or_in(c, b, seen)
        }
        Op::Ite(x, a, b) => uses_nxt_or_in(c, x, seen) || uses_nxt_or_in(c, a, seen) || uses_nxt_or_in(c, b, seen),
    };
    seen.insert(t, r);
    r
}

/// Does `t` mention any `Nxt` or `In` leaf? (convenience over a fresh memo)
pub fn mentions_step(c: &Ctx, t: T) -> bool {
    uses_nxt_or_in(c, t, &mut HashMap::new())
}

/// **The reference semantics.** Evaluates `t` with state `cur`, inputs `inp` and next state `nxt` (values
/// are masked to their width).
pub fn eval(c: &Ctx, t: T, cur: &[u128], inp: &[u128], nxt: &[u128]) -> u128 {
    Evaluator::new(c, &[t]).run(cur, inp, nxt)[0]
}

/// The reference semantics, compiled for repeated use: the cone of a set of root terms in dependency order
/// (children always have smaller ids), evaluated in one pass per assignment. `eval` is this with one root.
pub struct Evaluator<'a> {
    ctx: &'a Ctx,
    order: Vec<T>,
    roots: Vec<T>,
    val: Vec<u128>,
}

impl<'a> Evaluator<'a> {
    pub fn new(ctx: &'a Ctx, roots: &[T]) -> Self {
        let mut seen = vec![false; ctx.len()];
        let mut stack: Vec<T> = roots.to_vec();
        let mut order = Vec::new();
        while let Some(x) = stack.pop() {
            if seen[x as usize] {
                continue;
            }
            seen[x as usize] = true;
            order.push(x);
            match ctx.node(x).op {
                Op::Const(_) | Op::Cur(_) | Op::Nxt(_) | Op::In(_) => {}
                Op::Not(a) | Op::Ext(a, _, _) => stack.push(a),
                Op::And(a, b) | Op::Or(a, b) | Op::Xor(a, b) | Op::Add(a, b) | Op::Sub(a, b) | Op::Eq(a, b) | Op::Ult(a, b) | Op::Cat(a, b) | Op::Shl(a, b) | Op::Lshr(a, b) | Op::Udiv(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                Op::Ite(x, a, b) => {
                    stack.push(x);
                    stack.push(a);
                    stack.push(b);
                }
            }
        }
        order.sort_unstable();
        Evaluator { ctx, order, roots: roots.to_vec(), val: vec![0; ctx.len()] }
    }

    /// The value of each root under the given assignment.
    pub fn run(&mut self, cur: &[u128], inp: &[u128], nxt: &[u128]) -> Vec<u128> {
        let c = self.ctx;
        for &t in &self.order {
            let n = c.node(t);
            let v = match n.op {
                Op::Const(v) => v,
                Op::Cur(i) => cur[i as usize],
                Op::Nxt(i) => nxt[i as usize],
                Op::In(i) => inp[i as usize],
                _ => apply(c, &n.op, n.w, &|x: T| self.val[x as usize]),
            } & mask(n.w);
            self.val[t as usize] = v;
        }
        self.roots.iter().map(|&r| self.val[r as usize]).collect()
    }
}

/// **The semantics of every non-leaf operation**, given the values of its operands (`g`). The ONE definition: [`eval`],
/// [`Evaluator`] and the blaster's constant folding all call it. Not for leaves (`Const`, `Cur`, `Nxt`, `In`).
pub fn apply(c: &Ctx, op: &Op, w: u32, g: &dyn Fn(T) -> u128) -> u128 {
    let m = mask(w);
    match *op {
        Op::Const(_) | Op::Cur(_) | Op::Nxt(_) | Op::In(_) => unreachable!("leaves have no operands"),
        Op::Not(a) => !g(a),
        Op::And(a, b) => g(a) & g(b),
        Op::Or(a, b) => g(a) | g(b),
        Op::Xor(a, b) => g(a) ^ g(b),
        Op::Add(a, b) => g(a).wrapping_add(g(b)),
        Op::Sub(a, b) => g(a).wrapping_sub(g(b)),
        Op::Eq(a, b) => (g(a) == g(b)) as u128,
        Op::Ult(a, b) => (g(a) < g(b)) as u128,
        Op::Ite(x, a, b) => {
            if g(x) & 1 == 1 {
                g(a)
            } else {
                g(b)
            }
        }
        Op::Ext(a, _, lo) => g(a) >> lo,
        Op::Cat(a, b) => {
            let lw = c.width(b);
            if lw >= 128 {
                g(b)
            } else {
                (g(a) << lw) | g(b)
            }
        }
        Op::Shl(a, s) => {
            let (x, s) = (g(a), g(s));
            if s >= w as u128 {
                0
            } else {
                x << s
            }
        }
        Op::Lshr(a, s) => {
            let (x, s) = (g(a), g(s));
            if s >= w as u128 {
                0
            } else {
                x >> s
            }
        }
        Op::Udiv(a, b) => g(a).checked_div(g(b)).unwrap_or(m),
    }
}

impl Ctx {
    /// Re-check every node's width and operand ids from scratch (the builders enforce this, but a [`Ctx`] a
    /// checker is handed need not have come from the builders). `Err` names the first bad node.
    pub fn validate(&self) -> Result<(), String> {
        let n = self.nodes.len() as u32;
        for (i, node) in self.nodes.iter().enumerate() {
            let w = node.w;
            if !(1..=MAX_W).contains(&w) {
                return Err(format!("node {i}: width {w} out of range"));
            }
            let child = |t: T| -> Result<u32, String> {
                if (t as usize) >= i || t >= n {
                    Err(format!("node {i}: operand {t} is not an earlier node"))
                } else {
                    Ok(self.nodes[t as usize].w)
                }
            };
            let ok = match node.op {
                Op::Const(v) => v & mask(w) == v,
                Op::Cur(v) | Op::Nxt(v) => self.vars.get(v as usize).is_some_and(|x| x.1 == w),
                Op::In(v) => self.inputs.get(v as usize).is_some_and(|x| x.1 == w),
                Op::Not(a) => child(a)? == w,
                Op::And(a, b) | Op::Or(a, b) | Op::Xor(a, b) | Op::Add(a, b) | Op::Sub(a, b) | Op::Udiv(a, b) => child(a)? == w && child(b)? == w,
                Op::Eq(a, b) | Op::Ult(a, b) => w == 1 && child(a)? == child(b)?,
                Op::Ite(c, a, b) => child(c)? == 1 && child(a)? == w && child(b)? == w,
                Op::Ext(a, hi, lo) => lo <= hi && hi < child(a)? && hi - lo + 1 == w,
                Op::Cat(a, b) => child(a)? + child(b)? == w,
                Op::Shl(a, s) | Op::Lshr(a, s) => child(a)? == w && child(s)? >= 1,
            };
            if !ok {
                return Err(format!("node {i} ({:?}, width {w}) is ill-formed", node.op));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
impl Ctx {
    /// Append a node WITHOUT the builders' checks (plants only: a forged claim the checker must reject).
    pub fn push_raw(&mut self, op: Op, w: u32) -> T {
        self.nodes.push(Node { op, w });
        (self.nodes.len() - 1) as T
    }
}

impl Ctx {
    /// Population count as a balanced tree of adders (result width `rw`). Same value as [`Ctx::popcount`]; a different
    /// circuit (measured: the lemma `popcount(w | bit) == popcount(w) + 1` takes the SAT core 15 s with this form).
    pub fn popcount_tree(&mut self, a: T, rw: u32) -> T {
        let w = self.width(a);
        let mut layer: Vec<T> = (0..w).map(|i| self.bit(a, i)).collect();
        let mut width = 1u32;
        while layer.len() > 1 {
            let nw = width + 1;
            let mut next = Vec::new();
            for pair in layer.chunks(2) {
                if pair.len() == 2 {
                    let (x, y) = (self.zext(pair[0], nw), self.zext(pair[1], nw));
                    next.push(self.add(x, y));
                } else {
                    next.push(self.zext(pair[0], nw));
                }
            }
            layer = next;
            width = nw;
        }
        self.zext(layer[0], rw)
    }
}

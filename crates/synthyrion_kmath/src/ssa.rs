// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **C10 / K21 -- LOOP-CARRIED AND MULTI-ASSIGNED LOCALS, VERSIONED** (KERNEL-MATH-6, 2026-10-14).
//!
//! # The gap this closes
//!
//! The data encoder gives a local ONE bitvector, so a local assigned more than once (`let mut i = 0; ..; i += 1`) got no bitvector at all.
//! After a loop is cut (`loops::cut_back_edges`) that is every loop counter, so `while i < desc.len() { desc[i] .. i += 3 }` lost the
//! guard `i < len` (it compared a value the encoder did not have) and with it the bounds check it protects: the checker reported the
//! index as a candidate panic although the guard and the index read the SAME value.
//!
//! # The method: single static assignment over the ACYCLIC graph, with havoc at the joins
//!
//! [`versioned`] rewrites a CFG that is already acyclic (the cut graph) so that every scalar local with several assignments becomes
//! several locals, one per assignment, and each read names the version that reaches it:
//!
//! * a read after exactly one reaching definition reads that version -- exact;
//! * where several definitions reach a join, a NEW version is introduced at the top of the join block and assigned an
//!   unmodelled value (a HAVOC: any value). Over-approximate, never unsound: a proof that holds for every value holds for the real one;
//! * **at a loop head the carried locals are havoc'd, and that IS the induction hypothesis**: the cut graph already proves the body
//!   for every iteration by leaving the carried locals unconstrained; versioning keeps them unconstrained AT THE HEAD while letting the
//!   guard and the body, which read the head's value, agree with each other. Nothing is assumed about the head value except what an
//!   inductive invariant (below) proves.
//!
//! # Inductive invariants for carried locals (counted premises)
//!
//! A carried local often needs a bound the guard does not give (`n_usages <= MAX_USAGES` where the guard is on another variable).
//! [`invariants`] finds the smallest mask `2^n - 1` for each carried local that is (a) BASE: every definition reaching the loop head from
//! outside is within it (proven with `probe_exceeds`), and (b) STEP: every definition reaching a back edge is within it, proven UNDER the
//! assumption that the head value is, by the same fixpoint `sinv` uses -- it starts at the entry bounds and rises to the step bounds, and a
//! local whose step cannot be bounded is dropped (no invariant, plain havoc). Each surviving bound is printed as a premise.
//!
//! # Disclosed limits
//!
//! Only scalar locals (an integer or `bool` type), never address-taken, never written through a projection; a local read through a
//! `Drop` or a projected `switchInt` is left alone. An arithmetic fact that holds only along a particular path through a join is lost
//! (the join havocs). It proves panic-freedom for every value of the carried locals, which is STRONGER than for the reachable ones.

use std::collections::{BTreeMap, BTreeSet};

use synthyrion_vcompile::path::{probe_exceeds, CallFacts, Probe, ProbeAt};
use synthyrion_vcompile::{Bound, Reachability, Target};
use synthyrion_vmir::{Block, BlockId, Cfg, Decl, IntTy, Local, Operand, Rvalue, Statement, SwitchOn, Terminator};

/// A loop-carried local at one loop head.
#[derive(Clone, Debug)]
pub struct Carried {
    pub head: BlockId,
    /// The ORIGINAL local.
    pub original: Local,
    /// The havoc version that is the local's value at the head.
    pub at_head: Local,
    /// `(predecessor block, version)` for every definition that reaches the head from outside the loop.
    pub entries: Vec<(BlockId, Local)>,
    /// `(back-edge source block, version at its end)` for every back edge into this head.
    pub steps: Vec<(BlockId, Local)>,
}

/// The result of versioning.
#[derive(Clone, Debug)]
pub struct Versioned {
    pub cfg: Cfg,
    pub carried: Vec<Carried>,
    /// How many locals were split, and how many havocs were introduced (joins + loop heads).
    pub split: usize,
    pub havocs: usize,
    /// Exact phi nodes introduced at joins.
    pub phis: usize,
}

fn rename_text(text: &str, map: &dyn Fn(Local) -> Local) -> String {
    let b = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'_' && (i == 0 || !(b[i - 1] as char).is_alphanumeric()) && i + 1 < b.len() && b[i + 1].is_ascii_digit() {
            let mut j = i + 1;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            if let Ok(n) = text[i + 1..j].parse::<Local>() {
                out.push('_');
                out.push_str(&map(n).to_string());
                i = j;
                continue;
            }
        }
        out.push(b[i] as char);
        i += 1;
    }
    out
}

fn rename_operand(o: &Operand, map: &dyn Fn(Local) -> Local) -> Operand {
    match o {
        Operand::Copy(l) => Operand::Copy(map(*l)),
        Operand::Move(l) => Operand::Move(map(*l)),
        Operand::Projection { moved, place } => {
            let mut p = place.clone();
            p.base = place.base.map(map);
            p.text = rename_text(&place.text, map);
            Operand::Projection { moved: *moved, place: p }
        }
        other => other.clone(),
    }
}

fn is_scalar(cfg: &Cfg, l: Local) -> bool {
    let t = cfg.local_ty(l);
    t != IntTy::Unknown && t.is_signed().is_some()
}

/// Reverse post-order of the blocks reachable from the entry (the graph is acyclic).
fn topo(cfg: &Cfg) -> Vec<BlockId> {
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    let mut stack: Vec<(BlockId, Vec<BlockId>, usize)> = Vec::new();
    if cfg.block(0).is_none() {
        return order;
    }
    seen.insert(0);
    stack.push((0, cfg.block(0).map(|b| b.terminator.successors()).unwrap_or_default(), 0));
    while let Some(top) = stack.last_mut() {
        if top.2 < top.1.len() {
            let s = top.1[top.2];
            top.2 += 1;
            if cfg.block(s).is_some() && seen.insert(s) {
                let succ = cfg.block(s).map(|b| b.terminator.successors()).unwrap_or_default();
                stack.push((s, succ, 0));
            }
        } else {
            order.push(top.0);
            stack.pop();
        }
    }
    order.reverse();
    order
}

/// The natural loop of the back edges into `head` (computed on the ORIGINAL graph): the head plus every block that reaches a back-edge
/// source without passing the head.
fn loop_body(original: &Cfg, head: BlockId, sources: &[BlockId]) -> BTreeSet<BlockId> {
    let mut preds: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for b in &original.blocks {
        for s in b.terminator.successors() {
            preds.entry(s).or_default().push(b.id);
        }
    }
    let mut body: BTreeSet<BlockId> = BTreeSet::new();
    body.insert(head);
    let mut work: Vec<BlockId> = sources.to_vec();
    while let Some(b) = work.pop() {
        if body.insert(b) {
            for p in preds.get(&b).cloned().unwrap_or_default() {
                work.push(p);
            }
        }
    }
    body
}

/// Version the acyclic graph `cut` (the result of cutting `original`'s back edges `edges`). `None` when nothing needed versioning.
pub fn versioned(original: &Cfg, cut: &Cfg, edges: &[(BlockId, BlockId)]) -> Option<Versioned> {
    // ── which locals are candidates ─────────────────────────────────────────────────────────────
    let mut assigns: BTreeMap<Local, usize> = BTreeMap::new();
    let mut banned: BTreeSet<Local> = BTreeSet::new();
    for p in &cut.params {
        *assigns.entry(*p).or_default() += 1; // the caller's write
    }
    for b in &cut.blocks {
        for s in &b.statements {
            if s.rv.is_marker() {
                continue;
            }
            match (s.place, s.place_base) {
                (Some(l), _) => *assigns.entry(l).or_default() += 1,
                (None, Some(base)) => {
                    banned.insert(base); // a projected write: a partial update this model cannot split
                }
                _ => {}
            }
            if let Rvalue::Ref { place, .. } = &s.rv {
                banned.extend(place.locals());
            }
        }
        match &b.terminator {
            Terminator::Call { dest: Some(d), .. } => *assigns.entry(*d).or_default() += 1,
            Terminator::SwitchInt { on, on_place, .. } if *on_place != SwitchOn::PlainLocal => {
                banned.insert(*on);
            }
            Terminator::Drop { place: Some(l), .. } => {
                banned.insert(*l);
            }
            _ => {}
        }
    }
    let cands: BTreeSet<Local> = assigns
        .iter()
        .filter(|(l, n)| **n >= 2 && !banned.contains(l) && is_scalar(cut, **l))
        .map(|(l, _)| *l)
        .collect();
    if cands.is_empty() {
        return None;
    }

    // ── loops (on the original graph) ───────────────────────────────────────────────────────────
    let mut by_head: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for (from, to) in edges {
        by_head.entry(*to).or_default().push(*from);
    }
    let mut assigned_in_loop: BTreeMap<BlockId, BTreeSet<Local>> = BTreeMap::new();
    for (head, srcs) in &by_head {
        let body = loop_body(original, *head, srcs);
        let mut set = BTreeSet::new();
        for id in body {
            if let Some(b) = original.block(id) {
                for s in &b.statements {
                    if let Some(l) = s.place {
                        set.insert(l);
                    }
                }
                if let Terminator::Call { dest: Some(d), .. } = &b.terminator {
                    set.insert(*d);
                }
            }
        }
        assigned_in_loop.insert(*head, set);
    }

    // ── versions ────────────────────────────────────────────────────────────────────────────────
    let mut next_local: Local = cut.decls.iter().map(|d| d.local).chain(cut.params.iter().copied()).max().unwrap_or(0) + 1;
    for b in &cut.blocks {
        for s in &b.statements {
            for l in synthyrion_vmir::locals_in(&s.rvalue).into_iter().chain(synthyrion_vmir::locals_in(&s.place_text)) {
                next_local = next_local.max(l + 1);
            }
        }
    }
    let mut new_decls: Vec<Decl> = Vec::new();
    let mut fresh = |orig: Local, decls: &mut Vec<Decl>, cfg: &Cfg| -> Local {
        let l = next_local;
        next_local += 1;
        let d = cfg.decls.iter().find(|d| d.local == orig);
        decls.push(Decl { local: l, ty: d.and_then(|d| d.ty.clone()), name: d.and_then(|d| d.name.clone()) });
        l
    };

    let order = topo(cut);
    let mut preds: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for id in &order {
        if let Some(b) = cut.block(*id) {
            for s in b.terminator.successors() {
                preds.entry(s).or_default().push(*id);
            }
        }
    }
    // state: block -> local -> version at block END; `None` entry in the map = undefined on that path.
    let mut exit_state: BTreeMap<BlockId, BTreeMap<Local, Local>> = BTreeMap::new();
    let mut out_blocks: BTreeMap<BlockId, Block> = BTreeMap::new();
    let mut carried: Vec<Carried> = Vec::new();
    let mut havocs = 0usize;
    let mut phis = 0usize;
    let mut split_versions: BTreeSet<Local> = BTreeSet::new();

    for id in &order {
        let Some(b) = cut.block(*id) else { continue };
        let ps = preds.get(id).cloned().unwrap_or_default();
        let mut cur: BTreeMap<Local, Local> = BTreeMap::new();
        let mut prologue: Vec<Statement> = Vec::new();
        let is_head = by_head.contains_key(id);
        for x in &cands {
            let from_preds: Vec<Option<Local>> = ps.iter().map(|p| exit_state.get(p).and_then(|m| m.get(x)).copied()).collect();
            let defined: BTreeSet<Local> = from_preds.iter().flatten().copied().collect();
            let carried_here = is_head && assigned_in_loop.get(id).is_some_and(|s| s.contains(x));
            let initial = if cut.params.contains(x) && *id == 0 { Some(*x) } else { None };
            if carried_here {
                let h = fresh(*x, &mut new_decls, cut);
                havocs += 1;
                prologue.push(havoc(h));
                cur.insert(*x, h);
                carried.push(Carried {
                    head: *id,
                    original: *x,
                    at_head: h,
                    entries: ps.iter().filter_map(|p| exit_state.get(p).and_then(|m| m.get(x)).map(|v| (*p, *v))).collect(),
                    steps: Vec::new(),
                });
            } else if defined.len() == 1 {
                // one reaching definition (a path where the local is still undefined cannot reach a read: definite assignment)
                cur.insert(*x, *defined.iter().next().expect("len 1"));
            } else if defined.len() > 1 {
                // several definitions reach this join: an EXACT phi over the incoming edges
                let h = fresh(*x, &mut new_decls, cut);
                phis += 1;
                let pairs: Vec<(BlockId, Local)> = ps.iter().filter_map(|p| exit_state.get(p).and_then(|m| m.get(x)).map(|v| (*p, *v))).collect();
                prologue.push(phi(h, &pairs));
                cur.insert(*x, h);
            } else if let Some(v) = initial {
                cur.insert(*x, v);
            }
        }
        let read = |l: Local, cur: &BTreeMap<Local, Local>| -> Local { cur.get(&l).copied().unwrap_or(l) };
        let mut statements: Vec<Statement> = prologue;
        for s in &b.statements {
            let (rvalue, rv, renamed_place_text) = {
                let map = |l: Local| read(l, &cur);
                let rvalue = rename_text(&s.rvalue, &map);
                let rv = if rvalue == s.rvalue { s.rv.clone() } else { Rvalue::parse(&rvalue) };
                (rvalue, rv, rename_text(&s.place_text, &map))
            };
            match s.place {
                Some(x) if cands.contains(&x) && !s.rv.is_marker() => {
                    let v = fresh(x, &mut new_decls, cut);
                    split_versions.insert(v);
                    cur.insert(x, v);
                    statements.push(Statement { place: Some(v), place_base: Some(v), place_text: format!("_{v}"), rvalue, rv });
                }
                _ => {
                    let place_text = if s.place.is_some() { s.place_text.clone() } else { renamed_place_text };
                    statements.push(Statement { place: s.place, place_base: s.place_base, place_text, rvalue, rv });
                }
            }
        }
        let terminator = match &b.terminator {
            Terminator::SwitchInt { on, on_place, targets, otherwise } => {
                let map = |l: Local| read(l, &cur);
                Terminator::SwitchInt {
                    on: if *on_place == SwitchOn::PlainLocal { map(*on) } else { *on },
                    on_place: *on_place,
                    targets: targets.clone(),
                    otherwise: *otherwise,
                }
            }
            Terminator::Assert { cond, success, unwind, check } => {
                let map = |l: Local| read(l, &cur);
                Terminator::Assert {
                    cond: cond.map(map),
                    success: *success,
                    unwind: *unwind,
                    check: check.as_ref().map(|(o, e)| (rename_operand(o, &map), *e)),
                }
            }
            Terminator::Call { func, args, dest, target } => {
                let args: Vec<Option<Local>> = {
                    let map = |l: Local| read(l, &cur);
                    args.iter().map(|a| a.map(&map)).collect()
                };
                let dest = match dest {
                    Some(d) if cands.contains(d) => {
                        let v = fresh(*d, &mut new_decls, cut);
                        split_versions.insert(v);
                        cur.insert(*d, v);
                        Some(v)
                    }
                    other => *other,
                };
                Terminator::Call { func: func.clone(), args, dest, target: *target }
            }
            other => other.clone(),
        };
        // a back edge leaves this block: its version of every carried local is the loop's STEP value
        for (from, to) in edges {
            if from == id {
                for c in carried.iter_mut().filter(|c| c.head == *to) {
                    if let Some(v) = cur.get(&c.original) {
                        c.steps.push((*id, *v));
                    }
                }
            }
        }
        exit_state.insert(*id, cur);
        out_blocks.insert(*id, Block { id: *id, statements, terminator });
    }

    let mut out = cut.clone();
    for blk in out.blocks.iter_mut() {
        if let Some(nb) = out_blocks.remove(&blk.id) {
            *blk = nb;
        }
    }
    out.decls.extend(new_decls);
    // a carried local's steps come from blocks that may be visited AFTER the head in topological order: recorded above as each is processed.
    Some(Versioned { cfg: out, carried, split: cands.len(), havocs, phis })
}

fn phi(l: Local, pairs: &[(BlockId, Local)]) -> Statement {
    let text = format!("phi {}", pairs.iter().map(|(p, v)| format!("bb{p}=_{v}")).collect::<Vec<_>>().join(" "));
    Statement { place: Some(l), place_base: Some(l), place_text: format!("_{l}"), rvalue: text.clone(), rv: Rvalue::Unmodelled(text) }
}

fn havoc(l: Local) -> Statement {
    Statement { place: Some(l), place_base: Some(l), place_text: format!("_{l}"), rvalue: "havoc".to_string(), rv: Rvalue::Unmodelled("havoc".to_string()) }
}

/// The result of the invariant search.
#[derive(Clone, Debug, Default)]
pub struct SsaInvariants {
    /// `(local, max)` bounds to assume on the head versions.
    pub bounds: Vec<(Local, u128)>,
    pub lines: Vec<String>,
}

/// The inductive bound for each carried local (see the module header). `facts` are the facts the function is checked under.
///
/// Locals are solved ONE AT A TIME, each to its own fixpoint, and a bound is only assumed while proving a LATER local's step once it is FINAL:
/// every published bound is inductive given only bounds published before it, so the chain is well founded. A local whose search needs more than
/// [`PROBES_PER_LOCAL`] queries, or whose bound would exceed [`USEFUL_MAX`] (a counter that climbs to the width of its type is not bounded
/// by anything a guard did not already say), is dropped -- plain havoc -- and the others are unaffected.
pub fn invariants(v: &Versioned, name: &str, bound: Bound, target: Target, facts: &CallFacts) -> SsaInvariants {
    const PROBES_PER_LOCAL: usize = 40;
    const PROBES_PER_FUNCTION: usize = 96;
    const USEFUL_MAX: u128 = 0xFFFF;
    let mut inv = SsaInvariants::default();
    let width_of = |l: Local| -> Option<u32> {
        let it = v.cfg.local_ty(l);
        if it == IntTy::Bool || it.is_signed()? {
            return None;
        }
        let w = it.bits_for_target(target.bits())?;
        (2..=64).contains(&w).then_some(w)
    };
    let holds = |f: &CallFacts, block: BlockId, local: Local, max: u128, used: &mut usize| -> Option<bool> {
        if *used >= PROBES_PER_LOCAL {
            return None; // out of budget: neither yes nor no
        }
        *used += 1;
        Some(matches!(
            probe_exceeds(&v.cfg, bound, target, f, Probe { at: ProbeAt::LocalAt { block, local }, field: None, max }),
            Reachability::Unreachable
        ))
    };
    // smallest mask the value stays within at `block`, charging every query to `used`; None = none found within the budget
    let smallest = |f: &CallFacts, block: BlockId, local: Local, w: u32, used: &mut usize| -> Option<u128> {
        let mut out_of_budget = false;
        let r = crate::xcall::smallest_mask(w.min(17), &mut |max| match holds(f, block, local, max, used) {
            Some(b) => b,
            None => {
                out_of_budget = true;
                false
            }
        });
        if out_of_budget {
            None
        } else {
            r
        }
    };
    let mut published: Vec<(Local, u128)> = Vec::new();
    let mut spent = 0usize;
    for c in &v.carried {
        if spent >= PROBES_PER_FUNCTION {
            break; // a bound published so far is FINAL; the rest stay plain havoc
        }
        let Some(w) = width_of(c.at_head) else { continue };
        if c.entries.is_empty() || c.steps.is_empty() {
            continue;
        }
        let mut used = 0usize;
        let mut base = CallFacts { ..facts.clone() };
        base.param_max.extend(published.iter().copied());
        // BASE: every definition reaching the head from outside
        let mut k = Some(0u128);
        for (blk, ver) in &c.entries {
            let m = smallest(&base, *blk, *ver, w, &mut used);
            k = match (k, m) {
                (Some(a), Some(m)) => Some(a.max(m)),
                _ => None,
            };
        }
        let Some(mut k) = k else {
            spent += used;
            continue;
        };
        // STEP: every definition reaching a back edge, assuming the head value is within the current bound
        let mut ok = true;
        'fix: loop {
            if k > USEFUL_MAX {
                ok = false;
                break;
            }
            let mut f = base.clone();
            f.param_max.push((c.at_head, k));
            for (blk, ver) in &c.steps {
                match holds(&f, *blk, *ver, k, &mut used) {
                    Some(true) => {}
                    Some(false) => match smallest(&f, *blk, *ver, w, &mut used) {
                        Some(m) if m > k => {
                            k = m;
                            continue 'fix;
                        }
                        _ => {
                            ok = false;
                            break 'fix;
                        }
                    },
                    None => {
                        ok = false;
                        break 'fix;
                    }
                }
            }
            break;
        }
        spent += used;
        if ok {
            published.push((c.at_head, k));
            inv.bounds.push((c.at_head, k));
            inv.lines.push(format!(
                "loop-invariant {name}: local _{} at bb{} <= {k} ({} entry definition(s), {} back edge(s), each proven)",
                c.original,
                c.head,
                c.entries.len(),
                c.steps.len()
            ));
        }
    }
    inv
}

#[cfg(test)]
#[path = "ssa_tests.rs"]
mod ssa_tests;

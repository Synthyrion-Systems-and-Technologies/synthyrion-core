// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **C10 / K21 -- FACTS CARRIED ACROSS A CALL** (KERNEL-MATH-4, 2026-10-13).
//!
//! # The gap this closes
//!
//! `synthyrion_vmm::AddressSpace::{descend, step, map, translate, unmap}` index a 512-entry table with an index
//! whose `< 512` bound is the postcondition of ANOTHER function (`pml4_index` .. `pt_index`, each `& 0x1FF`).
//! The model checker gave every call's result one unconstrained value, so the bounds check was a candidate
//! panic. This module derives two kinds of fact, each PROVEN by the checker itself, and hands them to
//! `synthyrion_vcompile::path` as `CallFacts`:
//!
//! 1. **A callee SUMMARY (postcondition).** "When `f` returns, field `i` of its result is at most `2^n - 1`."
//!    Proven from `f`'s OWN body by `probe_exceeds`: *can control reach a `Return` with the result above the
//!    bound?* UNSAT is the proof. `n` is found by binary search (the claim is monotone in `n`). The summary
//!    is derived with NO preconditions, so it holds for every caller. A callee that cannot return (it
//!    panics) contributes nothing: the summary speaks only of executions that return.
//! 2. **A PRECONDITION on a PRIVATE function's parameters.** "`descend`'s `idx` is at most `2^n - 1` on
//!    entry." It is assumed while checking `descend` and DISCHARGED at every call site: the probe asks, in
//!    each caller, whether the argument can exceed the bound at the call, and the precondition is the
//!    maximum over all sites. It is only derived when the function is non-`pub`, the file declares no
//!    external `mod x;` (a child module could call a private parent item), and the number of textual uses
//!    of the name (comments and `#[cfg(test)]` code removed) equals the number of direct call sites in the
//!    MIR -- so there is no function-pointer use and no call the checker did not see.
//!
//! Neither is assumed: a fact exists only when its probe came back UNSAT. Recursive functions (a function
//! that can reach itself through in-file calls) get no fact in either direction, so the assume-guarantee
//! argument cannot be circular. Phase 1 (summaries) uses no preconditions and phase 2 (preconditions) uses
//! phase 1's summaries, so a summary never rests on a precondition.
//!
//! # Matching, and why it is exact
//!
//! A call terminator names its callee by text. A fact attaches to a call only when the text equals the
//! function's KEY exactly: a free function's own name, or `Type::method` for a method whose first
//! parameter is `self`/`&self`/`&mut self` of that type. A std function with the same last path segment
//! (`Vec::get`) therefore never matches an in-file `FrameAllocator::get`. A `const fn` has two MIR bodies
//! (runtime and CTFE); a summary is the field-wise MAXIMUM over the bodies, and every body's call sites
//! must satisfy a precondition.
//!
//! # Disclosed limits
//!
//! * Only unsigned integer results/parameters and flat tuples of them; bounds are masks `2^n - 1`.
//! * A constant argument has no local, so a parameter fed a constant at any site gets no precondition.
//! * The textual-use count strips `//` comments by a plain scan (a `//` inside a string literal only
//!   removes text, which can make a count smaller, never hide a use: the count must still equal the MIR's).
//! * Callees outside the file stay havocked, exactly as before.

use std::collections::{BTreeMap, BTreeSet};

use synthyrion_prover::{Check, Property, Verdict};
use synthyrion_vcompile::path::{probe_exceeds, CallFacts, Probe, ProbeAt, ResultFact};
use synthyrion_vcompile::{Bound, Reachability, Target};
use synthyrion_vmir::{BlockId, Cfg, IntTy, Terminator};

/// What was derived for one file, with the counted derivations spelled out.
#[derive(Clone, Debug, Default)]
pub struct FileFacts {
    /// The facts to check cfg `i` under (parallel to the extracted cfgs).
    pub per_cfg: Vec<CallFacts>,
    /// One line per derived summary and per derived precondition.
    pub lines: Vec<String>,
    /// Summaries derived.
    pub summaries: usize,
    /// Preconditions derived (one per function parameter).
    pub preconditions: usize,
    /// Struct-field invariants derived (one counted premise per field) -- see [`crate::sinv`].
    pub struct_invariants: usize,
}

/// The KEY a call site's text must equal to reach this function, or `None` when the function cannot be
/// matched exactly (a closure, a trait impl, an associated function without `self`).
pub fn fn_key(cfg: &Cfg) -> Option<String> {
    let n = cfg.name.as_str();
    if n.contains("{closure") {
        return None;
    }
    if let Some(rest) = n.strip_prefix("<impl at ") {
        let (_, method) = rest.split_once(">::")?;
        if method.contains("::") || method.contains('<') {
            return None;
        }
        let first = *cfg.params.first()?;
        let ty = cfg.decls.iter().find(|d| d.local == first)?.ty.as_deref()?;
        let ty = ty.trim().trim_start_matches("&mut ").trim_start_matches('&').trim();
        // `self`/`&self`/`&mut self` of a plain named type; anything generic is not matched.
        let named = !ty.is_empty() && ty.chars().all(|c| c.is_alphanumeric() || c == '_');
        let has_self = cfg.decls.iter().any(|d| d.local == first && d.name.as_deref() == Some("self"));
        return (named && has_self).then(|| format!("{ty}::{method}"));
    }
    // A free function: a plain identifier.
    (!n.is_empty() && n.chars().all(|c| c.is_alphanumeric() || c == '_')).then(|| n.to_string())
}

fn unsigned_width(ty: &str, target: Target) -> Option<u32> {
    let it = IntTy::parse(ty.trim());
    if it == IntTy::Bool || it.is_signed()? {
        return None;
    }
    let w = it.bits_for_target(target.bits())?;
    (2..=64).contains(&w).then_some(w)
}

fn local_ty_text(cfg: &Cfg, l: u32) -> String {
    cfg.decls.iter().find(|d| d.local == l).and_then(|d| d.ty.clone()).unwrap_or_default()
}

/// The result's shape: `(is_tuple, per-field unsigned width)`; `None` when no field is a bound-able integer.
fn result_shape(cfg: &Cfg, target: Target) -> Option<(bool, Vec<Option<u32>>)> {
    let t = local_ty_text(cfg, 0);
    let t = t.trim();
    if let Some(inner) = t.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        if inner.contains(['(', '<', '[', '&']) || inner.trim().is_empty() {
            return None;
        }
        let ws: Vec<Option<u32>> = inner.split(',').map(|x| unsigned_width(x, target)).collect();
        return ws.iter().any(Option::is_some).then_some((true, ws));
    }
    unsigned_width(t, target).map(|w| (false, vec![Some(w)]))
}

/// Smallest `2^n - 1` (n in 1..width) for which `holds` is UNSAT-proven; `None` when even the widest
/// non-trivial bound fails or the solver gives no answer.
pub(crate) fn smallest_mask(width: u32, holds: &mut dyn FnMut(u128) -> bool) -> Option<u128> {
    let mask = |n: u32| (1u128 << n) - 1;
    if width < 2 || !holds(mask(width - 1)) {
        return None;
    }
    let (mut lo, mut hi) = (1u32, width - 1);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if holds(mask(mid)) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Some(mask(lo))
}

/// Cut and premise-rewritten graph a function is judged on (provided by `loops`).
pub type Judged = Vec<Option<Cfg>>;

struct Ctx<'a> {
    cfgs: &'a [Cfg],
    graphs: &'a Judged,
    keys: Vec<Option<String>>,
    groups: BTreeMap<String, Vec<usize>>,
    /// group key -> group keys it calls directly.
    calls: BTreeMap<String, BTreeSet<String>>,
    recursive: BTreeSet<String>,
    private_closed: BTreeMap<String, bool>,
    bound: Bound,
    target: Target,
    posts: BTreeMap<String, Option<ResultFact>>,
    pres: BTreeMap<String, Vec<(usize, u128)>>,
    lines: Vec<String>,
}

#[allow(clippy::type_complexity)] // a one-off tuple/closure type; naming it would add an alias used once
fn direct_calls(cfg: &Cfg) -> Vec<(BlockId, String, Vec<Option<u32>>, Option<u32>)> {
    cfg.blocks
        .iter()
        .filter_map(|b| match &b.terminator {
            Terminator::Call { func, args, dest, .. } => Some((b.id, func.clone(), args.clone(), *dest)),
            _ => None,
        })
        .collect()
}

impl<'a> Ctx<'a> {
    fn reaches_self(&self, start: &str) -> bool {
        let mut seen = BTreeSet::new();
        let mut stack: Vec<&String> = self.calls.get(start).map(|s| s.iter().collect()).unwrap_or_default();
        while let Some(k) = stack.pop() {
            if k == start {
                return true;
            }
            if seen.insert(k.clone()) {
                if let Some(next) = self.calls.get(k) {
                    stack.extend(next.iter());
                }
            }
        }
        false
    }

    /// The facts cfg `i` is checked (and probed) under: its callees' summaries and its own preconditions.
    fn facts_for(&mut self, i: usize) -> CallFacts {
        let mut f = CallFacts::default();
        let Some(cfg) = self.cfgs.get(i) else { return f };
        let callee_keys: BTreeSet<String> = direct_calls(cfg)
            .into_iter()
            .filter(|(_, func, _, _)| self.groups.contains_key(func))
            .map(|(_, func, _, _)| func)
            .collect();
        for k in callee_keys {
            if let Some(r) = self.post_of(&k) {
                f.results.push(r);
            }
        }
        if let Some(k) = self.keys[i].clone() {
            for (pi, max) in self.pre_of(&k) {
                if let Some(l) = cfg.params.get(pi) {
                    f.param_max.push((*l, max));
                }
            }
        }
        f
    }

    /// PHASE 1: the callee's summary, with no preconditions.
    fn post_of(&mut self, key: &str) -> Option<ResultFact> {
        if let Some(r) = self.posts.get(key) {
            return r.clone();
        }
        // Mark in-progress as "none": a cycle is excluded already, this only guards re-entry.
        self.posts.insert(key.to_string(), None);
        let out = self.compute_post(key);
        self.posts.insert(key.to_string(), out.clone());
        out
    }

    fn compute_post(&mut self, key: &str) -> Option<ResultFact> {
        if self.recursive.contains(key) {
            return None;
        }
        let idxs = self.groups.get(key)?.clone();
        let (tuple, widths) = result_shape(&self.cfgs[idxs[0]], self.target)?;
        let mut fields: Vec<Option<u128>> = vec![None; widths.len()];
        for (fi, w) in widths.iter().enumerate() {
            let Some(w) = *w else { continue };
            let mut worst: Option<u128> = Some(0);
            for &i in &idxs {
                let Some(g) = self.graphs[i].as_ref() else { worst = None; break };
                // Summaries use the callee's OWN callees' summaries and NO preconditions.
                let mut facts = CallFacts::default();
                let callee_keys: BTreeSet<String> = direct_calls(g)
                    .into_iter()
                    .filter(|(_, func, _, _)| self.groups.contains_key(func))
                    .map(|(_, func, _, _)| func)
                    .collect();
                for k in callee_keys {
                    if k != key {
                        if let Some(r) = self.post_of(&k) {
                            facts.results.push(r);
                        }
                    }
                }
                let (bound, target) = (self.bound, self.target);
                let field = tuple.then_some(fi);
                let b = smallest_mask(w, &mut |max| {
                    matches!(
                        probe_exceeds(g, bound, target, &facts, Probe { at: ProbeAt::Return, field, max }),
                        Reachability::Unreachable
                    )
                });
                worst = match (worst, b) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    _ => None,
                };
                if worst.is_none() {
                    break;
                }
            }
            fields[fi] = worst;
        }
        if fields.iter().all(Option::is_none) {
            return None;
        }
        let shown: Vec<String> = fields
            .iter()
            .enumerate()
            .filter_map(|(i, f)| f.map(|m| format!("field {i} <= {m}")))
            .collect();
        self.lines.push(format!("summary {key}: {}", shown.join(", ")));
        Some(ResultFact { callee: key.to_string(), tuple, fields })
    }

    /// PHASE 2: a private function's parameter preconditions, each the maximum over every call site.
    fn pre_of(&mut self, key: &str) -> Vec<(usize, u128)> {
        if let Some(r) = self.pres.get(key) {
            return r.clone();
        }
        self.pres.insert(key.to_string(), Vec::new());
        let out = self.compute_pre(key);
        self.pres.insert(key.to_string(), out.clone());
        out
    }

    fn compute_pre(&mut self, key: &str) -> Vec<(usize, u128)> {
        if self.recursive.contains(key) || !self.private_closed.get(key).copied().unwrap_or(false) {
            return Vec::new();
        }
        let Some(idxs) = self.groups.get(key).cloned() else { return Vec::new() };
        let first = &self.cfgs[idxs[0]];
        let nparams = first.params.len();
        let widths: Vec<Option<u32>> =
            first.params.iter().map(|p| unsigned_width(&local_ty_text(first, *p), self.target)).collect();
        // Every call site in every body of every caller (the CTFE twin of a caller is a caller too).
        let mut sites: Vec<(usize, BlockId, Vec<Option<u32>>)> = Vec::new();
        for (ci, c) in self.cfgs.iter().enumerate() {
            for (b, func, args, _) in direct_calls(c) {
                if func == key {
                    sites.push((ci, b, args));
                }
            }
        }
        if sites.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (pi, w) in widths.iter().enumerate().take(nparams) {
            let Some(w) = *w else { continue };
            let mut worst: Option<u128> = Some(0);
            for (ci, b, args) in &sites {
                if args.len() != nparams || args[pi].is_none() {
                    worst = None;
                    break;
                }
                let Some(g) = self.graphs[*ci].as_ref() else { worst = None; break };
                let facts = self.facts_for(*ci);
                let (bound, target, blk, arg) = (self.bound, self.target, *b, pi);
                let m = smallest_mask(w, &mut |max| {
                    matches!(
                        probe_exceeds(g, bound, target, &facts, Probe { at: ProbeAt::CallArg { block: blk, arg }, field: None, max }),
                        Reachability::Unreachable
                    )
                });
                worst = match (worst, m) {
                    (Some(a), Some(m)) => Some(a.max(m)),
                    _ => None,
                };
                if worst.is_none() {
                    break;
                }
            }
            if let Some(m) = worst {
                self.lines.push(format!("precondition {key} param {pi} <= {m} (all {} call site(s) proven)", sites.len()));
                out.push((pi, m));
            }
        }
        out
    }
}

/// Source with `//` comments removed and everything from the first `#[cfg(test)]` line dropped.
pub(crate) fn production_text(src: &str) -> String {
    let mut out = String::new();
    for line in src.lines() {
        if line.trim_start().starts_with("#[cfg(test)]") {
            break;
        }
        out.push_str(&strip_strings(line.split("//").next().unwrap_or("")));
        out.push('\n');
    }
    out
}

/// A line with the contents of its `"..."` literals removed (a name inside a message is not a use).
/// A lone `"` (a char literal) drops the rest of the line, which can only LOWER a count -- and the count
/// must equal the MIR's exactly, so it can only refuse, never admit.
fn strip_strings(line: &str) -> String {
    let mut out = String::new();
    let mut in_str = false;
    let mut esc = false;
    for c in line.chars() {
        if in_str {
            if esc {
                esc = false;
            } else if c == '\\' {
                esc = true;
            } else if c == '"' {
                in_str = false;
            }
        } else if c == '"' {
            in_str = true;
        } else {
            out.push(c);
        }
    }
    out
}

fn word_count(text: &str, word: &str) -> usize {
    let bytes = text.as_bytes();
    let ok = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut n = 0;
    let mut from = 0;
    while let Some(at) = text[from..].find(word) {
        let s = from + at;
        let e = s + word.len();
        if (s == 0 || !ok(bytes[s - 1])) && (e >= bytes.len() || !ok(bytes[e])) {
            n += 1;
        }
        from = e;
    }
    n
}

/// A file that declares no external `mod x;` (a child module could otherwise see its private items).
pub(crate) fn closed_file(src: &str) -> bool {
    !production_text(src).lines().any(|l| {
        let t = l.trim();
        (t.starts_with("mod ") || t.starts_with("pub mod ") || t.starts_with("pub(crate) mod ")) && t.ends_with(';')
    })
}

/// Whether `method`'s name is used in `src` exactly as its definition plus `sites` direct calls, the
/// definition carries no `pub`, and the file pulls in no external module.
fn private_and_closed(src: &str, method: &str, sites: usize) -> bool {
    if !closed_file(src) {
        return false;
    }
    let text = production_text(src);
    let defs: Vec<&str> = text
        .lines()
        .filter(|l| {
            let t = l.trim_start();
            let t = t.trim_start_matches("pub ").trim_start_matches("pub(crate) ");
            let t = t.trim_start_matches("const ").trim_start_matches("unsafe ");
            t.starts_with(&format!("fn {method}(")) || t.starts_with(&format!("fn {method}<"))
        })
        .collect();
    if defs.len() != 1 || defs[0].contains("pub") {
        return false;
    }
    word_count(&text, method) == 1 + sites
}

/// Derive the facts for every cfg of a file. `src` is the file's text (for the closure check).
pub fn derive_facts(src: &str, cfgs: &[Cfg], graphs: &Judged, bound: Bound, target: Target) -> FileFacts {
    let keys: Vec<Option<String>> = cfgs.iter().map(fn_key).collect();
    let mut groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, k) in keys.iter().enumerate() {
        if let Some(k) = k {
            groups.entry(k.clone()).or_default().push(i);
        }
    }
    let mut calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (k, idxs) in &groups {
        let set = calls.entry(k.clone()).or_default();
        for &i in idxs {
            for (_, func, _, _) in direct_calls(&cfgs[i]) {
                if groups.contains_key(&func) {
                    set.insert(func);
                }
            }
        }
    }
    let mut ctx = Ctx {
        cfgs,
        graphs,
        keys,
        groups,
        calls,
        recursive: BTreeSet::new(),
        private_closed: BTreeMap::new(),
        bound,
        target,
        posts: BTreeMap::new(),
        pres: BTreeMap::new(),
        lines: Vec::new(),
    };
    let gk: Vec<String> = ctx.groups.keys().cloned().collect();
    for k in &gk {
        if ctx.reaches_self(k) {
            ctx.recursive.insert(k.clone());
        }
    }
    // The textual-use gate: call sites counted from the FIRST body of each calling group only (the CTFE
    // twin of a `const fn` repeats its calls), plus every unkeyed body (closures are single bodies).
    for k in &gk {
        let mut sites = 0usize;
        let mut counted: BTreeSet<&String> = BTreeSet::new();
        for (ci, c) in cfgs.iter().enumerate() {
            let owner = ctx.keys[ci].as_ref();
            if let Some(o) = owner {
                if !counted.insert(o) {
                    continue;
                }
            }
            sites += direct_calls(c).iter().filter(|(_, f, _, _)| f == k).count();
        }
        let method = k.rsplit("::").next().unwrap_or(k);
        let ok = private_and_closed(src, method, sites) && !k.is_empty();
        ctx.private_closed.insert(k.clone(), ok);
    }
    let mut per_cfg = Vec::with_capacity(cfgs.len());
    for i in 0..cfgs.len() {
        per_cfg.push(ctx.facts_for(i));
    }
    let mut lines = std::mem::take(&mut ctx.lines);
    lines.sort();
    lines.dedup();
    let summaries = lines.iter().filter(|l| l.starts_with("summary ")).count();
    let preconditions = lines.iter().filter(|l| l.starts_with("precondition ")).count();
    FileFacts { per_cfg, lines, summaries, preconditions, struct_invariants: 0 }
}

/// Re-run a panic-freedom check without facts, to learn whether a proof NEEDED them.
pub fn proven_without_facts(cfg: &Cfg, bound: Bound, target: Target) -> bool {
    matches!(Check::run(cfg, Property::PanicFree, bound, target).verdict, Verdict::Proven)
}

#[cfg(test)]
#[path = "xcall_tests.rs"]
mod xcall_tests;

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! BOUNDED MODEL CHECKING OF COUNTED `for` LOOPS (VALPARITY-N, 2026-10-18; Kani-parity capability 4, fixtures `loop_counted` and
//! `loop_array_in_bounds`).
//!
//! # The gap
//!
//! A loop is, to the data encoder, a local assigned many times. `loops::cut_back_edges` handles it with the weakest possible induction
//! hypothesis (every carried local may hold anything), which is exact for `while i < n { i += 1 }` and hopeless for
//! `for i in 0..10 { s += i }`: with `s` free, `s + i` can overflow, so the checker said CANDIDATE where real Kani, which unrolls the ten
//! iterations, proves it.
//!
//! # The method: unroll exactly, then let the existing SSA and prover do the rest
//!
//! For one shape only, the one `for i in A..B` compiles to with constant `A` and `B`,
//!
//! ```text
//!   I0: _4 = Range { start: const A, end: const B };  _3 = into_iter(move _4) -> I1
//!   I1: _5 = move _3;  goto H
//!   H : _7 = &mut _5;  _6 = Range::next(copy _7) -> D
//!   D : _8 = discriminant(_6);  switchInt(move _8) -> [0: EXIT, 1: BODY, otherwise: UNREACHABLE]
//!   BODY: _9 = copy ((_6 as Some).0);  ...  goto H
//! ```
//!
//! the trip count is exactly `B - A`. The loop is replaced by that many copies of the body, copy `k` starting with `_9 = const (A + k)`,
//! the last copy leaving to EXIT; the iterator, `next` and the discriminant switch disappear. The result is ACYCLIC, so
//! `ssa::versioned` splits every multiply-assigned local into versions with exact phi nodes and the prover checks every copy's
//! overflow and bounds checks against concrete values. Nothing is cut, havocked or assumed about the carried locals: this is an
//! exact bounded model check with the unwinding assertion discharged by construction (the trip count is the bound).
//!
//! # The premise, counted
//!
//! `Range<T>::next` yields `start, start+1, ..` while `start < end` (std's documented behaviour, for the primitive integers). That is
//! assumed, not proven, and every unrolled loop is counted as one premise in the result.
//!
//! # What it refuses (every refusal leaves the function exactly as it was: CANDIDATE, never a guess)
//!
//! A bound that is not a constant, `..=` ranges, a trip count above [`MAX_TRIPS`], any use of the iterator or its option outside the
//! recognised statements, a body with a `break` (a second way out), a body block entered from anywhere but inside the body, and any
//! type but the primitive integers.
use synthyrion_kmath::loops::{back_edges, FnResult};
use synthyrion_kmath::ssa;
use synthyrion_prover::{Check, Property, Verdict};
use synthyrion_vcompile::path::CallFacts;
use synthyrion_vcompile::{Bound, Target};
use synthyrion_vmir::{Block, BlockId, Cfg, Decl, Local, Operand, Place, Statement, SwitchOn, Terminator};
use std::collections::{BTreeMap, BTreeSet};

/// The largest trip count unrolled. Past it the loop is left to the cut-graph method.
pub const MAX_TRIPS: i128 = 64;

/// A statement built by parsing one line of MIR through the real parser.
fn statement(text: &str) -> Statement {
    let mir = format!("fn t() -> () {{\n    bb0: {{\n        {text};\n        return;\n    }}\n}}\n");
    synthyrion_vmir::parse(&mir).into_iter().next().and_then(|c| c.blocks.into_iter().next()).and_then(|b| b.statements.into_iter().next()).expect("a statement line parses")
}

fn preds_of(cfg: &Cfg, id: BlockId) -> Vec<BlockId> {
    let mut v = Vec::new();
    for b in &cfg.blocks {
        for s in b.terminator.successors() {
            if s == id {
                v.push(b.id);
            }
        }
    }
    v
}

/// Whether the text of `s` mentions local `_n` as a whole token.
fn mentions(text: &str, n: Local) -> bool {
    let pat = format!("_{n}");
    let mut from = 0;
    while let Some(i) = text[from..].find(&pat) {
        let at = from + i;
        let before_ok = at == 0 || !text[..at].chars().next_back().is_some_and(|c| c.is_alphanumeric() || c == '_');
        let after = at + pat.len();
        let after_ok = !text[after..].starts_with(|c: char| c.is_ascii_digit());
        if before_ok && after_ok {
            return true;
        }
        from = after;
    }
    false
}

fn terminator_mentions(t: &Terminator, n: Local) -> bool {
    match t {
        Terminator::SwitchInt { on, .. } => *on == n,
        Terminator::Call { args, dest, .. } => args.iter().flatten().any(|a| *a == n) || *dest == Some(n),
        Terminator::Assert { cond, .. } => *cond == Some(n),
        Terminator::Drop { place, .. } => *place == Some(n),
        _ => false,
    }
}

fn block_mentions(b: &Block, n: Local) -> bool {
    b.statements.iter().any(|s| mentions(&s.rvalue, n) || mentions(&s.place_text, n)) || terminator_mentions(&b.terminator, n)
}

/// `0_u32` / `-3_i32` -> (value, suffix).
fn parse_const(text: &str) -> Option<(i128, String)> {
    let t = text.trim().trim_end_matches('}').trim().trim_end_matches(',').trim();
    let (num, suffix) = t.rsplit_once('_')?;
    Some((num.trim().parse().ok()?, suffix.to_string()))
}

fn field_const(rvalue: &str, field: &str) -> Option<(i128, String)> {
    let key = format!("{field}: const ");
    let rest = &rvalue[rvalue.find(&key)? + key.len()..];
    let end = rest.find([',', ' ', '}']).unwrap_or(rest.len());
    parse_const(&rest[..end])
}

const INT_SUFFIXES: [&str; 12] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];

/// `text` with every `_N` token for which `map` answers `Some(M)` rewritten to `_M`.
fn rename_text(text: &str, map: &dyn Fn(Local) -> Option<Local>) -> String {
    let b = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < b.len() {
        let boundary = i == 0 || !(b[i - 1] as char).is_alphanumeric() && b[i - 1] != b'_';
        if b[i] == b'_' && boundary && i + 1 < b.len() && b[i + 1].is_ascii_digit() {
            let mut j = i + 1;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            if let Ok(n) = text[i + 1..j].parse::<Local>() {
                out.push('_');
                out.push_str(&map(n).unwrap_or(n).to_string());
                i = j;
                continue;
            }
        }
        out.push(b[i] as char);
        i += 1;
    }
    out
}

fn rename_statement(s: &Statement, map: &dyn Fn(Local) -> Option<Local>) -> Statement {
    if s.place_text.is_empty() {
        return statement(&rename_text(&s.rvalue, map));
    }
    statement(&format!("{} = {}", rename_text(&s.place_text, map), rename_text(&s.rvalue, map)))
}

fn rename_place(p: &Place, map: &dyn Fn(Local) -> Option<Local>) -> Place {
    Place { base: p.base.map(|b| map(b).unwrap_or(b)), field: p.field, text: rename_text(&p.text, map) }
}

fn rename_operand(o: &Operand, map: &dyn Fn(Local) -> Option<Local>) -> Operand {
    match o {
        Operand::Copy(l) => Operand::Copy(map(*l).unwrap_or(*l)),
        Operand::Move(l) => Operand::Move(map(*l).unwrap_or(*l)),
        Operand::Projection { moved, place } => Operand::Projection { moved: *moved, place: rename_place(place, map) },
        other => other.clone(),
    }
}

/// `None` when the terminator reads a renamed local in a way that cannot be rewritten faithfully (a projected switch).
fn rename_terminator(t: &Terminator, map: &dyn Fn(Local) -> Option<Local>) -> Option<Terminator> {
    let m = |l: Local| map(l).unwrap_or(l);
    Some(match t {
        Terminator::SwitchInt { on, on_place, targets, otherwise } => {
            if !on_place.is_the_value() && map(*on).is_some() {
                return None;
            }
            Terminator::SwitchInt { on: m(*on), on_place: *on_place, targets: targets.clone(), otherwise: *otherwise }
        }
        Terminator::Call { func, args, dest, target } => Terminator::Call {
            func: func.clone(),
            args: args.iter().map(|a| a.map(m)).collect(),
            dest: dest.map(m),
            target: *target,
        },
        Terminator::Assert { cond, success, unwind, check } => Terminator::Assert {
            cond: cond.map(m),
            success: *success,
            unwind: *unwind,
            check: check.as_ref().map(|(op, v)| (rename_operand(op, map), *v)),
        },
        Terminator::Drop { place, target, unwind } => Terminator::Drop { place: place.map(m), target: *target, unwind: *unwind },
        other => other.clone(),
    })
}

/// One recognised counted loop.
struct Loop {
    init_goto: BlockId,
    init_call: BlockId,
    head: BlockId,
    discr: BlockId,
    unreachable: BlockId,
    exit: BlockId,
    body: BlockId,
    region: BTreeSet<BlockId>,
    start: i128,
    trips: i128,
    ty: String,
    item: Option<Local>,
    iter: Local,
    opt: Local,
}

fn recognise(cfg: &Cfg) -> Option<Loop> {
    for h in &cfg.blocks {
        let Terminator::Call { func, args, dest: Some(opt), target: Some(d_id) } = &h.terminator else { continue };
        let opt = *opt;
        if !func.contains(" as Iterator>::next") || !func.trim_start_matches('<').starts_with("std::ops::Range<") {
            continue;
        }
        let ty = func.trim_start_matches('<').trim_start_matches("std::ops::Range<").split('>').next()?.to_string();
        if !INT_SUFFIXES.contains(&ty.as_str()) {
            continue;
        }
        let Some(Some(r)) = args.first().copied() else { continue };
        // H: `r = &mut it`, nothing else
        let [hs] = h.statements.as_slice() else { continue };
        let Some(iter) = hs.rvalue.trim().strip_prefix("&mut _").and_then(|n| n.parse::<Local>().ok()) else { continue };
        if hs.place != Some(r) {
            continue;
        }
        // D: `d = discriminant(opt)`; switch [0: EXIT, 1: BODY, otherwise: UNREACHABLE]
        let d = cfg.block(*d_id)?;
        let [ds] = d.statements.as_slice() else { continue };
        let Some(dl) = ds.place else { continue };
        if ds.rvalue.trim() != format!("discriminant(_{opt})") {
            continue;
        }
        let Terminator::SwitchInt { on, on_place: SwitchOn::PlainLocal, targets, otherwise } = &d.terminator else { continue };
        if *on != dl {
            continue;
        }
        let ([(0, exit), (1, body)], u) = (targets.as_slice(), *otherwise) else { continue };
        if !matches!(cfg.block(u)?.terminator, Terminator::Diverge("unreachable")) {
            continue;
        }
        // the entry: exactly one non-loop predecessor of H, a plain goto from I1
        let preds = preds_of(cfg, h.id);
        let region = region_of(cfg, *body, h.id)?;
        let outside: Vec<BlockId> = preds.iter().copied().filter(|p| !region.contains(p)).collect();
        let [i1_id] = outside.as_slice() else { continue };
        let i1 = cfg.block(*i1_id)?;
        if !matches!(i1.terminator, Terminator::Goto(t) if t == h.id) {
            continue;
        }
        // I1: `it = move tmp`, tmp = result of into_iter in I0 of a constant Range
        let [is] = i1.statements.as_slice() else { continue };
        if is.place != Some(iter) {
            continue;
        }
        let tmp = is.rvalue.trim().strip_prefix("move _").and_then(|n| n.parse::<Local>().ok())?;
        let i0_preds = preds_of(cfg, *i1_id);
        let [i0_id] = i0_preds.as_slice() else { continue };
        let i0 = cfg.block(*i0_id)?;
        let Terminator::Call { func: f0, args: a0, dest: Some(t0), target: Some(t1) } = &i0.terminator else { continue };
        if !f0.contains("as IntoIterator>::into_iter") || *t0 != tmp || *t1 != *i1_id {
            continue;
        }
        let Some(Some(range_local)) = a0.first().copied() else { continue };
        let Some(rs) = i0.statements.iter().rev().find(|s| s.place_base == Some(range_local)) else { continue };
        if rs.place != Some(range_local) || !rs.rvalue.contains("Range::<") {
            continue;
        }
        let ((a, ta), (b, tb)) = (field_const(&rs.rvalue, "start")?, field_const(&rs.rvalue, "end")?);
        if ta != ty || tb != ty {
            continue;
        }
        let trips = (b - a).max(0);
        if trips > MAX_TRIPS {
            continue;
        }
        // the body: first statement reads the item out of the option; the iterator, its borrow, the option and the
        // discriminant are mentioned nowhere else in the function
        let bb = cfg.block(*body)?;
        // `for i in ..` reads the item out of the option in the body's first statement; `for _ in ..` reads nothing
        let item = bb
            .statements
            .first()
            .filter(|s| s.rvalue.trim().starts_with(&format!("copy ((_{opt} as Some).0")))
            .and_then(|s| s.place);
        let allowed_head_d = [h.id, *d_id];
        let mut clean = true;
        for blk in &cfg.blocks {
            for n in [iter, opt, dl, r] {
                let own = allowed_head_d.contains(&blk.id) || blk.id == *i1_id || blk.id == *i0_id;
                let skip_first = blk.id == *body && item.is_some();
                let stmts = blk.statements.iter().skip(usize::from(skip_first));
                let hit = stmts.clone().any(|s| mentions(&s.rvalue, n) || mentions(&s.place_text, n)) || (!own && terminator_mentions(&blk.terminator, n));
                if hit && !own {
                    clean = false;
                }
            }
        }
        if !clean || region.contains(exit) || region.contains(&u) || region.contains(d_id) || region.contains(&h.id) {
            continue;
        }
        // the iterator/tmp locals appear in I0/I1/H/D only
        if cfg.blocks.iter().any(|blk| ![h.id, *i0_id, *i1_id].contains(&blk.id) && block_mentions(blk, iter)) {
            continue;
        }
        return Some(Loop { init_goto: *i1_id, init_call: *i0_id, head: h.id, discr: *d_id, unreachable: u, exit: *exit, body: *body, region, start: a, trips, ty, item, iter, opt });
    }
    None
}

/// Blocks reachable from `entry` without passing through `head`; `None` when one of them is entered from outside the set (other
/// than `entry` from the discriminant switch) -- a second way into the loop body.
fn region_of(cfg: &Cfg, entry: BlockId, head: BlockId) -> Option<BTreeSet<BlockId>> {
    let mut seen = BTreeSet::new();
    let mut stack = vec![entry];
    while let Some(b) = stack.pop() {
        if b == head || !seen.insert(b) {
            continue;
        }
        stack.extend(cfg.block(b)?.terminator.successors());
    }
    for b in &seen {
        if *b == entry {
            continue;
        }
        if preds_of(cfg, *b).iter().any(|p| !seen.contains(p)) {
            return None;
        }
    }
    Some(seen)
}

fn retarget(t: &mut Terminator, map: &dyn Fn(BlockId) -> BlockId) {
    match t {
        Terminator::Goto(b) => *b = map(*b),
        Terminator::SwitchInt { targets, otherwise, .. } => {
            for (_, b) in targets.iter_mut() {
                *b = map(*b);
            }
            *otherwise = map(*otherwise);
        }
        Terminator::Call { target: Some(b), .. } => *b = map(*b),
        Terminator::Call { target: None, .. } => {}
        Terminator::Assert { success, unwind, .. } => {
            *success = map(*success);
            if let Some(u) = unwind {
                *u = map(*u);
            }
        }
        Terminator::Drop { target, unwind, .. } => {
            *target = map(*target);
            if let Some(u) = unwind {
                *u = map(*u);
            }
        }
        _ => {}
    }
}

/// Replace one recognised loop by its exact unrolling. `None` when nothing is recognised.
pub fn unroll_one(cfg: &Cfg) -> Option<Cfg> {
    let l = recognise(cfg)?;
    let mut out = cfg.clone();
    let mut next_id = cfg.blocks.iter().map(|b| b.id).max().unwrap_or(0) + 1;
    // copy k's id for each region block
    let mut copies: Vec<BTreeMap<BlockId, BlockId>> = Vec::new();
    for _ in 0..l.trips {
        let mut m = BTreeMap::new();
        for b in &l.region {
            m.insert(*b, next_id);
            next_id += 1;
        }
        copies.push(m);
    }
    let entry_of = |k: usize| -> BlockId {
        if k < copies.len() {
            copies[k][&l.body]
        } else {
            l.exit
        }
    };
    // Locals written inside the body and mentioned nowhere outside it are per-iteration temporaries (the overflow pair of `s += i`, the item).
    // Each copy gets its own, so no local is assigned once per copy -- which the data encoder would leave free. Locals that live across the
    // loop (the accumulator) keep their name; `ssa::versioned` versions those.
    let removed: BTreeSet<BlockId> = l.region.iter().copied().chain([l.head, l.discr, l.unreachable, l.init_goto]).collect();
    let mut written: BTreeSet<Local> = BTreeSet::new();
    for b in &l.region {
        let blk = cfg.block(*b)?;
        written.extend(blk.statements.iter().filter_map(|s| s.place_base));
        if let Terminator::Call { dest: Some(d), .. } = &blk.terminator {
            written.insert(*d);
        }
    }
    let temps: BTreeSet<Local> = written
        .into_iter()
        .filter(|w| !cfg.params.contains(w) && !cfg.blocks.iter().any(|blk| !removed.contains(&blk.id) && !l.region.contains(&blk.id) && block_mentions(blk, *w)))
        .collect();
    let mut next_local = cfg
        .decls
        .iter()
        .map(|d| d.local)
        .chain(cfg.blocks.iter().flat_map(|b| b.statements.iter().filter_map(|s| s.place_base)))
        .max()
        .unwrap_or(0)
        + 1;
    let mut new_blocks = Vec::new();
    for (k, m) in copies.iter().enumerate() {
        let mut lm: BTreeMap<Local, Local> = BTreeMap::new();
        for w in &temps {
            lm.insert(*w, next_local);
            if let Some(d) = cfg.decls.iter().find(|d| d.local == *w) {
                out.decls.push(Decl { local: next_local, ty: d.ty.clone(), name: None });
            }
            next_local += 1;
        }
        let map = |x: Local| lm.get(&x).copied();
        for b in &l.region {
            let orig = cfg.block(*b).expect("region block exists");
            let mut nb = Block {
                id: m[b],
                statements: orig.statements.iter().map(|s| rename_statement(s, &map)).collect(),
                terminator: rename_terminator(&orig.terminator, &map)?,
            };
            if let (true, Some(item)) = (*b == l.body, l.item) {
                let item = lm.get(&item).copied().unwrap_or(item);
                nb.statements[0] = statement(&format!("_{item} = const {}_{}", l.start + k as i128, l.ty));
            }
            retarget(&mut nb.terminator, &|t| if t == l.head { entry_of(k + 1) } else { m.get(&t).copied().unwrap_or(t) });
            new_blocks.push(nb);
        }
    }
    // the entry now goes straight to copy 0 (or the exit when the range is empty); `into_iter` and the move into the iterator local are gone
    let init_target = entry_of(0);
    let i0 = out.blocks.iter_mut().find(|b| b.id == l.init_call)?;
    i0.terminator = Terminator::Goto(init_target);
    // the iterator machinery and the original region are gone
    out.blocks.retain(|b| !removed.contains(&b.id));
    out.blocks.extend(new_blocks);
    let _ = (l.opt, l.iter);
    Some(out)
}

/// Unroll every recognised loop (innermost-first is not needed: only whole counted loops with no nested loop in the region are
/// recognised, because a nested loop's back edge makes `region_of` see a block entered from inside only -- so a nested counted loop
/// is unrolled on a later pass, once the outer region has become straight-line copies).
pub fn unroll_all(cfg: &Cfg) -> Option<(Cfg, usize)> {
    let mut cur = cfg.clone();
    let mut n = 0;
    while let Some(next) = unroll_one(&cur) {
        cur = next;
        n += 1;
        if n > 16 {
            return None;
        }
    }
    (n > 0).then_some((cur, n))
}

/// The verdict on `cfg` after exact unrolling, or `None` when nothing was recognised or the unrolled graph is not proven.
pub fn prove_by_unrolling(cfg: &Cfg, premise_ok: bool) -> Option<FnResult> {
    prove_and_keep(cfg, premise_ok).map(|(r, _)| r)
}

/// [`prove_by_unrolling`], with the unrolled graph the proof was drawn on.
pub fn prove_and_keep(cfg: &Cfg, premise_ok: bool) -> Option<(FnResult, Cfg)> {
    let (un, loops) = unroll_all(cfg)?;
    if !back_edges(&un).is_empty() {
        return None; // a loop of another shape remains
    }
    let g = if premise_ok { synthyrion_kmath::loops::discharge_compiler_unreachable(&synthyrion_kmath::loops::discharge_impossible_arms(&un).0).0 } else { un.clone() };
    let checked = ssa::versioned(&un, &g, &[]).map(|v| v.cfg).unwrap_or(g);
    let r = Check::run_with_facts(&checked, Property::PanicFree, Bound::default(), Target::host(), &CallFacts::default());
    match r.verdict {
        Verdict::Proven => Some((FnResult::Proven { premises: loops }, un)),
        other => {
            if std::env::var("VPN_DEBUG").is_ok() {
                eprintln!("UNROLL-DEBUG {}: {other:?} regime={}", cfg.name, r.regime.describe());
            }
            None
        }
    }
}

// ── STD MODELS: a local `Box` and a local `Vec` (Kani-parity capability 7, fixtures `box_deref` and `vec_push_then_index`) ────────────────

fn decl_ty(cfg: &Cfg, local: Local) -> Option<&str> {
    cfg.decls.iter().find(|d| d.local == local).and_then(|d| d.ty.as_deref())
}

/// How many times each local is assigned in the whole function (statements, call destinations, parameters).
fn assign_counts(cfg: &Cfg) -> BTreeMap<Local, usize> {
    let mut m: BTreeMap<Local, usize> = BTreeMap::new();
    for p in &cfg.params {
        *m.entry(*p).or_default() += 1;
    }
    for b in &cfg.blocks {
        for s in &b.statements {
            if let Some(l) = s.place_base {
                *m.entry(l).or_default() += 1;
            }
        }
        if let Terminator::Call { dest: Some(d), .. } = &b.terminator {
            *m.entry(*d).or_default() += 1;
        }
    }
    m
}

/// Alignment of the primitive types on the 64-bit hosts the checker targets.
fn align_of_primitive(ty: &str) -> Option<u128> {
    Some(match ty {
        "u8" | "i8" | "bool" => 1,
        "u16" | "i16" => 2,
        "u32" | "i32" | "f32" | "char" => 4,
        "u64" | "i64" | "usize" | "isize" | "f64" => 8,
        "u128" | "i128" => 16,
        _ => return None,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fact {
    /// The pointer inside a `Box<T>`; the payload is `align_of::<T>()`.
    Ptr(u128),
    /// That pointer's address as an integer.
    Addr(u128),
    /// `address & mask`.
    Masked(u128, u128),
    True,
    False,
}

fn operand_local(arg: &str) -> Option<Local> {
    let t = arg.trim().strip_prefix("copy ").or_else(|| arg.trim().strip_prefix("move "))?;
    t.trim().strip_prefix('_')?.parse().ok()
}

/// `Op(a, b)` -> ("Op", ["a", "b"]).
fn call_form(rv: &str) -> Option<(&str, Vec<&str>)> {
    let t = rv.trim();
    let open = t.find('(')?;
    let inner = t[open + 1..].strip_suffix(')')?;
    Some((&t[..open], inner.split(", ").collect()))
}

/// **A `Box` holds a non-null, aligned pointer.** rustc inserts a null check and an alignment check before it reads through a raw pointer
/// (`*b` on a `Box<u32>` lowers to `copy (*_3)` behind two asserts on the box's own pointer). The invariant of `Box<T>` for a sized
/// primitive `T` is exactly what those two asserts test, and a file that forbids `unsafe` cannot build a `Box` that breaks it. Each
/// assert whose condition is computed ONLY from a `Box`'s pointer, an `&`-mask equal to `align_of::<T>() - 1` and a comparison with zero is
/// discharged (the terminator becomes a goto to its success edge) and COUNTED. A pointer that does not come from a `Box` local is never
/// touched, and neither is any other assert.
pub fn discharge_box_checks(cfg: &Cfg) -> Option<(Cfg, usize)> {
    let counts = assign_counts(cfg);
    let mut facts: BTreeMap<Local, Fact> = BTreeMap::new();
    for _ in 0..8 {
        let before = facts.len();
        for b in &cfg.blocks {
            for s in &b.statements {
                let Some(p) = s.place else { continue };
                if counts.get(&p) != Some(&1) || facts.contains_key(&p) {
                    continue;
                }
                let rv = s.rvalue.trim();
                let fact = if let Some(rest) = rv.strip_prefix("copy ((_") {
                    // copy ((_2.0: std::ptr::Unique<u32>).0: std::ptr::NonNull<u32>) as *const u32 (Transmute)
                    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
                    let boxed = digits.parse::<Local>().ok().and_then(|bl| decl_ty(cfg, bl)).and_then(|t| t.strip_prefix("std::boxed::Box<")?.strip_suffix('>'));
                    match boxed {
                        Some(t) if rv.ends_with("(Transmute)") && rv.contains(".0: std::ptr::NonNull<") => align_of_primitive(t).map(Fact::Ptr),
                        _ => None,
                    }
                } else if let Some(x) = rv.strip_suffix(" as usize (Transmute)").and_then(operand_local) {
                    match facts.get(&x) {
                        Some(Fact::Ptr(a)) | Some(Fact::Addr(a)) => Some(Fact::Addr(*a)),
                        _ => None,
                    }
                } else if let Some(x) = rv.strip_suffix(" as *const () (PtrToPtr)").and_then(operand_local) {
                    match facts.get(&x) {
                        Some(Fact::Ptr(a)) => Some(Fact::Ptr(*a)),
                        _ => None,
                    }
                } else if let Some((op, args)) = call_form(rv) {
                    match (op, args.as_slice()) {
                        ("BitAnd", [a, m]) => {
                            let mask = m.trim().strip_prefix("const ").and_then(parse_const).map(|(v, _)| v as u128);
                            match (operand_local(a).and_then(|l| facts.get(&l).copied()), mask) {
                                (Some(Fact::Addr(al)), Some(m)) => Some(Fact::Masked(m, al)),
                                _ => None,
                            }
                        }
                        ("Eq", [a, z]) if z.trim() == "const 0_usize" => match operand_local(a).and_then(|l| facts.get(&l).copied()) {
                            Some(Fact::Masked(m, al)) if m + 1 == al => Some(Fact::True),
                            Some(Fact::Addr(_)) => Some(Fact::False),
                            _ => None,
                        },
                        ("Not", [a]) => match operand_local(a).and_then(|l| facts.get(&l).copied()) {
                            Some(Fact::False) => Some(Fact::True),
                            Some(Fact::True) => Some(Fact::False),
                            _ => None,
                        },
                        _ => None,
                    }
                } else {
                    None
                };
                if let Some(f) = fact {
                    facts.insert(p, f);
                }
            }
        }
        if facts.len() == before {
            break;
        }
    }
    let mut out = cfg.clone();
    let mut n = 0;
    for b in out.blocks.iter_mut() {
        if let Terminator::Assert { success, check: Some((op, expected)), .. } = &b.terminator {
            let l = match op {
                Operand::Copy(l) | Operand::Move(l) => *l,
                _ => continue,
            };
            let proven = matches!((facts.get(&l), expected), (Some(Fact::True), true) | (Some(Fact::False), false));
            if proven {
                b.terminator = Terminator::Goto(*success);
                n += 1;
            }
        }
    }
    (n > 0).then_some((out, n))
}

/// **A local `Vec` counts its pushes.** For a `Vec` local that is built by the constant aggregate `Vec { .., len: const N }`, mentioned
/// only through its `len` field, `&mut` borrows that feed nothing but `Vec::push`/`push_mut`, and a drop, the `len` field becomes an ordinary
/// `usize` local `L`: initialised to `N`, incremented by one at each push, read wherever `(v.1: usize)` was read. The index assert behind
/// `v[0]` then asks about `L`, which the path-sensitive prover knows exactly. Counted premise: `push` adds exactly one to `len` (and its
/// capacity-overflow panic is unreachable below `isize::MAX` elements). Any other use of the vector or of a borrow of it (`clear`, `len()`
/// through `&v`, passing it away) and the model does not apply: the function stays as it was.
pub fn model_local_vec_len(cfg: &Cfg) -> Option<(Cfg, usize)> {
    let counts = assign_counts(cfg);
    let mut out = cfg.clone();
    let mut applied = 0;
    let mut next_local = cfg.decls.iter().map(|d| d.local).chain(cfg.blocks.iter().flat_map(|b| b.statements.iter().filter_map(|s| s.place_base))).max().unwrap_or(0) + 1;
    let vecs: Vec<Local> = cfg.decls.iter().filter(|d| d.ty.as_deref().is_some_and(|t| t.starts_with("std::vec::Vec<"))).map(|d| d.local).collect();
    for v in vecs {
        if counts.get(&v) != Some(&1) {
            continue;
        }
        // the initialiser
        let Some((ib, ii)) = cfg.blocks.iter().find_map(|b| b.statements.iter().position(|s| s.place == Some(v)).map(|i| (b.id, i))) else { continue };
        let init = &cfg.block(ib)?.statements[ii];
        if !init.rvalue.trim().starts_with("Vec::<") {
            continue;
        }
        let Some((n0, ty)) = field_const(&init.rvalue, "len") else { continue };
        if ty != "usize" || n0 < 0 {
            continue;
        }
        // audit every mention of the vector and collect the borrows
        let proj_len = format!("(_{v}.1: usize)");
        let mut ok = true;
        let mut refs: BTreeSet<Local> = BTreeSet::new();
        for b in &cfg.blocks {
            for (si, s) in b.statements.iter().enumerate() {
                if b.id == ib && si == ii {
                    continue;
                }
                if !mentions(&s.rvalue, v) && !mentions(&s.place_text, v) {
                    continue;
                }
                if s.rvalue.trim() == format!("&mut _{v}") {
                    match s.place {
                        Some(r) if counts.get(&r) == Some(&1) => {
                            refs.insert(r);
                        }
                        _ => ok = false,
                    }
                } else if mentions(&s.place_text, v) {
                    ok = false; // a write into the vector other than through push
                } else {
                    // every remaining mention must be a field projection `_v.k` (the len read is replaced below)
                    let rest = s.rvalue.replace(&proj_len, "LEN");
                    let needle = format!("_{v}");
                    let mut from = 0;
                    while let Some(i) = rest[from..].find(&needle) {
                        let at = from + i + needle.len();
                        let boundary_before = from + i == 0 || !rest[..from + i].ends_with(|c: char| c.is_alphanumeric() || c == '_');
                        let digit_after = rest[at..].starts_with(|c: char| c.is_ascii_digit());
                        if boundary_before && !digit_after && !rest[at..].starts_with('.') {
                            ok = false;
                        }
                        from = at;
                    }
                }
            }
            match &b.terminator {
                Terminator::Drop { place: Some(p), .. } if *p == v => {}
                t if terminator_mentions(t, v) => ok = false,
                _ => {}
            }
        }
        if !ok {
            continue;
        }
        // the borrows feed only pushes
        let is_push = |f: &str| f.contains("Vec::<") && (f.trim_end().ends_with("::push") || f.trim_end().ends_with("::push_mut"));
        let mut push_blocks: Vec<BlockId> = Vec::new();
        for b in &cfg.blocks {
            for r in &refs {
                if b.statements.iter().any(|s| s.place != Some(*r) && (mentions(&s.rvalue, *r) || mentions(&s.place_text, *r))) {
                    ok = false;
                }
                match &b.terminator {
                    Terminator::Call { func, args, dest, target: Some(_) } if args.iter().flatten().any(|a| a == r) => {
                        let single_first = args.first().copied().flatten() == Some(*r) && args.iter().flatten().filter(|a| *a == r).count() == 1;
                        if is_push(func) && single_first {
                            // the call's result (a reference to the pushed element) must be unused
                            if let Some(d) = dest {
                                let used = cfg.blocks.iter().any(|x| {
                                    x.statements.iter().any(|s| s.place != Some(*d) && (mentions(&s.rvalue, *d) || mentions(&s.place_text, *d)))
                                        || (x.id != b.id && terminator_mentions(&x.terminator, *d))
                                });
                                if used || counts.get(d) != Some(&1) {
                                    ok = false;
                                }
                            }
                            push_blocks.push(b.id);
                        } else {
                            ok = false;
                        }
                    }
                    t if terminator_mentions(t, *r) => ok = false,
                    _ => {}
                }
            }
        }
        if !ok {
            continue;
        }
        // rewrite
        let l = next_local;
        next_local += 1;
        out.decls.push(Decl { local: l, ty: Some("usize".to_string()), name: None });
        for b in out.blocks.iter_mut() {
            let mut stmts: Vec<Statement> = Vec::new();
            for (si, s) in b.statements.iter().enumerate() {
                if s.rvalue.contains(&proj_len) {
                    let rv = s.rvalue.replace(&proj_len, &format!("_{l}"));
                    stmts.push(statement(&if s.place_text.is_empty() { rv } else { format!("{} = {rv}", s.place_text) }));
                } else {
                    stmts.push(s.clone());
                }
                if b.id == ib && si == ii {
                    stmts.push(statement(&format!("_{l} = const {n0}_usize")));
                }
            }
            b.statements = stmts;
            if push_blocks.contains(&b.id) {
                if let Terminator::Call { target: Some(t), .. } = &b.terminator {
                    let t = *t;
                    b.statements.push(statement(&format!("_{l} = Add(copy _{l}, const 1_usize)")));
                    b.terminator = Terminator::Goto(t);
                }
            }
        }
        applied += 1;
    }
    (applied > 0).then_some((out, applied))
}

// ── PROVING AGAINST rustc's OWN INLINED MIR (Kani-parity capability 5: callee summaries and struct invariants across calls) ────────────

/// The CFGs of `path` as rustc's MIR optimiser leaves them with inlining and scalar replacement of aggregates switched on
/// (`-Zmir-opt-level=2 -Zinline-mir`, reachable on the stable compiler through `RUSTC_BOOTSTRAP=1`). A call to a small function of the
/// same file is replaced by its body and a struct that never escapes becomes plain locals, so the relation a constructor establishes
/// (`Span::new` gives `lo <= hi`) and the use that needs it (`width` computes `hi - lo`) land in ONE function the path-sensitive prover can
/// read. Empty when rustc refuses.
pub fn inlined_cfgs(path: &std::path::Path) -> Vec<Cfg> {
    let dir = std::env::temp_dir().join(format!("valparity_n_inline_{}", std::process::id()));
    if std::fs::create_dir_all(&dir).is_err() {
        return Vec::new();
    }
    let out = dir.join(format!("{:x}.mir", path.as_os_str().len() ^ std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos() as usize).unwrap_or(0)));
    // synthyrion-sast: allow runtime-process-spawn -- the parity harness runs the real compiler, exactly as synthyrion_vmir::invoke does
    let ok = std::process::Command::new("rustc")
        .env("RUSTC_BOOTSTRAP", "1")
        .args(["--edition", "2021", "-Zmir-opt-level=2", "-Zinline-mir", "--emit=mir", "--crate-type=lib", "-o"])
        .arg(&out)
        .arg(path)
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !ok {
        return Vec::new();
    }
    let text = std::fs::read_to_string(&out).unwrap_or_default();
    let _ = std::fs::remove_file(&out);
    synthyrion_vmir::parse(&text)
}

/// A function the per-function checker left open, re-checked on its inlined form. Counts one premise: that the compiler's MIR optimiser
/// preserves behaviour (including every panic), which is what any compiled-MIR checker rests on.
pub fn prove_on_inlined(inlined: &[Cfg], name: &str, premise_ok: bool) -> Option<(FnResult, Cfg)> {
    let c = inlined.iter().find(|c| c.name == name)?;
    // the std models first (each rewrite is counted as a premise of the result)
    let mut models = 0;
    let mut c = c.clone();
    if let Some((g, n)) = discharge_box_checks(&c) {
        c = g;
        models += n;
    }
    if let Some((g, n)) = model_local_vec_len(&c) {
        c = g;
        models += n;
    }
    let c = &c;
    let verdict = synthyrion_kmath::loops::classify(c, Bound::default(), Target::host(), premise_ok);
    if std::env::var("VPN_DEBUG").is_ok() {
        eprintln!("INLINED-DEBUG {name}: {verdict:?}");
    }
    match verdict {
        FnResult::Proven { premises } => Some((FnResult::Proven { premises: premises + 1 + models }, c.clone())),
        FnResult::ProvenByInduction { back_edges, premises } => Some((FnResult::ProvenByInduction { back_edges, premises: premises + 1 + models }, c.clone())),
        _ => None,
    }
}

#[cfg(test)]
mod unroll_tests {
    use super::*;
    use synthyrion_vmir::invoke::{extract_file, Extraction};

    fn cfg_of(tag: &str, src: &str, fname: &str) -> Cfg {
        let dir = std::env::temp_dir().join(format!("valparity_n_unroll_{}_{}", std::process::id(), tag));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fixture.rs");
        std::fs::write(&path, format!("#![forbid(unsafe_code)]\n{src}")).unwrap();
        match extract_file(&path) {
            Extraction::Ok { cfgs, .. } => cfgs.into_iter().find(|c| c.name.rsplit("::").next() == Some(fname)).unwrap_or_else(|| panic!("no {fname}")),
            Extraction::DidNotCompile { stderr } => panic!("{tag} does not compile: {stderr}"),
            Extraction::NoToolchain { detail } => panic!("no rustc: {detail}"),
        }
    }

    fn proven(tag: &str, src: &str) -> bool {
        let c = cfg_of(tag, src, "f");
        prove_by_unrolling(&c, true).is_some()
    }

    /// The loop IS recognised and unrolled, and the checker then finds the panic in it: a refusal to recognise would also read as "not
    /// proven", which would make the hostile fixtures below pass without the engine ever looking at them.
    fn refuted(tag: &str, src: &str) -> bool {
        let c = cfg_of(tag, src, "f");
        unroll_all(&c).is_some() && prove_by_unrolling(&c, true).is_none()
    }

    /// Proven on rustc's inlined MIR of `f` in `src` (a standalone file).
    fn inlined_proves(tag: &str, src: &str) -> bool {
        let dir = std::env::temp_dir().join(format!("valparity_n_inl_{}_{}", std::process::id(), tag));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fixture.rs");
        std::fs::write(&path, format!("#![forbid(unsafe_code)]
{src}")).unwrap();
        let cfgs = inlined_cfgs(&path);
        assert!(!cfgs.is_empty(), "{tag}: rustc produced no MIR");
        prove_on_inlined(&cfgs, "f", true).is_some()
    }

    const SPAN: &str = "pub struct Span { lo: u32, hi: u32 } impl Span { fn new(a: u32, b: u32) -> Span { if a <= b { Span { lo: a, hi: b } } else { Span { lo: b, hi: a } } } fn width(&self) -> u32 { self.hi - self.lo } }";

    #[test]
    fn a_constructor_that_orders_its_fields_makes_the_subtraction_safe_once_inlined() {
        assert!(inlined_proves("i1", &format!("{SPAN} pub fn f(a: u32, b: u32) -> u32 {{ Span::new(a, b).width() }}")));
    }

    #[test]
    fn a_constructor_that_does_not_order_its_fields_is_not_proven() {
        assert!(!inlined_proves("i2", &format!("{SPAN} pub fn f(a: u32, b: u32) -> u32 {{ Span {{ lo: a, hi: b }}.width() }}")));
    }

    #[test]
    fn a_broken_constructor_with_both_arms_unordered_is_not_proven() {
        let src = "pub struct Span { lo: u32, hi: u32 } impl Span { fn new(a: u32, b: u32) -> Span { if a <= b { Span { lo: a, hi: b } } else { Span { lo: a, hi: b } } } fn width(&self) -> u32 { self.hi - self.lo } } pub fn f(a: u32, b: u32) -> u32 { Span::new(a, b).width() }";
        assert!(!inlined_proves("i3", src));
    }

    #[test]
    fn inlining_a_callee_that_can_overflow_keeps_its_overflow_check() {
        assert!(!inlined_proves("i4", "fn g(x: u32) -> u32 { x + 1 } pub fn f(x: u32) -> u32 { g(x) }"));
    }

    #[test]
    fn a_callee_whose_guard_the_caller_does_not_establish_is_not_proven() {
        assert!(!inlined_proves("i5", "fn g(x: u32, y: u32) -> u32 { if x > 5 { x - y } else { 0 } } pub fn f(x: u32, y: u32) -> u32 { g(x, y) }"));
    }

    // ---- std models: a local Box and a local Vec ------------------------------------------------------------------------------------

    /// As `inlined_proves`, for a file that does NOT forbid `unsafe` (the fixtures that need a raw pointer).
    fn inlined_proves_unsafe_allowed(tag: &str, src: &str) -> bool {
        let dir = std::env::temp_dir().join(format!("valparity_n_inlu_{}_{}", std::process::id(), tag));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fixture.rs");
        std::fs::write(&path, src).unwrap();
        let cfgs = inlined_cfgs(&path);
        assert!(!cfgs.is_empty(), "{tag}: rustc produced no MIR");
        prove_on_inlined(&cfgs, "f", false).is_some()
    }

    #[test]
    fn reading_a_box_is_safe_because_a_box_is_aligned_and_non_null() {
        assert!(inlined_proves("b1", "pub fn f(x: u32) -> u32 { let b = Box::new(x); *b }"));
        assert!(inlined_proves("b2", "pub fn f(x: u64) -> u64 { let b = Box::new(x); *b }"));
        assert!(inlined_proves("b3", "pub fn f(x: u8) -> u8 { let b = Box::new(x); *b }"));
    }

    #[test]
    fn a_raw_pointer_that_does_not_come_from_a_box_keeps_its_checks() {
        // `&x as *const u32` is not a Box: nothing here says it is aligned or non-null, so the dereference checks stay.
        assert!(!inlined_proves_unsafe_allowed("b4", "pub fn f(x: u32) -> u32 { let r = &x; let p = r as *const u32; unsafe { *p } }"));
    }

    /// A box MIR whose alignment mask is the WRONG one for `u32` (1, not 3): only the null check may be discharged, never the alignment check.
    #[test]
    fn a_mask_that_is_not_the_types_alignment_minus_one_is_not_discharged() {
        let mir = "fn f(_1: u32) -> u32 {
    debug x => _1;
    let mut _0: u32;
    let _2: std::boxed::Box<u32>;
    let mut _3: *const u32;
    let mut _4: usize;
    let mut _5: usize;
    let mut _6: bool;
    let mut _7: bool;
    let mut _8: bool;
    bb0: {
        _2 = Box::<u32>::new(move _1) -> [return: bb1, unwind continue];
    }
    bb1: {
        _3 = copy ((_2.0: std::ptr::Unique<u32>).0: std::ptr::NonNull<u32>) as *const u32 (Transmute);
        _4 = copy _3 as usize (Transmute);
        _5 = BitAnd(copy _4, const 1_usize);
        _6 = Eq(copy _5, const 0_usize);
        assert(copy _6, \"misaligned pointer dereference\", const 4_usize, copy _4) -> [success: bb3, unwind unreachable];
    }
    bb2: {
        return;
    }
    bb3: {
        _7 = Eq(copy _4, const 0_usize);
        _8 = Not(copy _7);
        assert(copy _8, \"null pointer dereference occurred\") -> [success: bb4, unwind unreachable];
    }
    bb4: {
        _0 = copy (*_3);
        drop(_2) -> [return: bb2, unwind continue];
    }
}
";
        let cfg = synthyrion_vmir::parse(mir).into_iter().next().expect("the fixture parses");
        let (out, n) = discharge_box_checks(&cfg).expect("the null check is discharged");
        assert_eq!(n, 1, "exactly the null check; the alignment check with the wrong mask must stay");
        assert!(matches!(out.block(1).unwrap().terminator, Terminator::Assert { .. }), "the alignment assert is untouched");
        let right = mir.replace("const 1_usize", "const 3_usize");
        let cfg = synthyrion_vmir::parse(&right).into_iter().next().unwrap();
        assert_eq!(discharge_box_checks(&cfg).expect("both discharged").1, 2, "control: the right mask discharges both");
    }

    #[test]
    fn indexing_a_vec_after_a_push_is_safe() {
        assert!(inlined_proves("v1", "pub fn f(x: u8) -> u8 { let mut v = Vec::new(); v.push(x); v[0] }"));
        assert!(inlined_proves("v2", "pub fn f(x: u8) -> u8 { let mut v = Vec::new(); v.push(x); v.push(x); v[1] }"));
    }

    #[test]
    fn indexing_past_the_pushes_is_not_proven() {
        assert!(!inlined_proves("v3", "pub fn f(x: u8) -> u8 { let mut v = Vec::new(); v.push(x); v[1] }"));
        assert!(!inlined_proves("v4", "pub fn f(x: u8) -> u8 { let mut v: Vec<u8> = Vec::new(); let _ = x; v[0] }"));
        assert!(!inlined_proves("v5", "pub fn f(x: u8) -> u8 { let mut v = Vec::new(); if x > 3 { v.push(x); } v[0] }"));
    }

    #[test]
    fn a_vec_that_is_shortened_or_lent_is_not_modelled() {
        // clear() takes the borrow too: the model must not apply, and v[0] really panics
        assert!(!inlined_proves("v6", "pub fn f(x: u8) -> u8 { let mut v = Vec::new(); v.push(x); v.clear(); v[0] }"));
        // a shared borrow (len) is also outside the model
        assert!(!inlined_proves("v7", "pub fn f(x: u8) -> u8 { let mut v = Vec::new(); v.push(x); let n = v.len(); v[n] }"));
    }

    #[test]
    fn a_counted_sum_that_cannot_overflow_is_proven_by_unrolling() {
        assert!(proven("a1", "pub fn f(n: u32) -> u32 { let mut s = 0u32; for i in 0..10 { s += i; } s + (n & 1) }"));
    }

    #[test]
    fn an_indexed_loop_inside_its_array_is_proven() {
        assert!(proven("a2", "pub fn f(x: u8) -> u32 { let a = [x; 8]; let mut s = 0u32; for i in 0..8 { s += a[i] as u32; } s }"));
    }

    #[test]
    fn an_empty_range_is_proven_and_a_loop_after_the_loop_is_still_checked() {
        assert!(proven("a3", "pub fn f(x: u32) -> u32 { let mut s = x & 7; for _ in 5..5 { s += 1; } s }"));
    }

    // ---- hostile: programs that CAN panic must never be proven --------------------------------------------------------------------

    #[test]
    fn a_counted_sum_that_overflows_on_the_fifth_iteration_is_not_proven() {
        assert!(refuted("h1", "pub fn f(n: u32) -> u32 { let mut s = 0u32; for _ in 0..10 { s += 1_000_000_000; } s + (n & 1) }"));
    }

    #[test]
    fn an_index_one_past_the_array_on_the_last_iteration_is_not_proven() {
        assert!(refuted("h2", "pub fn f(x: u8) -> u32 { let a = [x; 8]; let mut s = 0u32; for i in 0..9 { s += a[i] as u32; } s }"));
    }

    #[test]
    fn a_panic_after_the_loop_is_not_hidden_by_the_unrolling() {
        assert!(refuted("h3", "pub fn f(n: u32) -> u32 { let mut s = 0u32; for i in 0..3 { s += i; } s - n }"));
    }

    #[test]
    fn a_data_dependent_panic_inside_the_body_is_not_hidden() {
        assert!(refuted("h4", "pub fn f(n: u32) -> u32 { let mut s = 0u32; for i in 0..3 { s += 100 / (n + i - 1); } s }"));
    }

    #[test]
    fn a_bound_that_is_not_a_constant_is_not_unrolled() {
        let c = cfg_of("n1", "pub fn f(n: u32) -> u32 { let mut s = 0u32; for i in 0..n { s += i & 1; } s }", "f");
        assert!(unroll_all(&c).is_none(), "an input-dependent bound has no trip count to unroll");
    }

    #[test]
    fn an_inclusive_range_is_not_recognised() {
        let c = cfg_of("n2", "pub fn f(x: u8) -> u32 { let a = [x; 8]; let mut s = 0u32; for i in 0..=8 { s += a[i] as u32; } s }", "f");
        assert!(unroll_all(&c).is_none());
    }

    #[test]
    fn a_trip_count_past_the_cap_is_not_unrolled() {
        let c = cfg_of("n3", "pub fn f(n: u32) -> u32 { let mut s = 0u32; for i in 0..1000 { s = s.wrapping_add(i); } s + n }", "f");
        assert!(unroll_all(&c).is_none());
    }

    #[test]
    fn a_loop_with_a_break_is_not_unrolled() {
        let c = cfg_of("n4", "pub fn f(n: u32) -> u32 { let mut s = 0u32; for i in 0..5 { if i == n { break; } s += i; } s }", "f");
        assert!(unroll_all(&c).is_none());
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **C10 / K21 -- STRUCT INVARIANTS AS COUNTED, PROVEN PREMISES** (KERNEL-MATH-4, 2026-10-14).
//!
//! # The gap this closes
//!
//! `synthyrion_usb::ohci::Ring::{complete, in_flight}` are safe because `head, tail < RING`. The checker saw
//! `copy ((*_1).0: usize)` as an unmodelled read, so every overflow check on it was a candidate panic. The
//! invariant cannot be assumed -- it has to be PROVEN, and it is, by induction over the type:
//!
//! 1. **Eligible struct.** A plain `struct S { .. }` defined in the file, whose bounded fields are unsigned
//!    integers and NOT `pub` (a `pub` field can be written from anywhere), in a file that forbids `unsafe`
//!    and declares no external `mod x;` (a child module could see the private fields).
//! 2. **Establishment.** EVERY aggregate `S { f: const c, .. }` in the file (every constructor, derived `Default`
//!    included) gives the field a value at most `K`. A constructor whose field is not a constant leaves the field
//!    with no invariant; a functional update `S { .., ..base }` disqualifies the struct.
//! 3. **Preservation.** EVERY write to the field -- a projected assignment `((*_1).k: T) = rhs` in any function --
//!    stores a value at most `K`, proven with `probe_exceeds` on the written right-hand side UNDER the
//!    assumption that every field read is at most its `K`. A `&mut` to the field itself disqualifies it.
//!    Whole-struct writes copy a value that was itself built by a constructor.
//! 4. **Fixpoint.** `K` starts at the constructors' bounds and is raised to the writes' bounds until nothing
//!    changes; a field whose writes cannot be bounded is dropped. At the fixpoint `K` is inductive.
//!
//! Each surviving field is ONE COUNTED PREMISE, printed as `struct-invariant S: f <= K (c constructor
//! site(s), w write site(s))`. The use is exact: every read of the field is a fresh bitvector at most `K`
//! (fresh per read, because the field may be rewritten between two reads).
//!
//! # Disclosed limits
//!
//! Bounds are masks `2^n - 1`; only a plain named-field struct without generics; the access scan is by MIR
//! place text; `unsafe` is excluded by the file-level `forbid`, which is the same premise the enum-validity
//! rewrite already rests on.

use std::collections::BTreeSet;

use synthyrion_vcompile::path::{probe_exceeds, CallFacts, FieldFact, Probe, ProbeAt};
use synthyrion_vcompile::{Bound, Reachability, Target};
use synthyrion_vmir::{Cfg, IntTy, Rvalue};

use crate::xcall::{derive_facts, production_text, FileFacts};

/// `((*_N).K: T)` or `(_N.K: T)` -> `(N, K, T)`.
pub fn parse_field_place(text: &str) -> Option<(u32, u32, String)> {
    let inner = text.trim().strip_prefix('(')?.strip_suffix(')')?;
    let (place, ty) = inner.rsplit_once(": ")?;
    let (l, f) = match place.strip_prefix("(*_") {
        Some(r) => r.split_once(").")?,
        None => place.strip_prefix('_')?.split_once('.')?,
    };
    Some((l.parse().ok()?, f.parse().ok()?, ty.trim().to_string()))
}

#[derive(Clone, Debug)]
struct StructDef {
    name: String,
    /// `(field name, type text, is_pub)` in declaration order.
    fields: Vec<(String, String, bool)>,
}

/// Plain `struct Name { a: T, pub b: U }` definitions of the production text (no generics, no tuple structs).
fn parse_structs(src: &str) -> Vec<StructDef> {
    let text = production_text(src);
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find("struct ") {
        let s = from + at;
        from = s + 7;
        if s > 0 {
            let prev = text.as_bytes()[s - 1];
            if prev.is_ascii_alphanumeric() || prev == b'_' {
                continue;
            }
        }
        let rest = &text[s + 7..];
        let name: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
        if name.is_empty() {
            continue;
        }
        let after = rest[name.len()..].trim_start();
        let Some(body) = after.strip_prefix('{') else { continue };
        let Some(end) = body.find('}') else { continue };
        let mut fields = Vec::new();
        let mut ok = true;
        for part in body[..end].split(',') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            let is_pub = p.starts_with("pub");
            let p = p.trim_start_matches("pub(crate)").trim_start_matches("pub(super)").trim_start_matches("pub ").trim();
            let Some((n, t)) = p.split_once(':') else {
                ok = false;
                break;
            };
            fields.push((n.trim().to_string(), t.trim().to_string(), is_pub));
        }
        if ok && !fields.is_empty() {
            out.push(StructDef { name, fields });
        }
    }
    out
}

fn mask_of(v: u128) -> u128 {
    let mut n = 1u32;
    while n < 127 && v > (1u128 << n) - 1 {
        n += 1;
    }
    (1u128 << n) - 1
}

fn const_value(operand: &str) -> Option<u128> {
    let r = operand.trim().strip_prefix("const ")?;
    let digits: String = r.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

/// Constructor sites of `name`: per site, the text of each `field: operand`; `None` when the aggregate is a
/// functional update or unreadable (the struct is then ineligible).
fn constructor_sites(cfgs: &[Cfg], name: &str) -> Option<Vec<Vec<(String, String)>>> {
    let head = format!("{name} {{");
    let mut sites = Vec::new();
    for c in cfgs {
        for b in &c.blocks {
            for s in &b.statements {
                let t = s.rvalue.trim();
                if !t.starts_with(&head) {
                    continue;
                }
                let inner = t.strip_prefix(&head)?.trim().strip_suffix('}')?;
                let mut pairs = Vec::new();
                for part in inner.split(',') {
                    let p = part.trim();
                    if p.is_empty() {
                        continue;
                    }
                    let (n, v) = p.split_once(':')?;
                    pairs.push((n.trim().to_string(), v.trim().to_string()));
                }
                sites.push(pairs);
            }
        }
    }
    Some(sites)
}

/// `probe` the written value of one write site holds under `facts`; the smallest mask, or `None`.
fn write_bound(g: &Cfg, facts: &CallFacts, block: u32, stmt: usize, width: u32, bound: Bound, target: Target) -> Option<u128> {
    crate::xcall::smallest_mask(width, &mut |max| {
        matches!(
            probe_exceeds(g, bound, target, facts, Probe { at: ProbeAt::StmtRhs { block, stmt }, field: None, max }),
            Reachability::Unreachable
        )
    })
}

/// Everything [`derive_facts`] derives, plus the struct invariants, merged into each cfg's facts.
pub fn derive_file_facts(
    src: &str,
    cfgs: &[Cfg],
    graphs: &crate::xcall::Judged,
    premise_ok: bool,
    bound: Bound,
    target: Target,
) -> FileFacts {
    let mut ff = derive_facts(src, cfgs, graphs, bound, target);
    if !premise_ok || !crate::xcall::closed_file(src) {
        return ff;
    }
    let mut alive: Vec<FieldFact> = Vec::new();
    let mut counted: Vec<(String, String, u128, usize, usize)> = Vec::new();
    for def in parse_structs(src) {
        let Some(ctors) = constructor_sites(cfgs, &def.name) else { continue };
        if ctors.is_empty() {
            continue;
        }
        // Eligible fields and their constructor bounds.
        let mut cand: Vec<(u32, String, u32, u128)> = Vec::new();
        for (idx, (fname, fty, is_pub)) in def.fields.iter().enumerate() {
            let it = IntTy::parse(fty);
            if *is_pub || it.is_signed() != Some(false) || it == IntTy::Bool {
                continue;
            }
            let Some(w) = it.bits_for_target(target.bits()) else { continue };
            if !(2..=64).contains(&w) {
                continue;
            }
            let mut k = Some(0u128);
            for site in &ctors {
                let v = site.iter().find(|(n, _)| n == fname).and_then(|(_, o)| const_value(o));
                k = match (k, v) {
                    (Some(a), Some(v)) => Some(a.max(mask_of(v))),
                    _ => None,
                };
            }
            if let Some(k) = k {
                cand.push((idx as u32, fname.clone(), w, k));
            }
        }
        // Writes, and references to a field (which disqualify it).
        let mut writes: Vec<(usize, u32, usize, u32)> = Vec::new(); // (cfg, block, stmt, field)
        let mut referenced: BTreeSet<u32> = BTreeSet::new();
        let ty_of = |c: &Cfg, l: u32| -> String {
            let t = c.decls.iter().find(|d| d.local == l).and_then(|d| d.ty.clone()).unwrap_or_default();
            t.trim().trim_start_matches("&mut ").trim_start_matches('&').trim().to_string()
        };
        for (ci, c) in cfgs.iter().enumerate() {
            for b in &c.blocks {
                for (si, s) in b.statements.iter().enumerate() {
                    if let Some((l, f, _)) = parse_field_place(&s.place_text) {
                        if ty_of(c, l) == def.name {
                            writes.push((ci, b.id, si, f));
                        }
                    }
                    if let Rvalue::Ref { place, mutable, raw } = &s.rv {
                        if !(*mutable || *raw) {
                            continue;
                        }
                        if let Some((l, f, _)) = parse_field_place(&place.text) {
                            if ty_of(c, l) == def.name {
                                referenced.insert(f);
                            }
                        }
                    }
                }
            }
        }
        cand.retain(|(i, _, _, _)| !referenced.contains(i));
        // The fixpoint.
        let mut guard = 0;
        'fix: loop {
            guard += 1;
            if guard > 80 || cand.is_empty() {
                break;
            }
            let field_max: Vec<FieldFact> = cand
                .iter()
                .map(|(i, _, _, k)| FieldFact { ty: def.name.clone(), field: *i, max: *k })
                .collect();
            for &(ci, blk, si, f) in &writes {
                let Some(pos) = cand.iter().position(|(i, _, _, _)| *i == f) else { continue };
                let Some(g) = graphs[ci].as_ref() else {
                    cand.remove(pos);
                    continue 'fix;
                };
                let mut facts = ff.per_cfg[ci].clone();
                facts.field_max = field_max.clone();
                match write_bound(g, &facts, blk, si, cand[pos].2, bound, target) {
                    None => {
                        cand.remove(pos);
                        continue 'fix;
                    }
                    Some(m) if m > cand[pos].3 => {
                        cand[pos].3 = m;
                        continue 'fix;
                    }
                    Some(_) => {}
                }
            }
            break;
        }
        for (i, fname, _, k) in &cand {
            alive.push(FieldFact { ty: def.name.clone(), field: *i, max: *k });
            counted.push((
                def.name.clone(),
                fname.clone(),
                *k,
                ctors.len(),
                writes.iter().filter(|w| w.3 == *i).count(),
            ));
        }
    }
    if !alive.is_empty() {
        for f in ff.per_cfg.iter_mut() {
            f.field_max = alive.clone();
        }
        for (s, f, k, c, w) in &counted {
            ff.lines.push(format!("struct-invariant {s}: {f} <= {k} ({c} constructor site(s), {w} write site(s), each proven)"));
        }
        ff.lines.sort();
        ff.lines.dedup();
        ff.struct_invariants = counted.len();
    }
    ff
}

#[cfg(test)]
#[path = "sinv_tests.rs"]
mod sinv_tests;


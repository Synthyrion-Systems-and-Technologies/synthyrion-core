// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! **THE MEMORY MODEL** — which places can be proven to be DIFFERENT memory, and which cannot.
//!
//! ```text
//!   synthyrion_vmir::parse  ->  Cfg  ->  memory_model  ->  Memory::alias(a, b)
//!                                                    Distinct | May | Must
//! ```
//!
//! # What this is for
//!
//! Everything above this crate encodes CONTROL FLOW. `synthyrion_vcompile`'s refusal census says what that
//! costs: **`not-an-integer` is 53.1% of refused statements**, and the reason a struct field, a
//! reference, or an index is "not an integer" is that nothing in the pipeline could say WHICH STORAGE
//! it named. A reachability checker becomes something more only when it can answer that.
//!
//! This is the smallest honest piece of that answer, and it is deliberately the NEGATIVE half:
//! **when may two places be proven to be different memory?** Distinctness is what a prover needs
//! before it may keep a constraint about `a` while writing through `b`; getting it wrong in the
//! permissive direction discards a constraint that still holds, or keeps one that does not.
//!
//! # THE RULE, stated completely
//!
//! A [`MPlace`] is a root local plus a projection chain — `((*_1).2: Rights)` is root `_1`, path
//! `[Deref, Field(2)]`. Two places are [`Alias::Distinct`] in exactly two situations:
//!
//! 1. **Same root, identical prefix, then different FIELDS.** `(*_1).0` and `(*_1).1` are disjoint
//!    because they are two fields of one object and the language's own layout rules make the fields
//!    of a struct disjoint storage. The identical prefix is what makes "one object" true; without it
//!    the two field numbers are indices into possibly different objects.
//! 2. **Different roots, neither address-taken, and NEITHER PLACE GOES THROUGH A DEREF.** Two locals
//!    whose addresses were never taken are two separate slots, and nothing can make them the same.
//!
//! Everything else is [`Alias::May`], including every case where the answer is merely unknown. Two
//! places with the same text are [`Alias::Must`].
//!
//! # WHY IT REFUSES MORE THAN IT MUST, on purpose
//!
//! `(*_1)` and `(*_2)` for two reference parameters is the case the whole module is shaped around:
//! `f(a: &T, b: &T)` may be called with `a == b`, so the two derefs may be the SAME memory, and no
//! amount of looking at this function's body can decide it. That is [`Alias::May`] and it is the
//! answer whatever the types are — a caller is free to pass the same object twice.
//!
//! The failure mode being designed against is one-directional. A place pair wrongly reported
//! `Distinct` lets a prover keep a fact that a write has already invalidated, which is a FALSE PROOF.
//! A pair wrongly reported `May` costs precision and nothing else. So every uncertainty resolves to
//! `May`, and a place whose text this module cannot parse becomes [`MPlace::Opaque`], which may alias
//! anything at all — including itself, since two spellings it cannot read might be one location.
//!
//! # WHAT IS NOT HERE — and it is most of a memory model
//!
//! This is a first increment against V-169, not the finished article. Absent, by name:
//!
//! * **No store, and no flow.** `alias` is a static relation over place TEXT. Nothing here knows
//!   which writes happened before which reads, so this cannot yet answer "is this constraint still
//!   valid" — only "could these two be the same storage".
//! * **No offsets, sizes or layout.** Fields are compared by INDEX, never by address range, so this
//!   cannot reason about overlapping ranges, unions, or transmutes.
//! * **No index reasoning.** `_1[_2]` and `_1[_3]` are `May` even when `_2` and `_3` are provably
//!   different, because that needs the value layer this module deliberately does not consult.
//! * **No interprocedural reasoning.** A pointer that came out of a call is a root like any other.
//! * **No allocation identity.** Two `Box`es are two derefs; nothing distinguishes them.
//!
//! Each of those makes the model refuse more, never claim more.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::{Cfg, Local};

/// One step of a projection chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proj {
    /// `*p` — follow a pointer. The step that makes distinctness unprovable across roots.
    Deref,
    /// `.K` — a field, by index. Disjoint from any OTHER field of the same object.
    Field(u32),
    /// `[_n]` — an index whose value this module does not know.
    Index(Local),
}

/// A place: a root local and how the code reaches from it to the storage it names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MPlace {
    Rooted {
        root: Local,
        path: Vec<Proj>,
        /// Verbatim, always — the text this was read from.
        text: String,
    },
    /// A place whose text this module could not read.
    ///
    /// **Not an error and not skipped.** An unparsed place that vanished would silently narrow the
    /// set of places a prover thinks exist, which is the shape a false proof takes here. It is kept,
    /// and it aliases everything.
    Opaque { text: String },
}

impl MPlace {
    pub fn text(&self) -> &str {
        match self {
            MPlace::Rooted { text, .. } | MPlace::Opaque { text } => text,
        }
    }

    pub fn root(&self) -> Option<Local> {
        match self {
            MPlace::Rooted { root, .. } => Some(*root),
            MPlace::Opaque { .. } => None,
        }
    }

    /// Whether reaching this storage follows a pointer at any step.
    pub fn through_deref(&self) -> bool {
        match self {
            MPlace::Rooted { path, .. } => path.contains(&Proj::Deref),
            MPlace::Opaque { .. } => true,
        }
    }
}

/// What can be said about two places naming the same storage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alias {
    /// Provably different storage. The only answer a prover may act on.
    Distinct,
    /// They may be the same. **Includes every case that is merely unknown.**
    May,
    /// The same place, named the same way.
    Must,
}

impl Alias {
    /// The word a report prints.
    pub fn label(self) -> &'static str {
        match self {
            Alias::Distinct => "DISTINCT",
            Alias::May => "MAY ALIAS",
            Alias::Must => "MUST ALIAS",
        }
    }
}

/// One function's memory, as far as this module can see it.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Memory {
    function: String,
    /// Locals whose address is taken anywhere in the body. A local in this set may be reached
    /// through a pointer, so it can no longer be told apart from a deref.
    address_taken: BTreeSet<Local>,
    /// Every place WRITTEN in the body, in order of appearance, duplicates removed.
    written: Vec<MPlace>,
    /// Places whose text could not be read — kept as a count so a shrinking model is visible.
    opaque: usize,
}

impl Memory {
    /// The memory model of one parsed function.
    pub fn of(cfg: &Cfg) -> Memory {
        let mut m = Memory { function: cfg.name.clone(), ..Memory::default() };
        for b in &cfg.blocks {
            for s in &b.statements {
                for l in addresses_taken_in(&s.rvalue) {
                    m.address_taken.insert(l);
                }
                if !s.place_text.is_empty() {
                    let p = parse_place(&s.place_text);
                    if matches!(p, MPlace::Opaque { .. }) {
                        m.opaque += 1;
                    }
                    if !m.written.iter().any(|q| q.text() == p.text()) {
                        m.written.push(p);
                    }
                }
            }
        }
        m
    }

    pub fn function(&self) -> &str {
        &self.function
    }

    pub fn address_taken(&self) -> &BTreeSet<Local> {
        &self.address_taken
    }

    pub fn written(&self) -> &[MPlace] {
        &self.written
    }

    /// Read a place in this function's context.
    pub fn place(&self, text: &str) -> MPlace {
        parse_place(text)
    }

    /// **The relation.** See the module header for the two rules that can return `Distinct`.
    pub fn alias(&self, a: &MPlace, b: &MPlace) -> Alias {
        // An unreadable place may be anything, including the other one.
        let (MPlace::Rooted { root: ra, path: pa, .. }, MPlace::Rooted { root: rb, path: pb, .. }) =
            (a, b)
        else {
            return Alias::May;
        };

        if ra == rb && pa == pb {
            return Alias::Must;
        }

        if ra == rb {
            // RULE 1 — identical prefix, then two different FIELDS of that one object.
            //
            // The identical prefix is what makes "one object" true. Without it, `.0` and `.1` are
            // indices into two places that might themselves be anywhere.
            let common = pa.iter().zip(pb.iter()).take_while(|(x, y)| x == y).count();
            if let (Some(Proj::Field(i)), Some(Proj::Field(j))) = (pa.get(common), pb.get(common)) {
                if i != j {
                    return Alias::Distinct;
                }
            }
            // Anything else under one root — one path a prefix of the other, an index, a deref
            // divergence — overlaps or is unknown.
            return Alias::May;
        }

        // RULE 2 — two different locals, neither reachable through a pointer.
        //
        // Both conditions are needed. A deref means the storage is somewhere else entirely and the
        // root only says which pointer was followed; an address that has been taken means some
        // pointer elsewhere in the body may lead back here.
        let untouched = |r: &Local, p: &MPlace| !self.address_taken.contains(r) && !p.through_deref();
        if untouched(ra, a) && untouched(rb, b) {
            return Alias::Distinct;
        }

        Alias::May
    }

    /// Whether these two places may be treated as different storage. **`Distinct` only.**
    ///
    /// A separate name from [`Memory::alias`] because this is the question a caller acts on, and
    /// `alias(..) != Alias::May` is the mistake it exists to prevent — that expression treats
    /// `Must` as distinct, which is exactly backwards.
    pub fn proven_distinct(&self, a: &MPlace, b: &MPlace) -> bool {
        self.alias(a, b) == Alias::Distinct
    }

    /// Both halves of what this model saw.
    pub fn disclose(&self) -> String {
        format!(
            "`{}`: {} place(s) written ({} unreadable), {} local(s) address-taken",
            self.function,
            self.written.len(),
            self.opaque,
            self.address_taken.len()
        )
    }
}

/// **The memory model of the single function in `mir`.**
///
/// Errors rather than choosing when the text holds none or more than one function: which function a
/// memory model is ABOUT is not a thing to guess, and the same disposition is recorded across this
/// pipeline for callee resolution.
pub fn memory_model(mir: &str) -> Result<Memory, String> {
    let cfgs = crate::parse(mir);
    match cfgs.len() {
        1 => Ok(Memory::of(&cfgs[0])),
        0 => Err("no function in the MIR text".to_string()),
        n => Err(format!(
            "{n} functions in the MIR text ({}) — a memory model is about ONE function and choosing \
             would be a guess",
            cfgs.iter().map(|c| c.name.as_str()).collect::<Vec<_>>().join(", ")
        )),
    }
}

/// Locals whose ADDRESS is taken by this rvalue text.
///
/// Deliberately over-broad: `&((*_1).0: u32)` marks `_1`, even though what escaped is a field. A
/// root marked when it need not have been costs a `Distinct` that was available; a root MISSED lets
/// two places be called distinct while a pointer to one of them is live.
fn addresses_taken_in(rvalue: &str) -> Vec<Local> {
    let mut out = Vec::new();
    let b = rvalue.as_bytes();
    for (i, c) in b.iter().enumerate() {
        if *c != b'&' {
            continue;
        }
        // Everything from the `&` to the end of this borrow expression; the first local named in it
        // is the root whose storage escapes.
        let rest = &rvalue[i + 1..];
        let end = rest.find(',').unwrap_or(rest.len());
        for l in crate::locals_in(&rest[..end]) {
            if !out.contains(&l) {
                out.push(l);
            }
        }
    }
    out
}

/// Read MIR place text into a root and a projection chain, or [`MPlace::Opaque`].
///
/// # The shapes accepted, and why the rest is refused rather than approximated
///
/// MIR nests places inside-out: `((*_1).0: u32)` is field 0 of the deref of `_1`. The accepted forms
/// have every `*` BEFORE the root local and every field or index AFTER it, which makes the chain
/// readable left to right:
///
/// ```text
///   _1                     root 1, []
///   (*_1)                  root 1, [Deref]
///   (_2.0: u32)            root 2, [Field(0)]
///   ((*_1).2: Rights)      root 1, [Deref, Field(2)]
///   (((*_1).0: T).1: U)    root 1, [Deref, Field(0), Field(1)]
///   (*_13)[_16]            root 13, [Deref, Index(16)]
/// ```
///
/// A second indirection — `(*(*_1).0)`, where a `*` appears AFTER the root — cannot be ordered by
/// this scan, and a chain in the wrong order would compare the wrong steps and could report two
/// overlapping places as distinct. It is [`MPlace::Opaque`], which aliases everything. So is a
/// downcast, a static, and anything else unrecognised.
fn parse_place(text: &str) -> MPlace {
    let opaque = || MPlace::Opaque { text: text.to_string() };
    let t = text.trim();
    let b = t.as_bytes();

    // UNBALANCED TEXT IS REFUSED, not read as far as it goes. `(*_1` scans cleanly to `[Deref]` and
    // looks like a perfectly good place; it is a truncation, and a truncated place names less
    // storage than the real one — which is the direction that turns an overlap into a `Distinct`.
    if t.matches('(').count() != t.matches(')').count()
        || t.matches('[').count() != t.matches(']').count()
    {
        return opaque();
    }
    let mut i = 0usize;
    let mut path: Vec<Proj> = Vec::new();

    // Leading `(` and `*`. Each `*` is one deref applied to the root, innermost first.
    //
    // A `(` AFTER a `*` is the tell for a second indirection — `(*(*_1).0)` — where the derefs do
    // not all apply to the root and the chain cannot be ordered by this scan. Without this guard the
    // scan produced `[Deref, Deref, Field(0)]` for that text when the truth is
    // `[Deref, Field(0), Deref]`, and a chain in the wrong order compares the wrong steps: RULE 1
    // would then find two different fields at a common prefix that is not actually common, and
    // report two overlapping places as DISTINCT. Found by this module's own proofs, not by review.
    //
    // Consecutive stars are fine — `(**_1)` is `[Deref, Deref]`, both applied to the root in order.
    let mut derefs = 0usize;
    while i < b.len() && (b[i] == b'(' || b[i] == b'*') {
        if b[i] == b'*' {
            derefs += 1;
        } else if derefs > 0 {
            return opaque();
        }
        i += 1;
    }
    // `&raw const`, `&`, statics, promoted — not a place this reads.
    if i >= b.len() || b[i] != b'_' {
        return opaque();
    }
    i += 1;
    let start = i;
    while i < b.len() && b[i].is_ascii_digit() {
        i += 1;
    }
    if i == start {
        return opaque();
    }
    let Ok(root) = t[start..i].parse::<Local>() else { return opaque() };
    for _ in 0..derefs {
        path.push(Proj::Deref);
    }

    // Trailing projections.
    while i < b.len() {
        match b[i] {
            b')' => i += 1,
            b'.' => {
                i += 1;
                let s = i;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                if i == s {
                    return opaque();
                }
                let Ok(f) = t[s..i].parse::<u32>() else { return opaque() };
                path.push(Proj::Field(f));
            }
            b'[' => {
                i += 1;
                if i >= b.len() || b[i] != b'_' {
                    return opaque();
                }
                i += 1;
                let s = i;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                let Ok(idx) = t[s..i].parse::<Local>() else { return opaque() };
                if i >= b.len() || b[i] != b']' {
                    return opaque();
                }
                i += 1;
                path.push(Proj::Index(idx));
            }
            // A type annotation runs to the close paren of the projection it belongs to. Skipped
            // whole, because a type may itself contain `:` and `<..>`.
            b':' => {
                let mut depth = 0usize;
                while i < b.len() {
                    match b[i] {
                        b'(' | b'<' | b'[' => depth += 1,
                        b'>' | b']' => depth = depth.saturating_sub(1),
                        b')' if depth == 0 => break,
                        b')' => depth -= 1,
                        _ => {}
                    }
                    i += 1;
                }
            }
            b' ' => i += 1,
            // `as Variant` (a downcast) and anything else: not ordered by this scan.
            _ => return opaque(),
        }
    }

    MPlace::Rooted { root, path, text: t.to_string() }
}

#[cfg(test)]
#[path = "memory_tests.rs"]
mod memory_tests;

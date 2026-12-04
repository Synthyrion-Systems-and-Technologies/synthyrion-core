// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! **V-170 — UNDEFINED BEHAVIOUR, FOUND BY EXECUTING THE MIR.**
//!
//! ```text
//!   parse -> Cfg -> memory_model -> Memory      (V-169, the storage relation)
//!                        |
//!                        +-------> ub_interp(mir, input) -> Vec<Ub>     <- this module
//!                                  walk ONE path, `input` picks the branches
//! ```
//!
//! # THE PROBLEM THIS MODULE IS BUILT AROUND, STATED FIRST
//!
//! `unsafe` reports **306 sites and 17 blocking**, and nothing in this workspace has ever executed
//! one under a UB detector. That is the gap row `V-170` names. But the pipeline underneath has a
//! stated and severe limit, and building on top of it without honouring that limit would manufacture
//! the worst possible output — a false clean bill:
//!
//! > The model checker encodes **CONTROL FLOW ONLY**. `UNSAT` is a real proof; `SAT` is only a
//! > CANDIDATE. `Cfg::data_is_trustworthy` holds for **2 of 1,754** functions in this tree.
//!
//! A UB interpreter that returned an empty list over a control-flow-only model would be claiming
//! *"this function has no undefined behaviour"* on the strength of a model that cannot represent
//! most of what the function does. **Silence would be the finding, and nobody would read it.**
//!
//! # SO THE RETURN VALUE CANNOT MEAN "NOTHING FOUND"
//!
//! [`Ub`] therefore carries **two kinds of element and both travel in the same `Vec`**:
//!
//! * **Findings** — [`Ub::UseAfterFree`], [`Ub::DoubleFree`], [`Ub::DeadStorageRead`]. Real UB,
//!   witnessed on the path this input drove.
//! * **[`Ub::Unproven`] — a DISCLOSURE, not a finding.** One per thing the interpreter could not
//!   see: an unparsed line, an unmodelled rvalue, a call whose callee's effects are invisible from
//!   here, a branch this input did not take.
//!
//! The consequence is the whole design, and it is structural rather than documented:
//!
//! > **An empty `Vec<Ub>` is a PROOF that this function has none of the UB this module models.** It
//! > is reachable only when every statement was modelled, every branch was taken and nothing was
//! > found. Any gap at all puts an `Unproven` in the vector, so "we looked and saw nothing" can
//! > never be spelled the same way as "there is nothing".
//!
//! [`verdict`] is the function that names the three states apart — [`UbVerdict::ProvedAbsent`],
//! [`UbVerdict::Found`], [`UbVerdict::NotFound`] — so a caller cannot collapse the last two by
//! writing `findings.is_empty()`.
//!
//! # WHY AN INTERPRETER AND NOT A SCAN
//!
//! Row `V-170`'s test is `a_use_after_free_in_a_fixture_is_detected_by_execution`, and *by
//! execution* is the load-bearing half. A pattern scan for `StorageDead` followed by a deref finds
//! the same text on paths that never run together — the two halves of the report are then a
//! coincidence of line order rather than a witness. This walks blocks in the order control reaches
//! them, carries an abstract store forward across the edges, and reports only what it actually
//! stepped over. `input` is what picks each `switchInt` arm, so a finding always names an input
//! that produces it.
//!
//! # WHAT IS MODELLED, AND WHAT IS NOT — BY NAME
//!
//! Modelled: `StorageLive` / `StorageDead`, `drop(_n)`, borrows (`&_n`, `&mut _n`, `&raw _n`) as
//! an edge from the borrower to the borrowed root, reads through `(*_n)`, and reads of a local.
//!
//! **Absent, and every one of them produces an [`Ub::Unproven`] rather than being ignored:**
//!
//! * **No heap.** `Box`, `alloc`, `dealloc` and `free` are function CALLS, and a call's effect on
//!   storage is invisible from this function's MIR. Every call on the path is disclosed.
//! * **No loops beyond their first traversal.** A block already visited on this path ends the walk
//!   with a disclosure. Unrolling would need a value layer to bound the trip count, and guessing a
//!   bound is how an interpreter reports a clean sweep over the iterations it chose not to run.
//! * **No values.** Which `switchInt` arm is *feasible* is not asked; `input` picks one. So a
//!   finding is real for that path and the paths not taken are disclosed, never assumed clean.
//! * **No interprocedural reasoning, no offsets, no layout.** Inherited from
//!   [`crate::memory`], which states each of them, and each makes this refuse more rather than
//!   claim more.
//!
//! Every one of those absences is one-directional in the same way the memory model's are: they can
//! cost a finding, and they cannot manufacture a proof — because the thing that would have been
//! examined instead becomes an `Unproven`, and one `Unproven` is enough to withdraw the proof.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::{BlockId, Cfg, Local, Rvalue, Terminator};

// ── what the interpreter can say ──────────────────────────────────────────────────────────────────

/// One thing the interpreter observed. **Three findings and one disclosure**, in one vector.
///
/// Mixing them is deliberate and it is the point: a caller that wants only the findings has to
/// filter, and the act of filtering is the act of noticing that the disclosures exist. A second
/// return channel for "what I could not see" is a channel callers forget to read, and the whole
/// failure mode here is a caller who reads an empty list as a clean bill of health.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ub {
    /// A read or write through a pointer whose referent's storage is already dead.
    UseAfterFree {
        function: String,
        /// The block the use happened in — reached by execution, not by line order.
        block: BlockId,
        /// The place text, verbatim, as the statement wrote it.
        place: String,
        /// The borrowing local the use went through.
        through: Local,
        /// The root whose storage died.
        referent: Local,
        /// Where it died. The other half of the witness.
        killed_at: BlockId,
    },
    /// A local dropped twice on one path with no intervening `StorageLive`.
    DoubleFree { function: String, block: BlockId, local: Local, killed_at: BlockId },
    /// A local read directly after its own storage was killed.
    DeadStorageRead { function: String, block: BlockId, local: Local, killed_at: BlockId },
    /// **NOT A FINDING — the interpreter saying what it could not see.**
    ///
    /// One per gap, each naming the gap. A vector holding any of these is a vector over which no
    /// absence claim may be made, and [`verdict`] enforces exactly that.
    Unproven { function: String, reason: String },
}

impl Ub {
    /// Whether this element is real UB rather than a disclosure.
    pub fn is_finding(&self) -> bool {
        !matches!(self, Ub::Unproven { .. })
    }

    /// The function this element is about — present on every variant, including the disclosures,
    /// because a disclosure that does not say which function it is about cannot be acted on.
    pub fn function(&self) -> &str {
        match self {
            Ub::UseAfterFree { function, .. }
            | Ub::DoubleFree { function, .. }
            | Ub::DeadStorageRead { function, .. }
            | Ub::Unproven { function, .. } => function,
        }
    }

    pub fn label(&self) -> &'static str {
        match self {
            Ub::UseAfterFree { .. } => "use-after-free",
            Ub::DoubleFree { .. } => "double-free",
            Ub::DeadStorageRead { .. } => "read of dead storage",
            Ub::Unproven { .. } => "UNPROVEN (a disclosure, not a finding)",
        }
    }
}

/// **THE THREE STATES A UB RESULT CAN BE IN, AND THE WHOLE REASON THIS ENUM EXISTS.**
///
/// `NotFound` and `ProvedAbsent` are the two that get collapsed, always in the same direction and
/// always to the same effect: a report that the code is clean when the truth is that the instrument
/// was blind. Over a model that encodes control flow only — where `data_is_trustworthy` holds for 2
/// of 1,754 functions — `NotFound` is the overwhelmingly common answer and `ProvedAbsent` is rare
/// and precious. Spelling them the same way would waste the rare one and misreport the common one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UbVerdict {
    /// Every statement modelled, every branch taken, nothing found. **A proof**, and the only state
    /// from which "this function has no UB of these kinds" may be said.
    ProvedAbsent,
    /// UB was witnessed. The count is of findings only; disclosures do not inflate it.
    Found(usize),
    /// Nothing found AND something unseen. **Not a proof**, and `unseen` says how far from one.
    NotFound { unseen: usize },
}

impl UbVerdict {
    /// Whether an absence claim may be made. `false` for both `Found` and `NotFound`, which is the
    /// asymmetry the whole module exists to preserve.
    pub fn proves_absence(&self) -> bool {
        matches!(self, UbVerdict::ProvedAbsent)
    }
}

/// Read a result into its verdict. **The only place the three states are decided.**
///
/// A free function over the slice rather than a method on a wrapper type, so that it can be driven
/// from a hand-built `Vec<Ub>` in a test without an interpreter run in front of it — the seam the
/// suite requires wherever a verdict would otherwise be computed inline from data the function
/// gathered itself.
///
/// Findings win over disclosures: a run that found a use-after-free AND could not see three other
/// blocks is `Found`, because the finding is true whatever the blind spots were.
pub fn verdict(out: &[Ub]) -> UbVerdict {
    let found = out.iter().filter(|u| u.is_finding()).count();
    if found > 0 {
        return UbVerdict::Found(found);
    }
    let unseen = out.len() - found;
    if unseen > 0 {
        return UbVerdict::NotFound { unseen };
    }
    UbVerdict::ProvedAbsent
}

// ── the abstract store ────────────────────────────────────────────────────────────────────────────

/// What the interpreter knows about one local's storage on this path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Storage {
    /// Storage exists. Either declared live or never killed.
    Live,
    /// Storage was killed in this block, and nothing revived it.
    Dead(BlockId),
}

/// The machine state carried along the path.
struct Store {
    storage: BTreeMap<Local, Storage>,
    /// `borrower -> referent`. Built from `_n = &_m`, and it is the edge that turns a dead local
    /// into a DANGLING POINTER rather than merely a dead slot.
    borrows: BTreeMap<Local, Local>,
}

impl Store {
    fn new() -> Store {
        Store { storage: BTreeMap::new(), borrows: BTreeMap::new() }
    }

    /// A local nothing has said anything about is [`Storage::Live`].
    ///
    /// The permissive default is the sound one HERE, and the direction matters: assuming an unseen
    /// local was dead would invent use-after-frees out of locals whose `StorageLive` this parser
    /// simply did not record — false findings, which are how a detector gets switched off.
    fn state(&self, l: Local) -> Storage {
        self.storage.get(&l).copied().unwrap_or(Storage::Live)
    }

    fn kill(&mut self, l: Local, at: BlockId) {
        self.storage.insert(l, Storage::Dead(at));
    }

    fn revive(&mut self, l: Local) {
        self.storage.insert(l, Storage::Live);
        // A local whose storage is fresh is no longer whatever it used to point at.
        self.borrows.remove(&l);
    }
}

/// `StorageLive(_3)` / `StorageDead(_3)` -> `(is_dead, 3)`.
fn storage_marker(text: &str) -> Option<(bool, Local)> {
    let (dead, rest) = if let Some(r) = text.strip_prefix("StorageDead(") {
        (true, r)
    } else if let Some(r) = text.strip_prefix("StorageLive(") {
        (false, r)
    } else {
        return None;
    };
    let rest = rest.trim_end_matches(')');
    crate::locals_in(rest).first().map(|l| (dead, *l))
}

/// Every local named inside a `(*_n)` in this text — the pointers this statement follows.
///
/// Text-level because a projection chain is text at this layer; [`crate::memory::MPlace`] parses one
/// place, and a statement may follow several. Over-broad in the safe direction: a local named next to
/// a deref that is not the one dereferenced costs a disclosure at worst, never a silent pass, because
/// a local it wrongly credits is one whose liveness is then CHECKED rather than skipped.
fn derefs_in(text: &str) -> Vec<Local> {
    let mut out = Vec::new();
    let b = text.as_bytes();
    for (i, c) in b.iter().enumerate() {
        if *c != b'*' {
            continue;
        }
        let rest = &text[i + 1..];
        // The first local after the star is the pointer being followed.
        if let Some(l) = crate::locals_in(rest).first() {
            if !out.contains(l) {
                out.push(*l);
            }
        }
    }
    out
}

// ── the interpreter ───────────────────────────────────────────────────────────────────────────────

/// **V-170 — walk one path of `mir` and report the undefined behaviour on it.**
///
/// `input` drives the branches: at each `switchInt` the next unconsumed byte selects an arm
/// (`byte % (targets + 1)`, with the last index meaning `otherwise`), so a finding always names an
/// input that reaches it. When `input` runs out the walk takes `otherwise` and says so.
///
/// # The return value is not a finding list
///
/// See the module header. Findings and disclosures share this vector, and **an empty vector is a
/// proof**. Use [`verdict`] rather than `is_empty()` on anything that matters — `NotFound` and
/// `ProvedAbsent` are both "no findings" and only one of them means the code is clean.
///
/// # Every function in the text, not just the first
///
/// [`crate::memory::memory_model`] errors when the text holds more than one function, because a
/// memory model is *about* one function and choosing would be a guess. This has no such problem:
/// there is nothing to choose. Each function is walked with the same `input` and its findings carry
/// its own name, so a fixture holding a broken function and a sound one reports exactly one.
pub fn ub_interp(mir: &str, input: &[u8]) -> Vec<Ub> {
    let cfgs = crate::parse(mir);
    if cfgs.is_empty() {
        return alloc::vec![Ub::Unproven {
            function: "<none>".to_string(),
            reason: "the MIR text parsed into no function at all, so nothing was executed and \
                     nothing may be concluded — an empty result here would be a proof about a \
                     program that was never read"
                .to_string(),
        }];
    }
    let mut out = Vec::new();
    for cfg in &cfgs {
        interpret(cfg, input, &mut out);
    }
    out
}

/// Walk one function.
fn interpret(cfg: &Cfg, input: &[u8], out: &mut Vec<Ub>) {
    let f = cfg.name.clone();

    // ── WHAT THE PARSER ITSELF COULD NOT READ, DISCLOSED BEFORE A SINGLE STEP ────────────────────
    //
    // These are `crate::Cfg`'s own honesty channels and they are consulted rather than trusted away.
    // An unparsed line is a statement that might have killed storage; an unmodelled rvalue is a
    // right-hand side that might have borrowed. Either one can hide the second half of a witness, so
    // neither may sit under a proof.
    if !cfg.unparsed.is_empty() {
        out.push(Ub::Unproven {
            function: f.clone(),
            reason: format!(
                "{} line(s) of this function did not parse, and an unparsed line may be the \
                 StorageDead or the borrow that completes a witness: {}",
                cfg.unparsed.len(),
                cfg.unparsed.join(" ; ")
            ),
        });
    }
    let unmodelled = cfg.unmodelled_rvalues();
    if !unmodelled.is_empty() {
        out.push(Ub::Unproven {
            function: f.clone(),
            reason: format!(
                "{} rvalue(s) are recognised but not modelled by this parser, so what they read or \
                 borrowed is invisible here: {}",
                unmodelled.len(),
                unmodelled.join(" ; ")
            ),
        });
    }
    if !cfg.edges_resolve() {
        out.push(Ub::Unproven {
            function: f.clone(),
            reason: "a terminator names a block that is not in this graph, so the walk below \
                     followed a truncated control-flow graph"
                .to_string(),
        });
    }

    let mut store = Store::new();
    let mut seen: BTreeSet<BlockId> = BTreeSet::new();
    let mut branches_not_taken = 0usize;
    let mut fuel = input.iter().copied();
    let mut at: BlockId = match cfg.entry() {
        Some(b) => b.id,
        None => {
            out.push(Ub::Unproven {
                function: f,
                reason: "this function has no entry block, so no path exists to execute".to_string(),
            });
            return;
        }
    };

    loop {
        if !seen.insert(at) {
            // A LOOP. Stopping is the honest move and the disclosure is what makes it honest:
            // unrolling needs a bound on the trip count, which needs the value layer this module
            // does not have, and choosing a bound would report a clean sweep over the iterations
            // nobody ran.
            out.push(Ub::Unproven {
                function: f.clone(),
                reason: format!(
                    "control returned to bb{at}, so this path contains a loop. The walk stops here \
                     rather than choosing a trip count it cannot justify, and every later block is \
                     unexamined"
                ),
            });
            return;
        }
        let Some(block) = cfg.block(at) else {
            out.push(Ub::Unproven {
                function: f.clone(),
                reason: format!("bb{at} is named by a terminator but is not in the graph"),
            });
            return;
        };

        for st in &block.statements {
            step(cfg, &f, block.id, st, &mut store, out);
        }

        match &block.terminator {
            Terminator::Goto(next) => at = *next,
            Terminator::SwitchInt { on, on_place, targets, otherwise } => {
                // A discriminant read is a read like any other, and a switch on a dead local is
                // exactly as undefined as an arithmetic one.
                check_read(&f, block.id, &format!("_{on}"), &store, out);
                // ...but `on` is only EVERY local read when the place is not a multi-local
                // projection. `switchInt(copy (*_1)[_7])` also reads `_7`, which the terminator
                // cannot hold, so a use-after-free of the index would go unchecked here. An
                // unchecked read is reported as unchecked; an empty `Ub` vector is a PROOF in this
                // module, and a gap that stayed silent would be folded into one.
                if !on_place.reads_accounted() {
                    out.push(Ub::Unproven {
                        function: f.clone(),
                        reason: format!(
                            "the switch in bb{} branches on a place built from more than one local, \
                             so only its base `_{on}` was checked for liveness",
                            block.id
                        ),
                    });
                }
                let arms = targets.len() + 1;
                let pick = match fuel.next() {
                    Some(b) => (b as usize) % arms,
                    None => {
                        // Out of input: take `otherwise`, and say so. Silently defaulting is how a
                        // fuzz driver's short input turns into a claim about the whole function.
                        out.push(Ub::Unproven {
                            function: f.clone(),
                            reason: format!(
                                "the input ran out at the switch in bb{}, so the fallthrough arm \
                                 was taken by default rather than chosen",
                                block.id
                            ),
                        });
                        targets.len()
                    }
                };
                branches_not_taken += arms - 1;
                at = if pick < targets.len() { targets[pick].1 } else { *otherwise };
            }
            Terminator::Drop { place, target, .. } => {
                if let Some(l) = *place {
                    match store.state(l) {
                        Storage::Dead(killed_at) => out.push(Ub::DoubleFree {
                            function: f.clone(),
                            block: block.id,
                            local: l,
                            killed_at,
                        }),
                        Storage::Live => {}
                    }
                    store.kill(l, block.id);
                } else {
                    out.push(Ub::Unproven {
                        function: f.clone(),
                        reason: format!(
                            "the drop in bb{} is of a projected place this parser did not reduce to \
                             a local, so the storage it ended is not tracked",
                            block.id
                        ),
                    });
                }
                at = *target;
            }
            Terminator::Call { target, .. } => {
                // A CALL IS A HOLE, and naming it is the whole of what this module can do about it.
                // The callee may free, may store a pointer, may do neither, and none of that is in
                // this function's MIR. This is where `Box`, `alloc`, `dealloc` and `free` all land.
                out.push(Ub::Unproven {
                    function: f.clone(),
                    reason: format!(
                        "bb{} calls another function, whose effect on storage is not visible from \
                         this MIR. Allocation and deallocation both arrive this way, so a heap \
                         use-after-free cannot be witnessed here",
                        block.id
                    ),
                });
                match target {
                    Some(next) => at = *next,
                    None => return,
                }
            }
            Terminator::Assert { success, .. } => at = *success,
            Terminator::Return => break,
            Terminator::Diverge(what) => {
                out.push(Ub::Unproven {
                    function: f.clone(),
                    reason: format!(
                        "the path ends in bb{} at `{what}`, so any block after it is unexamined",
                        block.id
                    ),
                });
                return;
            }
            Terminator::Unmodelled(text) => {
                out.push(Ub::Unproven {
                    function: f.clone(),
                    reason: format!(
                        "bb{} ends in a terminator this parser does not model, so control left the \
                         walk here: {text}",
                        block.id
                    ),
                });
                return;
            }
        }
    }

    // ── THE PATHS NOT TAKEN. The disclosure that keeps one input from becoming a claim about a
    //    function. Without it a straight-run over a branching function would return empty and read
    //    as a proof, which is precisely the collapse `UbVerdict` exists to prevent.
    if branches_not_taken > 0 {
        out.push(Ub::Unproven {
            function: f,
            reason: format!(
                "{branches_not_taken} branch(es) were not taken on this input, so this result is \
                 about ONE path and not about the function"
            ),
        });
    }
}

/// One statement, executed.
fn step(cfg: &Cfg, f: &str, block: BlockId, st: &crate::Statement, store: &mut Store, out: &mut Vec<Ub>) {
    // ── STORAGE MARKERS. `Rvalue::Marker` is what the parser turns them into, and reading them
    //    from the text keeps the one place that understands MIR syntax at one.
    if let Rvalue::Marker(text) = &st.rv {
        if let Some((dead, l)) = storage_marker(text) {
            if dead {
                store.kill(l, block);
            } else {
                store.revive(l);
            }
        }
        return;
    }

    // ── READS. Every deref on the right-hand side is a pointer followed; every deref on the LEFT is
    //    a write through one, and a write through a dangling pointer is the same UB as a read.
    check_read(f, block, &st.rvalue, store, out);
    // The ASSIGNED place is a read only where it follows a pointer: `(*_4) = ...` dereferences
    // `_4`, while `_3 = ...` merely writes `_3` and must not be reported as reading it. Passing
    // the whole place text through the direct-read arm would call every assignment target a read
    // and bury a real finding under one per statement.
    check_through_pointers(f, block, &st.place_text, store, out);

    // ── BORROWS. `_n = &_m` makes `_n` point at `_m`, which is the edge that lets a later
    //    `StorageDead(_m)` turn `_n` into a dangling pointer rather than an unrelated local.
    if let (Some(dst), Rvalue::Ref { place, .. }) = (st.place, &st.rv) {
        if let Some(src) = crate::locals_in(&place.text).first() {
            store.borrows.insert(dst, *src);
        }
    } else if let Some(dst) = st.place {
        // Any other whole-local assignment overwrites whatever `dst` used to point at. A stale
        // borrow edge left behind here would attribute a later deref to a referent this local no
        // longer holds — a finding about the wrong storage, which is worse than none.
        //
        // A COPY of a pointer PROPAGATES the edge: `_5 = copy _4` makes `_5` point wherever `_4`
        // did, and dropping that would lose the witness one move later.
        match crate::locals_in(&st.rvalue).first().and_then(|src| store.borrows.get(src).copied()) {
            Some(referent) => {
                store.borrows.insert(dst, referent);
            }
            None => {
                store.borrows.remove(&dst);
            }
        }
    }

    let _ = cfg;
}

/// Every pointer this text follows, checked against the store. **The half that applies to a write
/// target as well as a read**: dereferencing a dangling pointer is undefined in either direction.
fn check_through_pointers(f: &str, block: BlockId, text: &str, store: &Store, out: &mut Vec<Ub>) {
    for through in derefs_in(text) {
        // Through a pointer: the REFERENT's storage is what matters, not the pointer's own.
        if let Some(referent) = store.borrows.get(&through).copied() {
            if let Storage::Dead(killed_at) = store.state(referent) {
                out.push(Ub::UseAfterFree {
                    function: f.to_string(),
                    block,
                    place: text.to_string(),
                    through,
                    referent,
                    killed_at,
                });
            }
        }
        // And the pointer itself must be live to be read at all.
        if let Storage::Dead(killed_at) = store.state(through) {
            out.push(Ub::DeadStorageRead {
                function: f.to_string(),
                block,
                local: through,
                killed_at,
            });
        }
    }
}

/// A value being READ: every pointer it follows, plus — when it follows none — the locals it names
/// directly. A local read after its own `StorageDead` is undefined with no pointer involved.
fn check_read(f: &str, block: BlockId, text: &str, store: &Store, out: &mut Vec<Ub>) {
    check_through_pointers(f, block, text, store, out);
    if text.contains('*') {
        // A text that derefs has already been judged through the pointer. Also crediting the bare
        // locals inside it would report the SAME use twice under two labels, and a finding counted
        // twice is a count nobody can reconcile against the source.
        return;
    }
    for l in crate::locals_in(text) {
        if let Storage::Dead(killed_at) = store.state(l) {
            out.push(Ub::DeadStorageRead {
                function: f.to_string(),
                block,
                local: l,
                killed_at,
            });
        }
    }
}

#[cfg(test)]
#[path = "ub_tests.rs"]
mod ub_tests;

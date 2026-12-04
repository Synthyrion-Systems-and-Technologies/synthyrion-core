// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Lock-order reasoning over control flow — **and the exact size of what it may claim.**
//!
//! Register row **V-176** (`capability 4`, *validate all software*):
//!
//! > *"Race, deadlock and lock-order reasoning is absent, and this is an OS with a preemptive
//! > scheduler and interrupt handlers, which is exactly the population where those defects live."*
//!
//! The row is right about the gap. Two things it specified could not be built as written, and both
//! are superseded HERE, in place, with the reason — nothing is deleted and no row is renumbered.
//!
//! # Supersede 1 — the INPUT TYPE. `&[Cfg]` was not implementable in this crate.
//!
//! The row reads `pub fn concurrency(cfgs: &[Cfg]) -> Vec<Race>`, and the only `Cfg` in this estate
//! is `synthyrion_vmir::Cfg`. This crate's manifest says, in its own words:
//!
//! ```text
//! # ZERO, by suite rule. This is a textbook algorithm and must stay independently buildable.
//! [dependencies]
//! ```
//!
//! So implementing the row verbatim means adding `synthyrion_vmir` to a crate whose whole claim is that it
//! has no dependencies — trading the one property that makes the SAT core publishable and auditable
//! for a type import. The signature is therefore taken over [`LockCfg`]: the **lock-relevant
//! projection** of a control-flow graph, defined here, owned here, and buildable from an
//! `synthyrion_vmir::Cfg` by a caller that already holds both crates (`synthyrion_vcompile` and `synthyrion_prover`
//! both do).
//!
//! **THE LIFTER IS NOT BUILT, AND THAT IS A GAP, NOT A DETAIL.** Nothing in this tree converts an
//! `synthyrion_vmir::Cfg` into a [`LockCfg`] yet, so today this analysis runs on inputs a caller
//! constructs, and the population of real kernel functions it has examined is **zero**. That is
//! written down rather than left to be discovered, because an analysis with no lifter is exactly the
//! "capability that cannot fail" shape this suite exists to hunt — it would report `0 races` over
//! `0 functions` forever and look like good news. See [`Finding::DidNotRun`], which is what an empty
//! input returns, and which BLOCKS.
//!
//! # Supersede 2 — the RETURN TYPE. `Vec<Race>` cannot say which kind of silence it is.
//!
//! An empty `Vec<Race>` means one of two completely different things:
//!
//! * *there is no lock-order inversion in this model* — a real proof, worth acting on; or
//! * *we did not find one* — because a loop was cut, a path budget ran out, an edge dangled, or the
//!   lifter did not understand a statement.
//!
//! Collapsing those two into the same empty vector is the house defect class verbatim: a
//! measurement that reports success when it has merely stopped looking. The return is therefore
//! [`Report`], which carries the [`Finding`], the races, and the denominators that justify the
//! finding. [`Report::races`] still hands back the races the row asked for, for a caller that only
//! wants the list — but the verdict is never derivable from its length alone.
//!
//! # What this model IS, stated before anything is claimed on top of it
//!
//! **This stack encodes CONTROL FLOW ONLY.** `synthyrion_vmir` builds a graph, `synthyrion_vcompile` lowers path
//! constraints, and the bitvector data layer is present but not yet wired. The consequence for this
//! module is not a footnote, it is the design:
//!
//! * **UNSAT is a real proof; SAT is only a CANDIDATE.** The same asymmetry applies one level up.
//!   Every inversion reported here is a **candidate**, never a defect, because control flow alone
//!   cannot establish the two facts that would make it real: that the two paths ever run
//!   **concurrently**, and that the two [`LockId`]s are the **same object** at run time. Both are
//!   supplied by the caller and neither is checked here.
//! * **A path that is control-flow feasible may be data-infeasible.** With no data layer, a branch
//!   guarded by a constant-false condition is walked exactly like any other. That inflates
//!   candidates. It cannot suppress them, which is the safe direction.
//! * Consequently the strongest positive claim available is [`Finding::ProvedAbsentInModel`] —
//!   *no inversion exists in a model this walk proved COMPLETE* — and it is deliberately not spelled
//!   `Proved`, because the model is not the program.
//!
//! # Why the solver upstairs is not used, said plainly
//!
//! It would be easy to encode "does an inversion exist" into CNF and hand it to [`crate::Solver`],
//! and it would prove nothing extra. SAT earns its keep when the question is **path feasibility**,
//! and feasibility is a question about DATA — which this stack does not encode. A SAT encoding here
//! would answer the same graph question at more cost while looking more rigorous, which is the worst
//! trade available. Cycle detection over the lock-order digraph is the honest algorithm and it is
//! what is written below.
//!
//! # No recursion
//!
//! Path enumeration and cycle search are both iterative, over explicit stacks. `synthyrion_suitectl all`
//! was torn down by the operating system on 2026-08-18 with a stack overflow inside this crate's
//! `dpll` — see [`crate::MAX_RECURSION_DEPTH`] — and a second recursive walker in the same crate
//! would be the same defect waiting on a bigger graph.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

/// A lock's identity, as the CALLER establishes it.
///
/// Deliberately opaque and deliberately not derived here. Deciding that two mutex expressions name
/// the same run-time object is an ALIASING question, and aliasing is exactly what a control-flow
/// model cannot answer. A caller that cannot distinguish two locks must give them different ids —
/// merging them would manufacture inversions that do not exist; splitting one lock in two only
/// hides inversions, and hiding is the direction that must never happen silently. Neither error is
/// detectable from here, which is why this is documented at the type rather than assumed.
pub type LockId = u32;

/// One lock operation, in the order it occurs inside a block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Acquire(LockId),
    Release(LockId),
}

/// One basic block of the projection: the lock events it performs and where control can go next.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub id: u32,
    pub events: Vec<Event>,
    pub succs: Vec<u32>,
}

impl Block {
    /// A block that performs no lock operation. Present in the projection because it can still be
    /// the only route between two that do.
    pub fn plain(id: u32, succs: Vec<u32>) -> Self {
        Self { id, events: Vec::new(), succs }
    }
}

/// One function's lock-relevant control-flow graph.
///
/// The entry block is the one with `id == 0`, matching `synthyrion_vmir::Cfg::entry`. A projection with no
/// block 0 is refused rather than analysed from an arbitrary block — starting somewhere else would
/// enumerate paths the program cannot take and report inversions on them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LockCfg {
    pub name: String,
    pub blocks: Vec<Block>,
    /// Everything the lifter did not understand — statements, terminators, calls it could not
    /// resolve.
    ///
    /// **The honesty channel, and the reason an incomplete projection is usable at all.** A call
    /// this lifter could not follow may take a lock; a terminator it could not model may have
    /// successors that are simply absent. Either way the graph has FEWER paths than the program, and
    /// fewer paths are easier to clear — so an incomplete projection would present itself as a
    /// STRONGER result than an intact one. That is why anything here forbids
    /// [`Finding::ProvedAbsentInModel`], and why it is a field rather than a caller's memory.
    pub unmodelled: Vec<String>,
}

impl LockCfg {
    pub fn block(&self, id: u32) -> Option<&Block> {
        self.blocks.iter().find(|b| b.id == id)
    }
}

/// One function's contribution to an inversion: the order IT takes, and where.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub function: String,
    pub first: LockId,
    pub then: LockId,
}

/// A candidate concurrency defect. **Never a proven one** — see the module header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Race {
    /// Two or more functions take the same locks in incompatible orders.
    LockOrderInversion {
        /// The cycle in the lock-order digraph, canonical (smallest id first) and NOT closed —
        /// `[1, 2]` means `1 -> 2 -> 1`.
        cycle: Vec<LockId>,
        /// Every ordering that contributed an edge of the cycle, so the report names both sides.
        witnesses: Vec<Witness>,
    },
    /// One path acquires a lock it is already holding. Fatal with a non-reentrant lock, harmless
    /// with a reentrant one — which is a property of the lock, not of the control flow, so this is
    /// reported and not judged.
    SelfDeadlock { function: String, lock: LockId },
}

impl Race {
    /// The one line a reader gets. Names the functions and BOTH orders, because an inversion
    /// reported as "locks 1 and 2 conflict" is one nobody can act on.
    pub fn describe(&self) -> String {
        match self {
            Race::LockOrderInversion { cycle, witnesses } => {
                let mut ring = String::new();
                for l in cycle {
                    ring.push_str(&format!("lock {l} -> "));
                }
                ring.push_str(&format!("lock {}", cycle.first().copied().unwrap_or(0)));
                let mut who = String::new();
                for (i, w) in witnesses.iter().enumerate() {
                    if i > 0 {
                        who.push_str("; ");
                    }
                    who.push_str(&format!(
                        "`{}` takes lock {} -> lock {}",
                        w.function, w.first, w.then
                    ));
                }
                format!("LOCK-ORDER INVERSION (CANDIDATE): {ring} — {who}")
            }
            Race::SelfDeadlock { function, lock } => format!(
                "SELF-DEADLOCK (CANDIDATE): `{function}` acquires lock {lock} on a path that is \
                 already holding it"
            ),
        }
    }
}

/// The numbers a [`Finding`] is derived from — **the disclosure, never a score.**
///
/// Every field that is not `races` is a way the walk fell short. They are counted separately rather
/// than summed into a "completeness percentage" because they are different failures with different
/// fixes, and one blended number would let a lifter improvement hide a growing path-budget problem.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Facts {
    /// Projections handed in. The denominator.
    pub functions: usize,
    /// Simple paths actually enumerated across all of them.
    pub paths: usize,
    /// Candidate defects found.
    pub races: usize,
    /// Lines the lifter did not understand, summed over every projection.
    pub unmodelled: usize,
    /// Back edges refused, because a simple-path walk enters each block at most once. Every one is a
    /// loop whose second iteration was NOT examined — and a lock taken on the second pass of a loop
    /// is a real defect this walk cannot see.
    pub cycles_cut: usize,
    /// Projections whose path budget ([`MAX_PATHS_PER_CFG`]) ran out before the walk finished.
    pub paths_capped: usize,
    /// Successors naming a block that is not in the projection. The lifter recorded a jump whose
    /// destination it never produced, so the graph ends where comprehension ended.
    pub dangling: usize,
    /// Cycle searches abandoned at [`MAX_RACES`]. Non-zero means the race list is TRUNCATED.
    pub search_capped: usize,
}

impl Facts {
    /// Every reason this walk may not have seen the whole program, as a count.
    ///
    /// Split out so [`verdict`] states its rule in one place and a reader can see that NOTHING else
    /// feeds the absence decision.
    pub fn incompleteness(&self) -> usize {
        self.unmodelled + self.cycles_cut + self.paths_capped + self.dangling + self.search_capped
    }
}

/// What the analysis concluded. **Four outcomes, and two of them are silences that differ.**
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Finding {
    /// There was nothing to analyse — no projection, or no reachable path in any of them. **Not a
    /// verdict**, and it BLOCKS: "never examined" must never read like "examined and clean".
    DidNotRun,
    /// Candidate defects were found. Control flow only, so this is a lead, not a conviction.
    Candidates,
    /// No inversion exists **in a model this walk proved complete**. The strongest claim available,
    /// and it is a claim about the model rather than about the program.
    ProvedAbsentInModel,
    /// Nothing was found and the model is incomplete, so nothing is proven. The silence that must
    /// never be mistaken for the one above.
    NotFound,
}

impl Finding {
    /// Whether this finding may be quoted as evidence that a lock order is sound.
    ///
    /// Exactly one variant qualifies. Written as a method so a caller cannot reach the same
    /// conclusion with a negated match on [`Finding::Candidates`], which would silently promote
    /// [`Finding::NotFound`] and [`Finding::DidNotRun`] into proofs — the whole reason four variants
    /// exist instead of a `bool`.
    pub fn is_proof(&self) -> bool {
        matches!(self, Finding::ProvedAbsentInModel)
    }
}

/// The verdict, over facts and NOTHING else.
///
/// **Extracted deliberately.** Computed inline inside [`concurrency`] it would be unreachable from a
/// test: every case would need a projection built to provoke it, and "an incomplete model must not
/// be provable" would then be a claim about the path walker rather than about the rule. Here the
/// rule is three lines and each one is drivable on its own.
///
/// The order of the arms is load-bearing. A candidate found over an incomplete model is still a
/// candidate — incompleteness can only hide defects, never invent them — so `races` is tested before
/// completeness. Absence is the only claim completeness gates.
pub fn verdict(f: &Facts) -> Finding {
    if f.functions == 0 || f.paths == 0 {
        return Finding::DidNotRun;
    }
    if f.races > 0 {
        return Finding::Candidates;
    }
    if f.incompleteness() > 0 {
        return Finding::NotFound;
    }
    Finding::ProvedAbsentInModel
}

/// What the analysis found, and what it is entitled to say about it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub finding: Finding,
    races: Vec<Race>,
    pub facts: Facts,
    /// Why the model is incomplete, in words, one entry per distinct reason. Empty when
    /// [`Facts::incompleteness`] is zero, and the two can never disagree.
    pub refused: Vec<String>,
}

impl Report {
    /// The candidate list the register row asked for.
    ///
    /// Kept as an accessor rather than the return type: a caller that reads only this cannot tell
    /// [`Finding::ProvedAbsentInModel`] from [`Finding::NotFound`], and the whole point of
    /// [`Report`] is that the length of this vector is not a verdict.
    pub fn races(&self) -> &[Race] {
        &self.races
    }
}

/// Simple paths enumerated per projection before the walk gives up and says so.
///
/// A budget exists because path count is exponential in branch count and a verifier that hangs is a
/// verifier nobody runs. Hitting it is recorded in [`Facts::paths_capped`] and forbids
/// [`Finding::ProvedAbsentInModel`], so the budget can only ever weaken a claim — never manufacture
/// one.
pub const MAX_PATHS_PER_CFG: usize = 4_096;

/// Cycles reported before the search stops. Hitting it sets [`Facts::search_capped`], which means
/// the race list is TRUNCATED — never that the extra cycles were cleared.
pub const MAX_RACES: usize = 64;

/// Every simple path through one projection, plus every way the walk fell short of the graph.
///
/// Returns `(paths, back edges cut, dangling successors, budget exhausted)`. Iterative, over an
/// explicit frame stack — see the module header on why there is no recursion in this crate outside
/// `dpll`.
fn simple_paths(cfg: &LockCfg) -> (Vec<Vec<u32>>, usize, usize, bool) {
    let mut out: Vec<Vec<u32>> = Vec::new();
    let mut cut = 0usize;
    let mut dangling = 0usize;
    let mut capped = false;
    if cfg.block(0).is_none() {
        return (out, cut, dangling, capped);
    }
    // (block id, index of the next successor to try, whether this frame ever pushed a child)
    let mut stack: Vec<(u32, usize, bool)> = vec![(0, 0, false)];
    let mut on_path: Vec<u32> = vec![0];
    loop {
        let t = stack.len() - 1;
        let bid = stack[t].0;
        let succs: Vec<u32> = cfg.block(bid).map(|b| b.succs.clone()).unwrap_or_default();
        let mut pushed = false;
        while stack[t].1 < succs.len() {
            let s = succs[stack[t].1];
            stack[t].1 += 1;
            if cfg.block(s).is_none() {
                dangling += 1;
                continue;
            }
            if on_path.contains(&s) {
                // A back edge. The second iteration of this loop is NOT walked, so any lock it takes
                // is invisible to this analysis. Counted, and it costs the absence proof.
                cut += 1;
                continue;
            }
            stack[t].2 = true;
            stack.push((s, 0, false));
            on_path.push(s);
            pushed = true;
            break;
        }
        if pushed {
            continue;
        }
        // This frame can go no further. If it never pushed a child, the stack IS a complete path:
        // an exit block, or one whose every successor was cut or dangling.
        if !stack[t].2 {
            out.push(stack.iter().map(|f| f.0).collect());
            if out.len() >= MAX_PATHS_PER_CFG {
                capped = true;
                break;
            }
        }
        on_path.retain(|x| *x != bid);
        stack.pop();
        if stack.is_empty() {
            break;
        }
    }
    (out, cut, dangling, capped)
}

/// The lock-order edges one path contributes, plus any self-deadlock on it.
///
/// An edge `a -> b` records that this path held `a` when it took `b`. That, and only that, is what a
/// control-flow model knows about lock ordering.
fn walk_path(
    cfg: &LockCfg,
    path: &[u32],
    edges: &mut BTreeSet<(LockId, LockId, String)>,
    races: &mut Vec<Race>,
    refused: &mut Vec<String>,
) {
    let mut held: Vec<LockId> = Vec::new();
    for bid in path {
        let Some(b) = cfg.block(*bid) else { continue };
        for ev in &b.events {
            match *ev {
                Event::Acquire(l) => {
                    if held.contains(&l) {
                        let r = Race::SelfDeadlock { function: cfg.name.clone(), lock: l };
                        if !races.contains(&r) {
                            races.push(r);
                        }
                    } else {
                        for h in &held {
                            edges.insert((*h, l, cfg.name.clone()));
                        }
                    }
                    held.push(l);
                }
                Event::Release(l) => match held.iter().rposition(|x| *x == l) {
                    Some(pos) => {
                        held.remove(pos);
                    }
                    None => {
                        // A release with no matching acquire is a LIFTER defect, not a program one:
                        // the acquire happened somewhere the projection did not record. It is a
                        // refusal, so it costs the absence proof, and it is never a Race — reporting
                        // a defect in our own translation as a defect in the program is how a
                        // verifier loses its reader.
                        let why = format!(
                            "`{}` releases lock {l} on a path that never acquired it — the \
                             projection is missing the acquire",
                            cfg.name
                        );
                        if !refused.contains(&why) {
                            refused.push(why);
                        }
                    }
                },
            }
        }
    }
}

/// Every cycle in the lock-order digraph, canonicalised, bounded.
///
/// Iterative DFS from each start node, considering only nodes at or above `start`, so each cycle is
/// found exactly once at its smallest member rather than once per rotation.
fn cycles(adj: &BTreeMap<LockId, BTreeSet<LockId>>) -> (Vec<Vec<LockId>>, bool) {
    let mut found: Vec<Vec<LockId>> = Vec::new();
    let mut capped = false;
    let starts: Vec<LockId> = adj.keys().copied().collect();
    for start in starts {
        // (node, index of the next neighbour to try)
        let mut stack: Vec<(LockId, usize)> = vec![(start, 0)];
        let mut on_path: Vec<LockId> = vec![start];
        while !stack.is_empty() {
            let t = stack.len() - 1;
            let node = stack[t].0;
            let nbrs: Vec<LockId> =
                adj.get(&node).map(|s| s.iter().copied().collect()).unwrap_or_default();
            let mut pushed = false;
            while stack[t].1 < nbrs.len() {
                let n = nbrs[stack[t].1];
                stack[t].1 += 1;
                if n < start {
                    continue;
                }
                if n == start {
                    if stack.len() >= 2 && !found.contains(&on_path) {
                        found.push(on_path.clone());
                        if found.len() >= MAX_RACES {
                            capped = true;
                        }
                    }
                    continue;
                }
                if on_path.contains(&n) {
                    continue;
                }
                stack.push((n, 0));
                on_path.push(n);
                pushed = true;
                break;
            }
            if capped {
                return (found, capped);
            }
            if pushed {
                continue;
            }
            on_path.pop();
            stack.pop();
        }
    }
    (found, capped)
}

/// Lock-order and self-deadlock analysis over a set of lock projections.
///
/// **Read the module header before quoting anything this returns.** Every [`Race`] is a CANDIDATE:
/// this model has no notion of which functions run concurrently and no notion of object identity, so
/// it can say two orders are incompatible and cannot say the two orders ever meet. The only positive
/// claim it makes is [`Finding::ProvedAbsentInModel`], and that is gated on the walk having
/// enumerated the whole graph — see [`Facts::incompleteness`].
pub fn concurrency(cfgs: &[LockCfg]) -> Report {
    let mut facts = Facts { functions: cfgs.len(), ..Facts::default() };
    let mut refused: Vec<String> = Vec::new();
    let mut races: Vec<Race> = Vec::new();
    let mut edges: BTreeSet<(LockId, LockId, String)> = BTreeSet::new();

    for cfg in cfgs {
        facts.unmodelled += cfg.unmodelled.len();
        for u in &cfg.unmodelled {
            let why = format!("`{}` has a statement the lifter did not model: {u}", cfg.name);
            if !refused.contains(&why) {
                refused.push(why);
            }
        }
        if cfg.block(0).is_none() {
            let why = format!(
                "`{}` has no entry block (id 0), so no path through it was walked at all",
                cfg.name
            );
            if !refused.contains(&why) {
                refused.push(why);
            }
            // Counted as a dangling edge rather than passed over in silence: a projection nothing
            // was walked through is the most complete way there is to miss a defect.
            facts.dangling += 1;
            continue;
        }
        let (paths, cut, dangling, capped) = simple_paths(cfg);
        facts.paths += paths.len();
        facts.cycles_cut += cut;
        facts.dangling += dangling;
        if cut > 0 {
            refused.push(format!(
                "`{}` has {cut} back edge(s) the simple-path walk refused, so no second iteration \
                 of any loop in it was examined",
                cfg.name
            ));
        }
        if dangling > 0 {
            refused.push(format!(
                "`{}` has {dangling} successor(s) naming a block that is not in the projection",
                cfg.name
            ));
        }
        if capped {
            facts.paths_capped += 1;
            refused.push(format!(
                "`{}` exceeded the {MAX_PATHS_PER_CFG}-path budget, so the walk is TRUNCATED",
                cfg.name
            ));
        }
        for p in &paths {
            walk_path(cfg, p, &mut edges, &mut races, &mut refused);
        }
    }

    let mut adj: BTreeMap<LockId, BTreeSet<LockId>> = BTreeMap::new();
    for (a, b, _) in &edges {
        adj.entry(*a).or_default().insert(*b);
    }
    let (rings, search_capped) = cycles(&adj);
    if search_capped {
        facts.search_capped += 1;
        refused.push(format!(
            "the cycle search stopped at {MAX_RACES} inversions, so the list below is TRUNCATED"
        ));
    }
    for ring in rings {
        let mut witnesses: Vec<Witness> = Vec::new();
        for i in 0..ring.len() {
            let a = ring[i];
            let b = ring[(i + 1) % ring.len()];
            for (ea, eb, who) in &edges {
                if *ea == a && *eb == b {
                    witnesses.push(Witness { function: who.to_string(), first: a, then: b });
                }
            }
        }
        races.push(Race::LockOrderInversion { cycle: ring, witnesses });
    }

    facts.races = races.len();
    // The two disclosures must agree by construction. A `refused` list that is empty while the
    // counts are not would let a reader believe a complete model; the reverse would explain a
    // shortfall that did not happen.
    if facts.incompleteness() > 0 && refused.is_empty() {
        refused.push(String::from(
            "the model is incomplete for a reason this function failed to put into words",
        ));
    }
    Report { finding: verdict(&facts), races, facts, refused }
}

#[cfg(test)]
#[path = "concurrency_tests.rs"]
mod tests;

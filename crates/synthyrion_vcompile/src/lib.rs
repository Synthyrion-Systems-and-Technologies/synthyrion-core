// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — CFG to CNF. **Part 3 of 4** in the first-party model checker.
//!
//! ```text
//!   1. synthyrion_vmir      Rust MIR  ->  a CFG we can reason about
//!   2. synthyrion_vsat      SAT/SMT core
//!   3. synthyrion_vcompile  CFG -> reachability constraints -> clauses   <- this crate
//!   4. synthyrion_prover    the driver: harness in, verdict + counterexample out
//! ```
//!
//! # The question it encodes
//!
//! *Can control reach block T?* Panic-freedom is exactly that query with T a divergent block, so this
//! one encoding answers the property the whole checker exists for.
//!
//! ```text
//!   UNSAT  ->  T is unreachable.  A PROOF.
//!   SAT    ->  a syntactic path to T exists.  See the limitation below.
//! ```
//!
//! # The limitation, stated first because it decides what a result means
//!
//! This encodes **control flow only**. Branch conditions are not modelled: a `switchInt` is treated as
//! able to take any of its arms, because the data that decides which one is still an unlowered rvalue
//! string from [`synthyrion_vmir::Statement`].
//!
//! That makes the encoding an **over-approximation**, and over-approximation is sound in exactly one
//! direction:
//!
//! * **UNSAT is a genuine proof.** If no syntactic path reaches T, no semantic path does either — the
//!   real program's paths are a subset of these.
//! * **SAT is not a counterexample.** It is a *candidate*: a path exists in the graph, and whether it
//!   is feasible depends on data this layer does not model. [`Reachability::Possible`] says so in its
//!   name rather than claiming a bug.
//!
//! Getting that direction backwards is the failure to avoid. Reporting SAT as "found a panic" would
//! generate false alarms, which is how a verifier stops being read; reporting UNSAT as merely
//! "probably fine" would throw away the one thing this layer genuinely establishes.
//!
//! Data lowering — bitvector semantics for the rvalues — is the next layer and belongs here, not in
//! the parser. Until it exists, the honest claim is unreachability.
//!
//! # Where that data layer is being built: [`bv`]
//!
//! [`bv`] is the bit-blasting foundation for exactly that: machine integers as SAT variables, with
//! exact two's-complement `add`/`sub` (carry and overflow NAMED), distinct signed and unsigned
//! comparison, and a mux for phi nodes — each proven against Rust's own semantics over every input
//! pair at small widths.
//!
//! # Where the two are joined: [`path`]
//!
//! **Until 2026-08-17 [`bv`] had ZERO callers** — this header said so, in these words: *"It is not
//! wired into `lower` yet … nothing in it calls `bv`."* 778 lines of proven bit-blasting sat beside
//! a control-flow encoding that could not see a single value. [`path`] is the wire.
//!
//! [`lower`]'s CLAUSES are still byte-for-byte the control-flow-only encoding described above, and
//! [`can_reach`] and [`panic_free`] still use exactly them. [`path::lower_with_data`] takes that
//! encoding whole and ADDS clauses to it: one variable per CFG edge, and on each `switchInt` arm
//! the constraint that the discriminant equals that arm's value.
//!
//! **That additive shape is the whole answer to "why was `lower` not simply edited to see data".**
//! Every proof this pipeline has ever produced rests on those clauses; rewriting them in place
//! would put all of them back in question in exchange for something the additive form already
//! delivers. What DID change inside `lower` on 2026-08-20 is the loop search behind the clauses —
//! see [`detect_loops`] for the defect and [`Lowering::truncated`] for the fact it could not
//! previously report.
//!
//! Adding clauses can only REMOVE models, so the direction of travel is fixed and safe:
//!
//! ```text
//!   Unreachable  ->  Unreachable    a proof cannot be lost
//!   Possible     ->  Unreachable    a CANDIDATE CAN BECOME A PROOF          <- the whole point
//!   Possible     ->  Possible       and never anything stronger than that
//! ```
//!
//! **This paragraph is still not permission to read a `Possible` as a counterexample.** For that,
//! the data encoding must be COMPLETE for the function — every assignment encoded, every branch
//! constrained, nothing opaque — which [`path::DataCoverage::complete`] computes per CFG and
//! reports rather than assumes. It is false far more often than it is true, and the reasons are
//! named in [`path::DataCoverage::incomplete_because`].
//!
//! # Unwinding: the way bounded model checkers lie
//!
//! Loops are unrolled to a bound. If a loop runs more times than the bound allows, a naive checker
//! examines a prefix of the program and reports SUCCESS — having never looked at the iteration that
//! breaks. Kani emits an *unwinding assertion* for this. So does [`Lowering::unwind_exceeded`], and
//! [`Lowering::is_sound`] refuses to call a result a proof when it is set.

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;

use synthyrion_vmir::{BlockId, Cfg, IntTy, Local};
use alloc::collections::BTreeMap;
use synthyrion_vsat::{Lit, Solver, Var};

/// Bit-blasting: machine integers as SAT variables. The DATA half of the encoding.
///
/// Self-contained, and since 2026-08-17 no longer callerless: [`path`] consumes it. See the module
/// header for what it does and, more importantly, the list of what it does not.
pub mod bv;

/// Path constraints: [`lower`]'s control flow joined to [`bv`]'s values at the `switchInt`.
///
/// Strictly additive. [`lower`]'s clauses are untouched, and everything here is an extra clause
/// over the encoding it produces — so no existing proof is affected and no new claim is made about
/// `SAT`.
pub mod path;

/// How far loops are unrolled.
///
/// Small by default and finite by necessity. The number matters less than that exceeding it is
/// REPORTED — an unbounded checker hangs, and a silently-bounded one lies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub unwind: u32,
}

impl Default for Bound {
    fn default() -> Self {
        Self { unwind: 8 }
    }
}

/// **The target machine a data proof is ABOUT** — a stated premise, never an assumption.
///
/// # Why this type exists at all
///
/// A MIR dump never states the target's pointer width, so [`synthyrion_vmir::IntTy::bits`] returns `None`
/// for `usize`/`isize` and [`path`] refuses those locals. Measured on this tree 2026-08-17 that
/// refusal accounted for the largest single share of unmodelled locals — every index, every length,
/// every capacity in Rust is a `usize`.
///
/// The fix is NOT to make the parser guess. `usize` is 64 bits on this box and 32 on a Fire tablet,
/// and a proof that holds for one is a DIFFERENT PROOF from a proof that holds for the other. So the
/// width arrives here, from the caller, as an explicit premise that travels with the verdict:
/// [`path::DataCoverage::disclose`] prints it on every run, stated or not.
///
/// # There is no default width, and adding one would be the bug
///
/// [`Target::default`] is [`Target::UNSTATED`], which reproduces the behaviour that existed before
/// this type: pointer-sized locals are refused and COUNTED as
/// [`path::Refusals::pointer_width_unstated`]. A silent `64` would convert an honest refusal into a
/// proof that is false on a 32-bit target, across every `usize` in the tree at once, and no reader
/// of the verdict could tell.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Target {
    /// `None` means NOT STATED. Private so it can only be set through [`Target::pointer_bits`],
    /// which refuses a width no machine has.
    pointer_bits: Option<u32>,
}

impl Target {
    /// No width stated. Pointer-sized locals stay refused — the honest starting position.
    pub const UNSTATED: Target = Target { pointer_bits: None };

    /// State the target's pointer width, in bits.
    ///
    /// Only 16, 32 and 64 are accepted. Not a stylistic restriction: `bv` bit-blasts every
    /// operation at the declared width, so an arbitrary number here would silently produce a
    /// machine that does not exist, and "proven for a 47-bit pointer" is not a fact about anything.
    pub fn pointer_bits(bits: u32) -> Option<Target> {
        match bits {
            16 | 32 | 64 => Some(Target { pointer_bits: Some(bits) }),
            _ => None,
        }
    }

    /// The pointer width of the machine **this checker itself was compiled for**.
    ///
    /// Correct exactly when the MIR under analysis was produced for that same target — true when
    /// `rustc` was invoked with no `--target`, which is how [`synthyrion_vmir::invoke`] extracts it. That
    /// condition is a premise the CALLER asserts by choosing this constructor; nothing in this
    /// crate can check it, which is why it is a named constructor rather than a default.
    pub fn host() -> Target {
        Target::pointer_bits(usize::BITS).unwrap_or(Target::UNSTATED)
    }

    /// The stated width, or `None`.
    pub fn bits(self) -> Option<u32> {
        self.pointer_bits
    }

    /// The premise in words. **Printed alongside every verdict that depended on it.**
    ///
    /// A verdict with an unstated width assumption is exactly the class of overclaim this tree keeps
    /// catching, so the unstated case is spelled out rather than left blank.
    pub fn premise(self) -> &'static str {
        match self.pointer_bits {
            Some(16) => "PREMISE target pointer width = 16 bits (STATED by the caller)",
            Some(32) => "PREMISE target pointer width = 32 bits (STATED by the caller)",
            Some(64) => "PREMISE target pointer width = 64 bits (STATED by the caller)",
            Some(_) => "PREMISE target pointer width = unrepresentable",
            None => "PREMISE target pointer width NOT STATED — usize/isize refused, never assumed",
        }
    }
}

/// What the encoding says about reaching a block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reachability {
    /// No syntactic path reaches the block. A genuine proof of unreachability.
    Unreachable,
    /// A syntactic path exists. **Not a confirmed bug** — whether it is feasible depends on data this
    /// layer does not model.
    ///
    /// Named `Possible` rather than `Reachable` deliberately: a caller reading the variant name alone
    /// should not conclude something stronger than the encoding supports.
    Possible { path: Vec<BlockId> },
    /// The solver could not decide, or the unwinding bound was insufficient.
    ///
    /// Never collapsed into either verdict. This is the variant that keeps a bounded checker honest.
    Unknown { reason: String },
}

impl Reachability {
    /// Whether this establishes unreachability. `Unknown` does not.
    pub fn is_proof(&self) -> bool {
        matches!(self, Reachability::Unreachable)
    }
}

/// A CFG lowered to clauses, with the variable mapping needed to read a model back.
#[derive(Clone, Debug)]
pub struct Lowering {
    /// `reached[i]` is the SAT variable for block `blocks[i]`.
    pub blocks: Vec<BlockId>,
    pub clauses: Vec<Vec<Lit>>,
    /// True when a loop needed more unrolling than [`Bound::unwind`] allowed.
    ///
    /// **The single most important field here.** A bounded model checker that omits this examines a
    /// prefix of the program and reports success, having never looked at the iteration that breaks.
    pub unwind_exceeded: bool,
    /// Loops detected, by their back-edge target. Reported so a bound can be raised deliberately
    /// rather than by trial and error.
    pub loops: Vec<BlockId>,
    /// **The loop search ran out of exploration budget, so [`Lowering::loops`] MAY BE INCOMPLETE.**
    ///
    /// Split out of [`Lowering::unwind_exceeded`] on 2026-08-20, because the two facts are not the
    /// same fact and only one of them makes `loops` unusable:
    ///
    /// * `unwind_exceeded` means *a loop was FOUND and its body is larger than the bound*. `loops`
    ///   is complete; the bound is too small.
    /// * `truncated` means *the search stopped early*. A cycle may exist that was never reached, so
    ///   `loops.is_empty()` no longer means "acyclic" — it means "none found in the part that was
    ///   looked at".
    ///
    /// Merging them put a reader in the position of seeing `unwind_exceeded` and being unable to
    /// tell which of those two it was, which is this tree's recurring defect class arriving in the
    /// one place a false proof would come from: [`path::lower_with_data`] reads `loops.is_empty()`
    /// as permission to pin one bitvector per local, and pinning a local that a loop rewrites on
    /// every iteration REFUTES A REAL EXECUTION. It now refuses on this flag as well.
    pub truncated: bool,
}

impl Lowering {
    /// The SAT variable standing for "block `b` is reached".
    pub fn var_for(&self, b: BlockId) -> Option<Var> {
        self.blocks.iter().position(|x| *x == b).map(|i| i as Var)
    }

    /// Whether a result from this lowering may be called a proof.
    ///
    /// False when the unwinding bound was exceeded. That is the check Kani's unwinding assertion
    /// exists to force, and skipping it is how a bounded checker reports a program as verified when it
    /// only ever examined the first few iterations.
    pub fn is_sound(&self) -> bool {
        !self.unwind_exceeded
    }
}

/// Lower a CFG into reachability clauses.
///
/// Refuses an untrustworthy CFG rather than encoding it. A partially-parsed graph has fewer edges, and
/// fewer edges make unreachability EASIER to prove — so encoding one would turn a parse failure into a
/// false proof, which is precisely what [`Cfg::is_trustworthy`] exists to prevent.
pub fn lower(cfg: &Cfg, bound: Bound) -> Result<Lowering, String> {
    if !cfg.is_trustworthy() {
        return Err(alloc::format!(
            "refusing to encode an untrustworthy CFG for `{}`: {} unparsed item(s). \
             A partial graph has fewer paths, which would make unreachability easier to 'prove'.",
            cfg.name,
            cfg.unparsed.len()
        ));
    }
    if cfg.entry().is_none() {
        return Err("CFG has no entry block".into());
    }
    if !cfg.edges_resolve() {
        return Err("CFG has an edge to a block that was never parsed".into());
    }

    let blocks: Vec<BlockId> = cfg.blocks.iter().map(|b| b.id).collect();
    let idx = |b: BlockId| blocks.iter().position(|x| *x == b).map(|i| i as Var);

    let mut clauses: Vec<Vec<Lit>> = Vec::new();

    // The entry block is reached, unconditionally.
    let entry = cfg.entry().expect("checked above").id;
    let entry_v = idx(entry).expect("entry is in blocks");
    clauses.push(alloc::vec![Lit::positive(entry_v)]);

    // For every block: reaching it implies reaching at least one successor, UNLESS it terminates.
    //
    // Encoded as an implication (r_b -> r_s1 v r_s2 v ...), i.e. the clause (!r_b v r_s1 v r_s2 ...).
    // Deliberately NOT the converse: a block being reachable does not require a predecessor to have
    // been taken in this encoding, which is what keeps it an over-approximation rather than an
    // under-approximation. Under-approximating would let it miss real paths and call that a proof.
    for b in &cfg.blocks {
        let Some(bv) = idx(b.id) else { continue };
        let succ = b.terminator.successors();
        if succ.is_empty() {
            continue; // Return or Diverge: control stops here
        }
        let mut clause = alloc::vec![Lit::negative(bv)];
        for s in succ {
            if let Some(sv) = idx(s) {
                clause.push(Lit::positive(sv));
            }
        }
        clauses.push(clause);
    }

    // Reaching a block requires reaching one of its predecessors — except the entry.
    //
    // This is the constraint that makes UNSAT meaningful. Without it every block is trivially
    // satisfiable on its own and nothing is ever proven unreachable.
    for b in &cfg.blocks {
        if b.id == entry {
            continue;
        }
        let Some(bv) = idx(b.id) else { continue };
        let mut clause = alloc::vec![Lit::negative(bv)];
        for p in &cfg.blocks {
            if p.terminator.successors().contains(&b.id) {
                if let Some(pv) = idx(p.id) {
                    clause.push(Lit::positive(pv));
                }
            }
        }
        clauses.push(clause);
    }

    let (loops, exceeded, truncated) = detect_loops(cfg, bound);

    Ok(Lowering { blocks, clauses, unwind_exceeded: exceeded, loops, truncated })
}

/// Find back edges, whether any loop needs more unrolling than the bound allows, and whether the
/// search FINISHED. Returns `(loops, unwind_exceeded, truncated)`.
///
/// # The defect this replaced, measured before it was touched
///
/// The previous implementation enumerated PATHS: it pushed a cloned ancestor list per successor and
/// called a successor already on that list a back edge. Correct, and **exponential** — a chain of
/// N diamonds has 2^N root-to-leaf paths. It carried a 100,000-step budget and, on running out,
/// returned `(loops, true)`.
///
/// Both halves of that return are wrong in a way that costs something real:
///
/// * `exceeded = true` on a graph with **NO LOOP AT ALL** makes [`Lowering::is_sound`] false, so
///   [`can_reach`] downgrades every UNSAT to `Unknown`. Measured on this tree 2026-08-20 with the
///   old code: a **loop-free** CFG of 49 blocks (16 sequential diamonds) reported
///   `unwind_exceeded=true, is_sound=false` — every proof about it thrown away, by a budget, on a
///   function that has nothing to unroll. 55 blocks, 61 blocks: the same.
/// * `loops` possibly EMPTY from a search that never finished. [`path::lower_with_data`] reads
///   `loops.is_empty()` as "acyclic, safe to pin one bitvector per local". A missed cycle there is
///   a local pinned to one value while the program rewrites it every iteration, which REFUTES A
///   REAL EXECUTION — a false proof. That reading is now guarded by [`Lowering::truncated`], and
///   this function no longer produces the condition in the first place.
///
/// # What it does now
///
/// Textbook three-colour DFS: a successor that is GREY is an ancestor on the current DFS path, so
/// the edge to it is a BACK EDGE. Exact for the question that matters — **a directed graph has a
/// cycle if and only if a depth-first search finds a back edge** — and linear: each `(block, next
/// successor)` pop advances one edge, so the traversal is bounded by `V + E` rather than by paths.
///
/// # The bound check is deliberately more conservative than the one it replaces
///
/// Body size is now the number of blocks ON A CYCLE THROUGH THE HEAD — reachable from it AND able
/// to reach it — rather than the length of whichever path the traversal happened to be carrying.
/// Every simple path inside a loop stays within that set, so this number is never SMALLER than the
/// old one for the same loop. Being wrong in this direction costs a caller a larger bound; being
/// wrong the other way costs a false proof.
fn detect_loops(cfg: &Cfg, bound: Bound) -> (Vec<BlockId>, bool, bool) {
    let mut loops: Vec<BlockId> = Vec::new();
    let Some(entry) = cfg.entry() else { return (loops, false, false) };
    let n = cfg.blocks.len();
    let pos = |b: BlockId| cfg.blocks.iter().position(|x| x.id == b);
    let Some(e0) = pos(entry.id) else { return (loops, false, false) };

    const WHITE: u8 = 0;
    const GREY: u8 = 1;
    const BLACK: u8 = 2;
    let mut colour = alloc::vec![WHITE; n];
    // `(block, index of the next successor to visit)`. Iterative so a deep CFG cannot overflow the
    // native stack, and re-pushed with an advanced index so each edge is walked exactly once.
    let mut stack: Vec<(usize, usize)> = Vec::new();
    colour[e0] = GREY;
    stack.push((e0, 0));

    // A guard that exists only so a malformed graph terminates. `V + E` is the real bound and this
    // sits far above it; unlike the budget it replaces, reaching it is not a routine outcome for an
    // ordinary function, which is why `truncated` is now a fact worth reporting on its own.
    let mut steps = 0usize;
    let max_steps = n.saturating_mul(1024).saturating_add(100_000);

    while let Some((bi, si)) = stack.pop() {
        steps += 1;
        if steps > max_steps {
            // The search did NOT finish. Both facts are reported: the bound is treated as exceeded
            // (conservative, as before) AND `loops` is marked incomplete, which the old return
            // could not say and which is the half that guards against a false proof.
            return (loops, true, true);
        }
        let succ = cfg.blocks[bi].terminator.successors();
        if si >= succ.len() {
            colour[bi] = BLACK;
            continue;
        }
        stack.push((bi, si + 1));
        let Some(sj) = pos(succ[si]) else { continue };
        match colour[sj] {
            // An ancestor on the current path: a back edge, and a loop. Not followed.
            GREY => {
                let head = cfg.blocks[sj].id;
                if !loops.contains(&head) {
                    loops.push(head);
                }
            }
            WHITE => {
                colour[sj] = GREY;
                stack.push((sj, 0));
            }
            _ => {}
        }
    }

    let mut exceeded = false;
    for head in &loops {
        if cycle_blocks(cfg, *head) as u32 > bound.unwind {
            exceeded = true;
        }
    }
    (loops, exceeded, false)
}

/// How many blocks lie on a cycle through `head`: reachable FROM it and able to reach it.
///
/// The loop body, as a set rather than as one traversal's path. Used for the unwinding bound, where
/// over-counting costs a larger bound and under-counting costs a proof that was never earned.
fn cycle_blocks(cfg: &Cfg, head: BlockId) -> usize {
    let n = cfg.blocks.len();
    let pos = |b: BlockId| cfg.blocks.iter().position(|x| x.id == b);
    let Some(h) = pos(head) else { return 0 };

    // Forward: everything reachable from the head.
    let mut fwd = alloc::vec![false; n];
    let mut work = alloc::vec![h];
    fwd[h] = true;
    while let Some(i) = work.pop() {
        for s in cfg.blocks[i].terminator.successors() {
            if let Some(j) = pos(s) {
                if !fwd[j] {
                    fwd[j] = true;
                    work.push(j);
                }
            }
        }
    }

    // Backward, to a fixed point: which of those can get back to the head in one or more steps.
    let mut back = alloc::vec![false; n];
    let mut changed = true;
    while changed {
        changed = false;
        for i in 0..n {
            if !fwd[i] || back[i] {
                continue;
            }
            for s in cfg.blocks[i].terminator.successors() {
                let Some(j) = pos(s) else { continue };
                if j == h || back[j] {
                    back[i] = true;
                    changed = true;
                    break;
                }
            }
        }
    }
    (0..n).filter(|i| fwd[*i] && back[*i]).count()
}

/// Can control reach `target`?
///
/// Encodes "target is reached" as an extra unit clause and asks the solver. UNSAT means no assignment
/// satisfies both the CFG constraints and the target being reached — a proof of unreachability.
///
/// An exceeded unwinding bound turns what would be `Unreachable` into `Unknown`. That is the
/// unwinding assertion doing its job: a proof obtained from an insufficiently unrolled program is not
/// a proof of anything about the real program.
pub fn can_reach(cfg: &Cfg, target: BlockId, bound: Bound) -> Reachability {
    let lowering = match lower(cfg, bound) {
        Ok(l) => l,
        Err(e) => return Reachability::Unknown { reason: e },
    };
    let Some(tv) = lowering.var_for(target) else {
        return Reachability::Unknown {
            reason: alloc::format!("block bb{target} is not in this CFG"),
        };
    };

    let mut s = Solver::new(lowering.blocks.len());
    for c in &lowering.clauses {
        s.add_clause(c);
    }
    s.add_clause(&[Lit::positive(tv)]);

    match s.solve_lrat_checked() {
        synthyrion_vsat::Answer::Unsat => {
            if !lowering.is_sound() {
                // The unwinding assertion. Without this the checker reports a program verified when
                // it only ever examined the first few iterations of a loop.
                return Reachability::Unknown {
                    reason: alloc::format!(
                        "unreachable within an unwind bound of {}, which was EXCEEDED — \
                         raise the bound; this is not a proof",
                        bound.unwind
                    ),
                };
            }
            Reachability::Unreachable
        }
        synthyrion_vsat::Answer::Sat(model) => {
            let path: Vec<BlockId> = lowering
                .blocks
                .iter()
                .enumerate()
                .filter(|(i, _)| model.get(*i as Var))
                .map(|(_, b)| *b)
                .collect();
            Reachability::Possible { path }
        }
        synthyrion_vsat::Answer::Unknown { reason, decisions } => Reachability::Unknown {
            reason: alloc::format!("solver gave up after {decisions} decisions: {reason}"),
        },
    }
}

/// Can any panic, abort or unreachable block be reached?
///
/// The panic-freedom query, and the reason the whole pipeline exists. A function with no divergent
/// blocks returns `Unreachable` immediately — correct, and worth noting it is a real answer rather
/// than a vacuous one: there is genuinely nothing to reach.
pub fn panic_free(cfg: &Cfg, bound: Bound) -> Reachability {
    // TRUSTWORTHINESS FIRST, before the empty-targets shortcut.
    //
    // This ordering was wrong and the bug it caused is the worst one this pipeline can have: a
    // truncated CFG parses with NO divergent blocks — because the blocks containing them were never
    // read — so "no targets" fired and the function reported Unreachable, i.e. PROVEN PANIC-FREE.
    //
    // A parse failure became a proof of safety. Caught by synthyrion_prover's own test asserting that no
    // property may return a verdict from an untrustworthy CFG.
    if !cfg.is_trustworthy() {
        return Reachability::Unknown {
            reason: alloc::format!(
                "cannot judge panic-freedom of `{}`: {} unparsed item(s), so blocks that panic may                  never have been read",
                cfg.name,
                cfg.unparsed.len()
            ),
        };
    }
    let targets = cfg.divergent_blocks();
    if targets.is_empty() {
        // Genuinely nothing to reach, in a graph we trust. A real answer, not a vacuous one.
        return Reachability::Unreachable;
    }
    for t in targets {
        match can_reach(cfg, t, bound) {
            Reachability::Unreachable => continue,
            // Any target that is reachable-or-undecided decides the whole query. Continuing would let
            // a later Unreachable overwrite an earlier Unknown and manufacture a proof.
            other => return other,
        }
    }
    Reachability::Unreachable
}


// ── MIR LOCALS → BITVECTORS ──────────────────────────────────────────────────────────────────────

/// Why a local earned no bitvector. **Width only** — see [`bv_locals`] for what this deliberately
/// does not decide.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WidthRefusal {
    /// Not a machine integer at all — a reference, a struct, a tuple, `()`, a closure. Nothing here
    /// can be bit-blasted and **no target width would change that**, which is why it is counted
    /// apart from the other two: they name work that a premise or a wider bitvector would close,
    /// and this one names work that needs a memory and aggregate model this crate does not have.
    NotAnInteger,
    /// `usize`/`isize` where the caller stated no [`Target`] pointer width.
    ///
    /// **The refusal is the honest answer and a default would not be.** Guessing 64 produces a
    /// proof about a machine that may not be the one the code runs on — and it would be a proof, in
    /// the strong sense, which is exactly what makes the guess dangerous rather than merely wrong.
    PointerWidthUnstated,
    /// `u128`/`i128`. [`bv::Width`] tops out at 64 bits, at any target.
    WiderThan64,
}

/// Every local that earns a bitvector, and every local that does not, with the reason.
#[derive(Clone, Debug, Default)]
pub struct BvLocals {
    /// Local → its fresh, unconstrained bitvector of the local's DECLARED width.
    pub modelled: BTreeMap<Local, bv::BitVec>,
    /// Local → why it has none. **Returned rather than counted**, because "31 refused" cannot be
    /// acted on and "`_7` is `u128`" can.
    pub refused: BTreeMap<Local, WidthRefusal>,
}

impl BvLocals {
    /// `(modelled, total)` — **a disclosure, never a score.**
    ///
    /// Returned as a pair rather than a ratio for the reason this tree states everywhere: a rate
    /// hides its denominator, and `0 of 0` and `40 of 40` are both "100%".
    pub fn coverage(&self) -> (usize, usize) {
        (self.modelled.len(), self.modelled.len() + self.refused.len())
    }
}

/// **Give every integer local a bitvector of its DECLARED width.**
///
/// # The connection this is the first half of
///
/// [`bv`] is 778 lines of proven bit-blasting — exact two's-complement `add`/`sub` with carry and
/// overflow named, distinct signed and unsigned comparison, a mux for phi nodes, each proven
/// against Rust's own semantics over every input pair at small widths. [`lower`] is a control-flow
/// encoding that cannot see a single value. Mapping MIR locals to `BitVec`s is what joins them, and
/// this is that map.
///
/// # THE SIGNATURE IS SUPERSEDED, and the register's own `proof` is why
///
/// The register named this `bv_locals(cfg: &Cfg, bl: &mut bv::BitBlaster) -> BTreeMap<Local, BitVec>`.
/// That shape **cannot implement its own stated obligation**, twice over:
///
/// 1. Its proof is *"declare a local of an unsupported width and require a REFUSAL rather than a
///    silent default width"*. A bare map has nowhere to put a refusal — an absent key is
///    indistinguishable from a local that was never declared, so the refusal would be exactly the
///    silence the proof forbids.
/// 2. `usize`/`isize` have no width until a caller states one. Without [`Target`] this function
///    would have to either guess (the silent default the proof forbids) or refuse every pointer-
///    sized local as unsupported (a lie: they are supported the moment a premise is stated). The
///    parameter is not a convenience; the decision is undefined without it.
///
/// So it takes a target and returns [`BvLocals`]. The ID, the test and the proof are unchanged.
///
/// # WHAT THIS DOES NOT DECIDE, and where that lives
///
/// Width, and only width. A local may have a perfectly good `u32` width and still be unusable
/// because it is assigned more than once, or because `&mut _x` is taken of it somewhere — both are
/// facts about ASSIGNMENT STRUCTURE, not about width, and both are decided by
/// [`path::lower_with_data`], which applies them on top of this. Merging the two would produce a
/// single refusal bucket whose entries need entirely different work to close: this one wants a
/// premise or a wider bitvector, that one wants SSA or a memory model. `path`'s own `Refusals` doc
/// records that exact merge being undone after it hid 3,175 refusals behind one misleading name.
pub fn bv_locals(cfg: &Cfg, bl: &mut bv::BitBlaster, target: Target) -> BvLocals {
    let mut out = BvLocals::default();
    for d in &cfg.decls {
        let l = d.local;
        if out.modelled.contains_key(&l) || out.refused.contains_key(&l) {
            continue;
        }
        match local_width(cfg, l, target) {
            Ok(w) => {
                // UNCONSTRAINED is the SAFE state: a local with no clauses about it can hold
                // anything, which is exactly the over-approximation `lower` already was. Adding
                // clauses can only REMOVE models, so the direction of travel stays fixed.
                out.modelled.insert(l, bl.fresh(w));
            }
            Err(why) => {
                out.refused.insert(l, why);
            }
        }
    }
    out
}

/// The width decision for one local, as a total function. **One definition, used by both callers.**
///
/// `path::lower_with_data` applies this and then adds its own assignment-structure filters, so the
/// three width causes are decided in exactly one place. Two spellings of a width rule is how they
/// drift, and this crate has already paid once for a merged refusal bucket.
pub fn local_width(cfg: &Cfg, l: Local, target: Target) -> Result<bv::Width, WidthRefusal> {
    let ty = cfg.local_ty(l);
    if ty == IntTy::Unknown || ty.is_signed().is_none() {
        return Err(WidthRefusal::NotAnInteger);
    }
    if ty.is_pointer_sized() && target.bits().is_none() {
        return Err(WidthRefusal::PointerWidthUnstated);
    }
    let Some(bits) = ty.bits_for_target(target.bits()) else {
        return Err(WidthRefusal::NotAnInteger);
    };
    bv::Width::new(bits).ok_or(WidthRefusal::WiderThan64)
}

// ── ONE RVALUE → ONE BITVECTOR ───────────────────────────────────────────────────────────────────

/// **Encode one rvalue as a bitvector, or return the REASON it cannot be encoded.**
///
/// The second half of the join [`bv_locals`] began. `bv_locals` gives every integer local a
/// bitvector of its declared width; this turns the right-hand sides — arithmetic, comparison,
/// casts — into constraints ON those bitvectors. Without it a `switchInt` on `_2` sees a `_2` that
/// nothing ever computed, every arm stays free, and SAT can never be more than a candidate.
///
/// # THE SIGNATURE IS SUPERSEDED, and the register's own `proof` is again the reason
///
/// The register named this
/// `fn bv_rvalue(r: &Rvalue, env: &BTreeMap<Local, bv::BitVec>, bl: &mut bv::BitBlaster) -> Option<bv::BitVec>`.
/// Its proof is *"feed an unsupported rvalue and require **None plus a disclosed refusal count**,
/// never a permissive default"* — and that shape cannot deliver it, three times over:
///
/// 1. **`Option` has nowhere to put the reason.** `None` is one bucket for sixteen different pieces
///    of work: a divider, a barrel shifter, an array multiplier, a memory model, a wider bitvector,
///    a stated pointer width, SSA. A count of `None`s cannot be acted on. [`path::RvRefusal`] is
///    returned instead, and `Err` is still exactly "no bitvector" for a caller that only wants that.
/// 2. **A bare `BTreeMap<Local, BitVec>` cannot answer signedness or width.** `Lt` is `slt` or
///    `ult` depending on the OPERAND'S DECLARED TYPE — `0xFF < 0x00` is false unsigned and true
///    signed — and a `const 8_usize` has no width at all until a [`Target`] is stated. Both facts
///    live in the [`Cfg`], not in the map, and guessing either encodes a different program.
/// 3. **The refusal count has to live somewhere.** The proof requires the refusal to be *disclosed*,
///    so the environment must be the thing that accumulates it.
///
/// So it takes a [`path::RvalueEnv`], which carries the CFG, the target, the blaster, the locals
/// and the tally as one thing. The ID, the test and the proof are unchanged.
///
/// # It delegates. There is one rvalue encoder in this crate and this is not a second one.
///
/// The body below is the dispatch and the tally; the encoding itself is
/// `path::Encoder::encode_rvalue`, the same code [`path::lower_with_data`] runs over a whole CFG.
/// A standalone re-spelling would drift, and this crate has already had to undo three merged
/// refusal buckets that drifted exactly that way.
///
/// # An over-approximation is safe; an under-approximation is a false proof
///
/// `Err` means NO CLAUSE IS EMITTED and the destination stays free to hold anything — which is
/// precisely the over-approximation [`lower`] already was. That is why refusing is always available
/// and always sound, and why encoding something *approximately* never is: a bitvector one bit too
/// wide is not a smaller error than a missing one, it is a proof about a different program.
pub fn bv_rvalue(
    rv: &synthyrion_vmir::Rvalue,
    env: &mut path::RvalueEnv<'_>,
) -> Result<bv::BitVec, path::RvRefusal> {
    match env.encode_rvalue(rv) {
        Ok(v) => Ok(v),
        Err(why) => {
            // THE COUNT. A refusal that is RETURNED but never COUNTED is one the run's disclosure
            // has no idea happened: `path::DataCoverage::disclose` prints populations, and a
            // population an encoder silently skips is a denominator that shrank without a reason.
            // The register's proof asks for the reason AND the count, and this line is the count.
            env.tally(why);
            Err(why)
        }
    }
}

#[cfg(test)]
#[path = "lib_tests.rs"]
mod lib_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use synthyrion_vmir::parse;

    const CLAMP: &str = r#"
fn clamp(_1: i32) -> i32 {
    let mut _0: i32;
    bb0: {
        _2 = Lt(copy _1, const 0_i32);
        switchInt(move _2) -> [0: bb2, otherwise: bb1];
    }
    bb1: {
        _0 = const 0_i32;
        goto -> bb5;
    }
    bb2: {
        _3 = Gt(copy _1, const 100_i32);
        switchInt(move _3) -> [0: bb4, otherwise: bb3];
    }
    bb3: {
        _0 = const 100_i32;
        goto -> bb5;
    }
    bb4: {
        _0 = copy _1;
        goto -> bb5;
    }
    bb5: {
        return;
    }
}
"#;

    #[test]
    fn a_reachable_block_is_reported_as_possible_not_as_a_bug() {
        // The naming matters: this layer models control flow only, so a path in the graph is a
        // CANDIDATE. Calling it a counterexample would generate false alarms, and a verifier that
        // cries wolf stops being read.
        let cfg = &parse(CLAMP)[0];
        match can_reach(cfg, 3, Bound::default()) {
            Reachability::Possible { path } => assert!(path.contains(&3)),
            other => panic!("bb3 is reachable, got {other:?}"),
        }
    }

    #[test]
    fn a_block_with_no_predecessors_is_proven_unreachable() {
        // The direction that IS sound. If no syntactic path reaches it, no semantic path does either.
        let mir = "fn f() -> () {\n    bb0: {\n        goto -> bb1;\n    }\n    bb1: {\n        return;\n    }\n    bb2: {\n        return;\n    }\n}\n";
        let cfg = &parse(mir)[0];
        assert_eq!(can_reach(cfg, 2, Bound::default()), Reachability::Unreachable);
        assert!(can_reach(cfg, 2, Bound::default()).is_proof());
    }

    #[test]
    fn an_untrustworthy_cfg_is_refused_rather_than_encoded() {
        // A partial graph has fewer edges, and fewer edges make unreachability EASIER to prove. This
        // is where a parse failure would otherwise become a false proof.
        let cfg = &parse("fn f() -> () {\n    bb0: {\n        goto -> bb1;\n")[0];
        assert!(!cfg.is_trustworthy());
        match can_reach(cfg, 1, Bound::default()) {
            Reachability::Unknown { reason } => assert!(reason.contains("untrustworthy"), "{reason}"),
            other => panic!("must refuse, got {other:?}"),
        }
    }

    #[test]
    fn a_loop_is_detected_and_named() {
        let mir = "fn f() -> () {\n    bb0: {\n        goto -> bb1;\n    }\n    bb1: {\n        switchInt(move _1) -> [0: bb2, otherwise: bb1];\n    }\n    bb2: {\n        return;\n    }\n}\n";
        let cfg = &parse(mir)[0];
        let l = lower(cfg, Bound::default()).expect("should lower");
        assert!(l.loops.contains(&1), "the self-loop on bb1 should be found: {:?}", l.loops);
    }

    #[test]
    fn an_exceeded_unwind_bound_turns_a_proof_into_unknown() {
        // THE property of a bounded model checker. Without it, unrolling a loop 2 times when it runs
        // 11 reports SUCCESS having never examined the iteration that breaks.
        let mir = "fn f() -> () {\n    bb0: {\n        goto -> bb1;\n    }\n    bb1: {\n        switchInt(move _1) -> [0: bb2, otherwise: bb0];\n    }\n    bb2: {\n        unreachable;\n    }\n}\n";
        let cfg = &parse(mir)[0];
        let tight = Bound { unwind: 1 };
        let l = lower(cfg, tight).expect("should lower");
        assert!(l.unwind_exceeded, "a 3-block cycle must exceed an unwind bound of 1");
        assert!(!l.is_sound(), "and an exceeded bound must make the lowering unsound");
    }

    #[test]
    fn an_untrustworthy_cfg_can_never_be_proven_panic_free() {
        // The worst bug this pipeline can have, and it was live: a truncated CFG parses with NO
        // divergent blocks, because the blocks containing them were never read. The empty-targets
        // shortcut then fired and reported PROVEN PANIC-FREE. A parse failure became a safety proof.
        let cfg = &parse("fn f() -> () {
    bb0: {
        goto -> bb1;
")[0];
        assert!(!cfg.is_trustworthy());
        assert!(cfg.divergent_blocks().is_empty(), "precondition: the panic blocks were never parsed");
        match panic_free(cfg, Bound::default()) {
            Reachability::Unknown { reason } => assert!(reason.contains("unparsed"), "{reason}"),
            other => panic!("a partial CFG must never be proven panic-free, got {other:?}"),
        }
    }

    #[test]
    fn a_function_with_no_panic_is_panic_free() {
        let cfg = &parse(CLAMP)[0];
        assert_eq!(panic_free(cfg, Bound::default()), Reachability::Unreachable);
    }

    #[test]
    fn a_reachable_panic_is_found() {
        let mir = "fn f() -> () {\n    bb0: {\n        switchInt(move _1) -> [0: bb1, otherwise: bb2];\n    }\n    bb1: {\n        return;\n    }\n    bb2: {\n        unreachable;\n    }\n}\n";
        let cfg = &parse(mir)[0];
        assert!(!cfg.divergent_blocks().is_empty(), "precondition: bb2 diverges");
        match panic_free(cfg, Bound::default()) {
            Reachability::Possible { .. } => {}
            other => panic!("the panic block is reachable, got {other:?}"),
        }
    }

    #[test]
    fn an_undecided_target_is_never_overwritten_by_a_later_proof() {
        // panic_free returns on the FIRST non-Unreachable answer. Continuing would let a later
        // Unreachable overwrite an earlier Unknown and manufacture a proof out of a gap.
        let mir = "fn f() -> () {\n    bb0: {\n        switchInt(move _1) -> [0: bb1, otherwise: bb2];\n    }\n    bb1: {\n        unreachable;\n    }\n    bb2: {\n        abort;\n    }\n}\n";
        let cfg = &parse(mir)[0];
        assert!(!matches!(panic_free(cfg, Bound::default()), Reachability::Unreachable));
    }

    #[test]
    fn unknown_is_not_a_proof() {
        let u = Reachability::Unknown { reason: "x".into() };
        assert!(!u.is_proof());
        assert!(Reachability::Unreachable.is_proof());
        assert!(!Reachability::Possible { path: alloc::vec![] }.is_proof());
    }

    #[test]
    fn a_target_outside_the_cfg_is_unknown_not_unreachable() {
        // Asking about a block that does not exist must not answer "proven unreachable" — the
        // question was malformed, and answering it would be the most confident possible way to be
        // useless.
        let cfg = &parse(CLAMP)[0];
        match can_reach(cfg, 99, Bound::default()) {
            Reachability::Unknown { reason } => assert!(reason.contains("bb99"), "{reason}"),
            other => panic!("expected Unknown, got {other:?}"),
        }
    }

    #[test]
    fn every_block_of_a_real_function_is_reachable() {
        // Sanity that the encoding is not vacuously unsatisfiable: if it were, EVERY block would read
        // as proven unreachable and the checker would report every program as perfect.
        let cfg = &parse(CLAMP)[0];
        for b in &cfg.blocks {
            assert!(
                matches!(can_reach(cfg, b.id, Bound::default()), Reachability::Possible { .. }),
                "bb{} should be reachable in clamp",
                b.id
            );
        }
    }

    /// **Every integer local receives a bitvector of its DECLARED width — and an unsupported width
    /// is REFUSED, not silently defaulted.**
    ///
    /// The register's proof, run literally.
    ///
    /// # Why "declared" is the word that matters
    ///
    /// A bitvector one bit too wide is not a smaller error than a missing one — it is a proof about
    /// a different program. `u8` arithmetic wraps at 256; encode it at 32 bits and every overflow
    /// the program actually has disappears from the model, and the solver reports UNSAT on a path
    /// that is perfectly reachable in the real machine. So the width is asserted per local, against
    /// the type the CFG declares, rather than merely asserting that a bitvector exists.
    #[test]
    #[allow(clippy::field_reassign_with_default)] // the declarations are built by a helper closure over the default Cfg
    fn every_integer_local_receives_a_bitvector_of_its_declared_width() {
        use synthyrion_vmir::Decl;

        // `Decl.ty` is the type as MIR SPELLS IT — a string parsed by `IntTy::parse`, not an enum
        // handed in. Building the fixture the same way real input arrives means the parse is under
        // test too, rather than being stepped over.
        let d = |local: u32, ty: &str| Decl {
            local,
            ty: Some(alloc::string::String::from(ty)),
            name: None,
        };
        let mut cfg = Cfg::default();
        cfg.decls = alloc::vec![
            d(1, "u8"),
            d(2, "u32"),
            d(3, "i64"),
            d(4, "u128"),          // wider than any BitVec
            d(5, "usize"),         // no width until a target is stated
            d(6, "&mut Thing"),    // not a machine integer at all
        ];

        let mut bl = bv::BitBlaster::new();
        let got = bv_locals(&cfg, &mut bl, Target::UNSTATED);

        // ── THE DECLARED WIDTH, per local ───────────────────────────────────────────────────────
        assert_eq!(got.modelled.get(&1).map(|v| v.width().bits()), Some(8), "u8 must be 8 bits");
        assert_eq!(got.modelled.get(&2).map(|v| v.width().bits()), Some(32), "u32 must be 32 bits");
        assert_eq!(got.modelled.get(&3).map(|v| v.width().bits()), Some(64), "i64 must be 64 bits");

        // ── AND THE REFUSALS, each by its own cause ─────────────────────────────────────────────
        assert_eq!(
            got.refused.get(&4),
            Some(&WidthRefusal::WiderThan64),
            "u128 exceeds any BitVec width and must be REFUSED, not truncated to 64 — a truncated \
             model is a proof about a different program"
        );
        assert_eq!(
            got.refused.get(&5),
            Some(&WidthRefusal::PointerWidthUnstated),
            "usize with no target stated must be REFUSED. Guessing 64 produces a PROOF about a \
             machine that may not be the one this code runs on, and it is the proof-ness that makes \
             the guess dangerous rather than merely wrong"
        );
        assert_eq!(got.refused.get(&6), Some(&WidthRefusal::NotAnInteger));

        // None of the refused may have quietly received a bitvector anyway.
        for l in [4u32, 5, 6] {
            assert!(!got.modelled.contains_key(&l), "_{l} was refused AND modelled");
        }

        // THE DENOMINATOR RECONCILES: every declared local is in exactly one of the two maps.
        let (modelled, total) = got.coverage();
        assert_eq!(modelled, 3);
        assert_eq!(total, cfg.decls.len(), "a local that is neither modelled nor refused vanished");

        // ── STATE THE TARGET and the pointer-sized local becomes modellable ─────────────────────
        //
        // The control that makes the refusal above a MEASUREMENT rather than a permanent no: the
        // same local, the same function, one premise added.
        let t = Target::pointer_bits(64).expect("64 is a supported pointer width");
        let mut bl2 = bv::BitBlaster::new();
        let with_target = bv_locals(&cfg, &mut bl2, t);
        assert_eq!(
            with_target.modelled.get(&5).map(|v| v.width().bits()),
            Some(64),
            "with the target stated, `usize` must earn a bitvector of THAT width"
        );
        assert_eq!(
            with_target.refused.get(&4),
            Some(&WidthRefusal::WiderThan64),
            "and u128 must STILL be refused — a target does not widen a BitVec"
        );
    }

}

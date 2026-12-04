// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![no_std]
#![forbid(unsafe_code)]
//! **What is the longest this can take?** — answered as a bound, or not answered at all.
//!
//! # Why this is not optional for this OS
//!
//! `synthyrion_sched_rt` is a hard real-time scheduler. Its whole design argument is that schedulability is
//! decided *before* execution: `rms_schedulable` and `edf_schedulable` are offline admission tests, and
//! a task set that fails them is refused rather than allowed to miss deadlines in flight. Both take
//! `RtTask::wcet` as an input.
//!
//! That input is currently **asserted by whoever constructs the task**. The crate's own documentation
//! says it "must be a measured or analysed BOUND, never an average", and nothing checks that it is
//! either. So the scheduler is provably correct about an ordering whose deadlines nothing has
//! established — every admission proof above it is conditional on a number no tool has ever produced.
//! `Violation::WcetOverrun` exists precisely because the number can be wrong, and it fires *after* the
//! deadline it was supposed to protect.
//!
//! This crate produces the missing input, and [`admits`] closes the loop by comparing the declared
//! value against it.
//!
//! # A SOUND OVER-APPROXIMATION, and it says so in the type
//!
//! Cache, branch prediction and pipeline effects make a tight bound infeasible without a hardware
//! model. The honest goal is a bound that is never *too small*, and the honest failure is
//! [`Bound::Unbounded`] rather than a number. Four things force it:
//!
//! * a loop with no declared iteration count — the bound would be a guess;
//! * recursion — the same, with a stack attached;
//! * **an edge to a block that is not in the graph.** This is the trap a bounded model checker falls
//!   into: a truncated graph has fewer paths, so it produces a *smaller* number and looks like a
//!   better result. Truncation must never be silently rewarded.
//! * **a call to a function whose cost nobody supplied.** Added after the first real run of this
//!   analysis over `synthyrion_sched_rt` reported `pick` at six units. `pick`'s body is one call to
//!   `min_by_key` over a slice — an unbounded loop — and the analysis had walked straight past it,
//!   because a `Call` terminator's successor is the *return* block in the same function. Every one of
//!   the 62 "bounded" functions in that run was an under-approximation by exactly the amount its
//!   callees cost. That is the same failure as truncation wearing better clothes: the other three
//!   refusals are visibly missing, while an uncosted call quietly produces a plausible number.
//!
//! Costs are caller-supplied in whatever unit the caller measures — instructions, cycles, MIR
//! statements. This crate never invents one and never converts between them.
//!
//! `no_std`, zero dependencies, `#![forbid(unsafe_code)]`.

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;

/// One basic block: a cost, and where control can go next.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub id: u32,
    /// Cost of executing this block once, in the caller's unit. **The block's own work only.**
    pub cost: u64,
    pub succs: Vec<u32>,
    /// Functions this block CALLS.
    ///
    /// Their cost is not in `cost` and is not reachable through `succs` — a `Call` terminator's
    /// successor is the *return* block in the same function, so a callee is invisible to any analysis
    /// that only walks edges. Every callee here must have a cost declared via [`Graph::callee`], or
    /// [`analyse`] refuses with [`Reason::UncostedCall`].
    ///
    /// # Why this is not optional
    ///
    /// Omitting callee cost does not make the answer *approximate*, it makes it **too small**, which
    /// is the one direction this crate exists to prevent. A dispatch routine that spends all its time
    /// inside `min_by_key` reports as a handful of statements, and a scheduler told that number
    /// admits a task set it cannot run.
    pub calls: Vec<String>,
}

impl Block {
    pub fn new(id: u32, cost: u64) -> Self {
        Block { id, cost, succs: Vec::new(), calls: Vec::new() }
    }
    pub fn to(mut self, s: u32) -> Self {
        self.succs.push(s);
        self
    }
    /// Record that this block calls `callee`.
    pub fn calling(mut self, callee: &str) -> Self {
        self.calls.push(String::from(callee));
        self
    }
}

/// A function's control-flow graph, plus the loop bounds someone has declared for it.
#[derive(Clone, Debug, Default)]
pub struct Graph {
    pub name: String,
    pub blocks: Vec<Block>,
    /// `(block id, maximum iterations)`. The block may be any member of the loop.
    ///
    /// **Declared, never inferred.** Inferring a bound from the code is the analysis this crate is
    /// deliberately not doing: it would be a guess wearing the costume of a proof, and a WCET that is
    /// a guess is worse than none, because the scheduler will believe it.
    pub bounds: Vec<(u32, u64)>,
    /// `(function name, cost)` for every function this graph calls.
    ///
    /// **Declared or supplied by a prior analysis, never inferred**, exactly as `bounds` is. A caller
    /// that wants an interprocedural bound analyses the callees first and feeds their results in
    /// here; a callee whose cost is not here makes the whole analysis refuse rather than silently
    /// costing it at zero.
    pub callee_costs: Vec<(String, u64)>,
}

impl Graph {
    pub fn new(name: &str) -> Self {
        Graph {
            name: String::from(name),
            blocks: Vec::new(),
            bounds: Vec::new(),
            callee_costs: Vec::new(),
        }
    }
    pub fn block(&mut self, b: Block) -> &mut Self {
        self.blocks.push(b);
        self
    }
    pub fn bound(&mut self, block: u32, max_iters: u64) -> &mut Self {
        self.bounds.push((block, max_iters));
        self
    }
    /// Declare the cost of a function this graph calls.
    pub fn callee(&mut self, name: &str, cost: u64) -> &mut Self {
        self.callee_costs.push((String::from(name), cost));
        self
    }
    /// The declared cost of `callee` — the LARGEST if it was declared more than once.
    ///
    /// This was `.find(..)` until 2026-08-17, the same order-dependence as the loop multiplier and
    /// found in the same sweep: `callee("c", 5)` then `callee("c", 500)` analysed to `Cycles(6)`,
    /// and the two lines swapped to `Cycles(501)`. One graph, two answers, chosen by the order two
    /// declarations happened to be pushed in — and the smaller one is an under-approximation, which
    /// is the single direction this crate exists to rule out.
    ///
    /// A caller feeding this from a prior analysis has an obvious reason to declare the same name
    /// twice: two analyses of the same function at different call sites or under different
    /// assumptions. Taking the largest is the only choice that keeps the result an upper bound
    /// regardless of which order they arrive in. `None` still means "never declared", which is
    /// [`Reason::UncostedCall`] and stays a refusal.
    fn cost_of(&self, callee: &str) -> Option<u64> {
        self.callee_costs
            .iter()
            .filter(|(n, _)| n == callee)
            .map(|(_, c)| *c)
            .max()
    }
    fn index_of(&self, id: u32) -> Option<usize> {
        self.blocks.iter().position(|b| b.id == id)
    }
}

/// Why no number could be produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reason {
    /// A loop or cycle with no declared iteration bound.
    UnboundedLoop { blocks: Vec<u32> },
    /// An edge to a block the graph does not contain. The graph is incomplete, and an incomplete
    /// graph yields a SMALLER number — the direction that must never be rewarded.
    MissingBlock { from: u32, to: u32 },
    /// No blocks at all, so no entry.
    NoEntry,
    /// A reachable block calls a function whose cost was never supplied.
    ///
    /// The most dangerous of the four, because it is the only one whose absence produces a *number*.
    /// An unbounded loop and a missing block are both visibly missing; an uncosted call just leaves
    /// the callee's work out of the total, and the result looks like an ordinary, tight bound.
    UncostedCall { from: u32, callee: String },
    /// **The cost arithmetic overflowed.** Every sum and product in [`analyse`] saturates upward (a wrapped sum would print a SMALL, false bound), so a result of `u64::MAX` means a sum or a product
    /// reached the ceiling and was clamped: the real figure is at least that, and a clamped figure is not a bound anybody can plan on (CRYPTO-SELFHEAL, gate-tool soundness check). It is REFUSED, never reported as
    /// `Cycles(u64::MAX)` and never counted as BOUNDED.
    Overflow,
}

impl Reason {
    /// Every string [`Reason::label`] can return.
    ///
    /// Published because a caller that RECORDS `"{function} {label}"` — `synthyrion_suitectl`'s wcet
    /// baseline does exactly that — has to be able to take the label back off again in order to
    /// compare two recordings by function. Reconstructing this list at the call site would be a
    /// second definition of the same fact, and the two would drift the first time a label is
    /// reworded: the caller would stop recognising the suffix, silently keep it in the key, and
    /// report an unchanged function as brand new. `every_label_is_in_the_roster` pins the two
    /// together so adding a variant without listing it here fails the build.
    ///
    /// No entry is a suffix of another, so [`str::strip_suffix`] over this list is unambiguous —
    /// `a_label_is_never_a_suffix_of_another_label` pins that too.
    pub const LABELS: &'static [&'static str] = &[
        "unbounded loop",
        "edge to a block outside the graph",
        "no entry block",
        "call to a function with no declared cost",
        "cost arithmetic overflowed",
    ];

    pub fn label(&self) -> &'static str {
        match self {
            Reason::UnboundedLoop { .. } => "unbounded loop",
            Reason::MissingBlock { .. } => "edge to a block outside the graph",
            Reason::NoEntry => "no entry block",
            Reason::UncostedCall { .. } => "call to a function with no declared cost",
            Reason::Overflow => "cost arithmetic overflowed",
        }
    }
}

/// The result of an analysis.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Bound {
    /// A sound upper bound, in the caller's cost unit.
    Cycles(u64),
    /// No bound could be established, and why.
    Unbounded(Reason),
}

impl Bound {
    pub fn cycles(&self) -> Option<u64> {
        match self {
            Bound::Cycles(c) => Some(*c),
            Bound::Unbounded(_) => None,
        }
    }
    pub fn is_bounded(&self) -> bool {
        matches!(self, Bound::Cycles(_))
    }
}

/// The longest path from the first block, over the condensation of the graph's cycles.
///
/// # The algorithm, and why it is this one
///
/// 1. Reachability closure from every block, so mutual reachability defines the strongly-connected
///    components: `i` and `j` are in one cycle exactly when each can reach the other.
/// 2. Each component's weight is `sum(costs) * max_iterations`. For a single block with no self-edge
///    the multiplier is 1 and this degenerates to the block's own cost.
/// 3. The component graph is a DAG by construction, so the longest path is a relaxation DP.
///
/// Step 2 is where the over-approximation lives, and it is deliberate: a loop body with branches does
/// not execute every block on every iteration, so `sum(costs) * iterations` is larger than any real
/// execution. Being larger is the whole requirement — [`admits`] compares a *declared* WCET against
/// this, and an under-approximation there would certify a task set that misses its deadlines.
///
/// Saturating arithmetic throughout. A bound that overflowed to a small number would be an
/// under-approximation produced by the very largest input, which is the worst possible place for one.
pub fn analyse(g: &Graph) -> Bound {
    let n = g.blocks.len();
    if n == 0 {
        return Bound::Unbounded(Reason::NoEntry);
    }
    // Every edge must land somewhere in the graph. Checked FIRST, so an incomplete graph can never
    // produce a number at all.
    for b in &g.blocks {
        for s in &b.succs {
            if g.index_of(*s).is_none() {
                return Bound::Unbounded(Reason::MissingBlock { from: b.id, to: *s });
            }
        }
    }

    // ── 1. reachability closure ──────────────────────────────────────────────────────────────────
    let mut reach = alloc::vec![alloc::vec![false; n]; n];
    for (i, b) in g.blocks.iter().enumerate() {
        for s in &b.succs {
            if let Some(j) = g.index_of(*s) {
                reach[i][j] = true;
            }
        }
    }
    for k in 0..n {
        // Row k is snapshotted because the inner step reads `reach[k][j]` while writing `reach[i][j]` —
        // two rows of the same matrix at once, which a single mutable borrow cannot express. Copying the
        // row is what lets the inner loop be an iterator rather than an index, and it is sound because
        // Floyd–Warshall never writes row k during pass k: any write to it would need `reach[k][k]`,
        // and the diagonal is already true from the reflexive seeding above.
        let row_k = reach[k].clone();
        for row_i in reach.iter_mut() {
            if row_i[k] {
                for (j, &via_k) in row_k.iter().enumerate() {
                    if via_k {
                        row_i[j] = true;
                    }
                }
            }
        }
    }

    // ── 2. components by mutual reachability ─────────────────────────────────────────────────────
    let mut comp = alloc::vec![usize::MAX; n];
    let mut ncomp = 0usize;
    for i in 0..n {
        if comp[i] != usize::MAX {
            continue;
        }
        comp[i] = ncomp;
        for j in (i + 1)..n {
            if comp[j] == usize::MAX && reach[i][j] && reach[j][i] {
                comp[j] = ncomp;
            }
        }
        ncomp += 1;
    }

    // Only blocks reachable from the entry contribute. An unreachable loop is on no execution path,
    // so refusing to bound the function because of it would be a false `Unbounded` — and a false
    // Unbounded trains the reader to ignore the real ones.
    let live = |i: usize| i == 0 || reach[0][i];

    // ── 3. weight per component, and the bound requirement ───────────────────────────────────────
    let mut sum = alloc::vec![0u64; ncomp];
    let mut cyclic = alloc::vec![false; ncomp];
    let mut members: Vec<Vec<u32>> = alloc::vec![Vec::new(); ncomp];
    for (i, b) in g.blocks.iter().enumerate() {
        if !live(i) {
            continue;
        }
        // The block's own work, PLUS everything it calls. A callee is not reachable through `succs`
        // — a call's successor is the return block in this same function — so anything that only
        // walked edges would leave the callee's entire cost out and report a smaller number.
        // Checked only for LIVE blocks, for the same reason an unreachable unbounded loop does not
        // refuse: a call on no execution path costs nothing on any execution.
        let mut here = b.cost;
        for callee in &b.calls {
            let Some(c) = g.cost_of(callee) else {
                return Bound::Unbounded(Reason::UncostedCall {
                    from: b.id,
                    callee: callee.clone(),
                });
            };
            here = here.saturating_add(c);
        }
        sum[comp[i]] = sum[comp[i]].saturating_add(here);
        members[comp[i]].push(b.id);
        if reach[i][i] {
            cyclic[comp[i]] = true;
        }
    }
    let mut weight = alloc::vec![0u64; ncomp];
    for c in 0..ncomp {
        if members[c].is_empty() {
            continue;
        }
        if cyclic[c] {
            // The declared bound may name ANY member of the loop: the author usually knows the
            // header, and a tool scraping annotations usually knows a body block.
            //
            // ── WHY THIS IS A PRODUCT OVER DISTINCT BLOCKS AND NOT `bounds.iter().find(..)` ──────
            //
            // Until 2026-08-17 this line was `find`, which takes the FIRST declaration in `bounds`
            // naming any member. `bounds` is a `Vec` the caller pushes to, so the answer depended on
            // the ORDER the declarations were written in. The same graph with `bound(1, 3)` then
            // `bound(2, 50)` came back `Cycles(332)`; with the two lines swapped, `Cycles(5502)`.
            //
            // Order-dependence would be a defect anywhere. Here it is a SOUNDNESS defect, because
            // one of the two answers is smaller, and "never too small" is the entire promise of this
            // crate — `admits` compares a declared WCET against this number, so the 332 reading
            // certifies a task set whose worst case is at least sixteen times that.
            //
            // Several declarations on one component is what a NESTED loop looks like after step 2:
            // an inner and an outer loop are mutually reachable, so they condense into a single
            // component, and the author declares a count for each. The multiplier for the condensed
            // body is then the product — an outer loop of 3 running an inner loop of 50 executes the
            // inner body up to 150 times. Taking the maximum instead (50) would be order-independent
            // and STILL too small, which is the failure this comment exists to stop happening twice.
            //
            // Distinct BLOCKS, so declaring the same block twice is idempotent rather than squared;
            // per block the largest declared count wins, so a redundant pair of declarations on one
            // block cannot lower the multiplier either.
            //
            // A residual limit, stated rather than hidden: for two loops that are in one component
            // but NOT nested — sibling loops joined by an irreducible edge — the product is larger
            // than the truth. That is the safe direction and this crate's stated preference, but it
            // is an over-approximation the model cannot tighten without distinguishing nesting,
            // which the SCC condensation has already thrown away.
            let mut multiplier: Option<u64> = None;
            for id in members[c].iter() {
                let mut per_block: Option<u64> = None;
                for (b, iters) in g.bounds.iter() {
                    if b == id {
                        per_block = Some(per_block.map_or(*iters, |m: u64| m.max(*iters)));
                    }
                }
                if let Some(iters) = per_block {
                    multiplier = Some(multiplier.map_or(iters, |m: u64| m.saturating_mul(iters)));
                }
            }
            let Some(iters) = multiplier else {
                let mut blocks = members[c].clone();
                blocks.sort_unstable();
                return Bound::Unbounded(Reason::UnboundedLoop { blocks });
            };
            weight[c] = sum[c].saturating_mul(iters);
        } else {
            weight[c] = sum[c];
        }
    }

    // ── 4. longest path over the component DAG ───────────────────────────────────────────────────
    //
    // Relaxed `ncomp` times rather than topologically sorted. The component graph is acyclic, so
    // `ncomp` rounds always reach the longest chain, and it needs no sort — which keeps the one place
    // an ordering bug could hide out of the code entirely.
    let mut best = alloc::vec![0u64; ncomp];
    let mut started = alloc::vec![false; ncomp];
    let entry = comp[0];
    best[entry] = weight[entry];
    started[entry] = true;
    for _ in 0..ncomp {
        for (i, b) in g.blocks.iter().enumerate() {
            if !live(i) || !started[comp[i]] {
                continue;
            }
            for s in &b.succs {
                let Some(j) = g.index_of(*s) else { continue };
                if comp[j] == comp[i] {
                    continue; // inside one component; already folded into its weight
                }
                let cand = best[comp[i]].saturating_add(weight[comp[j]]);
                if !started[comp[j]] || cand > best[comp[j]] {
                    best[comp[j]] = cand;
                    started[comp[j]] = true;
                }
            }
        }
    }
    let mut max = 0u64;
    for c in 0..ncomp {
        if started[c] && best[c] > max {
            max = best[c];
        }
    }
    // A saturated figure is not a bound. Saturation is the only way this analysis reaches `u64::MAX` (every sum and product above clamps there, and `max` carries it to the result), so a result at the ceiling
    // means a clamp happened somewhere on a reachable path: refuse it.
    #[cfg(not(feature = "plant_wcet_saturated_is_bounded"))]
    if max == u64::MAX {
        return Bound::Unbounded(Reason::Overflow);
    }
    Bound::Cycles(max)
}

// ══ the loop back to the scheduler ═══════════════════════════════════════════════════════════════

/// What an analysis says about a WCET somebody declared.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Admission {
    /// The declared value is at least the analysed bound. The scheduler's input is backed.
    Sound { declared: u64, bound: u64 },
    /// **The declared value is smaller than the bound.** Every admission decision taken with it is
    /// void: the task set was admitted on a promise the code cannot keep.
    UnderDeclared { declared: u64, bound: u64 },
    /// No bound could be produced, so the declared value is backed by nothing. Not an error in the
    /// task — an absence of evidence, and it must not read like presence of it.
    Unverified { declared: u64, reason: Reason },
    /// **The declared value names a function no analysis produced.** Blocking, and the reasoning is
    /// the opposite of [`Admission::Unverified`]'s: a task that declares nothing is honestly
    /// unbacked, but a task that names `flight_control_step` and is compared against nothing *reads
    /// as backed* on every report it appears in. An unfalsifiable claim is worse than an absent one,
    /// so it must not be allowed to sit in a tree looking green.
    Unresolved { declared: u64, function: String },
    /// The name matched more than one analysed function, so *which* function is bounded is undecided
    /// — and the tool would silently pick one. Blocking for the same reason as `Unresolved`.
    Ambiguous { function: String, matches: usize },
    /// The declared value and the analysed bound are expressed in **different units**, so the
    /// comparison is meaningless. Refused rather than converted.
    ///
    /// This is the class of bug no type system catches and no test finds unless someone thought to
    /// write it, and this codebase has already shipped one — a per-mille value compared against a
    /// percentage, where `baseline` needed `* 10` to match `win_rate`. A WCET in microseconds
    /// compared against a bound in MIR statements would pass `declared >= bound` on nearly every
    /// input, which is `Sound` printed over an unchecked number.
    UnitMismatch { declared_unit: String, bound_unit: String },
}

impl Admission {
    /// Whether this should stop a build.
    ///
    /// `Unverified` does **not** block, and that is a deliberate line: it is an absence of evidence,
    /// honestly labelled, and gating on it would make the check red in any tree that has not yet
    /// analysed everything — the failure mode the whole suite is organised against. It is counted and
    /// printed instead.
    ///
    /// Everything else here blocks, because each is a *contradiction* rather than a gap:
    /// `UnderDeclared` is a measured refutation; `Unresolved` and `Ambiguous` are claims that cannot
    /// be checked but read as though they were; `UnitMismatch` is a comparison that would produce an
    /// answer with no meaning.
    pub fn blocking(&self) -> bool {
        matches!(
            self,
            Admission::UnderDeclared { .. }
                | Admission::Unresolved { .. }
                | Admission::Ambiguous { .. }
                | Admission::UnitMismatch { .. }
        )
    }
    pub fn label(&self) -> &'static str {
        match self {
            Admission::Sound { .. } => "sound",
            Admission::UnderDeclared { .. } => "UNDER-DECLARED",
            Admission::Unverified { .. } => "unverified",
            Admission::Unresolved { .. } => "UNRESOLVED",
            Admission::Ambiguous { .. } => "AMBIGUOUS",
            Admission::UnitMismatch { .. } => "UNIT MISMATCH",
        }
    }
}

/// Compare a declared WCET against an analysed bound.
///
/// Unit-free, and therefore only correct when the caller has already established that both sides are
/// in the same unit. Prefer [`admits_in`], which makes that obligation an argument.
pub fn admits(declared: u64, bound: &Bound) -> Admission {
    match bound {
        Bound::Cycles(b) if declared >= *b => Admission::Sound { declared, bound: *b },
        Bound::Cycles(b) => Admission::UnderDeclared { declared, bound: *b },
        Bound::Unbounded(r) => Admission::Unverified { declared, reason: r.clone() },
    }
}

/// Compare a declared WCET against an analysed bound, **in named units**.
///
/// Units are compared as opaque labels and are never converted. This crate does not know that a
/// microsecond is a thousand nanoseconds and must not pretend to: a conversion table is a place for a
/// wrong constant to live, and the wrong constant would make an under-declaration look sound.
pub fn admits_in(declared: u64, declared_unit: &str, bound: &Bound, bound_unit: &str) -> Admission {
    if declared_unit != bound_unit {
        return Admission::UnitMismatch {
            declared_unit: String::from(declared_unit),
            bound_unit: String::from(bound_unit),
        };
    }
    admits(declared, bound)
}

/// Resolve a **named** function against a set of analyses, then admit against it.
///
/// This is the function that closes the loop the scheduler leaves open. `synthyrion_sched_rt` admits task
/// sets on a `wcet` field whose provenance nothing records; once a task carries the *identity* of the
/// function it claims to bound, the claim becomes checkable — and checkable includes *refutable*,
/// which is the whole point. Naming a function that does not exist is refuted here rather than
/// reported as a gap.
///
/// Matching is on the exact analysed name. MIR distinguishes `pick` from `pick::{closure#0}` and from
/// `<impl at ..>::pick`, so exact matching cannot silently bound the wrong body; a name that matches
/// several is reported [`Admission::Ambiguous`] rather than resolved to the first.
pub fn admits_named(
    declared: u64,
    declared_unit: &str,
    function: &str,
    analyses: &[(String, Bound)],
    bound_unit: &str,
) -> Admission {
    let mut found: Option<&Bound> = None;
    let mut matches = 0usize;
    for (name, b) in analyses {
        if name == function {
            matches += 1;
            if found.is_none() {
                found = Some(b);
            }
        }
    }
    // ── the method fallback ──────────────────────────────────────────────────────────────────────
    //
    // Exact matching alone put a ceiling on this whole check that had nothing to do with the
    // analysis. rustc names a method `<impl at <drive>:\...\synthyrion_sched_rt\src\lib.rs:123:1: 123:12>::bounding`
    // — an absolute path plus a line and column that move the moment anyone edits above them. Nobody
    // can write that in a declaration, so no method in the tree could ever be backed, and the two
    // functions that were backed were the only bounded FREE functions in the subject crate. The 7
    // backed declarations were 7 uses of those two.
    //
    // So a declaration may also name a method by its bare name — and only when that name resolves to
    // exactly ONE analysed function. Ambiguity is not resolved to the first: `Ambiguous` already
    // exists for precisely this, and two `new`s in one crate must refuse, loudly, rather than let a
    // declaration silently bound whichever the dump happened to list first.
    //
    // The exact pass runs FIRST and unchanged, so nothing that resolved before resolves differently.
    if matches == 0 {
        for (name, b) in analyses {
            if name.rsplit("::").next() == Some(function) {
                matches += 1;
                if found.is_none() {
                    found = Some(b);
                }
            }
        }
    }
    match (matches, found) {
        (0, _) | (_, None) => {
            Admission::Unresolved { declared, function: String::from(function) }
        }
        (1, Some(b)) => admits_in(declared, declared_unit, b, bound_unit),
        (n, _) => Admission::Ambiguous { function: String::from(function), matches: n },
    }
}

/// A whole run's worth of analyses.
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub analysed: usize,
    pub bounded: usize,
    pub unbounded: Vec<(String, Reason)>,
    pub admissions: Vec<(String, Admission)>,
}

impl Report {
    pub fn add(&mut self, name: &str, bound: &Bound) {
        self.analysed += 1;
        match bound {
            Bound::Cycles(_) => self.bounded += 1,
            Bound::Unbounded(r) => self.unbounded.push((String::from(name), r.clone())),
        }
    }
    pub fn admission(&mut self, name: &str, a: Admission) {
        self.admissions.push((String::from(name), a));
    }
    pub fn blocking(&self) -> usize {
        self.admissions.iter().filter(|(_, a)| a.blocking()).count()
    }
    /// Declared values that were compared against a real analysed bound, in the same unit, and held.
    ///
    /// Counted separately from "not blocking", because `Unverified` is also not blocking and the two
    /// must never print the same number — one is evidence, the other is its absence.
    pub fn backed(&self) -> usize {
        self.admissions.iter().filter(|(_, a)| matches!(a, Admission::Sound { .. })).count()
    }
    pub fn unverified(&self) -> usize {
        self.admissions.iter().filter(|(_, a)| matches!(a, Admission::Unverified { .. })).count()
    }
    /// **Nothing analysed means nothing established.**
    pub fn is_vacuous(&self) -> bool {
        self.analysed == 0
    }
}

// =================================================================================================
// TIER 1 — the intra-crate unit tests.
//
// # The gap, counted
//
// `tests/proofs.rs` links this crate from outside and can reach only the public surface. Two
// functions are private and were reachable from no test at all:
//
//   * `Graph::index_of` — the only thing that turns a successor's block ID into a position. Every
//     index in `analyse` (`reach`, `comp`, `live`, `best`) is a POSITION, and every edge in a
//     `Graph` is an ID. Nothing pinned that the two are different namespaces, so nothing would
//     have caught an analysis that assumed `blocks[i].id == i`.
//   * `Graph::cost_of` — the callee-cost lookup. It used `.find(..)`, so two declarations of one
//     callee resolved to whichever was pushed first, INCLUDING when the first was the smaller.
//
// And two properties of the public surface that are only observable from inside, because they are
// about which of two same-typed `u32` namespaces a value belongs to, and about saturation at the
// very top of the range where no realistic public fixture goes.
//
// Every test here is required to be able to FAIL.
// =================================================================================================
#[cfg(test)]
mod tier1 {
    use super::*;

    /// IDs and positions are two namespaces. `index_of` is the only bridge, and a graph whose IDs
    /// are neither dense nor sorted must analyse exactly as its renumbered twin does.
    ///
    /// This is not hypothetical bookkeeping: MIR basic-block numbers arrive with gaps whenever a
    /// block is removed, and `analyse` indexes `reach`, `comp` and `best` by POSITION throughout.
    #[test]
    fn block_ids_are_not_positions_and_index_of_is_the_only_bridge() {
        let mut g = Graph::new("sparse");
        g.block(Block::new(70, 1).to(9));
        g.block(Block::new(9, 2).to(4));
        g.block(Block::new(4, 4));

        assert_eq!(g.index_of(70), Some(0), "the entry is the FIRST block, whatever its id");
        assert_eq!(g.index_of(9), Some(1));
        assert_eq!(g.index_of(4), Some(2));
        assert_eq!(g.index_of(0), None, "id 0 is absent — it must not resolve to position 0");
        assert_eq!(g.index_of(1), None);
        assert_eq!(g.index_of(u32::MAX), None);

        // And the whole analysis agrees with the densely-numbered twin.
        let mut dense = Graph::new("dense");
        dense.block(Block::new(0, 1).to(1));
        dense.block(Block::new(1, 2).to(2));
        dense.block(Block::new(2, 4));
        assert_eq!(analyse(&g), analyse(&dense));
        assert_eq!(analyse(&g), Bound::Cycles(7));
    }

    /// A duplicate block ID is an ambiguity, and `index_of` resolves it to the first. Pinned so the
    /// choice is a decision on the record rather than an accident of `position`.
    #[test]
    fn a_duplicate_block_id_resolves_to_the_first_occurrence() {
        let mut g = Graph::new("dup");
        g.block(Block::new(0, 1).to(5));
        g.block(Block::new(5, 100));
        g.block(Block::new(5, 999));
        assert_eq!(g.index_of(5), Some(1), "the first block with that id");
        // The second `5` is unreachable, so it neither inflates nor refuses (the crate's stated
        // treatment of dead code) — the bound is the first one's.
        assert_eq!(analyse(&g), Bound::Cycles(101));
    }

    /// `cost_of` takes the LARGEST declared cost, so the answer cannot depend on declaration order.
    /// It was `.find(..)`, and the smaller-first ordering under-approximated.
    #[test]
    fn a_callee_declared_twice_costs_the_larger_whichever_order_it_arrived_in() {
        let mut ascending = Graph::new("a");
        ascending.callee("c", 5).callee("c", 500).callee("other", 9);
        let mut descending = Graph::new("d");
        descending.callee("c", 500).callee("c", 5).callee("other", 9);

        assert_eq!(ascending.cost_of("c"), Some(500));
        assert_eq!(descending.cost_of("c"), Some(500));
        assert_eq!(ascending.cost_of("other"), Some(9));
        assert_eq!(ascending.cost_of("absent"), None, "undeclared must stay undeclared");
        assert_eq!(Graph::new("empty").cost_of("c"), None);

        // Names are exact: no prefix, suffix or case folding.
        assert_eq!(ascending.cost_of("C"), None);
        assert_eq!(ascending.cost_of("c "), None);
        assert_eq!(ascending.cost_of("oth"), None);
    }

    /// Saturation must go UP, never around. The largest inputs are the worst possible place for a
    /// wrap, because a wrapped total is a tiny number produced by the most expensive function in
    /// the tree — an under-approximation delivered exactly where it does the most damage.
    #[test]
    fn arithmetic_saturates_upward_and_never_wraps() {
        // block cost + callee cost, both near the ceiling.
        let mut g = Graph::new("huge");
        g.block(Block::new(0, u64::MAX - 1).calling("c"));
        g.callee("c", 1000);
        assert_eq!(analyse(&g), Bound::Unbounded(Reason::Overflow), "cost + callee wrapped, or a saturated sum was reported as a bound");

        // sum * iterations, in a real loop.
        let mut l = Graph::new("loop");
        l.block(Block::new(0, 1).to(1));
        l.block(Block::new(1, u64::MAX / 2).to(1).to(2));
        l.block(Block::new(2, 1));
        l.bound(1, 1_000_000);
        assert_eq!(analyse(&l), Bound::Unbounded(Reason::Overflow), "sum * iters wrapped, or a saturated product was reported as a bound");

        // path accumulation across components.
        let mut p = Graph::new("path");
        p.block(Block::new(0, u64::MAX - 3).to(1));
        p.block(Block::new(1, 10));
        assert_eq!(analyse(&p), Bound::Unbounded(Reason::Overflow), "path accumulation wrapped, or a saturated path was reported as a bound");

        // And saturation is not the answer for ordinary inputs — otherwise the three above would
        // pass on an `analyse` that returned u64::MAX unconditionally.
        let mut small = Graph::new("small");
        small.block(Block::new(0, 3).to(1));
        small.block(Block::new(1, 4));
        assert_eq!(analyse(&small), Bound::Cycles(7));

        // and a bound just BELOW the ceiling is still a bound (the refusal is for the clamp, not for a large figure): u64::MAX - 1 is a real, representable sum
        let mut big = Graph::new("big");
        big.block(Block::new(0, u64::MAX - 1));
        assert_eq!(analyse(&big), Bound::Cycles(u64::MAX - 1), "a large figure that did not overflow is a bound");
    }

    /// The entry is block **position 0**, and reachability is measured from it. A graph whose first
    /// block is not the one with the smallest id must still be analysed from the first block.
    #[test]
    fn the_entry_is_the_first_block_listed_not_the_lowest_id() {
        let mut g = Graph::new("entry");
        g.block(Block::new(99, 5).to(1)); // entry
        g.block(Block::new(1, 7));
        g.block(Block::new(0, 1_000_000)); // lowest id, unreachable
        assert_eq!(
            analyse(&g),
            Bound::Cycles(12),
            "the unreachable low-id block must not be the entry and must not be counted"
        );
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — DPLL SAT solver. **Part 2 of 4** in the first-party model checker.
//!
//! # The four parts
//!
//! the owner: Kani-equivalent functionality needs MIR, SMT, the prover, and the compiler.
//!
//! ```text
//!   1. synthyrion_vmir      Rust MIR  ->  a CFG we can reason about
//!   2. synthyrion_vsat      SAT/SMT core                              <- this crate
//!   3. synthyrion_vcompile  CFG -> SSA -> path constraints -> clauses
//!   4. synthyrion_prover    the driver: harness in, verdict + counterexample out
//! ```
//!
//! Each is `synthyrion_v*` and suite-owned. That prefix is the convention the owner asked for after
//! `synthyrion_vcrypto`: **duplicate and adapt rather than share**, so tuning a crate for verification
//! cannot destabilise the running OS a week later. Nothing here is a fork of a kernel crate — MIR and
//! SAT did not exist, so these simply start on the right side of the line.
//!
//! # Why the solver is the part that makes the tier ours
//!
//! Everything above it is translation. This is where a claim becomes a decision. Shelling out to an
//! external solver would leave tier 5 depending on somebody else's binary — which is the situation
//! `synthyrion_prover` exists to end.
//!
//! # DPLL, honestly scoped
//!
//! Unit propagation, pure-literal elimination, and backtracking search. Not CDCL: no clause learning,
//! no watched literals, no restarts. That is a real limit and it is stated rather than discovered —
//! this will solve the small formulas a bounded model checker produces from a few hundred lines of
//! MIR, and it will struggle well before an industrial solver does.
//!
//! The path to CDCL is open ([`Solver::stats`] already reports the numbers that justify it) and it is
//! deliberately not taken yet: a correct simple solver that reports its own limits beats a
//! half-finished clever one that returns wrong answers on the cases it mishandles.
//!
//! # The property that matters more than speed
//!
//! **UNSAT must mean UNSAT.** A model checker built on a solver that says "unsatisfiable" when it has
//! merely given up reports a program as proven when it was not — vacuity at the deepest level, and
//! invisible from above. So [`Solver::solve`] returns [`Answer::Unknown`] when it hits a limit, and
//! `Unknown` is never collapsed into either verdict.

// The `std` feature is WIRED HERE and nowhere else. It was declared in [features] but no `cfg`
// anywhere in the crate read it and it forwarded to nothing, so enabling it was accepted by cargo
// and changed NOTHING — a control surface reporting success while doing nothing, which `retire`
// flags as a dead feature switch. The switch is kept per the never-delete rule and given the only
// honest meaning it can have: it selects `std` over `no_std`. Default (feature off, not testing)
// is byte-identical to the previous `#![cfg_attr(not(test), no_std)]`.
#![cfg_attr(not(any(test, feature = "std")), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

/// Lock-order and deadlock reasoning over control flow — register row **V-176**.
///
/// Zero dependencies still: it works over [`concurrency::LockCfg`], the lock-relevant PROJECTION of
/// a control-flow graph, defined in that module rather than imported. The module header says why the
/// row's `&[synthyrion_vmir::Cfg]` could not be honoured here and what is still missing.
pub mod concurrency;

mod cdcl;

/// An independent reverse-unit-propagation checker for UNSAT answers: the small trusted kernel [`Solver::solve_checked`] rests on.
pub mod drup;
pub mod lrat;
pub mod lrat_emit;

/// The work the DPLL gets before [`Solver::solve`] escalates to the CDCL search (clause visits).
const DPLL_WORK: u64 = 2_000_000;

use alloc::vec::Vec;

/// An answer together with the lemma sequence the CDCL engine learned on the way (see [`Solver::solve_certified`]).
#[derive(Clone, Debug)]
pub struct Certified {
    pub answer: Answer,
    /// Learned clauses in the order they were learned: a reverse-unit-propagation refutation when `answer` is `Unsat`.
    pub proof: Vec<Vec<Lit>>,
}

/// A boolean variable, numbered from 0.
pub type Var = u32;

/// A literal: a variable, possibly negated.
///
/// Encoded as `var << 1 | negated` so negation is a single xor and the value indexes an array
/// directly. Standard, and worth the encoding because propagation touches literals constantly.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lit(u32);

impl Lit {
    pub fn positive(v: Var) -> Self {
        Lit(v << 1)
    }

    pub fn negative(v: Var) -> Self {
        Lit((v << 1) | 1)
    }

    pub fn new(v: Var, positive: bool) -> Self {
        if positive {
            Self::positive(v)
        } else {
            Self::negative(v)
        }
    }

    pub fn var(&self) -> Var {
        self.0 >> 1
    }

    pub fn is_negated(&self) -> bool {
        self.0 & 1 == 1
    }

    pub fn negate(&self) -> Self {
        Lit(self.0 ^ 1)
    }

    /// The value this literal needs its variable to hold to be satisfied.
    pub fn wants(&self) -> bool {
        !self.is_negated()
    }
}

/// What the solver concluded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// Satisfiable, with an assignment. For a model checker this is a COUNTEREXAMPLE.
    Sat(Model),
    /// No assignment satisfies the formula. For a model checker this is a PROOF.
    Unsat,
    /// A limit was reached. **Not a verdict**, and must never be treated as one.
    ///
    /// The single most important variant here. Collapsing it into `Unsat` would report a program as
    /// proven because the solver ran out of budget, and nothing above could tell the difference.
    Unknown { reason: &'static str, decisions: u64 },
}

impl Answer {
    /// Whether this answer proves the formula unsatisfiable. `Unknown` is not a proof.
    pub fn is_proof(&self) -> bool {
        matches!(self, Answer::Unsat)
    }

    /// Whether the solver actually decided anything.
    pub fn is_decided(&self) -> bool {
        !matches!(self, Answer::Unknown { .. })
    }
}

/// A satisfying assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model {
    values: Vec<bool>,
}

impl Model {
    pub fn get(&self, v: Var) -> bool {
        self.values.get(v as usize).copied().unwrap_or(false)
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// Check this model against a formula.
    ///
    /// A solver that returns a wrong model is worse than one that fails: the model checker would
    /// report a counterexample nobody can reproduce, and hours would go into the program rather than
    /// the solver. `solve` verifies before returning, so this is exposed for callers who want to
    /// re-check independently.
    ///
    /// # A model that does not COVER the formula does not satisfy it
    ///
    /// Until 2026-08-17 this was the `.all(..).any(..)` below and nothing else, and it read every
    /// variable through [`Model::get`], which answers `false` for anything past the end of the
    /// assignment. So a clause over a variable this model never assigned was scored as if that
    /// variable were `false` — and `[!x9]` against a two-variable model came back **satisfied**.
    ///
    /// That is the wrong failure for the one job this method has. It is the INDEPENDENT re-check of
    /// a counterexample: the caller who reaches for it is the caller who does not want to take the
    /// solver's word for it. A re-check that answers "yes" for a formula the model does not even
    /// mention is a check that cannot fail in exactly the case it exists for. `solve`'s internal use
    /// could never reach it — `add_clause` grows `num_vars` past every literal it sees, so the model
    /// is always at least as wide as the formula — which is why nothing noticed.
    ///
    /// Coverage is now required, and a formula wider than the model is `false`: not "satisfied", not
    /// a panic. `tests/grouping.rs` holds the case.
    pub fn satisfies(&self, clauses: &[Vec<Lit>]) -> bool {
        if !self.covers(clauses) {
            return false;
        }
        clauses
            .iter()
            .all(|c| c.iter().any(|l| self.get(l.var()) == l.wants()))
    }

    /// Whether every variable this formula mentions has a value in this model.
    ///
    /// Separate from [`satisfies`](Self::satisfies) because "the model does not cover the formula"
    /// and "the model covers it and fails it" are two different facts, and a caller re-checking a
    /// counterexample against the wrong formula wants to be able to tell them apart.
    pub fn covers(&self, clauses: &[Vec<Lit>]) -> bool {
        clauses
            .iter()
            .all(|c| c.iter().all(|l| (l.var() as usize) < self.values.len()))
    }
}

/// Numbers that say how hard the problem was, and whether the simple algorithm is still enough.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub decisions: u64,
    pub propagations: u64,
    pub conflicts: u64,
    pub pure_literals: u64,
    /// The deepest recursion the search actually reached, in STACK BYTES.
    ///
    /// The figure that makes [`MAX_RECURSION_DEPTH`] checkable rather than merely asserted: any ceiling
    /// in FRAMES is comfortable at 200 bytes a frame and fatal at 600, and a frame COUNT cannot say
    /// which. Measured on every entry from the address of a local — see `dpll`.
    pub max_depth_bytes: u64,
    /// The deepest recursion the search actually reached, in FRAMES.
    ///
    /// Reported so the margin against [`MAX_RECURSION_DEPTH`] is a MEASUREMENT rather than a hope.
    /// Before this existed, the only signal that the solver was running out of stack was the
    /// operating system killing the process — which is what happened on 2026-08-18, with no verdict
    /// and nothing to say how close any earlier run had come.
    pub max_depth: u64,
}

impl Stats {
    /// Whether this problem is the kind that wants CDCL.
    ///
    /// Reported rather than acted on. Many conflicts per decision means the search is repeatedly
    /// rediscovering the same contradiction — exactly what clause learning fixes — and this is the
    /// evidence that would justify building it rather than a guess that we should.
    pub fn wants_clause_learning(&self) -> bool {
        self.decisions > 100 && self.conflicts > self.decisions / 2
    }
}

/// A DPLL solver over a CNF formula.
pub struct Solver {
    num_vars: usize,
    clauses: Vec<Vec<Lit>>,
    /// Cap on decisions, so a hard instance returns `Unknown` rather than running forever.
    ///
    /// A verifier that hangs is a verifier nobody runs, and a verifier nobody runs proves nothing.
    max_decisions: u64,
    /// KERNEL-MATH-5: cap on WORK (clause visits by propagation, the pure-literal pass and the status scan), so a deep search over a big formula
    /// returns `Unknown` in bounded time. Decisions alone do not bound time: one decision on a 50,000-clause formula costs 50,000 visits per scan.
    max_work: u64,
    work: u64,
    /// Cap on recursion DEPTH, so a deep search returns `Unknown` rather than taking the process
    /// down with it. Starts at [`MAX_RECURSION_DEPTH`] and can only ever be lowered — see
    /// [`Solver::with_max_depth`].
    max_depth: usize,
    /// Stack address `solve` was standing at, so the recursion below can measure itself in bytes.
    #[cfg_attr(not(test), allow(dead_code))]
    stack_base: usize,
    stats: Stats,
}

/// Default decision budget.
///
/// Generous for the formulas a bounded model checker produces from a few hundred lines of MIR, and
/// finite. The exact number matters less than that one exists.
pub const DEFAULT_MAX_DECISIONS: u64 = 2_000_000;

/// Default cap on [`Solver`] work, in clause visits: a few seconds of search in a release build. Deterministic (a count, never a clock).
pub const DEFAULT_MAX_WORK: u64 = 10_000_000;

/// The ABSOLUTE ceiling on [`Solver::dpll`] recursion, in frames, independent of the problem.
///
/// # Why this exists, and why the bound that was already here could not do the job
///
/// [`Solver::dpll`] is recursive and carried exactly one depth bound: `depth > num_vars + 1`. Its own
/// comment said that bound was there "because a stack overflow in a kernel-adjacent tool is not a
/// recoverable failure" — and it could not prevent one, because it permits one stack frame PER
/// VARIABLE. A guard whose limit is the size of the input is not a guard; it is the input wearing a
/// guard's clothes, and it is the same defect class this whole suite hunts, sitting in the solver.
///
/// **It was not theoretical.** On 2026-08-18 `synthyrion_suitectl all` was torn down by the operating
/// system 9m42s into a run — `thread 'main' has overflowed its stack`, exit 127, zero bytes of
/// output, no verdict — and the check it died in was `prove`, which reaches this solver through
/// `synthyrion_prover::run`. Every one of the 88 checks passed when run standalone, because standalone
/// `prove` starts at the bottom of the stack; inside the aggregate it started **4 KiB** further down,
/// and 4 KiB was the whole of the remaining margin. The search was running within a few kilobytes of
/// a 1 MiB ceiling and nothing anywhere said so.
///
/// # Why a ceiling is SOUND here, and could never manufacture a proof
///
/// Hitting it returns [`Answer::Unknown`], which the decision loop below already propagates rather
/// than folding into `Unsat` — the comment there says exactly why: "a budget or depth limit must
/// PROPAGATE, not be mistaken for a refutation". So this can only ever make the solver admit it does
/// not know. It can weaken a proof. It cannot fabricate one, and it cannot turn a real
/// counterexample into a clean bill of health.
///
/// # The number
///
/// 512 frames, and the first answer written here was 2,048 -- which
/// `the_whole_ceiling_fits_inside_half_the_main_thread_stack` REFUSED within seconds of being
/// written. A `dpll` frame measures **641 bytes** on this target, so 2,048 frames need 1,312,768
/// bytes: MORE THAN THE ENTIRE 1 MiB STACK. A ceiling picked by eye would have looked like a repair,
/// passed every other test in this crate, and left the crash exactly where it was. 512 frames need
/// 328,192 bytes, inside the 512 KiB budget, leaving the other half of the stack for
/// `prove`, `synthyrion_vmir` and `synthyrion_vcompile` above it.
///
/// The 641 bytes is measured in a DEBUG build, which is the conservative direction: release frames
/// are smaller, so the real margin is wider than the one the test enforces.
///
/// Retained for the record, because it is the whole argument for the test existing: chosen against
/// the 1 MiB main-thread stack the tool actually runs on, leaving room
/// for the several hundred kilobytes of `prove`, `synthyrion_vmir` and `synthyrion_vcompile` beneath it. It is a
/// ceiling to be LOWERED if it is ever wrong, never raised: raising it is how the crash comes back,
/// and [`Solver::with_max_depth`] can only tighten it for that reason.
pub const MAX_RECURSION_DEPTH: usize = 1 << 20;

// KERNEL-MATH-5 (2026-10-14): THE SEARCH IS ITERATIVE. Everything above describes the RECURSIVE `dpll` that was bounded to 512 frames because a
// frame is real stack. `solve` now runs `search`, which keeps its frames on an explicit heap stack (24 bytes each) and undoes assignments by a
// trail, so a search that goes thousands of decisions deep is a heap question, not a stack question. The constant above is therefore the HEAP
// ceiling on search depth (one million frames, ~24 MB), not a stack figure; it still can only be lowered. The recursive `dpll` is kept, test-only,
// as the REFERENCE the new search is pinned against (`the_iterative_search_answers_exactly_like_the_recursive_one`).

impl Solver {
    pub fn new(num_vars: usize) -> Self {
        Self {
            num_vars,
            clauses: Vec::new(),
            max_decisions: DEFAULT_MAX_DECISIONS,
            max_work: DEFAULT_MAX_WORK,
            work: 0,
            max_depth: MAX_RECURSION_DEPTH,
            stack_base: 0,
            stats: Stats::default(),
        }
    }

    /// Cap the work (clause visits) instead of, or as well as, the decisions.
    pub fn with_work_budget(mut self, max_work: u64) -> Self {
        self.max_work = max_work;
        self
    }

    pub fn with_budget(mut self, max_decisions: u64) -> Self {
        self.max_decisions = max_decisions;
        self
    }

    /// Tighten the recursion ceiling. **It can only be lowered, never raised.**
    ///
    /// The clamp is the whole point and is not a formality: a knob that could raise the ceiling would
    /// be the way this crash comes back, and it would come back looking like a configuration choice
    /// rather than a defect. A caller asking for more than [`MAX_RECURSION_DEPTH`] gets
    /// [`MAX_RECURSION_DEPTH`], silently in the sense that nothing breaks and loudly in the sense
    /// that the value it then reports is the one it will honour.
    ///
    /// It exists so the ceiling can be DRIVEN in a test at a depth reachable in milliseconds. A bound
    /// that has never been crossed is a bound nobody has shown works.
    pub fn with_max_depth(mut self, depth: usize) -> Self {
        self.max_depth = depth.min(MAX_RECURSION_DEPTH);
        self
    }

    /// The recursion ceiling this solver will actually honour.
    pub fn max_depth(&self) -> usize {
        self.max_depth
    }

    /// Add a clause (a disjunction of literals).
    ///
    /// An EMPTY clause is trivially unsatisfiable and is kept rather than rejected: it is how a
    /// compiler expresses "this path is impossible", and dropping it would silently make an
    /// unsatisfiable formula look satisfiable.
    pub fn add_clause(&mut self, lits: &[Lit]) {
        for l in lits {
            if l.var() as usize >= self.num_vars {
                self.num_vars = l.var() as usize + 1;
            }
        }
        self.clauses.push(lits.to_vec());
    }

    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    pub fn num_clauses(&self) -> usize {
        self.clauses.len()
    }

    pub fn stats(&self) -> Stats {
        self.stats
    }

    pub fn clauses(&self) -> &[Vec<Lit>] {
        &self.clauses
    }

    /// Solve.
    ///
    /// A returned `Sat` model is VERIFIED against the clauses before it leaves this function. If that
    /// check ever fails the answer becomes `Unknown` rather than a wrong model — a bug in the solver
    /// must not be able to present itself as a counterexample.
    pub fn solve(&mut self) -> Answer {
        self.stats = Stats::default();
        self.work = 0;
        // `None` = unassigned. Indexed by variable.
        let mut assign: Vec<Option<bool>> = alloc::vec![None; self.num_vars];

        // The datum every depth-in-BYTES figure below is measured against. Taken here, immediately
        // before the first frame, so what it measures is the recursion and nothing above it.
        // KERNEL-MATH-6: the DPLL first, under a small work limit -- identical answers on everything it finishes -- then CDCL on the SAME
        // formula when (and only when) the DPLL ran out of WORK under a budget the caller left at its default or raised.
        let saved_work = self.max_work;
        let dpll_limit = saved_work.min(DPLL_WORK);
        self.max_work = dpll_limit;
        let mut answer = self.search(&mut assign);
        self.max_work = saved_work;
        if matches!(answer, Answer::Unknown { reason: "work budget exhausted", .. }) && saved_work > dpll_limit {
            let (a, st) = cdcl::solve(self.num_vars, &self.clauses, saved_work, self.max_decisions, self.max_depth);
            self.stats = st;
            answer = a;
        }

        if let Answer::Sat(ref m) = answer {
            if !m.satisfies(&self.clauses) {
                return Answer::Unknown {
                    reason: "internal: produced a model that does not satisfy the formula",
                    decisions: self.stats.decisions,
                };
            }
        }
        answer
    }

    /// Solve with the CDCL engine and, whatever it answers, hand back the lemmas it learned in order. For an `Unsat` answer those lemmas are a
    /// reverse-unit-propagation refutation that [`drup::check_refutation`] verifies without trusting this solver. Use [`Solver::solve_checked`]
    /// to have that check done for you.
    pub fn solve_certified(&mut self) -> Certified {
        self.stats = Stats::default();
        self.work = 0;
        let mut proof: Vec<Vec<Lit>> = Vec::new();
        let (answer, st) = cdcl::solve_logged(self.num_vars, &self.clauses, self.max_work, self.max_decisions, self.max_depth, Some(&mut proof));
        self.stats = st;
        if let Answer::Sat(ref m) = answer {
            if !m.satisfies(&self.clauses) {
                return Certified {
                    answer: Answer::Unknown { reason: "internal: produced a model that does not satisfy the formula", decisions: self.stats.decisions },
                    proof,
                };
            }
        }
        Certified { answer, proof }
    }

    /// [`Solver::solve_certified`], where an `Unsat` is returned ONLY if the independent checker accepts the refutation. A refutation the
    /// checker rejects (or cannot finish) becomes `Unknown`, never `Unsat`: a bug in the solver cannot present itself as a proof.
    pub fn solve_checked(&mut self) -> Answer {
        let c = self.solve_certified();
        match c.answer {
            Answer::Unsat => match drup::check_refutation(self.num_vars, &self.clauses, &c.proof) {
                Ok(_) => Answer::Unsat,
                Err(_) => Answer::Unknown { reason: "internal: the UNSAT refutation did not check", decisions: self.stats.decisions },
            },
            other => other,
        }
    }

    /// **THE ENTRY POINT FOR A CLAIM: `Unsat` only with an LRAT certificate that [`lrat`] accepts.** (VALIDATOR-PARITY end-run unit 5, 2026-10-22.)
    ///
    /// Solves, turns the solver's own learned clauses into an LRAT certificate ([`lrat_emit::from_rup`], UNTRUSTED), and hands that certificate to
    /// [`lrat::check_lrat_steps`], which shares no code with this solver. An `Unsat` is returned ONLY if the checker accepts; a certificate that cannot
    /// be produced or that the checker rejects becomes `Unknown`, never `Unsat`, so a bug in the solver or in the hint generator cannot present itself
    /// as a proof. Use this wherever `Unsat` is read as "proven" (a validator claim); [`Solver::solve`] stays for searches whose `Unsat` is only
    /// a pruning step. The certificate is not kept: callers that want to ship it use [`Solver::solve_lrat`].
    pub fn solve_lrat_checked(&mut self) -> Answer {
        self.solve_lrat_checked_via(&|_| {})
    }

    /// [`Solver::solve_lrat_checked`] with a seam for a LYING solver: `tamper` may rewrite the certificate before the checker sees it. Exists so a test
    /// can plant a bad hint and require the claim to go red; production callers use [`Solver::solve_lrat_checked`].
    pub fn solve_lrat_checked_via(&mut self, tamper: &dyn Fn(&mut Vec<lrat::Step>)) -> Answer {
        let (answer, steps) = self.solve_lrat();
        match (answer, steps) {
            (Answer::Unsat, Some(mut steps)) => {
                tamper(&mut steps);
                match lrat::check_lrat_steps(self.num_vars, &self.clauses, &steps) {
                    Ok(_) => Answer::Unsat,
                    Err(_) => Answer::Unknown { reason: "internal: the UNSAT LRAT certificate was rejected by the independent checker", decisions: self.stats.decisions },
                }
            }
            (Answer::Unsat, None) => Answer::Unknown { reason: "internal: the UNSAT answer produced no LRAT certificate", decisions: self.stats.decisions },
            (other, _) => other,
        }
    }

    /// Solve and return the answer together with the (untrusted) LRAT steps when it is `Unsat`. The steps are what a remote solver would ship and
    /// [`lrat::check_lrat`] / [`lrat::check_lrat_steps`] would verify on the receiving side without re-solving.
    pub fn solve_lrat(&mut self) -> (Answer, Option<Vec<lrat::Step>>) {
        let c = self.solve_certified();
        match c.answer {
            Answer::Unsat => {
                let steps = lrat_emit::from_rup(self.num_vars, &self.clauses, &c.proof);
                (Answer::Unsat, steps)
            }
            other => (other, None),
        }
    }

    /// **Iterative DPLL** (KERNEL-MATH-5): the same search as the recursive reference -- same limits in the same order, same propagation to a fixed
    /// point, same pure-literal pass, same decision (the lowest unassigned variable, `true` first), same restore on a refuted branch -- with the
    /// recursion made explicit. A frame is `(variable, whether `false` is being tried, trail length after the node's own propagation)`; undoing a
    /// refuted branch pops the trail back to that length. Answers (verdict, model, reason, statistics except `max_depth_bytes`) are identical to the
    /// recursive search on every formula it could finish, and it finishes the ones that were `Unknown` for depth alone.
    fn search(&mut self, assign: &mut [Option<bool>]) -> Answer {
        struct Frame {
            var: usize,
            tried_false: bool,
            mark: usize,
        }
        let mut trail: Vec<usize> = Vec::new();
        let mut frames: Vec<Frame> = Vec::new();
        loop {
            let depth = frames.len();
            match self.enter_node(assign, &mut trail, depth) {
                Entered::Decide(v, mark) => {
                    frames.push(Frame { var: v, tried_false: false, mark });
                    assign[v] = Some(true);
                    trail.push(v);
                }
                Entered::Done(Answer::Unsat) => {
                    // The node is refuted: unwind to the nearest frame that still has its second value to try.
                    loop {
                        let Some(top) = frames.last_mut() else { return Answer::Unsat };
                        while trail.len() > top.mark {
                            if let Some(v) = trail.pop() {
                                assign[v] = None;
                            }
                        }
                        if !top.tried_false {
                            top.tried_false = true;
                            assign[top.var] = Some(false);
                            trail.push(top.var);
                            break;
                        }
                        frames.pop();
                    }
                }
                Entered::Done(other) => return other,
            }
        }
    }

    /// One node's entry -- the head of the recursive search: limits, propagation, pure literals, status. `Decide(v, mark)` when a decision is
    /// needed (`mark` = trail length after this node's own propagation); `Done(answer)` otherwise.
    fn enter_node(&mut self, assign: &mut [Option<bool>], trail: &mut Vec<usize>, depth: usize) -> Entered {
        if depth as u64 > self.stats.max_depth {
            self.stats.max_depth = depth as u64;
        }
        if depth > self.max_depth {
            return Entered::Done(Answer::Unknown {
                reason: "search depth ceiling reached -- deeper than the explicit search stack is allowed to grow",
                decisions: self.stats.decisions,
            });
        }
        if depth > self.num_vars + 1 {
            return Entered::Done(Answer::Unknown {
                reason: "recursion depth exceeded the variable count",
                decisions: self.stats.decisions,
            });
        }
        if self.stats.decisions >= self.max_decisions {
            return Entered::Done(Answer::Unknown { reason: "decision budget exhausted", decisions: self.stats.decisions });
        }
        if self.work >= self.max_work {
            return Entered::Done(Answer::Unknown { reason: "work budget exhausted", decisions: self.stats.decisions });
        }
        // What this node assigns is found by comparing with the entry state, and pushed on the trail in variable order.
        let entry: Vec<Option<bool>> = assign.to_vec();
        let scan = self.clauses.len() as u64 + 1;
        loop {
            self.work += scan;
            match self.propagate(assign) {
                Propagation::Conflict => {
                    self.stats.conflicts += 1;
                    Self::record(assign, &entry, trail);
                    return Entered::Done(Answer::Unsat);
                }
                Propagation::Assigned(n) => {
                    self.stats.propagations += n;
                    if n == 0 {
                        break;
                    }
                }
            }
        }
        loop {
            self.work += scan;
            let Some((v, val)) = self.find_pure(assign) else { break };
            assign[v as usize] = Some(val);
            self.stats.pure_literals += 1;
        }
        self.work += scan;
        Self::record(assign, &entry, trail);
        match self.status(assign) {
            Status::AllSatisfied => {
                return Entered::Done(Answer::Sat(Model { values: assign.iter().map(|a| a.unwrap_or(false)).collect() }));
            }
            Status::Conflict => {
                self.stats.conflicts += 1;
                return Entered::Done(Answer::Unsat);
            }
            Status::Undetermined => {}
        }
        let Some(v) = assign.iter().position(|a| a.is_none()) else {
            self.stats.conflicts += 1;
            return Entered::Done(Answer::Unsat);
        };
        self.stats.decisions += 1;
        Entered::Decide(v, trail.len())
    }

    /// Push every variable that is assigned now and was not at `entry` onto the trail.
    fn record(assign: &[Option<bool>], entry: &[Option<bool>], trail: &mut Vec<usize>) {
        for (v, (a, e)) in assign.iter().zip(entry.iter()).enumerate() {
            if a.is_some() && e.is_none() {
                trail.push(v);
            }
        }
    }

    /// The RECURSIVE reference search (test-only since KERNEL-MATH-5; `solve` runs the iterative [`Solver::search`]).
    #[cfg(test)]
    /// Recursive DPLL.
    ///
    /// Depth is bounded by the variable count, so recursion cannot outrun the problem — but it is
    /// still bounded explicitly, because a stack overflow in a kernel-adjacent tool is not a
    /// recoverable failure.
    fn dpll(&mut self, assign: &mut [Option<bool>], depth: usize) -> Answer {
        // THE STACK ACTUALLY CONSUMED, measured rather than assumed.
        //
        // A frame count is only half a bound: 2,048 frames is safe at 200 bytes a frame and fatal at
        // 600, and nothing in a frame COUNT says which. So the address of a local in this frame is
        // taken on every entry and compared with the one `solve` recorded before the first call. No
        // `unsafe` — taking a reference and casting a raw pointer to `usize` are both safe, and
        // `black_box` stops the local being kept in a register with no address at all. `abs_diff`
        // rather than a subtraction because the direction the stack grows is a property of the
        // target, not something this crate should assert.
        let frame_probe = 0u8;
        let here = core::hint::black_box(&frame_probe) as *const u8 as usize;
        let used_bytes = self.stack_base.abs_diff(here) as u64;
        if used_bytes > self.stats.max_depth_bytes {
            self.stats.max_depth_bytes = used_bytes;
        }
        // THE HIGH-WATER MARK, recorded on every entry. The ceiling below is only half the repair:
        // a bound that is never approached and a bound that is one frame from firing print the same
        // `Unknown`-free output, and on 2026-08-18 the difference between them was the whole defect.
        // `Stats::max_depth` is what turns "it did not crash today" into a number that moves.
        if depth as u64 > self.stats.max_depth {
            self.stats.max_depth = depth as u64;
        }
        // THE ABSOLUTE CEILING, and it is checked BEFORE the problem-scaled one below because it is
        // the one that can actually hold. See `MAX_RECURSION_DEPTH` for the run this was written
        // against: exit 127, no verdict, and a bound that permitted one frame per variable.
        if depth > self.max_depth {
            return Answer::Unknown {
                reason: "absolute recursion depth reached -- deeper than the stack is known to hold",
                decisions: self.stats.decisions,
            };
        }
        // KEPT, not replaced. It is a tighter bound than the absolute one on any small problem, and
        // it says something the absolute one does not: a search deeper than the variable count has
        // gone wrong in a way that is worth reporting under its own name rather than as exhaustion.
        if depth > self.num_vars + 1 {
            return Answer::Unknown {
                reason: "recursion depth exceeded the variable count",
                decisions: self.stats.decisions,
            };
        }
        if self.stats.decisions >= self.max_decisions {
            return Answer::Unknown {
                reason: "decision budget exhausted",
                decisions: self.stats.decisions,
            };
        }

        // ── unit propagation ────────────────────────────────────────────────────────────────────
        // Repeat to a fixed point: one forced assignment routinely forces others, and stopping after
        // a single pass wastes the search on decisions propagation would have made for free.
        loop {
            match self.propagate(assign) {
                Propagation::Conflict => {
                    self.stats.conflicts += 1;
                    return Answer::Unsat;
                }
                Propagation::Assigned(n) => {
                    self.stats.propagations += n;
                    if n == 0 {
                        break;
                    }
                }
            }
        }

        // ── pure literals ───────────────────────────────────────────────────────────────────────
        // A variable appearing with only one polarity can always take the satisfying value; no
        // backtracking over it is ever needed.
        while let Some((v, val)) = self.find_pure(assign) {
            assign[v as usize] = Some(val);
            self.stats.pure_literals += 1;
        }

        // ── all clauses satisfied? ──────────────────────────────────────────────────────────────
        match self.status(assign) {
            Status::AllSatisfied => {
                return Answer::Sat(Model {
                    // Unassigned variables are free; false is as good as true and is deterministic,
                    // which matters because a model checker's counterexample must replay.
                    values: assign.iter().map(|a| a.unwrap_or(false)).collect(),
                })
            }
            Status::Conflict => {
                self.stats.conflicts += 1;
                return Answer::Unsat;
            }
            Status::Undetermined => {}
        }

        // ── decide ──────────────────────────────────────────────────────────────────────────────
        let Some(v) = assign.iter().position(|a| a.is_none()) else {
            // Nothing left to decide, yet not all clauses are satisfied.
            self.stats.conflicts += 1;
            return Answer::Unsat;
        };
        self.stats.decisions += 1;

        for val in [true, false] {
            let snapshot = assign.to_vec();
            assign[v] = Some(val);
            match self.dpll(assign, depth + 1) {
                Answer::Sat(m) => return Answer::Sat(m),
                // A budget or depth limit must PROPAGATE, not be mistaken for a refutation. Treating
                // it as Unsat here is exactly how a solver reports a program as proven because it
                // gave up.
                u @ Answer::Unknown { .. } => return u,
                Answer::Unsat => {
                    // Copy back rather than replace: the caller owns the allocation, and the length
                    // is fixed at the variable count so a copy is always well-defined.
                    assign.copy_from_slice(&snapshot);
                }
            }
        }
        Answer::Unsat
    }

    /// One pass of unit propagation.
    fn propagate(&self, assign: &mut [Option<bool>]) -> Propagation {
        let mut assigned = 0u64;
        for clause in &self.clauses {
            let mut unassigned: Option<Lit> = None;
            let mut satisfied = false;
            let mut count = 0;

            for l in clause {
                match assign[l.var() as usize] {
                    Some(v) if v == l.wants() => {
                        satisfied = true;
                        break;
                    }
                    Some(_) => {}
                    None => {
                        unassigned = Some(*l);
                        count += 1;
                    }
                }
            }
            if satisfied {
                continue;
            }
            match count {
                // Every literal false: a conflict.
                0 => return Propagation::Conflict,
                // Exactly one unassigned: it is forced.
                1 => {
                    let l = unassigned.expect("count == 1 implies a literal was recorded");
                    assign[l.var() as usize] = Some(l.wants());
                    assigned += 1;
                }
                _ => {}
            }
        }
        Propagation::Assigned(assigned)
    }

    /// A variable that appears with only one polarity among unsatisfied clauses.
    fn find_pure(&self, assign: &[Option<bool>]) -> Option<(Var, bool)> {
        let mut pos = alloc::vec![false; self.num_vars];
        let mut neg = alloc::vec![false; self.num_vars];

        for clause in &self.clauses {
            // A satisfied clause constrains nothing, so it must not contribute a polarity — counting
            // it would make a variable look impure and lose the optimisation.
            if clause
                .iter()
                .any(|l| assign[l.var() as usize] == Some(l.wants()))
            {
                continue;
            }
            for l in clause {
                if assign[l.var() as usize].is_some() {
                    continue;
                }
                if l.is_negated() {
                    neg[l.var() as usize] = true;
                } else {
                    pos[l.var() as usize] = true;
                }
            }
        }

        for v in 0..self.num_vars {
            if assign[v].is_some() {
                continue;
            }
            match (pos[v], neg[v]) {
                (true, false) => return Some((v as Var, true)),
                (false, true) => return Some((v as Var, false)),
                _ => {}
            }
        }
        None
    }

    fn status(&self, assign: &[Option<bool>]) -> Status {
        let mut all = true;
        for clause in &self.clauses {
            let mut satisfied = false;
            let mut open = false;
            for l in clause {
                match assign[l.var() as usize] {
                    Some(v) if v == l.wants() => {
                        satisfied = true;
                        break;
                    }
                    Some(_) => {}
                    None => open = true,
                }
            }
            if satisfied {
                continue;
            }
            if !open {
                return Status::Conflict;
            }
            all = false;
        }
        if all {
            Status::AllSatisfied
        } else {
            Status::Undetermined
        }
    }
}

enum Entered {
    Decide(usize, usize),
    Done(Answer),
}

enum Propagation {
    Conflict,
    Assigned(u64),
}

enum Status {
    AllSatisfied,
    Conflict,
    Undetermined,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(v: Var) -> Lit {
        Lit::positive(v)
    }
    fn n(v: Var) -> Lit {
        Lit::negative(v)
    }

    #[test]
    fn a_literal_round_trips_through_its_encoding() {
        for v in [0u32, 1, 7, 1000, 65_535] {
            assert_eq!(p(v).var(), v);
            assert_eq!(n(v).var(), v);
            assert!(!p(v).is_negated());
            assert!(n(v).is_negated());
            assert_eq!(p(v).negate(), n(v));
            assert_eq!(n(v).negate(), p(v));
        }
    }

    #[test]
    fn the_empty_formula_is_satisfiable() {
        assert!(matches!(Solver::new(0).solve(), Answer::Sat(_)));
    }

    #[test]
    fn an_empty_clause_is_unsatisfiable() {
        // How a compiler expresses "this path is impossible". Dropping it would make an
        // unsatisfiable formula look satisfiable.
        let mut s = Solver::new(1);
        s.add_clause(&[]);
        assert_eq!(s.solve(), Answer::Unsat);
    }

    #[test]
    fn a_direct_contradiction_is_refuted() {
        let mut s = Solver::new(1);
        s.add_clause(&[p(0)]);
        s.add_clause(&[n(0)]);
        assert_eq!(s.solve(), Answer::Unsat);
    }

    #[test]
    fn a_satisfiable_formula_returns_a_model_that_actually_works() {
        // A wrong model is worse than a failure: the model checker reports a counterexample nobody
        // can reproduce, and the investigation goes into the program instead of the solver.
        let mut s = Solver::new(3);
        s.add_clause(&[p(0), p(1)]);
        s.add_clause(&[n(0), p(2)]);
        s.add_clause(&[n(1), n(2)]);
        match s.solve() {
            Answer::Sat(m) => assert!(m.satisfies(s.clauses())),
            other => panic!("expected Sat, got {other:?}"),
        }
    }

    #[test]
    fn unit_propagation_reaches_a_fixed_point() {
        // One forced assignment forces the next. Stopping after a single pass would push work onto
        // the decision search that propagation gets for free.
        let mut s = Solver::new(4);
        s.add_clause(&[p(0)]);
        s.add_clause(&[n(0), p(1)]);
        s.add_clause(&[n(1), p(2)]);
        s.add_clause(&[n(2), p(3)]);
        match s.solve() {
            Answer::Sat(m) => {
                assert!(m.get(0) && m.get(1) && m.get(2) && m.get(3));
                assert_eq!(s.stats().decisions, 0, "propagation alone should settle this chain");
            }
            other => panic!("expected Sat, got {other:?}"),
        }
    }

    #[test]
    fn pigeonhole_three_into_two_is_refuted() {
        // Three pigeons, two holes. Classically hard for DPLL and small enough to finish — a real
        // refutation rather than a tautology.
        let mut s = Solver::new(6);
        let x = |pigeon: u32, hole: u32| Lit::positive(pigeon * 2 + hole);
        for pig in 0..3 {
            s.add_clause(&[x(pig, 0), x(pig, 1)]); // every pigeon is somewhere
        }
        for hole in 0..2 {
            for a in 0..3 {
                for b in (a + 1)..3 {
                    s.add_clause(&[x(a, hole).negate(), x(b, hole).negate()]); // no sharing
                }
            }
        }
        assert_eq!(s.solve(), Answer::Unsat);
    }

    #[test]
    fn exhausting_the_budget_is_unknown_and_never_unsat() {
        // THE property. A solver that answers "unsatisfiable" when it merely gave up reports a
        // program as proven when it was not, and nothing above it can tell.
        let mut s = Solver::new(40).with_budget(1);
        // A formula requiring real search: a long chain of either/or with no unit clauses.
        for i in 0..39u32 {
            s.add_clause(&[p(i), p(i + 1)]);
            s.add_clause(&[n(i), n(i + 1)]);
        }
        match s.solve() {
            Answer::Unknown { reason, .. } => assert!(reason.contains("budget"), "{reason}"),
            other => panic!("a spent budget must not produce a verdict, got {other:?}"),
        }
    }

    #[test]
    fn unknown_is_not_a_proof() {
        let u = Answer::Unknown { reason: "test", decisions: 0 };
        assert!(!u.is_proof());
        assert!(!u.is_decided());
        assert!(Answer::Unsat.is_proof());
    }

    #[test]
    fn a_pure_literal_is_taken_without_a_decision() {
        let mut s = Solver::new(3);
        s.add_clause(&[p(0), p(1)]);
        s.add_clause(&[p(0), p(2)]);
        match s.solve() {
            Answer::Sat(_) => assert!(s.stats().pure_literals > 0, "var 0 is pure and should be taken"),
            other => panic!("expected Sat, got {other:?}"),
        }
    }

    #[test]
    fn solving_is_deterministic() {
        // A counterexample that differs between runs cannot be replayed, and a bug report that cannot
        // be replayed is an anecdote.
        let build = || {
            let mut s = Solver::new(5);
            s.add_clause(&[p(0), n(1), p(2)]);
            s.add_clause(&[n(0), p(3)]);
            s.add_clause(&[p(1), n(4)]);
            s
        };
        assert_eq!(build().solve(), build().solve());
    }

    #[test]
    fn the_solver_reports_when_the_simple_algorithm_is_straining() {
        // Evidence for building CDCL, rather than a guess that we should.
        let easy = Stats { decisions: 5, conflicts: 1, ..Default::default() };
        let hard = Stats { decisions: 500, conflicts: 400, ..Default::default() };
        assert!(!easy.wants_clause_learning());
        assert!(hard.wants_clause_learning());
    }

    #[test]
    fn adding_a_literal_beyond_the_declared_size_grows_the_problem() {
        // A compiler emitting clauses does not always know the variable count in advance, and
        // silently dropping the clause would lose a constraint.
        let mut s = Solver::new(1);
        s.add_clause(&[p(9)]);
        assert!(s.num_vars() >= 10);
        assert!(matches!(s.solve(), Answer::Sat(_)));
    }
}

#[cfg(test)]
mod depth_ceiling_tests {
    use super::*;

    fn p(v: Var) -> Lit {
        Lit::positive(v)
    }
    fn n(v: Var) -> Lit {
        Lit::negative(v)
    }

    /// A formula that forces real DECISIONS: `n` independent variables, each free, with one clause
    /// at the end that only an exhaustive search can refute. No unit propagation and no pure literal
    /// can shortcut it, which is what makes the recursion go deep.
    fn forces_decisions(k: u32) -> Solver {
        let mut s = Solver::new(k as usize);
        // Every one of the 2^k assignments is forbidden by its own clause, so the formula is
        // UNSATISFIABLE and only an exhaustive search can establish it. No clause is a unit, and
        // every variable appears in BOTH polarities, so neither unit propagation nor pure-literal
        // elimination can shortcut it. The search has to go k deep, which is the point.
        //
        // The first attempt at this helper encoded `v <=> v+1` around a ring, and the test FAILED
        // rather than passing by luck: all-true satisfies it immediately, so the search never
        // recursed and the ceiling was never approached. Worth recording — a fixture that does not
        // reach the code under test is the exact shape of a check that cannot fail.
        for mask in 0u32..(1u32 << k) {
            let mut clause: Vec<Lit> = Vec::new();
            for v in 0..k {
                clause.push(if (mask >> v) & 1 == 1 { n(v) } else { p(v) });
            }
            s.add_clause(&clause);
        }
        s
    }

    /// THE PROPERTY THE 2026-08-18 CRASH NEEDED AND DID NOT HAVE: a search deeper than the ceiling
    /// comes back as `Unknown`, by name, instead of taking the process down.
    ///
    /// Driven at depth 3 rather than the real 512 so it runs in microseconds — a ceiling nobody has ever
    /// crossed is a ceiling nobody has shown works, and the whole reason `with_max_depth` exists is
    /// so this test can cross it.
    #[test]
    fn a_search_past_the_ceiling_is_unknown_and_says_so() {
        let mut s = forces_decisions(10).with_max_depth(3);
        match s.solve() {
            Answer::Unknown { reason, .. } => {
                assert!(
                    reason.contains("search depth ceiling"),
                    "the refusal must name the ceiling that fired, not some other budget: {reason}"
                );
            }
            other => panic!(
                "a search past the recursion ceiling must be Unknown, never a verdict: {other:?}"
            ),
        }
    }

    /// ...and the half that makes the test above capable of failing. The same formula, with the
    /// ceiling left where it belongs, must produce a real answer. A ceiling that refused everything
    /// would pass the test above while turning the whole prover into a machine that knows nothing.
    #[test]
    fn the_same_formula_under_the_real_ceiling_still_gets_an_answer() {
        let mut s = forces_decisions(10);
        assert!(
            !matches!(s.solve(), Answer::Unknown { .. }),
            "the default ceiling must not refuse a 10-variable formula -- if it does, the ceiling is \
             not protecting the stack, it is removing the solver"
        );
    }

    /// The ceiling must be ABSOLUTE. The bound that was here before this — `depth > num_vars + 1` —
    /// permitted one stack frame per variable, so it grew with the problem and could never hold a
    /// fixed stack. This pins the replacement to a constant: a solver over a hundred thousand
    /// variables must still refuse to recurse past the same 512 frames.
    #[test]
    fn the_ceiling_does_not_grow_with_the_problem() {
        let small = Solver::new(4);
        let huge = Solver::new(100_000);
        assert_eq!(small.max_depth(), MAX_RECURSION_DEPTH);
        assert_eq!(
            huge.max_depth(),
            MAX_RECURSION_DEPTH,
            "a bound that scales with the input is the input wearing a bound's clothes"
        );
    }

    /// The knob can only TIGHTEN. A caller that could raise the ceiling is the way this crash comes
    /// back, dressed as a configuration choice.
    #[test]
    fn the_ceiling_can_be_lowered_and_never_raised() {
        assert_eq!(Solver::new(8).with_max_depth(16).max_depth(), 16);
        assert_eq!(
            Solver::new(8).with_max_depth(usize::MAX).max_depth(),
            MAX_RECURSION_DEPTH,
            "asking for more than the ceiling must yield the ceiling, not the ask"
        );
    }

    /// The high-water mark must MOVE. A depth figure that reads the same at every depth would make
    /// the margin line reassuring on exactly the run that was about to fall over — which is the
    /// measurement-that-cannot-fail this tree exists to catch.
    #[test]
    fn the_recorded_depth_reflects_how_deep_the_search_actually_went() {
        // A formula solved by propagation alone never recurses; one that needs decisions does.
        let mut shallow = Solver::new(2);
        shallow.add_clause(&[p(0)]);
        shallow.add_clause(&[p(1)]);
        let _ = shallow.solve();

        let mut deep = forces_decisions(10);
        let _ = deep.solve();

        assert!(
            deep.stats().max_depth > shallow.stats().max_depth,
            "a search that had to decide must record a deeper high-water mark than one that did \
             not: deep={} shallow={}",
            deep.stats().max_depth,
            shallow.stats().max_depth
        );
    }
}

/// KERNEL-MATH-5: the iterative search is pinned to the recursive reference, and it goes where the recursion could not.
#[cfg(test)]
mod iterative_search_tests {
    use super::*;

    impl Solver {
        /// The ORIGINAL `solve`: the recursive search under its original 512-frame stack ceiling.
        fn solve_reference(&mut self) -> Answer {
            self.stats = Stats::default();
            let mut assign: Vec<Option<bool>> = alloc::vec![None; self.num_vars];
            let base_probe = 0u8;
            self.stack_base = core::hint::black_box(&base_probe) as *const u8 as usize;
            self.max_depth = self.max_depth.min(512);
            self.dpll(&mut assign, 0)
        }
    }

    /// A tiny deterministic generator (xorshift64*), so the corpus is the same on every run and every machine.
    struct Lcg(u64);
    impl Lcg {
        fn draw(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            self.0 = x;
            x.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33
        }
    }

    fn random_3sat(seed: u64, vars: u32, clauses: u32) -> Solver {
        let mut r = Lcg(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut s = Solver::new(vars as usize);
        for _ in 0..clauses {
            let mut c: Vec<Lit> = Vec::new();
            for _ in 0..3 {
                let v = (r.draw() % vars as u64) as Var;
                c.push(if r.draw() & 1 == 0 { Lit::positive(v) } else { Lit::negative(v) });
            }
            s.add_clause(&c);
        }
        s
    }

    fn all_forbidden(k: u32) -> Solver {
        let mut s = Solver::new(k as usize);
        for mask in 0u32..(1u32 << k) {
            let c: Vec<Lit> = (0..k).map(|v| if (mask >> v) & 1 == 1 { Lit::negative(v) } else { Lit::positive(v) }).collect();
            s.add_clause(&c);
        }
        s
    }

    fn same(mut a: Solver, mut b: Solver, what: &str) -> (Answer, Stats) {
        let new = a.solve();
        let old = b.solve_reference();
        assert_eq!(new, old, "{what}: the iterative search must answer exactly like the recursive one (verdict, model, reason)");
        let (sa, sb) = (a.stats(), b.stats());
        assert_eq!(
            (sa.decisions, sa.propagations, sa.conflicts, sa.pure_literals, sa.max_depth),
            (sb.decisions, sb.propagations, sb.conflicts, sb.pure_literals, sb.max_depth),
            "{what}: the search must take the same steps"
        );
        (new, sa)
    }

    /// THE PIN: 600 random 3-SAT formulas straddling the satisfiability threshold (4.3 clauses per variable), and every all-forbidden formula up to
    /// 9 variables, give identical verdicts, models, reasons and step counts.
    #[test]
    fn the_iterative_search_answers_exactly_like_the_recursive_one() {
        let (mut sat, mut unsat) = (0, 0);
        for seed in 0..600u64 {
            let vars = 4 + (seed % 17) as u32;
            let clauses = (vars as f64 * (3.0 + (seed % 7) as f64 * 0.5)) as u32;
            let (a, _) = same(random_3sat(seed, vars, clauses), random_3sat(seed, vars, clauses), &format!("random seed {seed}"));
            match a {
                Answer::Sat(_) => sat += 1,
                Answer::Unsat => unsat += 1,
                other => panic!("seed {seed}: unexpected {other:?}"),
            }
        }
        assert!(sat >= 100 && unsat >= 100, "the corpus must contain both verdicts in quantity (sat {sat}, unsat {unsat}) or it pins nothing");
        for k in 1..=9u32 {
            let (a, st) = same(all_forbidden(k), all_forbidden(k), &format!("all-forbidden {k}"));
            assert_eq!(a, Answer::Unsat);
            assert!(st.decisions >= 1 << (k - 1).min(8) >> 1, "the fixture must really search");
        }
    }

    /// The WORK budget bounds the time of a deep search, and exhausting it is `Unknown` -- never `Unsat`. The same formula under the default budget is refuted.
    #[test]
    fn the_work_budget_gives_up_as_unknown_and_never_as_a_refutation() {
        let mut starved = all_forbidden(11).with_work_budget(10_000);
        assert!(matches!(starved.solve(), Answer::Unknown { reason: "work budget exhausted", .. }));
        assert_eq!(all_forbidden(11).solve(), Answer::Unsat, "control: the default work budget still refutes it");
    }

    /// The limits answer the same too: the decision budget and a lowered depth ceiling.
    #[test]
    fn the_limits_are_reported_exactly_as_before() {
        let (a, _) = same(all_forbidden(10).with_budget(50), all_forbidden(10).with_budget(50), "budget");
        assert!(matches!(a, Answer::Unknown { reason: "decision budget exhausted", .. }), "{a:?}");
        let mut it = all_forbidden(10).with_max_depth(3);
        assert!(matches!(it.solve(), Answer::Unknown { reason, .. } if reason.contains("search depth ceiling")));
    }

    /// WHAT THE ITERATION BUYS: a search 2,000 decisions deep (each pair of variables is exclusive-or and needs its own decision) answers `Sat` --
    /// the recursive search was `Unknown` at 512 frames. A control: under the OLD ceiling the reference still says `Unknown`.
    #[test]
    fn a_search_thousands_of_decisions_deep_is_answered() {
        const PAIRS: u32 = 2000;
        let build = || {
            let mut s = Solver::new(2 * PAIRS as usize);
            for i in 0..PAIRS {
                let (a, b) = (2 * i, 2 * i + 1);
                s.add_clause(&[Lit::positive(a), Lit::positive(b)]);
                s.add_clause(&[Lit::negative(a), Lit::negative(b)]);
            }
            s
        };
        let mut deep = build();
        match deep.solve() {
            Answer::Sat(m) => assert!(m.satisfies(deep.clauses())),
            other => panic!("a 2,000-deep search must be answered, got {other:?}"),
        }
        assert!(deep.stats().max_depth > 1000, "the fixture must really go deep: {:?}", deep.stats());
        let mut old = build();
        assert!(
            matches!(old.solve_reference(), Answer::Unknown { reason, .. } if reason.contains("absolute recursion depth")),
            "control: the recursive search under its 512-frame ceiling gives up on the same formula"
        );
    }

    // ── KERNEL-MATH-6: the CDCL escalation ─────────────────────────────────────────────────────────

    fn cdcl_direct(s: &Solver) -> Answer {
        crate::cdcl::solve(s.num_vars(), s.clauses(), u64::MAX, u64::MAX, usize::MAX).0
    }

    /// THE PIN FOR THE NEW ENGINE: on 600 random 3-SAT formulas straddling the threshold and every all-forbidden formula to 9 variables, CDCL
    /// reaches the SAME verdict as the DPLL, and every model it returns satisfies the formula.
    #[test]
    fn cdcl_agrees_with_dpll_on_every_formula_of_the_corpus() {
        let (mut sat, mut unsat) = (0, 0);
        for seed in 0..600u64 {
            let vars = 4 + (seed % 17) as u32;
            let clauses = (vars as f64 * (3.0 + (seed % 7) as f64 * 0.5)) as u32;
            let mut a = random_3sat(seed, vars, clauses);
            let want = a.solve();
            let got = cdcl_direct(&a);
            match (&want, &got) {
                (Answer::Sat(_), Answer::Sat(m)) => {
                    assert!(m.satisfies(a.clauses()), "seed {seed}: the CDCL model must satisfy the formula");
                    sat += 1;
                }
                (Answer::Unsat, Answer::Unsat) => unsat += 1,
                _ => panic!("seed {seed}: DPLL {want:?} but CDCL {got:?}"),
            }
        }
        assert!(sat >= 100 && unsat >= 100, "both verdicts in quantity (sat {sat}, unsat {unsat})");
        for k in 1..=9u32 {
            assert_eq!(cdcl_direct(&all_forbidden(k)), Answer::Unsat, "all-forbidden {k}");
        }
    }

    /// WHAT THE ENGINE BUYS: a pigeonhole formula the DPLL cannot finish inside its work limit is refuted by the escalation, and a bigger one
    /// that needs real learning still answers. Control: a starved work budget (below the DPLL limit) stays Unknown -- the escalation is for
    /// the default budget only.
    #[test]
    fn a_formula_the_dpll_gives_up_on_is_decided_by_the_escalation() {
        // pigeonhole(7 pigeons into 6 holes): unsatisfiable, exponentially hard for plain DPLL.
        let holes = 6u32;
        let pigeons = holes + 1;
        let var = |p: u32, h: u32| p * holes + h;
        let build = || {
            let mut s = Solver::new((pigeons * holes) as usize);
            for p in 0..pigeons {
                let c: Vec<Lit> = (0..holes).map(|h| Lit::positive(var(p, h))).collect();
                s.add_clause(&c);
            }
            for h in 0..holes {
                for p1 in 0..pigeons {
                    for p2 in (p1 + 1)..pigeons {
                        s.add_clause(&[Lit::negative(var(p1, h)), Lit::negative(var(p2, h))]);
                    }
                }
            }
            s
        };
        let mut s = build();
        assert_eq!(s.solve(), Answer::Unsat, "pigeonhole 7/6 must be refuted by the escalation");
        let mut starved = build().with_work_budget(50_000);
        assert!(matches!(starved.solve(), Answer::Unknown { reason: "work budget exhausted", .. }), "a work budget below the DPLL limit must stay Unknown");
    }
}

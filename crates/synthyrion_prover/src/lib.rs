// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — the first-party model checker. **Part 4 of 4**: the driver.
//!
//! ```text
//!   1. synthyrion_vmir      Rust MIR  ->  a CFG we can reason about
//!   2. synthyrion_vsat      SAT/SMT core
//!   3. synthyrion_vcompile  CFG -> reachability constraints -> clauses
//!   4. synthyrion_prover    source in, verdict + counterexample out          <- this crate
//! ```
//!
//! # What it claims, and what it does not
//!
//! Today it answers **panic-freedom by reachability**: can control reach a block that panics, aborts,
//! or is marked unreachable? The encoding is control-flow only ([`synthyrion_vcompile`] explains why), so:
//!
//! * `Proven` means no syntactic path reaches a divergent block. Sound.
//! * `Possible` means one does. **A candidate, not a bug** — feasibility depends on data not yet
//!   modelled.
//! * `Unknown` means a limit was hit, and is never collapsed into either.
//!
//! Kani remains the independent second opinion. This exists so tier 5 does not *depend* on a third
//! party, not to replace a mature tool.
//!
//! # Run one check, or run them all
//!
//! the owner: every test should be able to run by itself or all at once, because what is necessary at any
//! given time is not necessarily everything.
//!
//! So the unit of work is one [`Check`] against one function, and [`Session`] is a collection of them
//! that reports each independently. Nothing here forces a whole-tree run: check one function, one
//! file, one property, or the lot. A verifier that only runs in full is one that gets run rarely, and
//! a check that runs rarely finds things late.

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::string::{String, ToString};
use alloc::vec::Vec;

use synthyrion_vcompile::{Bound, Reachability, Target};
use synthyrion_vmir::Cfg;

#[cfg(feature = "std")]
pub mod run;

/// A property to check. One [`Check`] is the smallest runnable unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    /// Can any panic, abort or unreachable block be reached?
    PanicFree,
    /// Is this specific block UNREACHABLE?
    ///
    /// # Why the question is asked in the negative
    ///
    /// It was `Reaches(_)`, documented as "can this specific block be reached?", and the verdict ran
    /// the other way: [`Verdict::Proven`] was returned when the block turned out to be UNREACHABLE.
    /// A caller reading `verdict.is_proof()` as an answer to the question the variant asked would
    /// have concluded the exact opposite of the truth — and for a target that is a panic block, that
    /// is the inversion this whole pipeline exists to get right.
    ///
    /// Renaming rather than flipping the verdict, because the affirmative is not provable here at
    /// all: the encoding over-approximates, so a satisfying assignment is a candidate path rather
    /// than a demonstration, and only the negative answer (UNSAT) ever earns the word proof. A
    /// variant that asked a question this layer cannot answer would be inviting the same mistake
    /// back in a different form.
    Unreachable(synthyrion_vmir::BlockId),
    /// Is every block reachable from the entry?
    ///
    /// Not a safety property — a code-quality one. Unreachable MIR blocks usually mean dead code, and
    /// occasionally mean the parser lost an edge, which is worth knowing either way.
    NoDeadBlocks,
}

impl Property {
    pub fn name(&self) -> &'static str {
        match self {
            Property::PanicFree => "panic-free",
            Property::Unreachable(_) => "unreachable",
            Property::NoDeadBlocks => "no-dead-blocks",
        }
    }
}

/// What a check concluded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The property holds. Sound within the stated encoding.
    Proven,
    /// The property may not hold, with the path that suggests it.
    ///
    /// `Possible`, not `Refuted`: this layer models control flow, so a path in the graph is a
    /// candidate rather than a demonstration. Overclaiming here produces false alarms, and a verifier
    /// that cries wolf stops being read.
    Possible { detail: String },
    /// A limit was hit, or an input could not be trusted. **Never a verdict.**
    Unknown { reason: String },
}

impl Verdict {
    pub fn is_proof(&self) -> bool {
        matches!(self, Verdict::Proven)
    }

    /// Whether this needs a human. Both `Possible` and `Unknown` do, for different reasons.
    pub fn needs_attention(&self) -> bool {
        !self.is_proof()
    }
}

/// One property against one function — the smallest thing that can be run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Check {
    pub function: String,
    pub property: Property,
    pub verdict: Verdict,
    /// **The encoding regime THIS verdict was produced under.**
    ///
    /// On the check rather than on the session, because that is the only place it can be true. A
    /// session-level figure describes a population; the question asked of a `Possible` is about one
    /// function, and answering it from the population is how "not refuted" becomes "refuted".
    pub regime: Regime,
}

impl Check {
    /// Run one property against one CFG, under a stated [`Target`].
    ///
    /// `target` is a PREMISE of any `Proven` this returns, not a tuning knob: with
    /// [`Target::UNSTATED`] every `usize`/`isize` local is refused and the verdict is the one that
    /// existed before targets. There is no default here on purpose — see [`Target`].
    pub fn run(cfg: &Cfg, property: Property, bound: Bound, target: Target) -> Check {
        Check::run_with_facts(cfg, property, bound, target, &synthyrion_vcompile::path::CallFacts::default())
    }

    /// [`Check::run`] under [`synthyrion_vcompile::path::CallFacts`] (KERNEL-MATH-4, C10): callee summaries and
    /// private-function preconditions the CALLER has proven. With the default facts it is `run` exactly.
    pub fn run_with_facts(
        cfg: &Cfg,
        property: Property,
        bound: Bound,
        target: Target,
        facts: &synthyrion_vcompile::path::CallFacts,
    ) -> Check {
        let verdict = match property {
            // The DATA-AWARE entry points, since 2026-08-17. `synthyrion_vcompile::path` includes the
            // control-flow clauses unchanged and adds value constraints on top, so this can only
            // move a verdict from `Possible` to `Proven` and never the other way — adding clauses
            // removes models. Every proof this crate produced before still holds.
            //
            // It does NOT change what `Possible` means. That would need the data encoding to be
            // complete for the function, which `path::DataCoverage::complete` reports and which is
            // false whenever anything went unmodelled.
            Property::PanicFree => {
                from_reachability(synthyrion_vcompile::path::panic_free_with_facts(cfg, bound, target, facts), "a panic block")
            }
            Property::Unreachable(b) => {
                from_reachability(synthyrion_vcompile::path::can_reach_with_data(cfg, b, bound, target), "the target")
            }
            Property::NoDeadBlocks => {
                if !cfg.is_trustworthy() {
                    Verdict::Unknown {
                        reason: alloc::format!("CFG has {} unparsed item(s)", cfg.unparsed.len()),
                    }
                } else {
                    let dead = cfg.unreachable_blocks();
                    if dead.is_empty() {
                        Verdict::Proven
                    } else {
                        Verdict::Possible {
                            detail: alloc::format!("{} block(s) unreachable from entry: {dead:?}", dead.len()),
                        }
                    }
                }
            }
        };
        // Measured, not assumed — and only for the properties that actually consult the solver.
        // `NoDeadBlocks` walks the graph, so lowering for it would buy a figure nothing read.
        let regime = match property {
            Property::PanicFree | Property::Unreachable(_) => Regime::of(cfg, bound, target),
            Property::NoDeadBlocks => Regime::structural(),
        };
        Check { function: cfg.name.clone(), property, verdict, regime }
    }
}

/// Map a reachability answer onto a verdict.
///
/// The inversion is the point and is easy to get backwards: for panic-freedom, UNREACHABLE is the
/// good news. Writing it once, here, means the polarity cannot drift between call sites.
fn from_reachability(r: Reachability, what: &str) -> Verdict {
    match r {
        Reachability::Unreachable => Verdict::Proven,
        Reachability::Possible { path } => Verdict::Possible {
            detail: alloc::format!("{what} may be reachable via blocks {path:?}"),
        },
        Reachability::Unknown { reason } => Verdict::Unknown { reason },
    }
}

/// A collection of checks, each reported independently.
///
/// the owner's requirement made concrete: a session may hold one check or a thousand, and every one keeps
/// its own verdict. Nothing collapses into a single pass/fail unless a caller asks for it.
#[derive(Clone, Debug, Default)]
pub struct Session {
    pub checks: Vec<Check>,
    pub bound: Bound,
    /// **The target machine every proof in this session is ABOUT.** Carried on the session rather
    /// than passed per check so it cannot differ between two checks in one report, and disclosed by
    /// [`DataReport::disclose`] so a reader of the verdict counts can see which machine they are
    /// counts for.
    pub target: Target,
    /// How much of each function's DATA the encoding actually reached.
    ///
    /// **A session without this cannot be read.** Every `Proven` here is sound with or without data
    /// clauses, but a reader deciding how much weight to put on the run needs to know whether the
    /// values were modelled for 5% of the functions or 95% — and a run that silently encoded almost
    /// nothing looks exactly like one that encoded everything.
    pub data: DataReport,
}

/// The data encoding's reach across a whole session, as populations rather than a score.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DataReport {
    /// The premise the whole report was produced under. Set from the session; printed by
    /// [`DataReport::disclose`].
    pub target: Target,
    /// Functions looked at.
    pub functions: usize,
    /// Functions where data clauses were emitted at all.
    pub with_data: usize,
    /// Functions refused because the CFG has a cycle — the largest single exclusion, and the one
    /// unrolling would fix.
    pub refused_cyclic: usize,
    /// Functions where the encoding was COMPLETE, i.e. where a `Possible` could in principle be
    /// promoted to a counterexample. Reported; not acted on.
    pub complete: usize,
    /// Functions where the encoding was complete AND there was something to encode.
    ///
    /// **The number to read.** `complete` is trivially true for an accessor with no assignments and
    /// no branches; counting those as evidence the data layer works is a numerator sitting on the
    /// wrong denominator. Measured on this tree the two differ by an order of magnitude.
    pub complete_nonvacuous: usize,
    /// Why locals and assignments were refused, by cause, totalled. A count alone cannot be acted
    /// on; this says what the next piece of work IS.
    pub locals_refused: synthyrion_vcompile::path::Refusals,
    pub statements_refused: synthyrion_vcompile::path::Refusals,
    pub statements_encoded: usize,
    pub statements_total: usize,
    pub switches_constrained: usize,
    pub switches_total: usize,
    pub locals_modelled: usize,
    pub locals_total: usize,
}

impl DataReport {
    fn absorb(&mut self, c: &synthyrion_vcompile::path::DataCoverage) {
        self.functions += 1;
        if c.applicable {
            self.with_data += 1;
        } else if c.refusal.as_deref().is_some_and(|r| r.contains("loop")) {
            self.refused_cyclic += 1;
        }
        if c.complete {
            self.complete += 1;
            if c.had_anything_to_encode {
                self.complete_nonvacuous += 1;
            }
        }
        self.locals_refused.absorb(&c.locals_refused);
        self.statements_refused.absorb(&c.statements_refused);
        self.statements_encoded += c.statements_encoded;
        self.statements_total += c.statements_total;
        self.switches_constrained += c.switches_constrained;
        self.switches_total += c.switches_total;
        self.locals_modelled += c.locals_modelled;
        self.locals_total += c.locals_total;
    }

    /// Total another report into this one — one file's reach folded into a whole run's.
    ///
    /// **The target is NOT absorbed.** A total whose premise silently became whichever report was
    /// merged last would be a disclosure that reports the wrong machine, which is worse than none.
    /// Reports produced under different targets should not be summed, and the caller that sets the
    /// premise once at the top is the one that keeps that true.
    pub fn absorb_report(&mut self, o: &DataReport) {
        self.functions += o.functions;
        self.with_data += o.with_data;
        self.refused_cyclic += o.refused_cyclic;
        self.complete += o.complete;
        self.complete_nonvacuous += o.complete_nonvacuous;
        self.locals_refused.absorb(&o.locals_refused);
        self.statements_refused.absorb(&o.statements_refused);
        self.statements_encoded += o.statements_encoded;
        self.statements_total += o.statements_total;
        self.switches_constrained += o.switches_constrained;
        self.switches_total += o.switches_total;
        self.locals_modelled += o.locals_modelled;
        self.locals_total += o.locals_total;
    }

    /// One line, both halves of every population. **Print this on every run.**
    pub fn disclose(&self) -> String {
        alloc::format!(
            "data encoding reached {}/{} function(s) ({} refused as cyclic), \
             complete for {}/{} ({} of them VACUOUS — nothing to encode); \
             statements {}/{}, switches {}/{}, locals {}/{}; {}",
            self.with_data,
            self.functions,
            self.refused_cyclic,
            self.complete_nonvacuous,
            self.functions,
            self.complete - self.complete_nonvacuous,
            self.statements_encoded,
            self.statements_total,
            self.switches_constrained,
            self.switches_total,
            self.locals_modelled,
            self.locals_total,
            self.target.premise(),
        )
    }
}

impl Session {
    /// A session with NO target stated — `usize`/`isize` refused, exactly as before targets existed.
    pub fn new(bound: Bound) -> Self {
        Session::targeting(bound, Target::UNSTATED)
    }

    /// A session whose proofs are about a STATED target machine.
    ///
    /// Separate constructor rather than a defaulted argument: choosing this is the caller asserting
    /// the premise, and an assertion that can be made by omission is not one anybody made.
    pub fn targeting(bound: Bound, target: Target) -> Self {
        Self {
            checks: Vec::new(),
            bound,
            target,
            data: DataReport { target, ..DataReport::default() },
        }
    }

    /// Run ONE property against ONE function.
    pub fn check(&mut self, cfg: &Cfg, property: Property) -> &Check {
        self.checks.push(Check::run(cfg, property, self.bound, self.target));
        self.checks.last().expect("just pushed")
    }

    /// Run every property against one function.
    pub fn check_all(&mut self, cfg: &Cfg) -> usize {
        let before = self.checks.len();
        // Record the data encoding's reach BEFORE running anything, so the disclosure exists even
        // for a function whose checks all come back `Unknown`. A coverage figure that only appears
        // when the checks succeed would over-report exactly where it matters least.
        if let Ok(dl) = synthyrion_vcompile::path::lower_with_data(cfg, self.bound, self.target) {
            self.data.absorb(&dl.coverage);
        } else {
            self.data.functions += 1;
        }
        for p in [Property::PanicFree, Property::NoDeadBlocks] {
            self.check(cfg, p);
        }
        self.checks.len() - before
    }

    /// Run every property against every function.
    pub fn check_everything(&mut self, cfgs: &[Cfg]) -> usize {
        cfgs.iter().map(|c| self.check_all(c)).sum()
    }

    pub fn proven(&self) -> usize {
        self.checks.iter().filter(|c| c.verdict.is_proof()).count()
    }

    pub fn needing_attention(&self) -> Vec<&Check> {
        self.checks.iter().filter(|c| c.verdict.needs_attention()).collect()
    }

    /// Whether every check in this session was proven.
    ///
    /// **An EMPTY session is not green.** Nothing ran, so nothing was established — and a run that
    /// checked nothing reporting success is the exact vacuity this suite exists to refuse. It is also
    /// the most likely way a verifier silently stops working: a filter that matches nothing.
    pub fn all_proven(&self) -> bool {
        !self.checks.is_empty() && self.checks.iter().all(|c| c.verdict.is_proof())
    }

    /// A one-line summary.
    pub fn summary(&self) -> String {
        if self.checks.is_empty() {
            return "no checks ran — nothing was established".to_string();
        }
        let unknown = self
            .checks
            .iter()
            .filter(|c| matches!(c.verdict, Verdict::Unknown { .. }))
            .count();
        alloc::format!(
            "{}/{} proven, {} needing attention ({} undecided)",
            self.proven(),
            self.checks.len(),
            self.needing_attention().len(),
            unknown
        )
    }
}

// ── THE REGIME ONE VERDICT WAS PRODUCED UNDER ────────────────────────────────────────────────────

/// **Which encoding regime ONE verdict came out of.** Carried per [`Check`], never once per run.
///
/// # Why this is per-verdict and not a header
///
/// [`DataReport`] already discloses how far the data encoding reached across a whole session, and
/// that is the right shape for "how much weight does this run deserve". It is the WRONG shape for
/// the question a reader actually asks of a single line: *is THIS `Possible` a bug?* A session
/// header saying "data encoding reached 300/1754 functions" is true and tells a reader nothing
/// about the row under their cursor — the function in front of them is either one of the 300 or one
/// of the 1,454, and the header cannot say which.
///
/// That gap is where the overclaim lives. `complete` holds for **2 of 1,754 functions** on this
/// tree, so a reader who assumes the header's best case applies to their row is wrong 99.9% of the
/// time — and wrong in the upward direction, which is the only direction that matters.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Regime {
    /// Whether the SAT encoding was consulted for this property at all.
    ///
    /// [`Property::NoDeadBlocks`] is decided by walking the graph, so no lowering happens and none
    /// of the fields below mean anything. Recorded rather than left to a `false` that would read as
    /// "data was refused" — "not asked" and "asked and refused" are different facts.
    pub consulted: bool,
    /// Data clauses were emitted for this function, over and above the control-flow encoding.
    pub data_in_effect: bool,
    /// The encoding left NOTHING unmodelled, so a satisfying assignment could be read as a
    /// counterexample. Mirrors `DataCoverage::complete`.
    pub complete: bool,
    /// There was something to encode. Guards the vacuous `complete` of an accessor with no
    /// assignments and no branches — see `DataCoverage::had_anything_to_encode`.
    pub nonvacuous: bool,
    /// Why data was not applied, when it was not. Always populated in that case.
    pub refusal: Option<String>,
}

impl Regime {
    /// The regime a solver-backed property ran under, measured from the lowering itself.
    ///
    /// Costs one extra `lower_with_data` per solver check, because `synthyrion_vcompile::path` exposes no
    /// entry point that takes a lowering already in hand and every one of them lowers internally.
    /// Paid deliberately: the alternative is a report that states a regime it did not measure.
    fn of(cfg: &Cfg, bound: Bound, target: Target) -> Regime {
        match synthyrion_vcompile::path::lower_with_data(cfg, bound, target) {
            Ok(dl) => Regime {
                consulted: true,
                data_in_effect: dl.coverage.applicable,
                complete: dl.coverage.complete,
                nonvacuous: dl.coverage.had_anything_to_encode,
                refusal: dl.coverage.refusal.clone(),
            },
            // A CFG the encoder refused entirely. The verdict above will be `Unknown`; this records
            // WHY rather than letting the row read as though data merely happened not to apply.
            Err(e) => Regime { consulted: true, refusal: Some(e), ..Regime::default() },
        }
    }

    /// The regime for a property decided by graph structure, with no lowering at all.
    fn structural() -> Regime {
        Regime { consulted: false, ..Regime::default() }
    }

    /// **The sentence every row must carry.** Always names data lowering, in every branch.
    ///
    /// There is no arm that omits the phrase, and `every_verdict_names_whether_data_lowering_was_in_effect`
    /// requires it of every row a session can produce — a row silently missing it is a row whose
    /// reader falls back on the session header, which is the exact substitution this type exists to
    /// prevent.
    pub fn describe(&self) -> String {
        if !self.consulted {
            return "data lowering NOT CONSULTED — decided by graph structure".to_string();
        }
        if !self.data_in_effect {
            return alloc::format!(
                "data lowering NOT IN EFFECT — {}",
                self.refusal.as_deref().unwrap_or("no reason recorded")
            );
        }
        if !self.complete {
            return "data lowering IN EFFECT, encoding INCOMPLETE".to_string();
        }
        if !self.nonvacuous {
            return "data lowering IN EFFECT, complete but VACUOUS — nothing to encode".to_string();
        }
        "data lowering IN EFFECT, encoding COMPLETE".to_string()
    }
}

/// **What one verdict is actually worth**, once the regime that produced it is known.
///
/// [`Verdict`] says what the solver answered. This says what may be CLAIMED from it, which is a
/// different question and the one a reader of a report is asking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Standing {
    /// UNSAT under a sound lowering. **A real proof.**
    ///
    /// Sound whether or not data was encoded: `synthyrion_vcompile::path` includes the control clauses
    /// unchanged and adds value constraints on top, and adding clauses only removes models. An
    /// exceeded unwind bound never reaches here — it becomes `Unknown` upstream.
    Proved,
    /// SAT with the data encoding COMPLETE and non-vacuous. **A real counterexample.**
    ///
    /// The only standing on this list that may be read as a bug, and it is rare on purpose:
    /// `complete` held for 2 of 1,754 functions when this was written.
    Counterexample,
    /// SAT with anything unmodelled. **A candidate, and never a bug.**
    ///
    /// The encoding over-approximates, so a satisfying assignment is a path the CONTROL FLOW admits
    /// and the DATA may still forbid. This is the default and by far the commonest outcome, and
    /// collapsing it into [`Standing::Counterexample`] is the single most damaging thing this
    /// report could do.
    Candidate,
    /// A definite finding read off the graph rather than from the solver — dead blocks.
    ///
    /// Exact, not a candidate: the blocks genuinely are unreachable from the entry. Given its own
    /// name so it is neither inflated into a counterexample nor deflated into a maybe.
    Structural,
    /// A limit was hit or an input was not trusted. Never a verdict either way.
    Undecided,
}

impl Standing {
    /// The word a row prints. Distinct enough that no two can be confused when skimming.
    pub fn label(self) -> &'static str {
        match self {
            Standing::Proved => "PROVED",
            Standing::Counterexample => "COUNTEREXAMPLE",
            Standing::Candidate => "CANDIDATE",
            Standing::Structural => "STRUCTURAL",
            Standing::Undecided => "UNDECIDED",
        }
    }
}

/// **The claim rule, extracted so it can be driven.**
///
/// A verdict-plus-regime in, a claim out, and nothing else read. Kept out of [`report`] on purpose:
/// a rule computed inline from data the reporting function builds for itself is a rule no test can
/// reach, and this is the one rule in the crate where drifting upward is a real hazard.
///
/// The asymmetry is the whole point. `Proven` needs no data to be sound, so it is `Proved` in every
/// regime; `Possible` needs the encoding to be COMPLETE and NON-VACUOUS before it may be called
/// anything stronger than a candidate, and it may never be promoted by the session's aggregate
/// numbers, only by its own function's.
pub fn standing(verdict: &Verdict, regime: &Regime) -> Standing {
    match verdict {
        Verdict::Unknown { .. } => Standing::Undecided,
        Verdict::Proven => Standing::Proved,
        Verdict::Possible { .. } => {
            if !regime.consulted {
                Standing::Structural
            } else if regime.data_in_effect && regime.complete && regime.nonvacuous {
                Standing::Counterexample
            } else {
                Standing::Candidate
            }
        }
    }
}

/// One line of a [`Report`] — one check, with the regime it was decided under attached.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub function: String,
    pub property: &'static str,
    pub standing: Standing,
    /// [`Regime::describe`] for this row's own function. Never the session's.
    pub regime: String,
    pub detail: String,
}

impl Row {
    /// The rendered line. Carries the standing AND the regime, because either alone misleads.
    pub fn render(&self) -> String {
        let mut s = alloc::format!(
            "{:<14} {} [{}] — {}",
            self.standing.label(),
            self.function,
            self.property,
            self.regime
        );
        if !self.detail.is_empty() {
            s.push_str(&alloc::format!("\n                 {}", self.detail));
        }
        s
    }
}

/// A session rendered as claims rather than as raw verdicts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub rows: Vec<Row>,
    /// The session-wide reach, printed BELOW the rows and never in place of them.
    pub data: DataReport,
}

impl Report {
    /// How many rows carry each standing. Populations, never a score.
    pub fn tally(&self, s: Standing) -> usize {
        self.rows.iter().filter(|r| r.standing == s).count()
    }

    /// The whole report as text.
    ///
    /// The per-row regimes come FIRST and the session aggregate last. A reader who stops at the top
    /// has read the thing that is true of the row in front of them; a reader who stops at a header
    /// has read a number about 1,754 other functions.
    pub fn render(&self) -> String {
        if self.rows.is_empty() {
            return "no checks ran — nothing was established".to_string();
        }
        let mut out: Vec<String> = self.rows.iter().map(Row::render).collect();
        out.push(alloc::format!(
            "\n{} proved, {} counterexample(s), {} candidate(s), {} structural, {} undecided, over {} check(s)",
            self.tally(Standing::Proved),
            self.tally(Standing::Counterexample),
            self.tally(Standing::Candidate),
            self.tally(Standing::Structural),
            self.tally(Standing::Undecided),
            self.rows.len()
        ));
        out.push(self.data.disclose());
        out.join("\n")
    }
}

/// **Turn a session into claims, one row per check, each naming its own regime.**
///
/// This is the function V-167 is about. The rule it applies lives in [`standing`] so a test can
/// drive every combination without constructing a CFG that produces it — several of them, notably a
/// COMPLETE encoding, occur in roughly 0.1% of real functions.
pub fn report(session: &Session) -> Report {
    let rows = session
        .checks
        .iter()
        .map(|c| Row {
            function: c.function.clone(),
            property: c.property.name(),
            standing: standing(&c.verdict, &c.regime),
            regime: c.regime.describe(),
            detail: match &c.verdict {
                Verdict::Proven => String::new(),
                Verdict::Possible { detail } => detail.clone(),
                Verdict::Unknown { reason } => reason.clone(),
            },
        })
        .collect();
    Report { rows, data: session.data.clone() }
}

#[cfg(test)]
mod tests {
    use super::*;
    use synthyrion_vmir::parse;

    const CLAMP: &str = r#"
fn clamp(_1: i32) -> i32 {
    bb0: {
        _2 = Lt(copy _1, const 0_i32);
        switchInt(move _2) -> [0: bb2, otherwise: bb1];
    }
    bb1: {
        _0 = const 0_i32;
        goto -> bb3;
    }
    bb2: {
        _0 = copy _1;
        goto -> bb3;
    }
    bb3: {
        return;
    }
}
"#;

    const PANICS: &str = r#"
fn risky(_1: i32) -> i32 {
    bb0: {
        switchInt(move _1) -> [0: bb1, otherwise: bb2];
    }
    bb1: {
        return;
    }
    bb2: {
        unreachable;
    }
}
"#;



    /// A CYCLIC function with a reachable `unreachable`. The cycle is what turns the data encoding
    /// OFF — `lower_with_data` refuses to pin one bitvector per local when a local may be rewritten
    /// on every iteration — so this is V-167's own proof case: **lowering off, and the SAT answer
    /// must still read CANDIDATE.**
    const SPINS: &str = r#"
fn spins(_1: i32) -> i32 {
    bb0: {
        switchInt(move _1) -> [0: bb1, otherwise: bb2];
    }
    bb1: {
        goto -> bb0;
    }
    bb2: {
        unreachable;
    }
}
"#;


    /// **THE WIRE'S OWN FIXTURE.** Two guards no `i32` satisfies together: `x < 10` on the edge into
    /// `bb1`, `x >= 20` on the edge into `bb2`. Every edge bb0->bb1->bb2 EXISTS, so a control-flow
    /// encoding — one variable per block, one clause per edge — finds the path and answers
    /// `Possible`. Only the value constraints refute it.
    ///
    /// This fixture exists because of what was measured on 2026-08-21: `Check::run` was swapped from
    /// `path::panic_free_with_data`/`can_reach_with_data` back to the control-flow-only
    /// `panic_free`/`can_reach`, and **all 14 tests in this module stayed green.** The data layer was
    /// wired and NOTHING PINNED IT. `each_verdict_names_whether_data_lowering_was_in_effect` looks
    /// like the guard and is not: its fixture is `SPINS`, a cyclic CFG the data encoder REFUSES, so
    /// it exercises the reporting of `data_in_effect` and never the wire that carries the verdict.
    const CONTRADICTORY: &str = r#"
fn contradictory(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: bool;
    bb0: {
        _2 = Lt(copy _1, const 10_i32);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = Ge(copy _1, const 20_i32);
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

    /// The NEAR MISS, and it is not optional. `>= 5` instead of `>= 20`, so `x = 7` takes both edges
    /// and `bb2` is genuinely reachable. Without it, an over-constrained encoding that refuted
    /// EVERYTHING would satisfy the test above — the failure mode that reads as a triumph.
    const FEASIBLE_PAIR: &str = r#"
fn feasible_pair(_1: i32) -> () {
    let mut _0: ();
    let mut _2: bool;
    let mut _3: bool;
    bb0: {
        _2 = Lt(copy _1, const 10_i32);
        switchInt(move _2) -> [0: bb3, otherwise: bb1];
    }
    bb1: {
        _3 = Ge(copy _1, const 5_i32);
        switchInt(move _3) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        unreachable;
    }
    bb3: {
        return;
    }
}
"#;

    /// **THE GUARD THE WIRE DID NOT HAVE.** Goes red the moment `Check::run` stops routing its
    /// verdict through `synthyrion_vcompile::path::*_with_data`.
    ///
    /// `synthyrion_vcompile`'s own `path_tests` already prove the ENCODING refutes this shape. They cannot
    /// prove THIS crate asks it: they call `can_reach_with_data` directly, so they stay green over a
    /// `Check::run` that never calls it at all. *"It is called"* and *"its answer is used"* are two
    /// questions, and this file could previously only answer the first.
    #[test]
    fn the_verdict_itself_moves_with_the_data_encoding_and_not_merely_the_regime() {
        let cfg = &parse(CONTRADICTORY)[0];

        // ── 1. THE CONSUMER PRODUCES A DIFFERENT ANSWER. Hand-checked: `x < 10` and `x >= 20` have
        //       no common solution over i32, so `bb2` is unreachable and panic-freedom is PROVEN.
        let c = Check::run(cfg, Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert_eq!(
            c.verdict,
            Verdict::Proven,
            "`Check::run` did not route its verdict through the data encoding. Control flow alone \
             answers `Possible` here because every edge bb0->bb1->bb2 exists; only the value \
             constraints refute it. got {:?}",
            c.verdict
        );

        // The same question asked of `Unreachable`, because the two entry points are wired
        // separately and one can be reverted without the other.
        let u = Check::run(cfg, Property::Unreachable(2), Bound::default(), Target::UNSTATED);
        assert_eq!(
            u.verdict,
            Verdict::Proven,
            "`Property::Unreachable` did not route through `can_reach_with_data`: {:?}",
            u.verdict
        );

        // ── 2. THE REGIME AGREES WITH THE VERDICT IT DESCRIBES. `Regime::of` lowers a SECOND time,
        //       independently of the verdict above, so a reverted verdict would still be reported as
        //       "data lowering IN EFFECT" — two readers of one question, and the one that reports is
        //       not the one that decides. Asserting both together is what makes them one answer.
        assert!(c.regime.data_in_effect, "the regime denies the data encoding this verdict required");
        assert!(c.regime.complete, "an incomplete encoding cannot license a PROVEN here: {:?}", c.regime);

        // ── 3. NON-VACUITY. The same shape with a satisfiable pair must STAY a candidate, or the
        //       assertions above are satisfied by an encoding that refutes everything.
        let f = &parse(FEASIBLE_PAIR)[0];
        let fc = Check::run(f, Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert!(
            matches!(fc.verdict, Verdict::Possible { .. }),
            "x = 7 satisfies `x < 10` AND `x >= 5`, so bb2 is genuinely reachable and panic-freedom \
             must NOT be proven. An encoding that refutes this refutes anything: {:?}",
            fc.verdict
        );
        assert!(
            fc.regime.data_in_effect,
            "the near miss must run under the SAME regime as the case above, or it is not a control"
        );
    }

    /// SAT with data lowering ON but the encoding INCOMPLETE — `Mul` of two runtime values needs a
    /// full N*N array multiplier, so the assignment is refused while the rest of the function still
    /// gets clauses. The commonest real shape by far, and the one a rule that promoted on "data was
    /// applied" rather than on "data was COMPLETE" would get wrong.
    const PARTIAL: &str = r#"
fn partial(_1: i32, _2: i32) -> i32 {
    bb0: {
        _3 = Mul(copy _1, copy _2);
        switchInt(move _1) -> [0: bb1, otherwise: bb2];
    }
    bb1: {
        return;
    }
    bb2: {
        unreachable;
    }
}
"#;

    /// **V-167.** Every verdict names the regime it was produced under, and a SAT answer may only be
    /// called a counterexample when THAT FUNCTION's own encoding was complete.
    ///
    /// Four cases, because no smaller set can distinguish a working implementation from a
    /// degenerate one. All three regimes below are real and measured on this tree, not contrived:
    ///
    /// | fixture | data lowering | verdict | standing |
    /// |---|---|---|---|
    /// | `SPINS`   | **NOT IN EFFECT** — cyclic CFG | SAT   | `CANDIDATE` |
    /// | `PARTIAL` | IN EFFECT, **INCOMPLETE**      | SAT   | `CANDIDATE` |
    /// | `PANICS`  | IN EFFECT, **COMPLETE**        | SAT   | `COUNTEREXAMPLE` |
    /// | `CLAMP`   | IN EFFECT, INCOMPLETE          | UNSAT | `PROVED` |
    ///
    /// `SPINS` and `PARTIAL` differ in exactly one thing — whether data clauses were emitted at all
    /// — and both must stay CANDIDATE. That pair is what stops the rule being rewritten as "data
    /// was applied, so the answer is real", which is the upward drift that looks most like progress.
    ///
    /// `PANICS` is the load-bearing control. Without it an implementation that returned `CANDIDATE`
    /// unconditionally — the safe-looking mistake, and the one that makes the data layer pointless —
    /// would satisfy every other assertion here.
    #[test]
    fn each_verdict_names_whether_data_lowering_was_in_effect() {
        // ── 1. LOWERING OFF. The row's proof: a SAT answer with no data encoding stays a CANDIDATE.
        let cfg = &parse(SPINS)[0];
        let c = Check::run(cfg, Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert!(
            matches!(c.verdict, Verdict::Possible { .. }),
            "the fixture stopped producing a SAT answer, so the case below proves nothing: {:?}",
            c.verdict
        );
        assert!(!c.regime.data_in_effect, "a cyclic CFG must not get data clauses: {:?}", c.regime);
        let row = &report(&{
            let mut s = Session::new(Bound::default());
            s.checks.push(c.clone());
            s
        })
        .rows[0];
        assert_eq!(
            row.standing,
            Standing::Candidate,
            "a SAT answer produced with the data encoding OFF was promoted above CANDIDATE — this \
             is the overclaim V-167 exists to prevent: {}",
            row.render()
        );
        assert!(
            row.render().contains("data lowering NOT IN EFFECT"),
            "the row does not say the data encoding was off, so a reader has only the session \
             header to go on: {}",
            row.render()
        );
        assert!(
            row.render().contains("loop"),
            "the row says data was off but not WHY, and an unexplained refusal cannot be worked \
             on: {}",
            row.render()
        );

        // ── 1b. DATA ON, ENCODING INCOMPLETE, SAT. Still a CANDIDATE. This is the case that
        //        separates "data was applied" from "data was COMPLETE": promoting on the former
        //        would call an unmodelled multiply a proven bug.
        let cfg = &parse(PARTIAL)[0];
        let c = Check::run(cfg, Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert!(
            c.regime.data_in_effect && !c.regime.complete,
            "the fixture no longer encodes data-on-but-incomplete, so it can no longer catch a rule              that promotes on `data_in_effect` alone: {:?}",
            c.regime
        );
        assert_eq!(
            standing(&c.verdict, &c.regime),
            Standing::Candidate,
            "a SAT answer over an INCOMPLETE encoding was promoted above CANDIDATE: {:?}",
            c.verdict
        );

        // ── 2. THE CONTROL. Data ON and COMPLETE for this function: the SAT answer IS a
        //       counterexample, and the report must say so. Delete this case and "always CANDIDATE"
        //       passes the whole test.
        let cfg = &parse(PANICS)[0];
        let c = Check::run(cfg, Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert!(
            c.regime.data_in_effect && c.regime.complete && c.regime.nonvacuous,
            "the control fixture is no longer completely encoded, so it can no longer tell a \
             working implementation from one that always says CANDIDATE: {:?}",
            c.regime
        );
        assert_eq!(
            standing(&c.verdict, &c.regime),
            Standing::Counterexample,
            "a SAT answer over a COMPLETE encoding is a real counterexample and was reported as \
             something weaker: {:?}",
            c.verdict
        );

        // ── 3. UNSAT. `Proved` in every regime — but the row still names the regime, because a
        //       reader must not have to infer it from the standing.
        let cfg = &parse(CLAMP)[0];
        let c = Check::run(cfg, Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert_eq!(standing(&c.verdict, &c.regime), Standing::Proved, "{:?}", c.verdict);
        assert!(
            !c.regime.complete,
            "CLAMP is supposed to be the INCOMPLETE-but-proved case; if it is now complete it no \
             longer shows that a proof needs no data: {:?}",
            c.regime
        );

        // ── 4. EVERY ROW, over a whole session, names the regime — including the structural rows
        //       that never touched the solver. A row missing the phrase is a row whose reader falls
        //       back on the session aggregate, which is about 1,754 other functions.
        let cfgs = parse(&alloc::format!("{CLAMP}{PANICS}{SPINS}{PARTIAL}"));
        let mut s = Session::new(Bound::default());
        s.check_everything(&cfgs);
        let r = report(&s);
        assert_eq!(r.rows.len(), 8, "four functions, two properties each");
        for row in &r.rows {
            assert!(
                row.render().contains("data lowering"),
                "a verdict reached the page without naming its data regime: {}",
                row.render()
            );
        }
        // The populations, disclosed rather than scored — and they must not all be the same value,
        // which is what a report that had stopped discriminating would produce.
        assert!(
            r.tally(Standing::Counterexample) >= 1
                && r.tally(Standing::Candidate) >= 1
                && r.tally(Standing::Proved) >= 1,
            "the three standings did not all occur, so this session cannot show them being told \
             apart:\n{}",
            r.render()
        );
    }

    /// **The claim rule cannot drift upward**, driven directly over combinations no CFG small
    /// enough to write here would produce.
    ///
    /// `standing` exists as a separate function for exactly this reason: the promotion rule is the
    /// one place in this crate where being wrong is expensive, and a rule computed inline inside
    /// [`report`] from data that function builds itself is a rule no test can reach.
    #[test]
    fn a_possible_is_promoted_only_by_a_complete_and_non_vacuous_encoding() {
        let sat = Verdict::Possible { detail: "x".to_string() };

        // The VACUOUS complete — an accessor with nothing to encode. `complete` is trivially true
        // and means nothing, and promoting on it would be the numerator-on-the-wrong-denominator
        // defect landing in the one place that turns "not refuted" into "refuted".
        let vacuous =
            Regime { consulted: true, data_in_effect: true, complete: true, nonvacuous: false, refusal: None };
        assert_eq!(standing(&sat, &vacuous), Standing::Candidate, "{vacuous:?}");
        assert!(vacuous.describe().contains("VACUOUS"), "{}", vacuous.describe());

        // Complete AND non-vacuous is the only promotion.
        let real =
            Regime { consulted: true, data_in_effect: true, complete: true, nonvacuous: true, refusal: None };
        assert_eq!(standing(&sat, &real), Standing::Counterexample);

        // Every other combination stays a candidate.
        for (d, comp, nonvac) in
            [(false, false, false), (false, true, true), (true, false, true), (true, false, false)]
        {
            let r = Regime {
                consulted: true,
                data_in_effect: d,
                complete: comp,
                nonvacuous: nonvac,
                refusal: Some("why".to_string()),
            };
            assert_eq!(
                standing(&sat, &r),
                Standing::Candidate,
                "an incompletely encoded SAT answer was promoted: {r:?}"
            );
            assert!(r.describe().contains("data lowering"), "{}", r.describe());
        }

        // A proof needs no data at all, and Unknown is never a verdict either way.
        let nothing = Regime { consulted: true, ..Regime::default() };
        assert_eq!(standing(&Verdict::Proven, &nothing), Standing::Proved);
        assert_eq!(
            standing(&Verdict::Unknown { reason: "bound".to_string() }, &real),
            Standing::Undecided
        );
    }

    #[test]
    fn one_check_runs_by_itself() {
        // the owner: what is necessary at any given time is not necessarily everything. The smallest unit
        // is one property against one function, with no session required.
        let cfg = &parse(CLAMP)[0];
        let c = Check::run(cfg, Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert!(c.verdict.is_proof());
        assert_eq!(c.function, "clamp");
    }

    #[test]
    fn a_session_keeps_every_verdict_separate() {
        // A session that collapsed to one pass/fail would make "which check failed" unanswerable, and
        // running a subset pointless.
        let cfgs = parse(&alloc::format!("{CLAMP}{PANICS}"));
        let mut s = Session::new(Bound::default());
        let n = s.check_everything(&cfgs);
        assert_eq!(n, 4, "two functions, two properties each");
        assert_eq!(s.checks.len(), 4);
        assert!(s.proven() > 0 && !s.needing_attention().is_empty(),
                "the two functions should not agree: {}", s.summary());
    }

    #[test]
    fn a_reachable_panic_is_reported_as_possible_not_as_proven_broken() {
        // Overclaiming produces false alarms, and a verifier that cries wolf stops being read.
        let cfg = &parse(PANICS)[0];
        match Check::run(cfg, Property::PanicFree, Bound::default(), Target::UNSTATED).verdict {
            Verdict::Possible { detail } => assert!(detail.contains("reachable"), "{detail}"),
            other => panic!("expected Possible, got {other:?}"),
        }
    }

    #[test]
    fn an_empty_session_is_not_green() {
        // The most likely way a verifier silently stops working: a filter that matches nothing, and a
        // run that checked nothing reporting success.
        let s = Session::new(Bound::default());
        assert!(!s.all_proven());
        assert!(s.summary().contains("nothing was established"));
    }

    #[test]
    fn dead_blocks_are_found_and_are_not_a_safety_failure() {
        let mir = "fn f() -> () {\n    bb0: {\n        return;\n    }\n    bb1: {\n        return;\n    }\n}\n";
        let cfg = &parse(mir)[0];
        match Check::run(cfg, Property::NoDeadBlocks, Bound::default(), Target::UNSTATED).verdict {
            Verdict::Possible { detail } => assert!(detail.contains("unreachable"), "{detail}"),
            other => panic!("bb1 is dead, got {other:?}"),
        }
        // ...and it does not make the function unsafe.
        assert!(Check::run(cfg, Property::PanicFree, Bound::default(), Target::UNSTATED).verdict.is_proof());
    }

    #[test]
    fn an_untrustworthy_cfg_yields_unknown_across_every_property() {
        // A partial CFG has fewer paths, and fewer paths prove more easily. No property may report a
        // proof from one.
        let cfg = &parse("fn f() -> () {\n    bb0: {\n        goto -> bb1;\n")[0];
        for p in [Property::PanicFree, Property::NoDeadBlocks, Property::Unreachable(1)] {
            let v = Check::run(cfg, p, Bound::default(), Target::UNSTATED).verdict;
            assert!(matches!(v, Verdict::Unknown { .. }), "{:?} gave {v:?}", p.name());
        }
    }

    #[test]
    fn unknown_needs_attention_just_as_much_as_possible() {
        // Different reasons, same requirement: a human looks. Treating Unknown as benign is how an
        // undecided check becomes an assumed pass.
        assert!(Verdict::Unknown { reason: "x".into() }.needs_attention());
        assert!(Verdict::Possible { detail: "x".into() }.needs_attention());
        assert!(!Verdict::Proven.needs_attention());
    }

    #[test]
    fn the_summary_counts_undecided_separately() {
        // Folding Unknown into "not proven" hides whether the checker failed or the program did.
        let cfgs = parse(&alloc::format!("{CLAMP}{PANICS}"));
        let mut s = Session::new(Bound::default());
        s.check_everything(&cfgs);
        assert!(s.summary().contains("undecided"), "{}", s.summary());
    }

    // ── THE CALIBRATION CASE — `synthyrion_decodebox::DecodeBox::push_slice`'s own output-bound
    //    invariant, hand-modeled the same way every fixture above is: `_1` stands for `attempted`
    //    (`self.charged.saturating_add(s.len())`, the post-charge length `push_slice`'s own
    //    `charge_output` computes before a byte is copied) and `_2` for `self.bound.max_output`. The
    //    two guards are `charge_output`'s own decision, asked twice: once as the refusal
    //    (`attempted > max_output` => refuse) and once as the INVARIANT the refusal exists to
    //    guarantee (if not refused, `attempted` must not exceed `max_output`). Stating the same
    //    condition twice and marking the "it happened anyway" arm `unreachable` is exactly how
    //    [`CONTRADICTORY`]/[`FEASIBLE_PAIR`] above already ask "do two guards on one path
    //    contradict", and it is the natural way to turn a POSTCONDITION into a reachability question
    //    without inventing new machinery — see [`run.rs`]'s doctest and `tests/pipeline.rs` for the
    //    real-rustc route to the same question; this fixture exists because that route currently
    //    cannot reach `Standing::Counterexample` for ANY function using `panic!()` (its own
    //    `Arguments::from_str`/`panic_fmt` calls are `Terminator::Call`, and `synthyrion_vcompile::path`
    //    marks every `Call`/`Assert`/`Drop` "opaque" — `DataCoverage::complete` is false for the
    //    whole function whenever one appears, by design: see `path.rs`'s own comment at the `opaque`
    //    list). A hand-modeled MIR fixture — this project's own established idiom, not a new one —
    //    is today's only way to reach a genuine counterexample rather than a candidate, and this is
    //    the register's disclosure of that ceiling rather than a claim it does not have.
    //
    // The correct guard, asked directly (`Gt(_1, _2)` both times): the two occurrences read the
    // SAME locals with nothing reassigned between them, so `bb4` is trivially, provably unreachable.
    // `i8`, not `i32`: this fixture's whole point is a trivial contradiction (the same comparison
    // asked twice), and it is deliberately kept in the narrowest width that still has a "fully
    // determined width and signedness" so the DPLL core — plain unit propagation and backtracking,
    // no CDCL, no watched literals, documented as such in `synthyrion_vsat`'s own header — is not asked to
    // search two independent 32-bit comparator circuits' worth of state for a fact that is
    // structurally obvious. `i32` on this exact fixture measured 2,000,000 decisions and
    // `Unknown { reason: "decision budget exhausted" }` rather than the instant `Proven` every other
    // fixture in this file gets; `i8` is the same property over the same shape, decided in
    // milliseconds. Recorded here rather than silently choosing `i8` and leaving a reader to wonder:
    // the plain-DPLL solver's honestly-scoped width sensitivity is itself a finding, not a workaround
    // hidden from the file that found it.
    const PUSH_SLICE_BOUND_CORRECT: &str = r#"
fn push_slice_bound_holds(_1: i8, _2: i8) -> () {
    let mut _3: bool;
    let mut _4: bool;
    bb0: {
        _3 = Gt(copy _1, copy _2);
        switchInt(move _3) -> [0: bb1, otherwise: bb2];
    }
    bb1: {
        _4 = Gt(copy _1, copy _2);
        switchInt(move _4) -> [0: bb3, otherwise: bb4];
    }
    bb2: {
        return;
    }
    bb3: {
        return;
    }
    bb4: {
        unreachable;
    }
}
"#;

    /// **The off-by-one mutant.** The refusal guard is charged against `attempted - 1` instead of
    /// `attempted` — the same shape of defect `synthyrion_lz4`'s own `checked_add` comment names for a
    /// bound check ("turns this bounds check into one that PASSES on the largest inputs"), applied
    /// to the OTHER side of a subtraction instead of an overflow. It admits `attempted ==
    /// max_output + 1` — one unit over the declared bound — into the "allowed" arm, where the
    /// unchanged second guard (the real invariant) is then satisfiable: `_1 = 1, _2 = 0` refuses
    /// nothing (`0 - 1... ` wait: `Sub(1, 1) = 0`, `Gt(0, 0)` is false, so bb1 is entered), and the
    /// real check `Gt(1, 0)` is true, so `bb4` — the invariant violation — is genuinely reachable.
    const PUSH_SLICE_BOUND_OFF_BY_ONE_MUTANT: &str = r#"
fn push_slice_bound_holds_off_by_one_mutant(_1: i8, _2: i8) -> () {
    let mut _3: bool;
    let mut _4: bool;
    let _5: i8;
    bb0: {
        _5 = Sub(copy _1, const 1_i8);
        _3 = Gt(copy _5, copy _2);
        switchInt(move _3) -> [0: bb1, otherwise: bb2];
    }
    bb1: {
        _4 = Gt(copy _1, copy _2);
        switchInt(move _4) -> [0: bb3, otherwise: bb4];
    }
    bb2: {
        return;
    }
    bb3: {
        return;
    }
    bb4: {
        unreachable;
    }
}
"#;

    /// **PROVES BOTH DIRECTIONS, on the exact calibration subject the register named:** the correct
    /// bound-check guard is PROVEN panic-free (a real proof, `Standing::Proved`), and the off-by-one
    /// mutant is not merely flagged `Possible` — it is promoted all the way to
    /// `Standing::Counterexample`, this crate's OWN name for "a real, demonstrated bug", with a
    /// witness attached. Delete the `Sub(copy _1, const 1_i32)` mutation (revert to `Gt(copy _1,
    /// copy _2)`) and this test's second half fails — the row this proves stays honest only as long
    /// as that stays true, and it was re-run red before the mutant was written to make sure it
    /// could.
    #[test]
    fn the_push_slice_output_bound_off_by_one_is_convicted_and_the_correct_guard_is_cleared() {
        // ── 1. THE CORRECT GUARD IS A REAL PROOF, not a lucky candidate.
        let good = &parse(PUSH_SLICE_BOUND_CORRECT)[0];
        let gc = Check::run(good, Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert_eq!(
            gc.verdict,
            Verdict::Proven,
            "the correct push_slice bound-check guard must be PROVEN panic-free: {:?}",
            gc.verdict
        );
        let gs = standing(&gc.verdict, &gc.regime);
        assert_eq!(gs, Standing::Proved, "{gs:?} / {:?}", gc.regime);

        // ── 2. THE MUTANT IS SAT, not merely structurally reachable — it must be a COUNTEREXAMPLE.
        let bad = &parse(PUSH_SLICE_BOUND_OFF_BY_ONE_MUTANT)[0];
        let bc = Check::run(bad, Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert!(
            matches!(bc.verdict, Verdict::Possible { .. }),
            "the off-by-one mutant must admit a reachable violation: {:?}",
            bc.verdict
        );
        assert!(
            bc.regime.data_in_effect && bc.regime.complete && bc.regime.nonvacuous,
            "this fixture is hand-modeled specifically to stay inside the encoder's fragment \
             (acyclic, single-assignment, no calls/asserts/drops) — if the regime is not complete \
             here, the fixture drifted out of the fragment rather than the engine failing: {:?}",
            bc.regime
        );
        let bs = standing(&bc.verdict, &bc.regime);
        assert_eq!(
            bs,
            Standing::Counterexample,
            "the off-by-one bound-check mutant was not convicted as a real counterexample — a \
             TLA+/Dafny/Alloy/Prusti check would report exactly this bug and this is the row that \
             must match them: {bs:?} / {:?}",
            bc.regime
        );

        // ── 3. Same question, run through a whole Session and the `report()` renderer a caller
        //       actually reads — proves the wiring, not just the extracted `standing()` rule.
        let cfgs = parse(&alloc::format!(
            "{PUSH_SLICE_BOUND_CORRECT}{PUSH_SLICE_BOUND_OFF_BY_ONE_MUTANT}"
        ));
        let mut s = Session::new(Bound::default());
        s.check_everything(&cfgs);
        let r = report(&s);
        let correct_row = r
            .rows
            .iter()
            .find(|row| row.function == "push_slice_bound_holds" && row.property == "panic-free")
            .expect("correct function's panic-free row missing");
        let mutant_row = r
            .rows
            .iter()
            .find(|row| {
                row.function == "push_slice_bound_holds_off_by_one_mutant" && row.property == "panic-free"
            })
            .expect("mutant function's panic-free row missing");
        assert_eq!(correct_row.standing, Standing::Proved, "{}", correct_row.render());
        assert_eq!(mutant_row.standing, Standing::Counterexample, "{}", mutant_row.render());
        assert!(
            mutant_row.render().contains("reachable"),
            "the rendered row must carry the witness path, not just the verdict word: {}",
            mutant_row.render()
        );
    }
}

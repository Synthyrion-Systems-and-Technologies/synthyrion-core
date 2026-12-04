// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A first-party, platform-neutral representation of a proof obligation and its result.
//!
//! # Why this exists
//!
//! Kani (tier 5) is Linux-only and third-party. It cannot compile on Windows and it cannot run
//! inside SYNTHYRION OS. Neither fact means what it proved is stuck on Linux: **what a proof engine
//! KNOWS about a property — the property itself, the precondition it was checked under, the bound
//! it was checked to, and the verdict — is not the engine.** It is data, the same way a device ID
//! or a register map is data (see `rewrite-to-rust-means-facts-not-expression`): re-deriving it in
//! another shape is not a derivative of Kani's source, it never touches Kani's source. This module
//! is that shape, so a run on this crate's own `for_all*` enumerator (tier 4, portable everywhere
//! `rustc` targets) and a run under Kani (tier 5, Linux-only) produce the SAME record type and can
//! sit side by side.
//!
//! # Reuse before rebuild
//!
//! [`Verdict`](crate::Verdict) already carries exactly this shape for tier 4 — `Proven{cases}` /
//! `Refuted{counterexample,checked}` — and
//! [`ObligationResult::from_verdict`](crate::obligation::ObligationResult::from_verdict) lifts one into this
//! module's engine-neutral form with no loss. What tier 4's `Verdict<T>` cannot express is a THIRD
//! outcome that only a bounded-unwind engine like Kani can produce: **the bound was too small to
//! finish, which is not a verdict about the property at all.**
//!
//! # The distinction this module exists to make load-bearing
//!
//! Investigating four non-terminating `synthyrion_provision` Kani harnesses (2026-08-23, lane GK) found
//! that a red CBMC run without a named assertion is not a result: `cargo kani` can fail because (a)
//! it found a genuine counterexample, (b) an explicit `--unwind`/`#[kani::unwind(N)]` bound was
//! smaller than a loop the harness actually reaches, or (c) the harness's `kani::assume` set was
//! unsatisfiable and it never checked anything. [`Outcome`](crate::obligation::Outcome) gives (a) and (b) separate constructors
//! so they cannot be collapsed into each other by a careless `if !success` — the caller has to name
//! which one it got. (c) is a property of the run, not the record: see `crate::Verdict::is_vacuous`
//! for the tier-4 analogue, and confirm satisfiability with a planted-violation test before trusting
//! any `Proven`.
//!
//! `no_std`, `#![forbid(unsafe_code)]`, no third-party dependency — inherits both from this crate.

use alloc::format;
use alloc::string::{String, ToString};

/// How a domain was bounded when an obligation was discharged.
///
/// The SAME obligation can be checked by more than one engine — tier 4 enumerates the WHOLE domain;
/// Kani (tier 5) symbolically explores it up to a stated CBMC unwind bound; a future symbolic-only
/// engine may report no finite bound at all. Recording *which kind* of bound was used is what lets a
/// result be compared honestly across engines: an enumerated `Proven{cases: 150}` and a Kani harness
/// whose unwind bound was too small to finish are not the same claim, even though both can print
/// something that looks like success at a glance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    /// Every element of a finite domain was enumerated — tier 4's `for_all*` family. The number is
    /// the domain size, independent of how many the predicate actually examined (see
    /// `Verdict::is_proven_nonvacuous` for why that second number matters too).
    Enumerated(u64),
    /// Symbolic execution was truncated to this many loop iterations — a CBMC `--unwind` value or
    /// the harness's own `#[kani::unwind(N)]`. A bound smaller than the deepest loop the property
    /// reaches does not refute anything; it means the engine could not finish, which is
    /// [`Outcome::BoundInsufficient`], never [`Outcome::Refuted`].
    Unwind(u32),
    /// No finite bound — a genuinely unbounded symbolic proof (interval/affine/branch-and-bound
    /// reasoning, this crate's own [`crate::symbolic`] module).
    Unbounded,
}

/// Which engine discharged (or attempted to discharge) the obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Engine {
    /// This crate's own exhaustive enumerator (`for_all`, `for_all_in`, `for_all_pairs`, and their
    /// `_deciding`/`_where` siblings). First-party, `no_std`, runs anywhere `rustc` targets.
    Tier4Enumeration,
    /// Kani (CBMC) — third-party, symbolic, Linux-only.
    Tier5Kani,
    /// This crate's own symbolic engine (`synthyrion_verify::symbolic`) — first-party, `no_std`, runs
    /// anywhere `rustc` targets.
    Tier5Symbolic,
}

/// One proof obligation, stated once, independent of which engine — or platform — discharges it.
///
/// `property` and `precondition` are free text on purpose: the goal is to describe a Kani harness's
/// `kani::assume` guard and a tier-4 `for_all_where` precondition in the *same* field without
/// inventing a parser for either. They are facts about what was checked (see the module's governing
/// rule on facts vs. expression) — not a re-implementation of anything Kani does internally.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obligation {
    pub property: String,
    pub precondition: String,
    pub bound: Bound,
    pub engine: Engine,
}

/// What discharging an obligation established. Three outcomes, not two.
///
/// The third is the one this module exists to name: an insufficient bound is not a refutation, and
/// it is not a proof either. Giving it its own constructor makes it structurally impossible for a
/// caller to fold "Kani could not finish" into "Kani proved a violation" or "Kani proved it holds" —
/// the exact confusion the governing brief warned this estate has made before.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Held over the whole stated bound — a genuine proof if [`Bound::Enumerated`]/[`Bound::Unbounded`],
    /// or a proof up to the stated unwind depth if [`Bound::Unwind`] (weaker, and the record says so
    /// via `bound` rather than hiding it).
    Proven { cases: u64 },
    /// A concrete input broke the property. `witness` is a human-readable rendering of it — this
    /// type stays `no_std`-with-`alloc` rather than generic over the counterexample's real type (the
    /// way [`crate::Verdict<T>`] is), because the point of this type is to travel outside the
    /// process — and often the language — that found it.
    Refuted { witness: String, checked: u64 },
    /// The engine could not reach a verdict within the stated [`Bound::Unwind`] — CBMC's "unwinding
    /// assertion failed", reported by file:line of the loop it could not finish. This is the outcome
    /// four `synthyrion_provision` Kani harnesses produced before their unwind bounds were set (2026-08-23):
    /// the property was never evaluated, favourably or otherwise.
    BoundInsufficient { loop_site: String },
}

/// The full record: what was checked, how, and what happened.
///
/// This is the unit this module is for — one record per obligation per engine per run, so a Kani
/// result and a tier-4 result for the SAME property sit side by side and can be compared directly,
/// on a machine that may never run Kani at all.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObligationResult {
    pub obligation: Obligation,
    pub outcome: Outcome,
}

impl ObligationResult {
    /// Build a result straight from this crate's own [`Verdict`](crate::Verdict) — tier 4's native
    /// outcome type — so a tier-4 proof becomes an [`ObligationResult`] with no translation loss:
    /// `Proven` and `Refuted` map directly, and there is no third outcome to invent, because tier 4
    /// either enumerates the whole domain or it does not run at all.
    pub fn from_verdict<T: core::fmt::Debug>(
        property: &str,
        precondition: &str,
        domain_size: u64,
        verdict: &crate::Verdict<T>,
    ) -> Self {
        let obligation = Obligation {
            property: property.to_string(),
            precondition: precondition.to_string(),
            bound: Bound::Enumerated(domain_size),
            engine: Engine::Tier4Enumeration,
        };
        let outcome = match verdict {
            crate::Verdict::Proven { cases } => Outcome::Proven { cases: *cases },
            crate::Verdict::Refuted { counterexample, checked } => Outcome::Refuted {
                witness: format!("{counterexample:?}"),
                checked: *checked,
            },
        };
        ObligationResult { obligation, outcome }
    }

    /// True only for a genuine, non-vacuous proof. Never true for `BoundInsufficient` — the
    /// distinction a caller comparing a Kani exit status to this record must not lose.
    pub fn is_proven_nonvacuous(&self) -> bool {
        matches!(self.outcome, Outcome::Proven { cases } if cases > 0)
    }
}

impl core::fmt::Display for ObligationResult {
    /// One deterministic, greppable line — plain text, first-party, no `serde`. Deliberately not a
    /// binary or escaped format: the reader this module is FOR is a human or a `grep`, on whichever
    /// of Windows / Linux / SYNTHYRION OS is running this crate, with no third-party parser required.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let engine = match self.obligation.engine {
            Engine::Tier4Enumeration => "tier4-enumeration",
            Engine::Tier5Kani => "tier5-kani",
            Engine::Tier5Symbolic => "tier5-symbolic",
        };
        let bound = match self.obligation.bound {
            Bound::Enumerated(n) => format!("enumerated({n})"),
            Bound::Unwind(n) => format!("unwind({n})"),
            Bound::Unbounded => "unbounded".to_string(),
        };
        match &self.outcome {
            Outcome::Proven { cases } => write!(
                f,
                "PROVEN\tengine={engine}\tbound={bound}\tcases={cases}\tproperty={}\tprecondition={}",
                self.obligation.property, self.obligation.precondition
            ),
            Outcome::Refuted { witness, checked } => write!(
                f,
                "REFUTED\tengine={engine}\tbound={bound}\tchecked={checked}\twitness={witness}\tproperty={}\tprecondition={}",
                self.obligation.property, self.obligation.precondition
            ),
            Outcome::BoundInsufficient { loop_site } => write!(
                f,
                "BOUND_INSUFFICIENT\tengine={engine}\tbound={bound}\tloop_site={loop_site}\tproperty={}\tprecondition={}",
                self.obligation.property, self.obligation.precondition
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Verdict;

    #[test]
    fn a_tier4_proven_verdict_lifts_with_no_loss() {
        let v: Verdict<u8> = Verdict::Proven { cases: 256 };
        let r = ObligationResult::from_verdict("x+1>x for every u8", "none", 256, &v);
        assert!(r.is_proven_nonvacuous());
        assert_eq!(r.obligation.bound, Bound::Enumerated(256));
        assert_eq!(r.obligation.engine, Engine::Tier4Enumeration);
        assert!(r.to_string().starts_with("PROVEN\t"));
    }

    #[test]
    fn a_tier4_refuted_verdict_carries_the_witness_as_text() {
        let v: Verdict<u8> = Verdict::Refuted { counterexample: 200, checked: 200 };
        let r = ObligationResult::from_verdict("x<200 for every u8", "none", 256, &v);
        assert!(!r.is_proven_nonvacuous());
        match &r.outcome {
            Outcome::Refuted { witness, checked } => {
                assert_eq!(witness, "200");
                assert_eq!(*checked, 200);
            }
            _ => panic!("expected Refuted"),
        }
        assert!(r.to_string().starts_with("REFUTED\t"));
    }

    /// PLANTED-VIOLATION PROOF, both ways (the estate's standing rule: a check that cannot fail is
    /// not a check). `is_proven_nonvacuous` must reject a zero-case Proven (the vacuity trap
    /// `Verdict::is_vacuous` exists to catch) — flip `cases` back to a real number and the same
    /// assertion must hold again.
    #[test]
    fn is_proven_nonvacuous_rejects_a_vacuous_proof_and_the_probe_is_real() {
        let vacuous: Verdict<u8> = Verdict::Proven { cases: 0 };
        let r = ObligationResult::from_verdict("declined every input", "none", 0, &vacuous);
        assert!(
            !r.is_proven_nonvacuous(),
            "PLANTED VIOLATION NOT CAUGHT: a zero-case Proven read as proven"
        );
        // Remove the plant: a genuine nonzero-case Proven must pass.
        let real: Verdict<u8> = Verdict::Proven { cases: 1 };
        let r2 = ObligationResult::from_verdict("declined every input", "none", 1, &real);
        assert!(r2.is_proven_nonvacuous(), "a real one-case proof was rejected");
    }

    /// `BoundInsufficient` must never satisfy `is_proven_nonvacuous` — the exact confusion (an
    /// unfinished CBMC unwind read as a passing proof) this module exists to make unrepresentable.
    #[test]
    fn bound_insufficient_is_never_proven() {
        let r = ObligationResult {
            obligation: Obligation {
                property: "p".to_string(),
                precondition: "none".to_string(),
                bound: Bound::Unwind(90),
                engine: Engine::Tier5Kani,
            },
            outcome: Outcome::BoundInsufficient {
                loop_site: "synt_crypto/src/lib.rs:594".to_string(),
            },
        };
        assert!(!r.is_proven_nonvacuous());
        assert!(r.to_string().starts_with("BOUND_INSUFFICIENT\t"));
    }
}

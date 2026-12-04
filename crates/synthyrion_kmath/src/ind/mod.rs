// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE UNBOUNDED PROOF MODE** (lane PROOF-FIRSTPARTY, owner ruling PROOF-PATH-1, 2026-10-19).
//!
//! Every other module in `synthyrion_kmath` sweeps a small finite domain. This one proves a property for every value of every state variable
//! (a `u64` ranges over all 2^64), for runs of any length, by induction -- and certifies the result with a checker that is small and
//! separately tested. Progress, the property table and the cross-reference to the Verus / Lean / Isabelle routes:
//! `docs/proofs/FIRSTPARTY_PROGRESS.md`.
//!
//! # Trusted and untrusted
//!
//! TRUSTED (what a "proved" rests on):
//! * [`term`] -- bit-vector terms, transition systems, and the reference semantics ([`term::apply`], one definition used everywhere).
//! * [`blast`] -- terms to CNF, unrolled over time: ripple adders, comparators, a restoring divider, barrel shifters, gate hash-consing,
//!   next-state aliasing under fixed inputs. Tested gate by gate against the reference semantics (exhaustive at small widths, random at
//!   37/64/128 bits, and over whole transition relations) with a planted fault in each gate class that the tests must convict.
//! * [`cert`] -- the claim, its obligations, and `check`: the only function that may say "proved". It rebuilds every obligation itself.
//! * [`rup`] -- a watched-literal reverse-unit-propagation checker, cross-checked against the slow reference `synthyrion_vsat::drup` on
//!   hundreds of valid, truncated and corrupted refutations (they agree on every one), with a planted fault in each of its three decisions.
//!
//! UNTRUSTED (it may be wrong; the checker catches it):
//! * [`sat`] -- the CDCL search engine (watched literals with blockers, VSIDS, restarts, clause minimisation, LBD database reduction).
//! * [`search`] -- k-induction, Houdini invariant strengthening, assumption refinement.
//! * [`models`] -- the kernel properties, each as a system with its conformance test against the REAL Rust and a plant per property.
//!
//! # Method
//!
//! Find an inductive invariant `I` (k-induction, strengthened); the obligations `init => I`, `I & trans => I'` and `I => P` are refuted
//! SAT queries; each refutation is a RUP proof that [`rup`] verifies. The invariant is a list of CONJUNCTS and every conjunct's base and
//! step is its own obligation (a small cone of influence each); a CASE SPLIT on the operation selector states each transition obligation
//! once per value of the selector (the checker enumerates all of them), which makes a disabled operation's circuit disappear.
//!
//! What is bounded in every model is stated in that model's header (the number of task slots, the frame argument), never implied.
pub mod blast;
pub mod cert;
pub mod models;
pub mod rup;
pub mod sat;
pub mod search;
pub mod term;

#[cfg(test)]
mod exp;
#[cfg(test)]
mod ind_tests;

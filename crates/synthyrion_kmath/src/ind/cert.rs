// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE CERTIFICATE AND ITS CHECKER** -- the small trusted core of the unbounded proof mode.
//!
//! LCF-style: whatever finds a proof (the SAT search, Houdini strengthening, a human's hand-written
//! invariant) is UNTRUSTED. It hands over a [`Cert`]; [`check`] is the only function that may say
//! "proved", and it believes nothing in the certificate except the claim itself:
//!
//! 1. it re-derives every proof obligation of the claim from the system with its OWN call to the blaster
//!    ([`obligation`]) -- the certificate carries no formulas, so a certificate cannot smuggle in an easier one;
//! 2. it requires one refutation per obligation and verifies each with `rup::check_refutation` (reverse unit propagation with two watched
//!    literals; cross-checked against the slow reference `synthyrion_vsat::drup` on random proofs, and sharing no code with the solver that
//!    produced them).
//!
//! The obligations of a claim: for each conjunct of the invariant its base cases and its step, and each property; with a case split on
//! input(s) (`Claim::split`), each obligation that crosses a transition is stated once per value of the split inputs (the checker
//! enumerates them all). A prover may leave invariant assumptions out of the formula it SEARCHES (a refutation of fewer clauses is a
//! refutation of the full formula); the checker never does.
//!
//! # What a [`Claim`] says, and what accepting it means
//!
//! `k`-induction with a (possibly strengthened) invariant `inv`:
//!
//! * **Base(j, i)**, `j < k`, conjunct `i`: `init(s0) & trans(s0,s1) & .. & trans(s_{j-1},s_j) & !inv_i(s_j)` is UNSAT -- every
//!   state reachable in fewer than `k` steps satisfies every conjunct of `inv`.
//! * **Step(i)**: `inv(s0) & .. & inv(s_{k-1}) & trans(s0,s1) & .. & trans(s_{k-1},s_k) & !inv_i(s_k)` is UNSAT --
//!   any `k` consecutive `inv` states are followed by a state satisfying conjunct `i`. With Base, by induction on the depth,
//!   EVERY reachable state satisfies `inv`, however long the run.
//! * **Prop(State p)**: `inv(s0) & !p(s0)` is UNSAT, so `p` holds in every reachable state.
//! * **Prop(Step q)**: `inv(s0) & trans(s0,s1) & !q(s0,i0,s1)` is UNSAT, so `q` holds on every reachable step.
//!
//! "Every state" means every assignment of the declared bit-vector widths: the proof does not depend on how
//! many steps are taken, nor on any value being small.
//!
//! # The trusted base, named
//!
//! `term.rs` (what a term means), `blast.rs` (terms to clauses), this file, and `rup.rs` (the RUP checker). Everything in `search.rs` and every model file is outside it. `ind_tests.rs` plants a wrong
//! invariant, a tampered proof, a dropped proof, a swapped claim and a mutated system, and requires [`check`]
//! to reject each.

use synthyrion_vsat::drup::ProofError;
use synthyrion_vsat::Lit;

use super::blast::{Cnf, Unroller};
use super::term::{mentions_step, Prop, System, T};

/// The work cap for checking one refutation. Running out is a REJECTION.
pub const CHECK_WORK: u64 = 20_000_000_000;

/// What is claimed.
#[derive(Clone, Debug)]
pub struct Claim {
    pub sys: System,
    /// The (strengthened) invariant, as a list of CONJUNCTS, each a boolean over the current state only. The invariant is
    /// their conjunction; listing them separately lets every conjunct's base and step obligation be refuted on its own
    /// (a small cone of influence each), which is what makes large systems tractable. Soundness is unchanged: a conjunction
    /// holds exactly when every conjunct does.
    pub inv: Vec<T>,
    /// Induction depth, `>= 1`.
    pub k: usize,
    /// Named properties to be implied by the invariant.
    pub props: Vec<(String, Prop)>,
    /// A CASE SPLIT on one input (at most [`MAX_SPLIT_BITS`] bits wide): every obligation that crosses a transition is
    /// stated once for EACH value of that input at the transition it crosses, with the input fixed to the constant. The
    /// checker enumerates every value itself, so the sub-obligations together cover the original obligation exactly; the
    /// gain is that all gates reading the input fold away and a disabled operation's whole circuit disappears.
    pub split: Vec<u32>,
}

/// The most bits (summed over the split inputs) a case split may enumerate: 2^8 = 256 cases.
pub const MAX_SPLIT_BITS: u32 = 8;

/// How many cases the inputs `split` enumerate (their bits concatenated, the first input in the low bits).
pub fn case_count(sys: &System, split: &[u32]) -> u32 {
    let bits: u32 = split.iter().map(|&i| sys.ctx.inputs[i as usize].1).sum();
    1u32 << bits
}

/// Fix the split inputs of `step` to the values encoded by `case`.
pub fn fix_case(u: &mut Unroller<'_>, sys: &System, split: &[u32], step: usize, case: u32) {
    let mut shift = 0u32;
    for &i in split {
        let w = sys.ctx.inputs[i as usize].1;
        u.fix_input(step, i, ((case >> shift) as u128) & ((1u128 << w) - 1));
        shift += w;
    }
}

/// One proof obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Goal {
    /// `Base(j, i, v)`: every state reachable in exactly `j` steps satisfies conjunct `i` (case `v` of the last transition).
    Base(usize, usize, u32),
    /// `Step(i, v)`: `k` consecutive invariant states are followed by a state satisfying conjunct `i` (case `v` of the last transition).
    Step(usize, u32),
    /// `Prop(p, v)`: the invariant implies property `p` (case `v` of its transition, for a step property).
    Prop(usize, u32),
}

impl Goal {
    pub fn label(&self, c: &Claim) -> String {
        match self {
            Goal::Base(j, i, v) => format!("base[{j}].inv[{i}].case[{v}]"),
            Goal::Step(i, v) => format!("step[k={}].inv[{i}].case[{v}]", c.k),
            Goal::Prop(i, v) => format!("prop[{}].case[{v}]", c.props[*i].0),
        }
    }
}

/// How many cases a transition-crossing obligation splits into (1 without a split).
pub fn cases(c: &Claim) -> u32 {
    case_count(&c.sys, &c.split)
}

/// Every goal of a claim, in the fixed order proofs are listed.
pub fn goals(c: &Claim) -> Vec<Goal> {
    let n = cases(c);
    let mut v: Vec<Goal> = Vec::new();
    for j in 0..c.k {
        for i in 0..c.inv.len() {
            // a base obligation of depth 0 crosses no transition
            let m = if j == 0 { 1 } else { n };
            v.extend((0..m).map(|case| Goal::Base(j, i, case)));
        }
    }
    for i in 0..c.inv.len() {
        v.extend((0..n).map(|case| Goal::Step(i, case)));
    }
    for (p, (_, prop)) in c.props.iter().enumerate() {
        let m = match prop {
            Prop::State(_) => 1,
            Prop::Step(_) => n,
        };
        v.extend((0..m).map(|case| Goal::Prop(p, case)));
    }
    v
}

/// The unrolled formula of one goal (kept open so the prover can read a model out of it).
pub fn unroll(c: &Claim, g: Goal) -> Unroller<'_> {
    let s = &c.sys;
    let mut u = Unroller::new(s);
    let assume_inv = |u: &mut Unroller<'_>, t: usize| {
        for &p in &c.inv {
            u.assume(p, t);
        }
    };
    let fix = |u: &mut Unroller<'_>, step: usize, case: u32| fix_case(u, &c.sys, &c.split, step, case);
    match g {
        Goal::Base(j, i, case) => {
            if j > 0 {
                fix(&mut u, j - 1, case);
            }
            u.assert_true(s.init, 0);
            for t in 0..j {
                u.assert_trans(s.trans, t);
            }
            u.assert_false(c.inv[i], j);
        }
        Goal::Step(i, case) => {
            fix(&mut u, c.k - 1, case);
            for t in 0..c.k {
                assume_inv(&mut u, t);
                u.assert_trans(s.trans, t);
            }
            u.assert_false(c.inv[i], c.k);
        }
        Goal::Prop(i, case) => {
            assume_inv(&mut u, 0);
            match c.props[i].1 {
                Prop::State(p) => u.assert_false(p, 0),
                Prop::Step(q) => {
                    fix(&mut u, 0, case);
                    u.assert_trans(s.trans, 0);
                    u.assert_false(q, 0);
                }
            }
        }
    }
    u
}

/// The CNF a refutation must refute.
pub fn obligation(c: &Claim, g: Goal) -> Cnf {
    unroll(c, g).finish()
}

/// A claimed proof: one refutation (lemma list) per goal, in [`goals`] order.
#[derive(Clone, Debug)]
pub struct Cert {
    pub claim: Claim,
    pub proofs: Vec<Vec<Vec<Lit>>>,
}

/// Why a certificate was rejected. Every variant is a rejection.
#[derive(Debug, PartialEq, Eq)]
pub enum Reject {
    /// The claim itself is ill-formed (widths, `init`/`inv`/state-property mentioning the next state, `k = 0`).
    Malformed(String),
    /// The number of proofs does not match the number of goals.
    ProofCount { want: usize, got: usize },
    /// A refutation did not check.
    Proof { goal: String, err: ProofError },
}

/// What an accepted certificate covered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Accepted {
    pub goals: usize,
    pub lemmas: usize,
    pub clauses: usize,
    pub vars: usize,
    pub work: u64,
}

fn well_formed(c: &Claim) -> Result<(), String> {
    c.sys.ctx.validate()?;
    if (c.sys.init as usize) >= c.sys.ctx.len() || (c.sys.trans as usize) >= c.sys.ctx.len() {
        return Err("init or trans names a term that does not exist".into());
    }
    c.sys.well_formed()?;
    if c.k == 0 {
        return Err("k must be at least 1".into());
    }
    let x = &c.sys.ctx;
    {
        let mut bits = 0u32;
        let mut seen = std::collections::BTreeSet::new();
        for &i in &c.split {
            match x.inputs.get(i as usize) {
                Some(&(_, w)) if seen.insert(i) => bits += w,
                _ => return Err("the case split must name distinct, existing inputs".into()),
            }
        }
        if bits > MAX_SPLIT_BITS {
            return Err(format!("the case split enumerates {bits} bits; at most {MAX_SPLIT_BITS} are allowed"));
        }
    }
    for &p in &c.inv {
        if (p as usize) >= x.len() || x.width(p) != 1 {
            return Err("every conjunct of the invariant must be a 1-bit term".into());
        }
        if mentions_step(x, p) {
            return Err("the invariant may only mention the current state".into());
        }
    }
    for (name, p) in &c.props {
        match *p {
            Prop::State(t) => {
                if (t as usize) >= x.len() || x.width(t) != 1 || mentions_step(x, t) {
                    return Err(format!("state property `{name}` must be a 1-bit term over the current state"));
                }
            }
            Prop::Step(t) => {
                if (t as usize) >= x.len() || x.width(t) != 1 {
                    return Err(format!("step property `{name}` must be a 1-bit term"));
                }
            }
        }
    }
    Ok(())
}

/// **THE CHECKER.** `Ok` only if the claim is well-formed and every goal's refutation verifies.
pub fn check(cert: &Cert) -> Result<Accepted, Reject> {
    let c = &cert.claim;
    well_formed(c).map_err(Reject::Malformed)?;
    let gs = goals(c);
    if cert.proofs.len() != gs.len() {
        return Err(Reject::ProofCount { want: gs.len(), got: cert.proofs.len() });
    }
    let mut acc = Accepted { goals: gs.len(), lemmas: 0, clauses: 0, vars: 0, work: 0 };
    let trace = std::env::var_os("SYNTHYRION_IND_TRACE").is_some();
    for (gi, (g, proof)) in gs.iter().zip(&cert.proofs).enumerate() {
        let t0 = std::time::Instant::now();
        let cnf = obligation(c, *g);
        if trace {
            eprintln!("[ind] check {}/{} {} ({} clauses, {} lemmas): blasted in {} ms", gi + 1, gs.len(), g.label(c), cnf.clauses.len(), proof.len(), t0.elapsed().as_millis());
        }
        let st = super::rup::check_refutation(cnf.nvars, &cnf.clauses, proof, CHECK_WORK).map_err(|err| Reject::Proof { goal: g.label(c), err })?;
        acc.lemmas += st.lemmas;
        acc.clauses += cnf.clauses.len();
        acc.vars += cnf.nvars;
        acc.work += st.work;
    }
    Ok(acc)
}

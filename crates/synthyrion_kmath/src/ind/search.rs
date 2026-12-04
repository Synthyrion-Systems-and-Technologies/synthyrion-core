// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE PROOF SEARCH** -- UNTRUSTED. Finds an invariant and a refutation per obligation, and hands them
//! over as a [`Cert`]. Nothing here is believed: [`crate::ind::cert::check`] re-derives the obligations and
//! re-verifies every refutation.
//!
//! * [`prove`] -- k-induction for a GIVEN invariant: solve each obligation, collect the refutations; if an
//!   obligation is satisfiable, return what that means (a real counterexample trace for a Base goal, an
//!   unreachable-state counterexample-to-induction for Step, a state the invariant does not rule out for a
//!   property).
//! * [`houdini`] -- invariant STRENGTHENING by elimination: start from candidate conjuncts, repeatedly find a
//!   counterexample-to-induction and drop every candidate it falsifies, until the conjunction is inductive.
//!   The candidates are guesses (the model author's lemmas, templates over the variables); the result is a
//!   guess too, until the checker accepts the certificate built from it.


use super::blast::Cnf;
use super::cert::{goals, unroll, Cert, Claim, Goal};
use super::term::{eval, Prop, System, T};

/// A state and the inputs of the step leaving it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    pub state: Vec<u128>,
    pub inputs: Vec<u128>,
}

/// What `prove` found.
#[derive(Debug)]
pub enum Outcome {
    /// Every obligation refuted; the certificate has NOT been checked yet.
    Proven(Box<Cert>),
    /// A REAL counterexample: a run from an initial state, within `k - 1` steps, that leaves the invariant.
    BaseFails { goal: String, trace: Vec<Frame> },
    /// The invariant is not inductive at this `k`: a chain of `k` invariant states with a successor outside
    /// it. The first state need not be reachable (a counterexample-to-induction, not a bug).
    NotInductive { trace: Vec<Frame> },
    /// The invariant does not imply a property: a state satisfying it where the property fails (reachable
    /// or not is not known here).
    PropNotImplied { prop: String, trace: Vec<Frame> },
    /// A solver limit was reached.
    Unknown { goal: String, why: String },
}

pub use super::sat::SatResult;

/// Search an obligation, leaving out the invariant assumptions it does not need: start from none, solve, and when the search finds a
/// model add every assumption that model violates, until the formula is refuted or a model satisfies them all. UNSAT of fewer
/// clauses is UNSAT of the full formula (the checker, which keeps every clause, accepts the same refutation); SAT with all
/// assumptions satisfied is a model of the full formula. Most obligations need a handful of the invariant's conjuncts, and the
/// rest only distract the search.
pub(crate) fn solve_refining(u: &super::blast::Unroller<'_>) -> SatResult {
    let n = u.hyp_count();
    let mut skip = vec![true; n];
    loop {
        let cnf = u.cnf_skipping(&skip);
        match solve(&cnf) {
            SatResult::Sat(model) => {
                let mut grew = false;
                #[allow(clippy::needless_range_loop)] // the index is used to address several parallel arrays at once
                for i in 0..n {
                    if skip[i] {
                        let l = u.hyp_lit(i);
                        let holds = model[l.var() as usize] ^ l.is_negated();
                        if !holds {
                            skip[i] = false;
                            grew = true;
                        }
                    }
                }
                if !grew {
                    return SatResult::Sat(model);
                }
            }
            other => return other,
        }
    }
}

fn solve(cnf: &Cnf) -> SatResult {
    let t0 = std::time::Instant::now();
    let trace = std::env::var_os("SYNTHYRION_IND_TRACE").is_some();
    if trace {
        eprintln!("[ind] begin solve {} vars {} clauses", cnf.nvars, cnf.clauses.len());
    }
    let r = super::sat::solve(cnf.nvars, &cnf.clauses, CONFLICT_BUDGET.load(std::sync::atomic::Ordering::Relaxed));
    if trace {
        let (verdict, lemmas) = match &r {
            SatResult::Sat(_) => ("SAT", 0),
            SatResult::Unsat(p) => ("UNSAT", p.len()),
            SatResult::Unknown(_) => ("UNKNOWN", 0),
        };
        eprintln!("[ind] solve {} vars {} clauses -> {verdict} ({lemmas} lemmas) in {} ms", cnf.nvars, cnf.clauses.len(), t0.elapsed().as_millis());
    }
    r
}

/// The solver's conflict budget per obligation.
pub const SOLVE_CONFLICTS: u64 = 50_000_000;

/// The conflict budget in force (a diagnostic may lower it so a hard query reports `Unknown` quickly).
pub static CONFLICT_BUDGET: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(SOLVE_CONFLICTS);

/// Run k-induction for `inv` and collect the refutations.
pub fn prove(sys: &System, inv: &[T], k: usize, props: Vec<(String, Prop)>) -> Outcome {
    prove_split(sys, inv, k, &[], props)
}

/// [`prove`] with a case split on input `split` (see `cert::Claim::split`).
pub fn prove_split(sys: &System, inv: &[T], k: usize, split: &[u32], props: Vec<(String, Prop)>) -> Outcome {
    let claim = Claim { sys: sys.clone(), inv: inv.to_vec(), k, props, split: split.to_vec() };
    let mut proofs = Vec::new();
    for g in goals(&claim) {
        let u = unroll(&claim, g);
        match solve_refining(&u) {
            SatResult::Unsat(proof) => proofs.push(proof),
            SatResult::Sat(m) => {
                let depth = match g {
                    Goal::Base(j, _, _) => j,
                    Goal::Step(..) => claim.k,
                    Goal::Prop(i, _) => match claim.props[i].1 {
                        Prop::State(_) => 0,
                        Prop::Step(_) => 1,
                    },
                };
                let trace: Vec<Frame> = (0..=depth).map(|t| Frame { state: u.state_at(&m, t), inputs: u.inputs_at(&m, t) }).collect();
                return match g {
                    Goal::Base(..) => Outcome::BaseFails { goal: g.label(&claim), trace },
                    Goal::Step(..) => Outcome::NotInductive { trace },
                    Goal::Prop(i, _) => Outcome::PropNotImplied { prop: claim.props[i].0.clone(), trace },
                };
            }
            SatResult::Unknown(reason) => return Outcome::Unknown { goal: g.label(&claim), why: reason.to_string() },
        }
    }
    Outcome::Proven(Box::new(Cert { claim, proofs }))
}

/// What `houdini` returns.
#[derive(Debug)]
pub struct Strengthened {
    /// The surviving candidates (their conjunction is the invariant).
    pub inv: Vec<T>,
    /// Indices (into the candidate list) that survived.
    pub kept: Vec<usize>,
    /// Counterexample-to-induction rounds it took.
    pub rounds: usize,
}

/// **Houdini**: the greatest subset of `cands` whose conjunction is 1-inductive (and holds initially).
/// `sys` gains the conjunction term. Returns `Err` only if the solver gives up or the model it reads back
/// disagrees with the reference evaluator (never a silent pass).
pub fn houdini(sys: &mut System, cands: &[T], split: &[u32]) -> Result<Strengthened, String> {
    let mut live: Vec<usize> = (0..cands.len()).collect();
    let mut rounds = 0usize;
    // Initiation: drop candidates some initial state falsifies.
    loop {
        let mut dropped = false;
        for pos in (0..live.len()).rev() {
            let c = cands[live[pos]];
            let claim = Claim { sys: sys.clone(), inv: vec![c], k: 1, props: vec![], split: vec![] };
            let mut u = super::blast::Unroller::new(&claim.sys);
            u.assert_true(claim.sys.init, 0);
            u.assert_false(c, 0);
            let cnf = u.cnf();
            match solve(&cnf) {
                SatResult::Unsat(_) => {}
                SatResult::Sat(_) => {
                    live.remove(pos);
                    dropped = true;
                }
                SatResult::Unknown(reason) => return Err(format!("initiation: {reason}")),
            }
        }
        if !dropped {
            break;
        }
    }
    // Consecution: remove what a counterexample-to-induction falsifies. Each live candidate is tested on its OWN
    // (assuming all live ones at step 0, refuting this one at step 1): a small cone of influence per query, instead of
    // one disjunction over everything. A pass in which every query is UNSAT ends the loop.
    loop {
        rounds += 1;
        if live.is_empty() {
            break;
        }
        let mut dropped_any = false;
        let snapshot = live.clone();
        for &ci in &snapshot {
            if !live.contains(&ci) {
                continue;
            }
            for case in 0..super::cert::case_count(sys, split) {
                let mut u = super::blast::Unroller::new(sys);
                super::cert::fix_case(&mut u, sys, split, 0, case);
                for &i in &live {
                    u.assume(cands[i], 0);
                }
                u.assert_trans(sys.trans, 0);
                u.assert_false(cands[ci], 1);
                match solve_refining(&u) {
                    SatResult::Unsat(_) => {}
                    SatResult::Sat(m) => {
                        let s0 = u.state_at(&m, 0);
                        let s1 = u.state_at(&m, 1);
                        let inp = u.inputs_at(&m, 0);
                        let before = live.len();
                        live.retain(|&i| eval(&sys.ctx, cands[i], &s1, &inp, &s1) & 1 == 1);
                        if live.len() == before || live.contains(&ci) {
                            return Err(format!("houdini: the solver's model ({s0:?} -> {s1:?}) falsifies no candidate under the reference evaluator"));
                        }
                        dropped_any = true;
                        break;
                    }
                    SatResult::Unknown(reason) => return Err(format!("consecution: {reason}")),
                }
            }
        }
        if !dropped_any {
            break;
        }
    }
    let picked: Vec<T> = live.iter().map(|&i| cands[i]).collect();
    Ok(Strengthened { inv: picked, kept: live, rounds })
}

/// Is `prop` implied by the invariant `inv`? Solves ONLY the property goal (not base / step), so a caller that has already
/// established that `inv` is `k`-inductive can test many properties without re-solving the induction each time.
/// `Ok(true)` = implied (a refutation was found; it is NOT checked here), `Ok(false)` = a state satisfying `inv` violates it.
pub fn implies_prop(sys: &System, inv: &[T], k: usize, split: &[u32], prop: Prop) -> Result<bool, String> {
    let claim = Claim { sys: sys.clone(), inv: inv.to_vec(), k, props: vec![("p".to_string(), prop)], split: split.to_vec() };
    for g in goals(&claim).into_iter().filter(|g| matches!(g, Goal::Prop(..))) {
        let u = unroll(&claim, g);
        match solve_refining(&u) {
            SatResult::Unsat(_) => {}
            SatResult::Sat(_) => return Ok(false),
            SatResult::Unknown(reason) => return Err(reason.to_string()),
        }
    }
    Ok(true)
}

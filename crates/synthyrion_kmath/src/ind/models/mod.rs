// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE KERNEL PROPERTIES AS SYSTEMS** -- each file states one frozen-core component as a [`System`], names
//! the properties proved of it, and cross-references the Verus / Lean rows that target the same property.
//!
//! A [`Model`] is everything the prover needs: the system, candidate invariant conjuncts (guesses for
//! Houdini, or the exact invariant when `k > 1`), and the named properties. [`run`] finds the invariant,
//! proves the claim, then hands the certificate to the TRUSTED checker -- a model is `Proved` only if
//! [`cert::check`](super::cert::check) accepted.
//!
//! # Fidelity, stated per model
//!
//! A proof about a model is worth what the model is worth. Each model file therefore ships a CONFORMANCE
//! test that drives the REAL Rust function (`synthyrion_caps`, `synthyrion_pmm`, `synthyrion_vmm`, `microkernel`) and the
//! model's own next-state term on the same inputs (edge values plus thousands of random ones) and requires
//! them to agree, and a PLANT per property: the model with the defect the property excludes, which must
//! come back refuted with a counterexample.

use std::time::Instant;

use super::cert::{check, Accepted};
use super::search::{houdini, implies_prop, prove_split, Outcome};
use super::term::{Ctx, Prop, System, T};

pub mod caps;
pub mod ipc;
pub mod pmm;
pub mod sched;
pub mod sep;
pub mod vmm;

/// One property's cross-reference to the other proof routes (matched row by row by property name).
#[derive(Clone, Debug)]
pub struct Xref {
    /// The Verus route's lemma / function (`proofs/verus/...`), or `-` if that route has no row yet.
    pub verus: &'static str,
    /// The Lean route's theorem, or `-`.
    pub lean: &'static str,
}

/// A model plus the claim made about it.
pub struct Model {
    /// Stable property-group name, e.g. `pmm.word`.
    pub name: &'static str,
    pub sys: System,
    /// Candidate invariant conjuncts.
    pub cands: Vec<T>,
    /// Induction depth. With `k == 1` the candidates are Houdini-pruned; otherwise their conjunction is used as given.
    pub k: usize,
    pub props: Vec<(String, Prop)>,
    /// The input to case-split every transition obligation on (its operation selector), if any.
    pub split: Vec<u32>,
    pub xref: Xref,
}

/// What a proved model reports.
#[derive(Clone, Debug)]
pub struct Proved {
    pub name: &'static str,
    pub k: usize,
    pub cands: usize,
    pub kept: usize,
    pub rounds: usize,
    pub props: Vec<String>,
    pub accepted: Accepted,
    pub millis: u128,
}

/// Find the invariant, prove, and have the trusted checker accept the certificate. `Err` carries what failed.
pub fn run(m: Model) -> Result<Proved, String> {
    let t0 = Instant::now();
    let Model { name, mut sys, cands, k, props, split, xref: _ } = m;
    let n = cands.len();
    let (inv, kept, rounds): (Vec<T>, usize, usize) = if k == 1 {
        let h = houdini(&mut sys, &cands, &split)?;
        (h.inv, h.kept.len(), h.rounds)
    } else {
        (cands.clone(), n, 0)
    };
    let names: Vec<String> = props.iter().map(|(n, _)| n.clone()).collect();
    match prove_split(&sys, &inv, k, &split, props) {
        Outcome::Proven(cert) => {
            let accepted = check(&cert).map_err(|r| format!("{name}: the checker REJECTED the certificate: {r:?}"))?;
            Ok(Proved { name, k, cands: n, kept, rounds, props: names, accepted, millis: t0.elapsed().as_millis() })
        }
        Outcome::BaseFails { goal, trace } => Err(format!("{name}: {goal} fails on a real run: {trace:?}")),
        Outcome::NotInductive { trace } => Err(format!("{name}: the invariant is not {k}-inductive: {trace:?}")),
        Outcome::PropNotImplied { prop, trace } => Err(format!("{name}: property `{prop}` is not implied: {trace:?}")),
        Outcome::Unknown { goal, why } => Err(format!("{name}: {goal}: solver gave up: {why}")),
    }
}

// ---------------------------------------------------------------------------------------------------------
// builder helpers shared by the model files
// ---------------------------------------------------------------------------------------------------------

/// Declare a state variable; returns `(index, current, next)`.
pub(crate) fn sv(c: &mut Ctx, name: &str, w: u32) -> (u32, T, T) {
    let i = c.var(name, w);
    (i, c.cur(i), c.nxt(i))
}

/// Declare an input; returns its term.
pub(crate) fn inp(c: &mut Ctx, name: &str, w: u32) -> T {
    let i = c.input(name, w);
    c.inp(i)
}

/// `a` is a subset of `b`, as bit sets: `a & !b == 0`.
pub(crate) fn subset(c: &mut Ctx, a: T, b: T) -> T {
    let nb = c.not(b);
    let x = c.and(a, nb);
    let z = c.konst(c.width(a), 0);
    c.eq(x, z)
}

/// One transition case: `guard` and every variable named in `updates` takes the given value, every other
/// variable in `all` is unchanged.
pub(crate) fn case(c: &mut Ctx, guard: T, updates: &[(u32, T)], all: &[u32]) -> T {
    let mut parts = vec![guard];
    for &v in all {
        let n = c.nxt(v);
        let val = match updates.iter().find(|(i, _)| *i == v) {
            Some(&(_, t)) => t,
            None => c.cur(v),
        };
        let e = c.eq(n, val);
        parts.push(e);
    }
    c.and_all(&parts)
}

/// Which properties does the model FAIL to establish? The invariant is found once (Houdini, `k == 1`), then
/// every property is attempted on its own, so a planted defect is convicted by name regardless of the order
/// the properties are listed in. `Ok(vec![])` means every property is proved (the certificates are not
/// produced or checked here: that is [`run`]'s job).
pub fn convicted_by(m: Model) -> Result<Vec<String>, String> {
    let Model { name, mut sys, cands, k, props, split, xref: _ } = m;
    let inv: Vec<T> = if k == 1 { houdini(&mut sys, &cands, &split)?.inv } else { cands.clone() };
    // the invariant must itself be k-inductive (base and step solved once, with no properties)
    match prove_split(&sys, &inv, k, &split, vec![]) {
        Outcome::Proven(_) => {}
        Outcome::Unknown { goal, why } => return Err(format!("{name}: {goal}: {why}")),
        other => return Err(format!("{name}: the invariant is not {k}-inductive: {other:?}")),
    }
    let mut out = Vec::new();
    for (pname, p) in props {
        match implies_prop(&sys, &inv, k, &split, p) {
            Ok(true) => {}
            Ok(false) => out.push(pname),
            Err(why) => return Err(format!("{name}: {pname}: {why}")),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod sep_tests;

#[cfg(test)]
mod ipc_tests;

/// Diagnostic: time each (candidate conjunct, operation case) consecution query of `m` on its own, capped by `budget` solver
/// work. Prints one line per query; used to find what makes a model's induction step slow.
#[cfg(test)]
pub fn diag_consecution(m: &Model, budget: u64) {
    use crate::ind::blast::Unroller;
    let ncase = crate::ind::cert::case_count(&m.sys, &m.split);
    for (ci, &cand) in m.cands.iter().enumerate() {
        for case in 0..ncase {
            let mut u = Unroller::new(&m.sys);
            crate::ind::cert::fix_case(&mut u, &m.sys, &m.split, 0, case);
            for &c in &m.cands {
                u.assume(c, 0);
            }
            u.assert_trans(m.sys.trans, 0);
            u.assert_false(cand, 1);
            let cnf = u.cnf();
            crate::ind::search::CONFLICT_BUDGET.store(budget, std::sync::atomic::Ordering::Relaxed);
            let t0 = std::time::Instant::now();
            let r = crate::ind::search::solve_refining(&u);
            let (v, lemmas) = match &r {
                crate::ind::sat::SatResult::Unsat(p) => ("UNSAT", p.len()),
                crate::ind::sat::SatResult::Sat(_) => ("SAT", 0),
                crate::ind::sat::SatResult::Unknown(_) => ("UNKNOWN(budget)", 0),
            };
            eprintln!("{} conjunct {ci} case {case}: {v} ({} vars, {} clauses, {lemmas} lemmas) in {} ms", m.name, cnf.nvars, cnf.clauses.len(), t0.elapsed().as_millis());
        }
    }
}

/// The transition relation of a system given as guarded updates, in FUNCTION form: enabled iff some guard holds (guards must be
/// mutually exclusive), and each listed variable's next value is an `ite` chain over the guards (unlisted variables are
/// unchanged). Every conjunct is `Nxt(v) == f(Cur, In)`, which the unroller turns into a plain substitution.
pub(crate) fn function_form(c: &mut Ctx, cases: &[(T, Vec<(u32, T)>)], all: &[u32]) -> T {
    let guards: Vec<T> = cases.iter().map(|(g, _)| *g).collect();
    let enabled = c.or_all(&guards);
    let mut parts = vec![enabled];
    for &v in all {
        let mut acc = c.cur(v);
        for (g, ups) in cases.iter().rev() {
            if let Some(&(_, t)) = ups.iter().find(|(i, _)| *i == v) {
                acc = c.ite(*g, t, acc);
            }
        }
        let n = c.nxt(v);
        parts.push(c.eq(n, acc));
    }
    c.and_all(&parts)
}

/// Every property of a model must be convicted by at least one planted defect: a property no plant can falsify is a
/// property whose proof has not been shown able to fail. Panics, naming the unplanted properties.
#[cfg(test)]
pub fn assert_plant_coverage(props: &[(String, Prop)], convicted: &std::collections::BTreeSet<String>) {
    let missing: Vec<&str> = props.iter().map(|(n, _)| n.as_str()).filter(|n| !convicted.contains(*n)).collect();
    assert!(missing.is_empty(), "properties with NO plant that convicts them: {missing:?}");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **UNTRUSTED.** Turns the solver's RUP lemma sequence ([`crate::Certified::proof`]) into an LRAT certificate by computing
//! each lemma's hints. Nothing here is believed: [`crate::lrat::check_lrat_steps`] re-verifies every hint, and a wrong
//! hint here is a rejection there, never an acceptance. It exists so the in-tree solver can feed the same checker an
//! external solver's output would, and so the checker has positive controls drawn from real solver runs.
//!
//! Hint generation is the textbook replay: assume the lemma false, then scan the database in id order; every clause
//! that is unit under the growing assignment is hinted (and assigned), the first falsified clause is hinted last.

use alloc::vec::Vec;

use crate::lrat::Step;
use crate::Lit;

fn truth(val: &[i8], l: Lit) -> i8 {
    let x = val[l.var() as usize];
    if l.wants() {
        x
    } else {
        -x
    }
}

/// The clause database with occurrence lists, so a lemma's propagation visits only the clauses that mention a literal that just
/// became false (the first version rescanned the whole database to a fixed point per lemma: 44x the solve time on this tree's
/// prove claims, 12 s for one of them).
struct Hinter {
    num_vars: usize,
    /// `(id, literals)`, in id order.
    clauses: Vec<(u64, Vec<Lit>)>,
    /// `occ[lit code]` = indices of clauses containing that literal.
    occ: Vec<Vec<usize>>,
    /// Clauses that can be unit or empty under the EMPTY assignment (at most one distinct literal).
    units: Vec<usize>,
}

enum Status {
    Satisfied,
    Open,
    Unit(Lit),
    Conflict,
}

impl Hinter {
    fn new(num_vars: usize) -> Self {
        Hinter { num_vars, clauses: Vec::new(), occ: alloc::vec![Vec::new(); num_vars * 2], units: Vec::new() }
    }

    fn add(&mut self, id: u64, lits: &[Lit]) {
        let ci = self.clauses.len();
        let mut distinct: Vec<Lit> = Vec::new();
        for l in lits {
            if !distinct.contains(l) {
                distinct.push(*l);
            }
        }
        for l in &distinct {
            self.occ[l.0 as usize].push(ci);
        }
        if distinct.len() <= 1 {
            self.units.push(ci);
        }
        self.clauses.push((id, lits.to_vec()));
    }

    fn status(&self, val: &[i8], ci: usize) -> Status {
        let mut open: Vec<Lit> = Vec::new();
        for &l in &self.clauses[ci].1 {
            match truth(val, l) {
                1 => return Status::Satisfied,
                0 if !open.contains(&l) => open.push(l),
                _ => {}
            }
        }
        match open.as_slice() {
            [] => Status::Conflict,
            [u] => Status::Unit(*u),
            _ => Status::Open,
        }
    }

    /// The hints that make `lemma` RUP, in replay order, or `None` when propagation finds no conflict. Hints are the DEPENDENCY CONE of
    /// the conflict (the reasons that were needed), not every clause that happened to become unit.
    fn hints_for(&self, lemma: &[Lit]) -> Option<Vec<i64>> {
        let mut val = alloc::vec![0i8; self.num_vars];
        let mut reason: Vec<Option<usize>> = alloc::vec![None; self.num_vars];
        let mut pos: Vec<usize> = alloc::vec![0; self.num_vars];
        let mut trail: Vec<Lit> = Vec::new();
        for l in lemma {
            let t = l.negate();
            let want = if t.wants() { 1 } else { -1 };
            if val[t.var() as usize] == -want {
                return Some(Vec::new()); // tautology: the checker accepts it with no hints
            }
            if val[t.var() as usize] == 0 {
                val[t.var() as usize] = want;
                pos[t.var() as usize] = trail.len();
                trail.push(t);
            }
        }
        let mut conflict: Option<usize> = None;
        let mut qhead = 0usize;
        let mut pending: Vec<usize> = self.units.clone();
        'outer: loop {
            while let Some(ci) = pending.pop() {
                match self.status(&val, ci) {
                    Status::Conflict => {
                        conflict = Some(ci);
                        break 'outer;
                    }
                    Status::Unit(u) => {
                        val[u.var() as usize] = if u.wants() { 1 } else { -1 };
                        reason[u.var() as usize] = Some(ci);
                        pos[u.var() as usize] = trail.len();
                        trail.push(u);
                    }
                    _ => {}
                }
            }
            if qhead >= trail.len() {
                break;
            }
            let falsified = trail[qhead].negate();
            qhead += 1;
            pending.extend(self.occ[falsified.0 as usize].iter().copied());
        }
        let conflict = conflict?;
        // Backward pass: the reasons the conflict depends on.
        let mut need: Vec<usize> = Vec::new(); // clause indices
        let mut seen = alloc::vec![false; self.num_vars];
        let mut stack: Vec<usize> = alloc::vec![conflict];
        while let Some(ci) = stack.pop() {
            for &l in &self.clauses[ci].1 {
                let v = l.var() as usize;
                if seen[v] {
                    continue;
                }
                seen[v] = true;
                if let Some(rc) = reason[v] {
                    need.push(rc);
                    stack.push(rc);
                }
            }
        }
        // Replay order = the order the implied literals were assigned.
        let mut order: Vec<(usize, usize)> = need
            .iter()
            .map(|&rc| {
                let implied = self.clauses[rc].1.iter().find(|l| reason[l.var() as usize] == Some(rc) && val[l.var() as usize] == if l.wants() { 1 } else { -1 }).expect("a reason clause has its implied literal");
                (pos[implied.var() as usize], rc)
            })
            .collect();
        order.sort_unstable();
        order.dedup();
        let mut hints: Vec<i64> = order.into_iter().map(|(_, rc)| self.clauses[rc].0 as i64).collect();
        hints.push(self.clauses[conflict].0 as i64);
        Some(hints)
    }
}

/// LRAT steps for a RUP refutation: one `Add` per lemma, then the empty clause. `None` when some lemma (or the final empty clause) is
/// not RUP, i.e. the proof does not hold and there is nothing honest to emit.
pub fn from_rup(num_vars: usize, clauses: &[Vec<Lit>], proof: &[Vec<Lit>]) -> Option<Vec<Step>> {
    if clauses.iter().flatten().chain(proof.iter().flatten()).any(|l| l.var() as usize >= num_vars) {
        return None;
    }
    let mut h = Hinter::new(num_vars);
    for (i, c) in clauses.iter().enumerate() {
        h.add(i as u64 + 1, c);
    }
    let mut steps = Vec::new();
    for (next, lemma) in (clauses.len() as u64 + 1..).zip(proof.iter().map(|l| l.as_slice()).chain(core::iter::once(&[][..]))) {
        let hints = h.hints_for(lemma)?;
        steps.push(Step::Add { id: next, lits: lemma.to_vec(), hints });
        if !lemma.is_empty() {
            h.add(next, lemma);
        }
    }
    Some(steps)
}

/// Render steps as text LRAT (the format `lrat::parse_lrat` reads and cadical writes).
pub fn to_text(steps: &[Step]) -> alloc::string::String {
    use alloc::string::String;
    use core::fmt::Write;
    let dimacs = |l: &Lit| -> i64 {
        let v = l.var() as i64 + 1;
        if l.wants() {
            v
        } else {
            -v
        }
    };
    let mut s = String::new();
    for st in steps {
        match st {
            Step::Add { id, lits, hints } => {
                let _ = write!(s, "{id}");
                for l in lits {
                    let _ = write!(s, " {}", dimacs(l));
                }
                let _ = write!(s, " 0");
                for h in hints {
                    let _ = write!(s, " {h}");
                }
                let _ = writeln!(s, " 0");
            }
            Step::Delete { ids } => {
                let _ = write!(s, "0 d");
                for i in ids {
                    let _ = write!(s, " {i}");
                }
                let _ = writeln!(s, " 0");
            }
        }
    }
    s
}

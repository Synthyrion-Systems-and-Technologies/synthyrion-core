// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE FAST REFUTATION CHECKER** -- reverse unit propagation with two watched literals. TRUSTED, and small on purpose.
//!
//! `synthyrion_vsat::drup::check_refutation` re-scans the whole clause database for every unit-propagation pass: it is
//! the clearest possible reading of the definition, and quadratic. The proofs the unbounded mode produces (10^3..10^5
//! lemmas over 10^4..10^5 clauses) take it minutes to hours. This file checks the SAME thing -- the identical notion of
//! "accepted" -- with watched literals, so a proof is checked in the time it took to find, not 100x that.
//!
//! The accepted set is defined exactly as in `drup`:
//!
//! * a lemma `C` is accepted when assuming every literal of `C` false and propagating unit clauses over the input
//!   clauses plus the lemmas accepted before it reaches a conflict (a clause with every literal false);
//! * a refutation is accepted when every lemma is accepted in order AND the database, with all its units propagated,
//!   is in conflict (the empty clause is RUP).
//!
//! `ind_tests` cross-checks this file against `drup` on hundreds of random formulas with valid, corrupted and truncated
//! proofs (they must agree on every one), plants a fault in each of its three decisions, and requires each to be
//! convicted by that cross-check.
//!
//! Level-0 facts (units of the database, and everything they force) are kept permanently; the assumptions of one lemma
//! are undone after its check. A conflict at level 0 means the database is already unsatisfiable: every later lemma is
//! then trivially implied, exactly as `drup` treats it.

use synthyrion_vsat::drup::{ProofError, ProofStats};
use synthyrion_vsat::Lit;

#[cfg(test)]
thread_local! {
    /// Planted faults (tests only): 1 = a lemma is accepted without being checked, 2 = a conflict is not noticed on a
    /// unit clause, 3 = the final "database is in conflict" test is skipped.
    pub static FAULT: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}
#[cfg(test)]
fn fault(n: u8) -> bool {
    FAULT.with(|f| f.get() == n)
}
#[cfg(not(test))]
fn fault(_n: u8) -> bool {
    false
}

fn code(l: Lit) -> usize {
    (l.var() as usize) << 1 | usize::from(l.is_negated())
}

struct Db {
    /// per variable: 0 unassigned, 1 true, -1 false
    val: Vec<i8>,
    trail: Vec<Lit>,
    qhead: usize,
    clauses: Vec<Vec<Lit>>,
    /// `watches[code(l)]` = clauses that watch literal `l` (it is one of their first two literals)
    watches: Vec<Vec<usize>>,
    work: u64,
    max_work: u64,
    /// the database is unsatisfiable at level 0
    refuted: bool,
}

impl Db {
    fn truth(&self, l: Lit) -> i8 {
        let x = self.val[l.var() as usize];
        if l.is_negated() {
            -x
        } else {
            x
        }
    }

    fn assign(&mut self, l: Lit) {
        self.val[l.var() as usize] = if l.is_negated() { -1 } else { 1 };
        self.trail.push(l);
    }

    /// Propagate to a fixed point. `Ok(true)` = conflict.
    fn propagate(&mut self) -> Result<bool, ProofError> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let falsified = p.negate();
            let fc = code(falsified);
            let mut ws = std::mem::take(&mut self.watches[fc]);
            let mut keep: Vec<usize> = Vec::with_capacity(ws.len());
            let mut conflict = false;
            let mut i = 0;
            while i < ws.len() {
                let ci = ws[i];
                i += 1;
                self.work += 1;
                if self.work > self.max_work {
                    ws.drain(..i - 1);
                    keep.extend(ws);
                    self.watches[fc] = keep;
                    return Err(ProofError::OutOfWork);
                }
                // make the falsified watch literal sit at position 1
                if self.clauses[ci][0] == falsified {
                    self.clauses[ci].swap(0, 1);
                }
                let first = self.clauses[ci][0];
                if self.truth(first) == 1 {
                    keep.push(ci);
                    continue;
                }
                // look for a replacement watch
                let mut moved = false;
                for k in 2..self.clauses[ci].len() {
                    let lk = self.clauses[ci][k];
                    if self.truth(lk) != -1 {
                        self.clauses[ci].swap(1, k);
                        self.watches[code(lk)].push(ci);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                keep.push(ci);
                if self.truth(first) == -1 {
                    // every literal false: conflict
                    conflict = true;
                    keep.extend_from_slice(&ws[i..]);
                    break;
                }
                // unit: `first` is the only open literal
                self.assign(first);
            }
            self.watches[fc] = keep;
            if conflict {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Add a clause at level 0 (the database persists), propagating whatever it forces. Sets `refuted` on a conflict.
    fn add(&mut self, mut c: Vec<Lit>) -> Result<(), ProofError> {
        // a tautology constrains nothing; duplicate literals are one literal
        c.sort_by_key(|l| code(*l));
        c.dedup();
        if c.windows(2).any(|w| w[0].var() == w[1].var()) {
            return Ok(());
        }
        // a clause satisfied at level 0 never propagates anything
        if c.iter().any(|&l| self.truth(l) == 1) {
            return Ok(());
        }
        // level-0 false literals can be dropped (they stay false for the rest of the proof)
        c.retain(|&l| self.truth(l) != -1);
        match c.len() {
            0 => {
                self.refuted = true;
            }
            1 => {
                if !fault(2) {
                    self.assign(c[0]);
                } else {
                    // planted: the unit is dropped
                }
                if self.propagate()? {
                    self.refuted = true;
                }
            }
            _ => {
                let ci = self.clauses.len();
                self.watches[code(c[0])].push(ci);
                self.watches[code(c[1])].push(ci);
                self.clauses.push(c);
            }
        }
        Ok(())
    }
}

/// Check that `proof` (a sequence of lemmas) refutes `clauses` over `num_vars` variables, within `max_work` watch visits.
pub fn check_refutation(num_vars: usize, clauses: &[Vec<Lit>], proof: &[Vec<Lit>], max_work: u64) -> Result<ProofStats, ProofError> {
    if clauses.iter().flatten().any(|l| l.var() as usize >= num_vars) {
        return Err(ProofError::VariableOutOfRange { lemma: None });
    }
    for (i, lemma) in proof.iter().enumerate() {
        if lemma.iter().any(|l| l.var() as usize >= num_vars) {
            return Err(ProofError::VariableOutOfRange { lemma: Some(i) });
        }
    }
    let mut db = Db { val: vec![0; num_vars], trail: Vec::new(), qhead: 0, clauses: Vec::new(), watches: vec![Vec::new(); num_vars * 2], work: 0, max_work, refuted: false };
    for c in clauses {
        db.add(c.clone())?;
        if db.refuted {
            // the input alone is unsatisfiable by propagation: any proof (including an empty one) is accepted
            return Ok(ProofStats { lemmas: proof.len(), work: db.work });
        }
    }
    if db.propagate()? {
        return Ok(ProofStats { lemmas: proof.len(), work: db.work });
    }
    for (i, lemma) in proof.iter().enumerate() {
        if db.refuted {
            break;
        }
        // RUP: assume every literal of the lemma false and propagate
        let mark = db.trail.len();
        let mut satisfied = false;
        for &l in lemma {
            match db.truth(l) {
                1 => {
                    satisfied = true;
                    break;
                }
                -1 => {}
                _ => db.assign(l.negate()),
            }
        }
        let implied = fault(1) || satisfied || db.propagate()?;
        // undo the assumptions
        while db.trail.len() > mark {
            let l = db.trail.pop().expect("non-empty");
            db.val[l.var() as usize] = 0;
        }
        db.qhead = mark;
        if !implied {
            return Err(ProofError::LemmaNotImplied { index: i });
        }
        db.add(lemma.clone())?;
    }
    if db.refuted || fault(3) {
        Ok(ProofStats { lemmas: proof.len(), work: db.work })
    } else {
        Err(ProofError::NoConflict)
    }
}

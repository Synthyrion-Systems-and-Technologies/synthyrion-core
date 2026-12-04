// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **CDCL** (KERNEL-MATH-6, 2026-10-14): conflict-driven clause learning, as the escalation behind the DPLL.
//!
//! The DPLL in `lib.rs` is kept FIRST and unchanged -- on every formula it finishes within its small work budget the answer, the model,
//! the reason and the step counts are exactly what they were. Only when it runs out of WORK (never when the caller lowered a budget or
//! the depth ceiling) does [`Solver::solve`](crate::Solver::solve) hand the formula to this search, which is what the bit-blasted
//! arithmetic of a loop body needs: two-watched-literal propagation (a clause is visited only when one of its two watched literals
//! becomes false, not on every scan), first-UIP clause learning, non-chronological backjumping, an activity-ordered decision heap with phase
//! saving, and Luby restarts.
//!
//! Soundness rests on three things, each checked: a returned model is verified against the ORIGINAL clauses by `solve` before it leaves
//! (a bug here cannot present itself as a counterexample); `Unsat` is only returned when the empty clause is derived at decision level 0
//! (a learned clause is a resolvent of clauses already in the database); and a budget exhaustion is `Unknown`, never `Unsat`.
//! `cdcl_agrees_with_dpll_on_every_formula_of_the_corpus` runs both on 600 random formulas and the structured fixtures and requires the
//! same verdict.

use alloc::vec::Vec;

use crate::{Answer, Lit, Model, Stats};

fn code(l: Lit) -> usize {
    (l.var() as usize) << 1 | usize::from(l.is_negated())
}

/// A literal code's negation.
fn neg(c: usize) -> usize {
    c ^ 1
}

const UNDEF: i8 = -1;

struct Heap {
    /// binary max-heap of variables by activity
    heap: Vec<usize>,
    pos: Vec<usize>,
}

const NOT_IN: usize = usize::MAX;

impl Heap {
    fn new(n: usize) -> Heap {
        Heap { heap: Vec::with_capacity(n), pos: alloc::vec![NOT_IN; n] }
    }
    fn contains(&self, v: usize) -> bool {
        self.pos[v] != NOT_IN
    }
    fn up(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        while i > 0 {
            let p = (i - 1) / 2;
            if act[self.heap[p]] >= act[v] {
                break;
            }
            self.heap[i] = self.heap[p];
            self.pos[self.heap[i]] = i;
            i = p;
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }
    fn down(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        loop {
            let l = 2 * i + 1;
            if l >= self.heap.len() {
                break;
            }
            let r = l + 1;
            let c = if r < self.heap.len() && act[self.heap[r]] > act[self.heap[l]] { r } else { l };
            if act[self.heap[c]] <= act[v] {
                break;
            }
            self.heap[i] = self.heap[c];
            self.pos[self.heap[i]] = i;
            i = c;
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }
    fn insert(&mut self, v: usize, act: &[f64]) {
        if self.contains(v) {
            return;
        }
        self.pos[v] = self.heap.len();
        self.heap.push(v);
        let i = self.heap.len() - 1;
        self.up(i, act);
    }
    fn bumped(&mut self, v: usize, act: &[f64]) {
        if self.contains(v) {
            let i = self.pos[v];
            self.up(i, act);
        }
    }
    fn pop(&mut self, act: &[f64]) -> Option<usize> {
        if self.heap.is_empty() {
            return None;
        }
        let top = self.heap[0];
        let last = self.heap.pop().expect("non-empty");
        self.pos[top] = NOT_IN;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = 0;
            self.down(0, act);
        }
        Some(top)
    }
}

struct Cdcl {
    n: usize,
    clauses: Vec<Vec<usize>>,
    learnt_from: usize,
    /// watches[lit code] = clauses watching that literal (it is one of the clause's first two)
    watches: Vec<Vec<usize>>,
    assign: Vec<i8>,
    level: Vec<usize>,
    reason: Vec<Option<usize>>,
    trail: Vec<usize>,
    lim: Vec<usize>,
    qhead: usize,
    act: Vec<f64>,
    inc: f64,
    phase: Vec<bool>,
    heap: Heap,
    seen: Vec<bool>,
    work: u64,
    stats: Stats,
}

enum Prop {
    Ok,
    Conflict(usize),
}

impl Cdcl {
    fn value(&self, c: usize) -> i8 {
        let a = self.assign[c >> 1];
        if a == UNDEF {
            UNDEF
        } else {
            // assign holds the value of the VARIABLE; a negated literal flips it
            i8::from((a == 1) != (c & 1 == 1))
        }
    }

    fn enqueue(&mut self, c: usize, reason: Option<usize>) {
        let v = c >> 1;
        self.assign[v] = i8::from(c & 1 == 0);
        self.level[v] = self.lim.len();
        self.reason[v] = reason;
        self.trail.push(c);
    }

    fn attach(&mut self, ci: usize) {
        let (a, b) = (self.clauses[ci][0], self.clauses[ci][1]);
        self.watches[a].push(ci);
        self.watches[b].push(ci);
    }

    fn propagate(&mut self) -> Prop {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            self.stats.propagations += 1;
            let falsified = neg(p); // the literal that just became false
            let mut ws = core::mem::take(&mut self.watches[falsified]);
            let mut i = 0;
            let mut keep = 0;
            let mut conflict = None;
            while i < ws.len() {
                let ci = ws[i];
                i += 1;
                self.work += 1;
                // make sure the falsified literal is at index 1
                if self.clauses[ci][0] == falsified {
                    self.clauses[ci].swap(0, 1);
                }
                let first = self.clauses[ci][0];
                if self.value(first) == 1 {
                    ws[keep] = ci;
                    keep += 1;
                    continue;
                }
                // look for a new watch
                let mut found = false;
                for k in 2..self.clauses[ci].len() {
                    let lk = self.clauses[ci][k];
                    if self.value(lk) != 0 {
                        self.clauses[ci].swap(1, k);
                        let nw = self.clauses[ci][1];
                        self.watches[nw].push(ci);
                        found = true;
                        break;
                    }
                }
                if found {
                    continue;
                }
                // unit or conflicting
                ws[keep] = ci;
                keep += 1;
                if self.value(first) == 0 {
                    conflict = Some(ci);
                    while i < ws.len() {
                        ws[keep] = ws[i];
                        keep += 1;
                        i += 1;
                    }
                    break;
                }
                self.enqueue(first, Some(ci));
            }
            ws.truncate(keep);
            self.watches[falsified] = ws;
            if let Some(ci) = conflict {
                self.qhead = self.trail.len();
                return Prop::Conflict(ci);
            }
        }
        Prop::Ok
    }

    fn bump(&mut self, v: usize) {
        self.act[v] += self.inc;
        if self.act[v] > 1e100 {
            for a in self.act.iter_mut() {
                *a *= 1e-100;
            }
            self.inc *= 1e-100;
        }
        let act = core::mem::take(&mut self.act);
        self.heap.bumped(v, &act);
        self.act = act;
    }

    /// First-UIP analysis: the learned clause (asserting literal first) and the level to backjump to.
    fn analyze(&mut self, mut confl: usize) -> (Vec<usize>, usize) {
        let mut learnt: Vec<usize> = Vec::new();
        learnt.push(0); // placeholder for the asserting literal
        let mut counter = 0usize;
        let mut p: Option<usize> = None;
        let mut idx = self.trail.len();
        let cur = self.lim.len();
        loop {
            let lits = self.clauses[confl].clone();
            for &q in lits.iter().skip(usize::from(p.is_some())) {
                let v = q >> 1;
                if !self.seen[v] && self.level[v] > 0 {
                    self.seen[v] = true;
                    self.bump(v);
                    if self.level[v] >= cur {
                        counter += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            // next literal on the trail that was seen
            loop {
                idx -= 1;
                if self.seen[self.trail[idx] >> 1] {
                    break;
                }
            }
            let lit = self.trail[idx];
            self.seen[lit >> 1] = false;
            counter -= 1;
            if counter == 0 {
                learnt[0] = neg(lit);
                break;
            }
            p = Some(lit);
            confl = self.reason[lit >> 1].expect("a non-decision literal has a reason");
            // the reason's first literal is `lit` itself: skip it (handled by `skip` above)
            let r = &mut self.clauses[confl];
            if r[0] != lit {
                if let Some(pos) = r.iter().position(|&x| x == lit) {
                    r.swap(0, pos);
                }
            }
        }
        for &q in learnt.iter().skip(1) {
            self.seen[q >> 1] = false;
        }
        // backjump level = the highest level among the other literals; put that literal second
        let mut bt = 0;
        if learnt.len() > 1 {
            let mut best = 1;
            for k in 1..learnt.len() {
                if self.level[learnt[k] >> 1] > self.level[learnt[best] >> 1] {
                    best = k;
                }
            }
            learnt.swap(1, best);
            bt = self.level[learnt[1] >> 1];
        }
        (learnt, bt)
    }

    fn backjump(&mut self, to: usize) {
        if self.lim.len() <= to {
            return;
        }
        let start = self.lim[to];
        while self.trail.len() > start {
            let c = self.trail.pop().expect("non-empty");
            let v = c >> 1;
            self.phase[v] = self.assign[v] == 1;
            self.assign[v] = UNDEF;
            self.reason[v] = None;
            let act = core::mem::take(&mut self.act);
            self.heap.insert(v, &act);
            self.act = act;
        }
        self.lim.truncate(to);
        self.qhead = self.trail.len();
    }

    fn luby(i: u64) -> u64 {
        // the Luby sequence 1,1,2,1,1,2,4,...
        let mut k = 1u64;
        while (1u64 << k) - 1 < i + 1 {
            k += 1;
        }
        let mut i = i;
        loop {
            if i + 1 == (1u64 << k) - 1 {
                return 1u64 << (k - 1);
            }
            i -= (1u64 << (k - 1)) - 1;
            k = 1;
            while (1u64 << k) - 1 < i + 1 {
                k += 1;
            }
        }
    }
}

/// Solve `clauses` over `num_vars` variables within `max_work` watch visits, `max_decisions` decisions and a decision-level ceiling of
/// `max_level`. The returned `Stats` are this search's.
pub(crate) fn solve(num_vars: usize, clauses: &[Vec<Lit>], max_work: u64, max_decisions: u64, max_level: usize) -> (Answer, Stats) {
    solve_logged(num_vars, clauses, max_work, max_decisions, max_level, None)
}

/// As [`solve`], and when `log` is given every learned clause is appended to it in the order it was learned: the lemma sequence of a
/// reverse-unit-propagation refutation, checked by [`crate::drup`], which shares no code with this module. Learned clauses are never deleted
/// here, so each lemma is implied by unit propagation over the input plus the lemmas before it.
pub(crate) fn solve_logged(
    num_vars: usize,
    clauses: &[Vec<Lit>],
    max_work: u64,
    max_decisions: u64,
    max_level: usize,
    mut log: Option<&mut Vec<Vec<Lit>>>,
) -> (Answer, Stats) {
    let n = num_vars;
    let mut s = Cdcl {
        n,
        clauses: Vec::new(),
        learnt_from: 0,
        watches: alloc::vec![Vec::new(); 2 * n],
        assign: alloc::vec![UNDEF; n],
        level: alloc::vec![0; n],
        reason: alloc::vec![None; n],
        trail: Vec::new(),
        lim: Vec::new(),
        qhead: 0,
        act: alloc::vec![0.0; n],
        inc: 1.0,
        phase: alloc::vec![false; n],
        heap: Heap::new(n),
        seen: alloc::vec![false; n],
        work: 0,
        stats: Stats::default(),
    };
    let _ = s.n;
    // load: drop tautologies and duplicate literals; an empty clause is UNSAT; units are enqueued at level 0
    let mut units: Vec<usize> = Vec::new();
    for c in clauses {
        let mut lits: Vec<usize> = c.iter().map(|l| code(*l)).collect();
        lits.sort_unstable();
        lits.dedup();
        if lits.windows(2).any(|w| w[0] >> 1 == w[1] >> 1) {
            continue; // x or not x
        }
        match lits.len() {
            0 => return (Answer::Unsat, s.stats),
            1 => units.push(lits[0]),
            _ => {
                s.clauses.push(lits);
                let ci = s.clauses.len() - 1;
                s.attach(ci);
            }
        }
    }
    s.learnt_from = s.clauses.len();
    for u in units {
        match s.value(u) {
            0 => return (Answer::Unsat, s.stats),
            1 => {}
            _ => s.enqueue(u, None),
        }
    }
    let act0 = alloc::vec![0.0f64; n];
    for v in 0..n {
        s.heap.insert(v, &act0);
    }
    if let Prop::Conflict(_) = s.propagate() {
        return (Answer::Unsat, s.stats);
    }
    let mut restarts = 0u64;
    let mut conflicts_in_run = 0u64;
    let mut run_limit = 100 * Cdcl::luby(0);
    loop {
        if s.work >= max_work {
            return (Answer::Unknown { reason: "work budget exhausted", decisions: s.stats.decisions }, s.stats);
        }
        match s.propagate() {
            Prop::Conflict(ci) => {
                s.stats.conflicts += 1;
                conflicts_in_run += 1;
                if s.lim.is_empty() {
                    return (Answer::Unsat, s.stats);
                }
                let (learnt, bt) = s.analyze(ci);
                if let Some(l) = log.as_deref_mut() {
                    l.push(learnt.iter().map(|&c| Lit(c as u32)).collect());
                }
                s.backjump(bt);
                if learnt.len() == 1 {
                    s.enqueue(learnt[0], None);
                } else {
                    let asserting = learnt[0];
                    s.clauses.push(learnt);
                    let ci = s.clauses.len() - 1;
                    s.attach(ci);
                    s.enqueue(asserting, Some(ci));
                }
                s.inc /= 0.95;
            }
            Prop::Ok => {
                if conflicts_in_run >= run_limit {
                    restarts += 1;
                    conflicts_in_run = 0;
                    run_limit = 100 * Cdcl::luby(restarts);
                    s.backjump(0);
                    continue;
                }
                if s.stats.decisions >= max_decisions {
                    return (Answer::Unknown { reason: "decision budget exhausted", decisions: s.stats.decisions }, s.stats);
                }
                // pick the most active unassigned variable
                let mut pick = None;
                let act = core::mem::take(&mut s.act);
                while let Some(v) = s.heap.pop(&act) {
                    if s.assign[v] == UNDEF {
                        pick = Some(v);
                        break;
                    }
                }
                s.act = act;
                let Some(v) = pick else {
                    let values: Vec<bool> = s.assign.iter().map(|a| *a == 1).collect();
                    return (Answer::Sat(Model { values }), s.stats);
                };
                if s.lim.len() + 1 > max_level {
                    return (
                        Answer::Unknown { reason: "search depth ceiling reached -- deeper than the explicit search stack is allowed to grow", decisions: s.stats.decisions },
                        s.stats,
                    );
                }
                s.stats.decisions += 1;
                s.lim.push(s.trail.len());
                if s.lim.len() as u64 > s.stats.max_depth {
                    s.stats.max_depth = s.lim.len() as u64;
                }
                let c = (v << 1) | usize::from(!s.phase[v]);
                s.enqueue(c, None);
            }
        }
    }
}

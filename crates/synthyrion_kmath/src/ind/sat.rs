// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE SEARCH ENGINE** -- a conflict-driven clause-learning SAT solver. UNTRUSTED: it only has to find refutations; every one it finds is
//! re-verified by [`crate::ind::rup`] before anything is believed, and every model it finds is re-checked against the formula.
//!
//! The mode's obligations are arithmetic-heavy (64- and 128-bit adders, comparators, shifters in one query) and the `synthyrion_vsat` core, which is
//! deliberately simple and keeps every learned clause forever, spent most of its time dragging a database of 10^5 lemmas through propagation.
//! This solver is the standard modern shape, written for this mode:
//!
//! * two watched literals with a BLOCKER (a clause whose blocker is true is not even loaded);
//! * first-UIP learning with recursive clause MINIMISATION;
//! * VSIDS decisions from a binary heap, phase saving, Luby restarts;
//! * LBD-guided DATABASE REDUCTION: the worse half of the learned clauses is dropped from the solver now and then.
//!
//! Soundness of the proof it logs: every learned clause (minimised) is a resolvent of clauses present when it was learned, so it is implied by
//! unit propagation over the input plus the lemmas logged before it. Deleting a clause from THIS solver never invalidates that: the checker keeps
//! every lemma ever logged and deletions only remove premises the solver no longer uses.

use synthyrion_vsat::Lit;

/// What the search concluded.
pub enum SatResult {
    /// Satisfiable; `model[v]` is variable `v`'s value.
    Sat(Vec<bool>),
    /// Unsatisfiable; `proof` is the learned clauses in order (a reverse-unit-propagation refutation).
    Unsat(Vec<Vec<Lit>>),
    /// A budget ran out.
    Unknown(&'static str),
}

const NONE: u32 = u32::MAX;

struct Cl {
    lits: Vec<u32>,
    learnt: bool,
    lbd: u32,
    deleted: bool,
}

#[derive(Clone, Copy)]
struct Watch {
    cref: u32,
    blocker: u32,
}

fn code(l: Lit) -> u32 {
    l.var() << 1 | u32::from(l.is_negated())
}
fn neg(c: u32) -> u32 {
    c ^ 1
}
fn to_lit(c: u32) -> Lit {
    Lit::new(c >> 1, c & 1 == 0)
}

struct Solver {
    cls: Vec<Cl>,
    watches: Vec<Vec<Watch>>,
    /// value per LITERAL code: 1 true, -1 false, 0 undefined
    val: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    trail: Vec<u32>,
    lim: Vec<usize>,
    qhead: usize,
    act: Vec<f64>,
    inc: f64,
    phase: Vec<bool>,
    heap: Vec<u32>,
    pos: Vec<u32>,
    seen: Vec<u8>,
    nlearnt: usize,
    max_learnt: usize,
    proof: Vec<Vec<Lit>>,
    conflicts: u64,
}

impl Solver {
    fn lit_val(&self, l: u32) -> i8 {
        self.val[l as usize]
    }

    fn enqueue(&mut self, l: u32, reason: u32) {
        self.val[l as usize] = 1;
        self.val[neg(l) as usize] = -1;
        let v = (l >> 1) as usize;
        self.level[v] = self.lim.len() as u32;
        self.reason[v] = reason;
        self.trail.push(l);
    }

    fn attach(&mut self, cref: u32) {
        let (a, b) = (self.cls[cref as usize].lits[0], self.cls[cref as usize].lits[1]);
        self.watches[a as usize].push(Watch { cref, blocker: b });
        self.watches[b as usize].push(Watch { cref, blocker: a });
    }

    /// Propagate; `Some(cref)` is a conflicting clause.
    fn propagate(&mut self) -> Option<u32> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let falsified = neg(p);
            let mut ws = std::mem::take(&mut self.watches[falsified as usize]);
            let mut i = 0;
            let mut j = 0;
            let mut confl = None;
            while i < ws.len() {
                let w = ws[i];
                i += 1;
                if self.lit_val(w.blocker) == 1 {
                    ws[j] = w;
                    j += 1;
                    continue;
                }
                let ci = w.cref as usize;
                if self.cls[ci].deleted {
                    continue;
                }
                // the falsified literal goes to position 1
                if self.cls[ci].lits[0] == falsified {
                    self.cls[ci].lits.swap(0, 1);
                }
                let first = self.cls[ci].lits[0];
                if first != w.blocker && self.lit_val(first) == 1 {
                    ws[j] = Watch { cref: w.cref, blocker: first };
                    j += 1;
                    continue;
                }
                // find a replacement watch
                let mut found = false;
                for k in 2..self.cls[ci].lits.len() {
                    let lk = self.cls[ci].lits[k];
                    if self.lit_val(lk) != -1 {
                        self.cls[ci].lits.swap(1, k);
                        self.watches[lk as usize].push(Watch { cref: w.cref, blocker: first });
                        found = true;
                        break;
                    }
                }
                if found {
                    continue;
                }
                ws[j] = Watch { cref: w.cref, blocker: first };
                j += 1;
                if self.lit_val(first) == -1 {
                    confl = Some(w.cref);
                    while i < ws.len() {
                        ws[j] = ws[i];
                        j += 1;
                        i += 1;
                    }
                    break;
                }
                self.enqueue(first, w.cref);
            }
            ws.truncate(j);
            self.watches[falsified as usize] = ws;
            if confl.is_some() {
                self.qhead = self.trail.len();
                return confl;
            }
        }
        None
    }

    // ---- the activity heap ----
    fn heap_up(&mut self, mut i: usize) {
        let v = self.heap[i];
        while i > 0 {
            let p = (i - 1) / 2;
            if self.act[self.heap[p] as usize] >= self.act[v as usize] {
                break;
            }
            self.heap[i] = self.heap[p];
            self.pos[self.heap[i] as usize] = i as u32;
            i = p;
        }
        self.heap[i] = v;
        self.pos[v as usize] = i as u32;
    }
    fn heap_down(&mut self, mut i: usize) {
        let v = self.heap[i];
        loop {
            let l = 2 * i + 1;
            if l >= self.heap.len() {
                break;
            }
            let r = l + 1;
            let c = if r < self.heap.len() && self.act[self.heap[r] as usize] > self.act[self.heap[l] as usize] { r } else { l };
            if self.act[self.heap[c] as usize] <= self.act[v as usize] {
                break;
            }
            self.heap[i] = self.heap[c];
            self.pos[self.heap[i] as usize] = i as u32;
            i = c;
        }
        self.heap[i] = v;
        self.pos[v as usize] = i as u32;
    }
    fn heap_insert(&mut self, v: u32) {
        if self.pos[v as usize] != NONE {
            return;
        }
        self.pos[v as usize] = self.heap.len() as u32;
        self.heap.push(v);
        let i = self.heap.len() - 1;
        self.heap_up(i);
    }
    fn heap_pop(&mut self) -> Option<u32> {
        if self.heap.is_empty() {
            return None;
        }
        let top = self.heap[0];
        let last = self.heap.pop().expect("non-empty");
        self.pos[top as usize] = NONE;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last as usize] = 0;
            self.heap_down(0);
        }
        Some(top)
    }
    fn bump(&mut self, v: u32) {
        self.act[v as usize] += self.inc;
        if self.act[v as usize] > 1e100 {
            for a in self.act.iter_mut() {
                *a *= 1e-100;
            }
            self.inc *= 1e-100;
        }
        if self.pos[v as usize] != NONE {
            let i = self.pos[v as usize] as usize;
            self.heap_up(i);
        }
    }

    fn backjump(&mut self, to: usize) {
        if self.lim.len() <= to {
            return;
        }
        let start = self.lim[to];
        while self.trail.len() > start {
            let l = self.trail.pop().expect("non-empty");
            let v = l >> 1;
            self.phase[v as usize] = l & 1 == 0;
            self.val[l as usize] = 0;
            self.val[neg(l) as usize] = 0;
            self.reason[v as usize] = NONE;
            self.heap_insert(v);
        }
        self.lim.truncate(to);
        self.qhead = self.trail.len();
    }

    /// Is `l` implied by the other literals of the learned clause (marked in `seen`)? The standard recursive minimisation test.
    fn redundant(&mut self, l: u32, abstract_levels: u32, to_clear: &mut Vec<u32>) -> bool {
        let mut stack = vec![l];
        let top = to_clear.len();
        while let Some(p) = stack.pop() {
            let r = self.reason[(p >> 1) as usize];
            debug_assert!(r != NONE);
            let lits = self.cls[r as usize].lits.clone();
            for &q in lits.iter().skip(1) {
                let v = (q >> 1) as usize;
                if self.seen[v] == 0 && self.level[v] > 0 {
                    if self.reason[v] != NONE && (abstract_levels & (1 << (self.level[v] & 31))) != 0 {
                        self.seen[v] = 1;
                        stack.push(q);
                        to_clear.push(q);
                    } else {
                        for &c in &to_clear[top..] {
                            self.seen[(c >> 1) as usize] = 0;
                        }
                        to_clear.truncate(top);
                        return false;
                    }
                }
            }
        }
        true
    }

    /// First-UIP analysis with minimisation: the learned clause (asserting literal first), the backjump level and its LBD.
    fn analyze(&mut self, mut confl: u32) -> (Vec<u32>, usize, u32) {
        let mut learnt: Vec<u32> = vec![0];
        let mut counter = 0usize;
        let mut p: u32 = NONE;
        let mut idx = self.trail.len();
        let cur = self.lim.len() as u32;
        loop {
            // a learned clause's reason keeps its implied literal at position 0
            let lits = self.cls[confl as usize].lits.clone();
            for &q in lits.iter() {
                if q == p {
                    continue;
                }
                let v = (q >> 1) as usize;
                if self.seen[v] == 0 && self.level[v] > 0 {
                    self.seen[v] = 1;
                    self.bump(v as u32);
                    if self.level[v] >= cur {
                        counter += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            loop {
                idx -= 1;
                if self.seen[(self.trail[idx] >> 1) as usize] != 0 {
                    break;
                }
            }
            let lit = self.trail[idx];
            self.seen[(lit >> 1) as usize] = 0;
            counter -= 1;
            if counter == 0 {
                learnt[0] = neg(lit);
                break;
            }
            p = lit;
            confl = self.reason[(lit >> 1) as usize];
        }
        // minimisation
        let mut abstract_levels = 0u32;
        for &q in learnt.iter().skip(1) {
            abstract_levels |= 1 << (self.level[(q >> 1) as usize] & 31);
        }
        let mut to_clear: Vec<u32> = learnt.clone();
        let mut out = vec![learnt[0]];
        #[allow(clippy::needless_range_loop)] // the index is used to address several parallel arrays at once
        for k in 1..learnt.len() {
            let q = learnt[k];
            if self.reason[(q >> 1) as usize] == NONE || !self.redundant(q, abstract_levels, &mut to_clear) {
                out.push(q);
            }
        }
        for &c in &to_clear {
            self.seen[(c >> 1) as usize] = 0;
        }
        let mut learnt = out;
        // backjump level: the highest level among the others, that literal second
        let mut bt = 0usize;
        if learnt.len() > 1 {
            let mut best = 1;
            for k in 1..learnt.len() {
                if self.level[(learnt[k] >> 1) as usize] > self.level[(learnt[best] >> 1) as usize] {
                    best = k;
                }
            }
            learnt.swap(1, best);
            bt = self.level[(learnt[1] >> 1) as usize] as usize;
        }
        // LBD: distinct decision levels
        let mut lv: Vec<u32> = learnt.iter().map(|&q| self.level[(q >> 1) as usize]).collect();
        lv.sort_unstable();
        lv.dedup();
        (learnt, bt, lv.len() as u32)
    }

    /// Drop the worse half of the learned clauses (high LBD first), never a clause that is currently a reason.
    fn reduce_db(&mut self) {
        let mut cand: Vec<(u32, u32)> = Vec::new(); // (lbd, cref)
        for (i, c) in self.cls.iter().enumerate() {
            if c.learnt && !c.deleted && c.lits.len() > 2 && c.lbd > 2 {
                let first = c.lits[0];
                let locked = self.lit_val(first) == 1 && self.reason[(first >> 1) as usize] == i as u32;
                if !locked {
                    cand.push((c.lbd, i as u32));
                }
            }
        }
        cand.sort_unstable_by(|a, b| b.cmp(a));
        let drop = cand.len() / 2;
        for &(_, ci) in cand.iter().take(drop) {
            let c = &mut self.cls[ci as usize];
            c.deleted = true;
            c.lits = Vec::new();
            self.nlearnt -= 1;
        }
    }
}

fn luby(i: u64) -> u64 {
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

/// Solve `clauses` over `nvars` variables, giving up after `max_conflicts` conflicts.
pub fn solve(nvars: usize, clauses: &[Vec<Lit>], max_conflicts: u64) -> SatResult {
    let n = nvars;
    let mut s = Solver {
        cls: Vec::new(),
        watches: vec![Vec::new(); 2 * n],
        val: vec![0; 2 * n],
        level: vec![0; n],
        reason: vec![NONE; n],
        trail: Vec::new(),
        lim: Vec::new(),
        qhead: 0,
        act: vec![0.0; n],
        inc: 1.0,
        phase: vec![false; n],
        heap: Vec::new(),
        pos: vec![NONE; n],
        seen: vec![0; n],
        nlearnt: 0,
        max_learnt: 0,
        proof: Vec::new(),
        conflicts: 0,
    };
    let mut units: Vec<u32> = Vec::new();
    for c in clauses {
        let mut lits: Vec<u32> = c.iter().map(|&l| code(l)).collect();
        lits.sort_unstable();
        lits.dedup();
        if lits.windows(2).any(|w| w[0] >> 1 == w[1] >> 1) {
            continue;
        }
        match lits.len() {
            0 => return SatResult::Unsat(Vec::new()),
            1 => units.push(lits[0]),
            _ => {
                s.cls.push(Cl { lits, learnt: false, lbd: 0, deleted: false });
                let ci = (s.cls.len() - 1) as u32;
                s.attach(ci);
            }
        }
    }
    s.max_learnt = (s.cls.len() / 3).max(4000);
    for u in units {
        match s.lit_val(u) {
            -1 => return SatResult::Unsat(Vec::new()),
            1 => {}
            _ => s.enqueue(u, NONE),
        }
    }
    for v in 0..n as u32 {
        s.heap_insert(v);
    }
    if s.propagate().is_some() {
        return SatResult::Unsat(Vec::new());
    }
    let mut restarts = 0u64;
    let mut in_run = 0u64;
    let mut run_limit = 100 * luby(0);
    loop {
        match s.propagate() {
            Some(ci) => {
                s.conflicts += 1;
                in_run += 1;
                if s.lim.is_empty() {
                    return SatResult::Unsat(std::mem::take(&mut s.proof));
                }
                if s.conflicts > max_conflicts {
                    return SatResult::Unknown("conflict budget exhausted");
                }
                let (learnt, bt, lbd) = s.analyze(ci);
                s.proof.push(learnt.iter().map(|&c| to_lit(c)).collect());
                s.backjump(bt);
                if learnt.len() == 1 {
                    s.enqueue(learnt[0], NONE);
                } else {
                    let asserting = learnt[0];
                    s.cls.push(Cl { lits: learnt, learnt: true, lbd, deleted: false });
                    let ci = (s.cls.len() - 1) as u32;
                    s.attach(ci);
                    s.nlearnt += 1;
                    s.enqueue(asserting, ci);
                }
                s.inc /= 0.95;
            }
            None => {
                if in_run >= run_limit {
                    restarts += 1;
                    in_run = 0;
                    run_limit = 100 * luby(restarts);
                    s.backjump(0);
                    if s.nlearnt > s.max_learnt {
                        s.reduce_db();
                        s.max_learnt += s.max_learnt / 10 + 500;
                    }
                    continue;
                }
                let mut pick = None;
                while let Some(v) = s.heap_pop() {
                    if s.val[(v << 1) as usize] == 0 {
                        pick = Some(v);
                        break;
                    }
                }
                let Some(v) = pick else {
                    let model: Vec<bool> = (0..n).map(|v| s.val[v << 1] == 1).collect();
                    return SatResult::Sat(model);
                };
                s.lim.push(s.trail.len());
                let c = (v << 1) | u32::from(!s.phase[v as usize]);
                s.enqueue(c, NONE);
            }
        }
    }
}

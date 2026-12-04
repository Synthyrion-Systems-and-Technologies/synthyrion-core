// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-1 items (2) TIME PARTITIONING as the code enforces it and (4) SCHEDULER LIVENESS: a
//! bounded model check of the stride tier, driving the REAL pure functions
//! [`microkernel::stride_next`], [`microkernel::stride_advance`] and [`microkernel::stride_join`].
//!
//! # The property, stated as the code enforces it (read before modelling, rule 0-G)
//!
//! The frozen core schedules TASKS, not partitions. `Kernel::schedule_2tier` runs an admitted
//! real-time task first (EDF through `synthyrion_sched_rt::pick`); otherwise the best-effort tier picks by
//! stride: the runnable task with the smallest virtual `pass`, which then advances by
//! `STRIDE1 / weight`. There is **no per-partition time window and no budget-overrun enforcement** in
//! the core — that is a disclosed gap (see the crate's report), not something this module claims.
//!
//! What the stride tier must guarantee for anyone to rely on it is a BOUNDED WAIT: every runnable task
//! is dispatched within a bound fixed by the weights alone, independent of uptime. Here the bound is
//!
//! ```text
//! B_i = sum over every OTHER task j of ( floor(stride_i / stride_j) + 1 ),   stride_k = STRIDE1 / w_k
//! ```
//!
//! because every runnable pass sits in `[vtime, vtime + stride_k]`, so another task can be picked ahead
//! of `i` at most `floor(stride_i / stride_j) + 1` times (the `+ 1` covers the lower-index tie rule).
//!
//! This bound FAILED on the kernel as it stood on 2026-10-08: a task spawned with `pass: 0`, or woken
//! with the pass it had when it blocked, waited for nothing and starved everyone else for a window that
//! grew with uptime (measured: 500 and 1001 consecutive quanta at N = 1000). `stride_join` (Waldspurger &
//! Weihl's global-pass rule) is the fix, and this sweep is what proves it holds.
//!
//! # The domain, and its stated limit
//!
//! Up to [`MAX_TASKS`] tasks, weights in [`WEIGHTS`], every interleaving of four events — dispatch,
//! block(i), wake(i), spawn(w) — to depth [`DEPTH`], from every initial task set. States are de-duplicated
//! by their pass offsets RELATIVE TO `vtime` (the stride decision and the join rule are translation
//! invariant), so the sweep covers every distinct situation reachable within the depth. It is a
//! BOUNDED model check: `Proven` means "no trace of length <= DEPTH violates the bound", which is
//! printed with the depth, never rounded up to "for all time". The depth is chosen so that the measured
//! starvation (block, a few dispatches, wake) is reachable well inside it — see the planted-fault row.

use microkernel::{stride_advance, stride_join, stride_next, stride_spawn_pass, STRIDE1};
use std::collections::BTreeSet;

/// Most tasks in a modelled system.
pub const MAX_TASKS: usize = 3;
/// The weights a task may carry.
pub const WEIGHTS: [u64; 3] = [1, 2, 3];
/// Trace length bound.
pub const DEPTH: usize = 12;
/// Safety cap on distinct states, so a future change that explodes the space reports `Incomplete`.
pub const STATE_CAP: usize = 5_000_000;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Task {
    pass: u64,
    weight: u64,
    runnable: bool,
    /// Dispatches of OTHER tasks since this one last ran or became runnable.
    waited: u64,
}

#[derive(Clone, Debug)]
struct Sys {
    tasks: Vec<Task>,
    vtime: u64,
}

fn stride(w: u64) -> u64 {
    STRIDE1 / w.max(1)
}

/// The wait bound for task `i` in system `s` — fixed by the weights alone.
pub(crate) fn bound(weights: &[u64], i: usize) -> u64 {
    let si = stride(weights[i]);
    weights
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != i)
        .map(|(_, &wj)| si / stride(wj) + 1)
        .sum()
}

impl Sys {
    /// The de-duplication key: everything the future depends on, with passes made relative to `vtime`.
    fn key(&self) -> Vec<(i128, u64, bool, u64)> {
        self.tasks
            .iter()
            .map(|t| (t.pass as i128 - self.vtime as i128, t.weight, t.runnable, t.waited))
            .collect()
    }
    fn weights(&self) -> Vec<u64> {
        self.tasks.iter().map(|t| t.weight).collect()
    }
}

#[derive(Clone, Copy, Debug)]
enum Event {
    Dispatch,
    Block(usize),
    Wake(usize),
    Spawn(u64),
}

/// Apply one event. Returns `None` if it is not enabled; `Some(Err(witness))` if the bound broke.
fn apply(s: &Sys, e: Event) -> Option<Result<Sys, String>> {
    let mut n = s.clone();
    match e {
        Event::Dispatch => {
            let cands: Vec<(u64, u64, bool)> = n.tasks.iter().map(|t| (t.pass, t.weight, t.runnable)).collect();
            let i = stride_next(&cands)?; // REAL decision
            n.vtime = n.vtime.max(n.tasks[i].pass); // the kernel's vtime advance at dispatch
            n.tasks[i].pass = stride_advance(n.tasks[i].pass, n.tasks[i].weight); // REAL advance
            n.tasks[i].waited = 0;
            let w = n.weights();
            for j in 0..n.tasks.len() {
                if j != i && n.tasks[j].runnable {
                    n.tasks[j].waited += 1;
                    let b = bound(&w, j);
                    if n.tasks[j].waited > b {
                        return Some(Err(format!(
                            "task {j} (weight {}) runnable and passed over {} times, bound {b}",
                            n.tasks[j].weight, n.tasks[j].waited
                        )));
                    }
                }
            }
        }
        Event::Block(i) => {
            if i >= n.tasks.len() || !n.tasks[i].runnable {
                return None;
            }
            n.tasks[i].runnable = false;
            n.tasks[i].waited = 0;
        }
        Event::Wake(i) => {
            if i >= n.tasks.len() || n.tasks[i].runnable {
                return None;
            }
            n.tasks[i].pass = stride_join(n.tasks[i].pass, n.vtime); // REAL join rule
            n.tasks[i].runnable = true;
            n.tasks[i].waited = 0;
        }
        Event::Spawn(w) => {
            if n.tasks.len() >= MAX_TASKS {
                return None;
            }
            // REAL spawn rule, as `spawn_weighted` applies it (KM6-D4, 2026-10-09: one stride ahead of vtime).
            let pass = stride_spawn_pass(n.vtime, w);
            n.tasks.push(Task { pass, weight: w, runnable: true, waited: 0 });
        }
    }
    Some(Ok(n))
}

fn events() -> Vec<Event> {
    let mut v = vec![Event::Dispatch];
    for i in 0..MAX_TASKS {
        v.push(Event::Block(i));
        v.push(Event::Wake(i));
    }
    for w in WEIGHTS {
        v.push(Event::Spawn(w));
    }
    v
}

/// The outcome of the sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SchedProof {
    /// No trace of length <= `depth` broke the bound; `states` distinct states were explored.
    Proven { states: usize, depth: usize },
    /// A trace broke the bound. `trace` is the event sequence, `why` the violation.
    Refuted { trace: Vec<String>, why: String },
    /// The state cap was hit before the depth was exhausted — nothing proven.
    Incomplete { explored: usize },
}

/// **THE PROOF.** Every initial task set (1..=MAX_TASKS tasks, every weight combination, all runnable at
/// pass 0), every interleaving of the four events to `DEPTH`, the wait bound checked after every dispatch.
/// One de-duplication entry: the remaining depth and [`Sys::key`].
type SeenKey = (usize, Vec<(i128, u64, bool, u64)>);

pub fn prove_stride_liveness() -> SchedProof {
    let mut seen: BTreeSet<SeenKey> = BTreeSet::new();
    let mut frontier: Vec<(Sys, Vec<String>)> = Vec::new();
    for n in 1..=MAX_TASKS {
        let mut combos: Vec<Vec<u64>> = vec![vec![]];
        for _ in 0..n {
            combos = combos
                .into_iter()
                .flat_map(|c| WEIGHTS.iter().map(move |&w| { let mut d = c.clone(); d.push(w); d }))
                .collect();
        }
        for ws in combos {
            let tasks = ws.iter().map(|&w| Task { pass: 0, weight: w, runnable: true, waited: 0 }).collect();
            frontier.push((Sys { tasks, vtime: 0 }, vec![format!("start weights {ws:?}")]));
        }
    }
    let menu = events();
    for depth in 0..DEPTH {
        let mut next: Vec<(Sys, Vec<String>)> = Vec::new();
        for (s, trace) in &frontier {
            for &e in &menu {
                match apply(s, e) {
                    None => {}
                    Some(Err(why)) => {
                        let mut t = trace.clone();
                        t.push(format!("{e:?}"));
                        return SchedProof::Refuted { trace: t, why };
                    }
                    // keyed by remaining depth too: the same state with more steps left is a new obligation
                    Some(Ok(n)) if seen.insert((DEPTH - depth - 1, n.key())) => {
                        if seen.len() > STATE_CAP {
                            return SchedProof::Incomplete { explored: seen.len() };
                        }
                        let mut t = trace.clone();
                        t.push(format!("{e:?}"));
                        next.push((n, t));
                    }
                    Some(Ok(_)) => {}
                }
            }
        }
        frontier = next;
    }
    SchedProof::Proven { states: seen.len(), depth: DEPTH }
}

#[cfg(test)]
#[path = "sched_tests.rs"]
mod sched_tests;

/// The outcome of the real-time precedence sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RtProof {
    /// Every configuration dispatched as required; `configs` configurations checked.
    Proven { configs: usize },
    /// A configuration dispatched the wrong tier or the wrong task.
    Refuted { witness: String },
}

/// **TIME PARTITIONING BETWEEN TIERS, as the core enforces it** — driven through the REAL
/// `Kernel::schedule_2tier`. Two admitted real-time tasks (every pair of deadlines from {10, 20, 30}) and two
/// best-effort tasks, every runnable/blocked combination (16 per deadline pair): whenever ANY admitted
/// real-time task is runnable the dispatch is `RealTime`, and it is the runnable one with the earliest
/// absolute deadline (ties to the lower id, `synthyrion_sched_rt::pick`'s rule); only when none is runnable may a
/// best-effort task run; when nothing is runnable the core idles. Best-effort work can therefore never take
/// a quantum from a runnable real-time task.
#[allow(deprecated)] // `spawn_rt` / `spawn_weighted` are the reviewed unadmitted surfaces kernel tests use
pub fn prove_rt_precedence() -> RtProof {
    use microkernel::{Dispatch, Kernel};
    let deadlines = [10u64, 20, 30];
    let mut configs = 0usize;
    for &d0 in &deadlines {
        for &d1 in &deadlines {
            for mask in 0u32..16 {
                let mut k = Kernel::new();
                let rt = [k.spawn_rt(100, d0), k.spawn_rt(100, d1)];
                let be = [k.spawn_weighted(1), k.spawn_weighted(1)];
                let all = [rt[0], rt[1], be[0], be[1]];
                for (bit, id) in all.iter().enumerate() {
                    if mask & (1 << bit) == 0 {
                        k.set_blocked(*id);
                    }
                }
                configs += 1;
                let runnable = |bit: usize| mask & (1 << bit) != 0;
                let rt_ready: Vec<(u64, u64)> =
                    [(d0, rt[0]), (d1, rt[1])].into_iter().enumerate().filter(|(b, _)| runnable(*b)).map(|(_, x)| x).collect();
                let expect = if let Some(&(_, id)) = rt_ready.iter().min() {
                    Some(Dispatch::RealTime(id))
                } else if runnable(2) || runnable(3) {
                    None // some best-effort task; which one is the stride rule's business (V-545)
                } else {
                    Some(Dispatch::Idle)
                };
                let got = k.schedule_2tier();
                let ok = match expect {
                    Some(e) => got == e,
                    None => matches!(got, Dispatch::BestEffort(id) if be.contains(&id) && runnable(if id == be[0] { 2 } else { 3 })),
                };
                if !ok {
                    return RtProof::Refuted {
                        witness: format!("deadlines ({d0}, {d1}), runnable mask {mask:04b}: expected {expect:?}, dispatched {got:?}"),
                    };
                }
            }
        }
    }
    RtProof::Proven { configs }
}

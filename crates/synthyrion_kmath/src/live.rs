// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **LIVENESS OF THE FROZEN CORE** (KERNEL-MATH-3, VAL-CAP-C13, 2026-10-09): the first properties checked with
//! the temporal / fairness layer ([`crate::fair`]).
//!
//! * [`prove_stride_progress`] -- **every runnable task eventually runs** under the stride scheduler, driven by
//!   the REAL `microkernel::{stride_next, stride_advance, stride_join, stride_spawn_pass}`.
//! * [`prove_partition_progress`] -- the same under the time-partitioned scheduler, driven by the REAL
//!   `microkernel::partition_next`, for every task whose partition owns a window.
//!
//! # Fairness, stated (a liveness claim is only as good as its assumption)
//!
//! The ONLY fairness assumed is that the dispatcher ticks: `WF(dispatch)` -- if some task is runnable from some
//! point on, a dispatch eventually happens (whichever task it picks). Everything else is ADVERSARIAL and
//! unconstrained: any task may block, be woken, exit, or a new task may be spawned, in any order, forever. A
//! task that blocks or exits is no longer owed a quantum, so "eventually runs" means "eventually runs, or stops
//! being runnable" -- the persistence form [`crate::fair::never_stuck_forever`] checks.
//!
//! # The abstraction, and why it is exact
//!
//! Passes are stored RELATIVE to the virtual time their task joins at -- the system's `vtime`, or under time
//! partitioning the task's PARTITION's own virtual time (`Kernel::join_vtime`) -- so the graph is finite.
//! (Before KM6-D5 the partitioned kernel had ONE global `vtime`; a partition's passes drifted below it without
//! bound and this graph could not close: measured, 3,000,000 states, `Incomplete`.) That is exact for
//! these functions: `stride_next` compares passes, `stride_advance` adds a constant, `stride_join` takes a max
//! with `vtime` -- all invariant under shifting every pass and `vtime` by the same amount (away from `u64`
//! saturation, which a 2^20 stride reaches after 2^44 quanta). A BLOCKED task's pass is clamped at `vtime`
//! (relative 0) because the only thing that ever reads it again is the join on wake, `max(pass, vtime)`.
//!
//! First-party, std, no unsafe.

use std::collections::BTreeSet;

use microkernel::{partition_next, stride_advance, stride_join, stride_next, stride_spawn_pass, Candidate, Window};

use crate::fair::{action_set, never_stuck_forever, FairnessConstraint, LivenessOutcome, TemporalGraph};

/// Most tasks in a modelled system.
pub const LIVE_MAX_TASKS: usize = 3;
/// The weights a task may carry. Powers of two, so every stride divides `STRIDE1` exactly and the relative
/// passes live on a finite lattice. MEASURED 2026-10-09: with weights {1, 2, 3} (strides 1048576, 524288,
/// 349525 -- three strides of weight 3 are ONE short of weight 1's) the passes drift by single units and the
/// graph passed 3,000,000 states without closing. A domain is stated, never widened silently.
pub const LIVE_WEIGHTS: [u64; 3] = [1, 2, 4];
/// Distinct-state cap for one exploration; past it the answer is `Incomplete`.
pub const LIVE_STATE_CAP: usize = 3_000_000;

/// One task of the stride graph.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct LiveTask {
    /// Pass relative to `vtime` (see the module header). Signed: under time partitioning a runnable task's
    /// pass CAN fall below the global `vtime` (another partition advanced it), and clamping it would change
    /// the order inside its partition -- an unsound abstraction.
    pub(crate) pass: i64,
    pub(crate) weight: u64,
    pub(crate) runnable: bool,
    /// The partition the task runs in (0 for the unpartitioned stride graph).
    pub(crate) partition: u64,
}

/// One node: the tasks in id order, the WATCHED task (the one the obligation is about; `None` once it exited)
/// and, for the partitioned graph, the tick's offset in the major frame.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct LiveNode {
    pub(crate) tasks: Vec<LiveTask>,
    pub(crate) watched: Option<usize>,
    pub(crate) tick: u64,
}

// Action labels (< 64, see `fair::action_set`).
pub(crate) const DISPATCH_OTHER: u32 = 0;
pub(crate) const DISPATCH_WATCHED: u32 = 1;
pub(crate) const IDLE_TICK: u32 = 2;
pub(crate) const fn block(i: usize) -> u32 {
    3 + i as u32
}
pub(crate) const fn wake(i: usize) -> u32 {
    3 + (LIVE_MAX_TASKS + i) as u32
}
pub(crate) const fn spawn(k: usize) -> u32 {
    3 + (2 * LIVE_MAX_TASKS + k) as u32
}
pub(crate) const fn exit(i: usize) -> u32 {
    3 + (2 * LIVE_MAX_TASKS + LIVE_WEIGHTS.len() + i) as u32
}

/// The outcome of a progress proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProgressProof {
    /// Every fair run gives every runnable (eligible) task a quantum eventually. Over a graph of this size.
    Holds { states: usize, edges: usize },
    /// A fair run on which a runnable task never runs: the lasso, rendered.
    Starves { prefix: Vec<String>, cycle: Vec<String> },
    /// The graph exceeded [`LIVE_STATE_CAP`] -- nothing proven.
    Incomplete { explored: usize },
}

fn label(a: u32) -> String {
    let n = LIVE_MAX_TASKS as u32;
    let k = LIVE_WEIGHTS.len() as u32;
    match a {
        DISPATCH_OTHER => "dispatch(another task)".into(),
        DISPATCH_WATCHED => "dispatch(the watched task)".into(),
        IDLE_TICK => "idle tick".into(),
        x if x < 3 + n => format!("block(task {})", x - 3),
        x if x < 3 + 2 * n => format!("wake(task {})", x - 3 - n),
        x if x < 3 + 2 * n + k => format!("spawn(weight {})", LIVE_WEIGHTS[(x - 3 - 2 * n) as usize]),
        x => format!("exit(task {})", x - 3 - 2 * n - k),
    }
}

pub(crate) fn show(n: &LiveNode) -> String {
    let t: Vec<String> = n
        .tasks
        .iter()
        .enumerate()
        .map(|(i, t)| {
            format!(
                "{}{}w{} pass+{}{}",
                if n.watched == Some(i) { "*" } else { "" },
                if t.partition != 0 { format!("p{:#x} ", t.partition) } else { String::new() },
                t.weight,
                t.pass,
                if t.runnable { "" } else { " blocked" }
            )
        })
        .collect();
    format!("[{}] tick {}", t.join(", "), n.tick)
}

/// Re-base every pass of `partition` on its new virtual time (see the module header for why the blocked clamp
/// is exact). Each partition keeps its OWN virtual time (`Kernel::join_vtime`, KM6-D5), so a dispatch re-bases
/// only its own partition; the unpartitioned graph is the one-partition case.
fn rebase(n: &mut LiveNode, vt: i64, partition: u64) {
    for t in n.tasks.iter_mut().filter(|t| t.partition == partition) {
        t.pass -= vt;
        if !t.runnable {
            t.pass = t.pass.max(0);
        }
    }
}

/// Relative pass -> the `u64` the real functions take, and back. The real functions see `vtime` at
/// [`ORIGIN`], so a relative pass `p` is the absolute pass `ORIGIN + p` -- far from 0 and from saturation.
pub(crate) const ORIGIN: u64 = 1 << 40;
pub(crate) fn abs(p: i64) -> u64 {
    (ORIGIN as i64 + p) as u64
}
pub(crate) fn rel(p: u64) -> i64 {
    p as i64 - ORIGIN as i64
}

/// The environment's moves, shared by both graphs: block, wake, spawn (into `spawn_partitions`), exit.
fn environment(s: &LiveNode, spawn_partitions: &[u64], out: &mut Vec<(u32, LiveNode)>) {
    for i in 0..s.tasks.len() {
        let mut n = s.clone();
        if s.tasks[i].runnable {
            n.tasks[i].runnable = false;
            out.push((block(i), n));
        } else {
            // REAL join rule, relative coordinates: vtime is 0 here.
            n.tasks[i].pass = rel(stride_join(abs(n.tasks[i].pass), ORIGIN));
            n.tasks[i].runnable = true;
            out.push((wake(i), n));
        }
        let mut n = s.clone();
        n.tasks.remove(i);
        n.watched = match s.watched {
            Some(w) if w == i => None,
            Some(w) if w > i => Some(w - 1),
            other => other,
        };
        out.push((exit(i), n));
    }
    if s.tasks.len() < LIVE_MAX_TASKS {
        for (k, &w) in LIVE_WEIGHTS.iter().enumerate() {
            for &p in spawn_partitions {
                let mut n = s.clone();
                // REAL spawn rule (`Kernel::spawn_weighted` calls the same function), relative vtime 0.
                n.tasks.push(LiveTask { pass: rel(stride_spawn_pass(ORIGIN, w)), weight: w, runnable: true, partition: p });
                out.push((spawn(k), n));
            }
        }
    }
}

/// Every initial system: 1..=LIVE_MAX_TASKS tasks, every weight, every partition from `parts`, all runnable at
/// pass 0, and every choice of watched task.
fn initial(parts: &[u64]) -> Vec<LiveNode> {
    let mut out = Vec::new();
    let mut sets: Vec<Vec<LiveTask>> = vec![vec![]];
    for _ in 0..LIVE_MAX_TASKS {
        let mut grown = Vec::new();
        for s in &sets {
            for &w in &LIVE_WEIGHTS {
                for &p in parts {
                    let mut t = s.clone();
                    t.push(LiveTask { pass: 0, weight: w, runnable: true, partition: p });
                    grown.push(t);
                }
            }
        }
        for t in &grown {
            for w in 0..t.len() {
                out.push(LiveNode { tasks: t.clone(), watched: Some(w), tick: 0 });
            }
        }
        sets = grown;
    }
    out
}

fn verdict(g: &TemporalGraph<LiveNode>, eligible: &dyn Fn(&LiveNode, usize) -> bool) -> ProgressProof {
    let stuck = |s: &LiveNode| s.watched.is_some_and(|w| s.tasks[w].runnable && eligible(s, w));
    let release = |_: &LiveNode, a: u32, _: &LiveNode| a == DISPATCH_WATCHED;
    let fair = [FairnessConstraint::Weak(action_set(&[DISPATCH_OTHER, DISPATCH_WATCHED, IDLE_TICK]))];
    match never_stuck_forever(g, &stuck, &release, &fair) {
        LivenessOutcome::Holds { states, edges } => ProgressProof::Holds { states, edges },
        LivenessOutcome::Violated(l) => {
            let render = |steps: &[(usize, u32)]| -> Vec<String> {
                steps.iter().map(|&(v, a)| format!("{}  --{}-->", show(&g.states[v]), label(a))).collect()
            };
            ProgressProof::Starves { prefix: render(&l.prefix), cycle: render(&l.cycle) }
        }
    }
}

/// The stride model's step relation: every `(action, successor)` of `s` -- the dispatcher's one deterministic
/// move and every environment move. Shared by the liveness proof and the scheduler refinement.
pub(crate) fn stride_successors(s: &LiveNode) -> Vec<(u32, LiveNode)> {
    let mut out = Vec::new();
    let cands: Vec<(u64, u64, bool)> = s.tasks.iter().map(|t| (abs(t.pass), t.weight, t.runnable)).collect();
    if let Some(i) = stride_next(&cands) {
        // REAL decision and advance; `vtime = max(vtime, pass)` exactly as `schedule_weighted` /
        // `schedule_2tier` do it, then re-based.
        let mut n = s.clone();
        let vt = n.tasks[i].pass.max(0);
        n.tasks[i].pass = rel(stride_advance(abs(n.tasks[i].pass), n.tasks[i].weight));
        rebase(&mut n, vt, 0);
        out.push((if s.watched == Some(i) { DISPATCH_WATCHED } else { DISPATCH_OTHER }, n));
    }
    environment(s, &[0], &mut out);
    out
}

/// **STRIDE PROGRESS.** Every runnable task eventually runs (or stops being runnable), on every run of the
/// stride tier in which the dispatcher keeps ticking, whatever the other tasks do. See the module header.
pub fn prove_stride_progress() -> ProgressProof {
    match TemporalGraph::explore_temporal(initial(&[0]), stride_successors, LIVE_STATE_CAP) {
        Err(explored) => ProgressProof::Incomplete { explored },
        Ok(g) => verdict(&g, &|_, _| true),
    }
}

/// The time-partition schedules the partitioned graph is checked under: two partitions, every window layout of
/// one or two windows each of one or two ticks, plus a schedule that leaves partition B with NO window.
pub fn partition_schedules() -> Vec<Vec<Window>> {
    let (a, b) = (0x1_0000u64, 0x2_0000u64);
    let mut v = Vec::new();
    for ta in 1..=2u64 {
        for tb in 1..=2u64 {
            v.push(vec![Window { partition: a, ticks: ta }, Window { partition: b, ticks: tb }]);
        }
    }
    v.push(vec![Window { partition: a, ticks: 1 }, Window { partition: b, ticks: 1 }, Window { partition: a, ticks: 1 }]);
    v.push(vec![Window { partition: a, ticks: 2 }]);
    v
}

/// **PARTITIONED PROGRESS.** Under each schedule of [`partition_schedules`], every runnable task WHOSE
/// PARTITION OWNS A WINDOW eventually runs, on every run in which the timer keeps ticking. (A task whose
/// partition has no window never runs -- by design, the window is never lent -- and is not owed a quantum.)
/// Returns the first schedule's failure, or the total size of the graphs proven.
pub fn prove_partition_progress() -> ProgressProof {
    let (a, b) = (0x1_0000u64, 0x2_0000u64);
    let mut total = (0usize, 0usize);
    for sched in partition_schedules() {
        let owners: BTreeSet<u64> = sched.iter().map(|w| w.partition).collect();
        let sch = sched.clone();
        let succ = move |s: &LiveNode| partition_successors(&sch, &[a, b], s);
        match TemporalGraph::explore_temporal(initial(&[a, b]), succ, LIVE_STATE_CAP) {
            Err(explored) => return ProgressProof::Incomplete { explored },
            Ok(g) => match verdict(&g, &|s, w| owners.contains(&s.tasks[w].partition)) {
                ProgressProof::Holds { states, edges } => {
                    total.0 += states;
                    total.1 += edges;
                }
                other => return other,
            },
        }
    }
    ProgressProof::Holds { states: total.0, edges: total.1 }
}

/// The partitioned model's step relation under `sch`, spawning into `parts`. Shared by the liveness proof and
/// the scheduler refinement.
pub(crate) fn partition_successors(sch: &[Window], parts: &[u64], s: &LiveNode) -> Vec<(u32, LiveNode)> {
    let frame: u64 = sch.iter().map(|w| w.ticks).sum();
    let mut out = Vec::new();
    let cands: Vec<Candidate> = s
        .tasks
        .iter()
        .map(|t| Candidate { partition: t.partition, pass: abs(t.pass), weight: t.weight, runnable: t.runnable, rt_deadline: None })
        .collect();
    let mut n = s.clone();
    n.tick = (s.tick + 1) % frame.max(1);
    // REAL decision (`Kernel::schedule_partitioned` calls the same function).
    match partition_next(sch, s.tick, &cands) {
        Some(i) => {
            // `schedule_partitioned`: the dispatched task's PARTITION virtual time = max(it, pass).
            let vt = n.tasks[i].pass.max(0);
            n.tasks[i].pass = rel(stride_advance(abs(n.tasks[i].pass), n.tasks[i].weight));
            let part = n.tasks[i].partition;
            rebase(&mut n, vt, part);
            out.push((if s.watched == Some(i) { DISPATCH_WATCHED } else { DISPATCH_OTHER }, n));
        }
        None => out.push((IDLE_TICK, n)),
    }
    environment(s, parts, &mut out);
    out
}

#[cfg(test)]
#[path = "live_tests.rs"]
mod live_tests;

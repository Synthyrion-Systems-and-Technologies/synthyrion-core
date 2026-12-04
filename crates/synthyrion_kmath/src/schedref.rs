// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **SCHEDULER REFINEMENT** (KERNEL-MATH-3, 2026-10-09): the REAL `microkernel::Kernel` scheduler -- its
//! dispatch paths, its join sites (spawn, wake, placement), its exit -- refines the scheduler model whose
//! liveness rows V-556 / V-557 prove ([`crate::live`]'s step relations, built from the real pure decisions).
//!
//! # Why this is needed on top of the liveness rows
//!
//! The liveness model calls the real `stride_next` / `stride_advance` / `stride_join` / `stride_spawn_pass` /
//! `partition_next`, but the GLUE around them -- which virtual time a join reads, when `vtime` moves, what a
//! placement does to a pass, what exit removes -- is written in `Kernel` and is modelled, not called. The C6
//! method closes that gap here exactly as V-551 closes it for memory:
//!
//! 1. an **abstraction function** from the real kernel (read through `Kernel::stride_snapshot`, which exposes
//!    the RAW virtual times, never the join rule under test) to the model's node: every task's pass relative
//!    to its partition's virtual time (the system's while unpartitioned), a blocked task's clamped at 0
//!    (exact: only the join on wake reads it again), the tick's offset in the major frame;
//! 2. **forward simulation**: every concrete step -- a tick of the real dispatcher, `set_blocked`,
//!    `set_runnable`, a `Send` to a task (the IPC path's own join site), a real admitted spawn (placed into a
//!    box under partitioning), the `Exit` syscall --
//!    from every reachable state of the stated domain, must be one of the model's OWN steps with the same
//!    label (an idle tick of the unpartitioned dispatcher with nothing runnable is matched by no step and must
//!    change nothing).
//!
//! # The domain, stated
//!
//! [`SchedRefMode::Stride`]: unconfined tasks under `schedule_2tier`, starting from weights {1, 4}.
//! [`SchedRefMode::Partitioned`]: two real sandbox boxes, schedule [A: 1 tick, B: 1 tick], starting from a
//! weight-1 task in A and a weight-4 task in B. Up to [`crate::live::LIVE_MAX_TASKS`] tasks, weights from
//! [`crate::live::LIVE_WEIGHTS`], every operation sequence breadth first to [`SCHEDREF_DEPTH`].
//!
//! First-party, std, no unsafe.

use synthyrion_sandbox::KernelPlace;
use std::collections::BTreeSet;

use synthyrion_abi::{SealedRequest, Syscall};
use synthyrion_caps::Rights;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use microkernel::{Dispatch, Kernel, Window};

use crate::live::{self, LiveNode, LiveTask, LIVE_MAX_TASKS, LIVE_WEIGHTS};

/// Breadth-first depth of the sweep.
pub const SCHEDREF_DEPTH: usize = 8;
/// Safety cap on distinct concrete states; past it the sweep is `Incomplete`.
pub const SCHEDREF_CAP: usize = 400_000;

/// The model's partitions (the real box roots are mapped onto these by index).
const MODEL_PARTS: [u64; 2] = [0x1_0000, 0x2_0000];

/// The two task-spawning paths with a weight, supplied by the caller (the genuine admission grants are a
/// dev-only fixture): a CONFINED task (parked until placed) and an UNCONFINED first-party task.
#[derive(Clone, Copy)]
pub struct WeightedSpawners {
    pub confined: fn(&mut Kernel, u64) -> u64,
    pub unconfined: fn(&mut Kernel, u64) -> u64,
    /// The capability-minting secret of the model-check kernel. The CALLER supplies it (a test passes a literal): no literal secret sits on a shipping path.
    pub secret: [u8; 64],
}

/// Which scheduler the sweep drives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SchedRefMode {
    Stride,
    Partitioned,
}

/// One concrete operation; task indices are positions in id order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SchedOp {
    Tick,
    Block(usize),
    Wake(usize),
    /// Spawn a task of weight `LIVE_WEIGHTS[weight]`; under partitioning, placed into box `part`.
    Spawn { weight: usize, part: usize },
    Exit(usize),
    /// Another task `Send`s a message to task `i` -- the IPC path's OWN join site: a blocked receiver is woken
    /// (the model's wake), a runnable one only gains a queued message (no scheduler change at all).
    Deliver(usize),
}

/// The label of a concrete step that must change nothing the scheduler model sees.
const STUTTER: u32 = 63;

/// The outcome of the sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SchedRefProof {
    /// Every concrete step from every reachable state was one of the model's own steps.
    Refines { states: usize, steps: usize, depth: usize },
    /// A concrete step the model does not allow -- a real finding.
    NonRefining { trace: Vec<SchedOp>, op: SchedOp, before: String, after: String, why: String },
    /// The sweep did not finish -- nothing proven.
    Incomplete { why: String },
}

struct World {
    k: Kernel,
    _sb: Sandboxer,
    boxes: Vec<SessionBox>,
    roots: Vec<u64>,
    ticks: u64,
    mode: SchedRefMode,
    sp: WeightedSpawners,
}

const RES: ResourceCap = ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 };
const SCHEDULE_TICKS: [u64; 2] = [1, 1];

/// The model arena of the lean worlds (SUITE-SPEED-5): the smallest legal arena plus room for the boxes' address-space roots and tables. The sweep's operations are asserted to touch
/// no frame (`explore_scheduler_refinement` checks `frames_in_use` around every step), so this only has to hold what `build_in` itself allocates; the default arena (65,536 frames)
/// allocated and filled ~5 MiB of per-frame columns on EVERY build, 55% of a step.
const LEAN_ARENA_FRAMES: usize = microkernel::MIN_MODEL_ARENA_FRAMES + 512;

fn build(mode: SchedRefMode, sp: WeightedSpawners) -> World {
    build_in(mode, sp, false)
}

fn build_in(mode: SchedRefMode, sp: WeightedSpawners, lean: bool) -> World {
    let mut k = if lean { Kernel::with_secret_and_arena(sp.secret, LEAN_ARENA_FRAMES) } else { Kernel::with_secret(sp.secret) };
    let mut sb = Sandboxer::new(DirId(1));
    let mut boxes = Vec::new();
    let mut roots = Vec::new();
    match mode {
        SchedRefMode::Stride => {
            (sp.unconfined)(&mut k, 1);
            (sp.unconfined)(&mut k, 4);
        }
        SchedRefMode::Partitioned => {
            for _ in 0..2 {
                let b = sb.open_session(&[Permission::Storage], &[Permission::Storage], RES);
                roots.push(b.aspace_root());
                boxes.push(b);
            }
            for (part, w) in [(0usize, 1u64), (1, 4)] {
                let id = (sp.confined)(&mut k, w);
                let placed = boxes[part].placement().map(|p| k.place(id, &p)).unwrap_or(false);
                assert!(placed, "FIXTURE: a confined task must be placed in a live box");
            }
            let sched = roots.iter().zip(SCHEDULE_TICKS).map(|(&partition, ticks)| Window { partition, ticks }).collect();
            assert!(k.set_partition_schedule(sched), "FIXTURE: the schedule installs");
        }
    }
    World { k, _sb: sb, boxes, roots, ticks: 0, mode, sp }
}

/// **THE ABSTRACTION FUNCTION.** `Err` names a concrete state the model cannot represent.
fn alpha(w: &World) -> Result<LiveNode, String> {
    let (vtime, pvtimes, tasks) = w.k.stride_snapshot();
    let mut out = Vec::new();
    for (id, pass, weight, runnable, partition) in tasks {
        let (base, part) = match w.mode {
            SchedRefMode::Stride => (vtime, 0),
            SchedRefMode::Partitioned => {
                let Some(i) = w.roots.iter().position(|&r| r == partition) else {
                    return Err(format!("task {id} runs in partition {partition:#x}, which is no box of the domain"));
                };
                let Some(&(_, pv)) = pvtimes.iter().find(|(p, _)| *p == partition) else {
                    return Err(format!("partition {partition:#x} has no virtual time of its own"));
                };
                (pv, MODEL_PARTS[i])
            }
        };
        let mut rel = pass as i64 - base as i64;
        if !runnable {
            rel = rel.max(0);
        }
        out.push(LiveTask { pass: rel, weight, runnable, partition: part });
    }
    let frame: u64 = SCHEDULE_TICKS.iter().sum();
    let tick = if w.mode == SchedRefMode::Partitioned { w.ticks % frame } else { 0 };
    Ok(LiveNode { tasks: out, watched: None, tick })
}

fn model_successors(mode: SchedRefMode, s: &LiveNode) -> Vec<(u32, LiveNode)> {
    match mode {
        SchedRefMode::Stride => live::stride_successors(s),
        SchedRefMode::Partitioned => {
            let sched: Vec<Window> =
                MODEL_PARTS.iter().zip(SCHEDULE_TICKS).map(|(&partition, ticks)| Window { partition, ticks }).collect();
            live::partition_successors(&sched, &MODEL_PARTS, s)
        }
    }
}

/// Apply one operation. `None` = not issuable here (mirrors the model's enabledness).
fn apply(w: &mut World, op: SchedOp) -> Option<Option<u32>> {
    let snap = w.k.stride_snapshot().2;
    let n = snap.len();
    let ids: Vec<u64> = snap.iter().map(|t| t.0).collect();
    Some(match op {
        SchedOp::Tick => {
            let d = match w.mode {
                SchedRefMode::Stride => w.k.schedule_2tier(),
                SchedRefMode::Partitioned => {
                    w.ticks += 1;
                    w.k.schedule_partitioned()
                }
            };
            match d {
                Dispatch::BestEffort(_) | Dispatch::RealTime(_) => Some(live::DISPATCH_OTHER),
                Dispatch::Idle if w.mode == SchedRefMode::Partitioned => Some(live::IDLE_TICK),
                Dispatch::Idle => None, // a stutter: must change nothing, and the model must have no dispatch
            }
        }
        SchedOp::Block(i) if i < n && snap[i].3 => {
            w.k.set_blocked(ids[i]);
            Some(live::block(i))
        }
        SchedOp::Wake(i) if i < n && !snap[i].3 => {
            w.k.set_runnable(ids[i]);
            Some(live::wake(i))
        }
        SchedOp::Spawn { weight, part } if n < LIVE_MAX_TASKS => {
            let wt = LIVE_WEIGHTS[weight];
            match w.mode {
                SchedRefMode::Stride => {
                    (w.sp.unconfined)(&mut w.k, wt);
                }
                SchedRefMode::Partitioned => {
                    let id = (w.sp.confined)(&mut w.k, wt);
                    let p = w.boxes[part].placement()?;
                    if !w.k.place(id, &p) {
                        return None;
                    }
                }
            }
            Some(live::spawn(weight))
        }
        SchedOp::Deliver(i) if i < n && n >= 2 => {
            let from = if i == 0 { ids[1] } else { ids[0] };
            let cap = w.k.sealed_endpoint_cap(ids[i], Rights::WRITE);
            let _ = w.k.syscall_sealed(from, SealedRequest { call: Syscall::Send, cap, args: [7, 0, 0, 0] });
            Some(if snap[i].3 { STUTTER } else { live::wake(i) })
        }
        SchedOp::Exit(i) if i < n => {
            let cap = w.k.sealed_task_cap(ids[i], Rights::EMPTY);
            let _ = w.k.syscall_sealed(ids[i], SealedRequest { call: Syscall::Exit, cap, args: [0; 4] });
            Some(live::exit(i))
        }
        _ => return None,
    })
}

fn menu(mode: SchedRefMode) -> Vec<SchedOp> {
    let mut v = vec![SchedOp::Tick];
    for i in 0..LIVE_MAX_TASKS {
        v.push(SchedOp::Block(i));
        v.push(SchedOp::Wake(i));
        v.push(SchedOp::Exit(i));
        v.push(SchedOp::Deliver(i));
    }
    let parts = if mode == SchedRefMode::Partitioned { 2 } else { 1 };
    for weight in 0..LIVE_WEIGHTS.len() {
        for part in 0..parts {
            v.push(SchedOp::Spawn { weight, part });
        }
    }
    v
}

/// The concrete observation states are deduplicated on: system vtime, partition vtimes, tasks (id dropped:
/// only the order matters), tick offset.
pub type SchedKey = (u64, Vec<(u64, u64)>, Vec<(u64, u64, u64, bool, u64)>, u64);

fn key(w: &World) -> SchedKey {
    let (v, p, t) = w.k.stride_snapshot();
    let t = t.into_iter().map(|(_, pass, wt, r, part)| (0, pass, wt, r, part)).collect();
    (v, p, t, w.ticks % SCHEDULE_TICKS.iter().sum::<u64>())
}

fn replay(trace: &[SchedOp], mode: SchedRefMode, sp: WeightedSpawners) -> World {
    replay_in(trace, mode, sp, false)
}

fn replay_in(trace: &[SchedOp], mode: SchedRefMode, sp: WeightedSpawners, lean: bool) -> World {
    let mut w = build_in(mode, sp, lean);
    for &op in trace {
        let _ = apply(&mut w, op);
    }
    w
}

/// **THE SWEEP.** See the module header.
///
/// SUITE-SPEED-5: each breadth-first level is explored by several threads on lean-arena worlds and merged IN FRONTIER ORDER, exactly as the IPC refinement sweep is
/// (`synthyrion_kmath::ipcref::explore_ipc_refinement`): the visited set, the step count, the frontier order and the FIRST divergence reported are those of the one-thread sweep
/// ([`explore_scheduler_refinement_reference`], the sweep as it was), pinned by a test at reduced depth.
pub fn prove_scheduler_refinement(mode: SchedRefMode, sp: WeightedSpawners) -> SchedRefProof {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).clamp(1, 16);
    explore_scheduler_refinement(mode, sp, SCHEDREF_DEPTH, threads).0
}

/// What a worker found for one frontier entry.
struct EntryOutcome {
    steps: usize,
    found: Vec<Found>,
}

enum Found {
    New { op: SchedOp, key: SchedKey },
    Stop(SchedRefProof),
}

/// The checks of one frontier entry: every operation of the menu, in menu order, each on a fresh lean world that replays the entry's trace first (the original loop body).
fn check_entry(mode: SchedRefMode, sp: WeightedSpawners, ops: &[SchedOp], visited: &BTreeSet<SchedKey>, trace: &[SchedOp]) -> EntryOutcome {
    let mut out = EntryOutcome { steps: 0, found: Vec::new() };
    for &op in ops {
        let mut w = replay_in(trace, mode, sp, true);
        let before = match alpha(&w) {
            Ok(s) => s,
            Err(why) => {
                out.found.push(Found::Stop(SchedRefProof::Incomplete { why }));
                return out;
            }
        };
        let used_before = w.k.frames_in_use();
        let Some(label) = apply(&mut w, op) else { continue };
        assert_eq!(w.k.frames_in_use(), used_before, "a scheduler step touches no frame (the lean arena is only sound while this holds)");
        out.steps += 1;
        let fail = |after: String, why: String| SchedRefProof::NonRefining {
            trace: trace.to_vec(),
            op,
            before: live::show(&before),
            after,
            why,
        };
        let after = match alpha(&w) {
            Ok(s) => s,
            Err(why) => {
                out.found.push(Found::Stop(fail(String::new(), why)));
                return out;
            }
        };
        let succ = model_successors(mode, &before);
        let matched = match label {
            Some(STUTTER) => after == before,
            Some(l) => succ.iter().any(|(a, s)| *a == l && *s == after),
            None => after == before && !succ.iter().any(|(a, _)| *a == live::DISPATCH_OTHER || *a == live::DISPATCH_WATCHED),
        };
        if !matched {
            let allowed: Vec<String> = succ.iter().filter(|(a, _)| Some(*a) == label).map(|(_, s)| live::show(s)).collect();
            out.found.push(Found::Stop(fail(live::show(&after), format!("NO MODEL STEP: the model allows [{}] for this label", allowed.join(" | ")))));
            return out;
        }
        let k = key(&w);
        if !visited.contains(&k) {
            out.found.push(Found::New { op, key: k });
        }
    }
    out
}

/// The sweep to `depth` on `threads` threads: the proof and the whole visited set. `threads == 1` runs everything on the calling thread, in the original order.
pub fn explore_scheduler_refinement(mode: SchedRefMode, sp: WeightedSpawners, depth: usize, threads: usize) -> (SchedRefProof, BTreeSet<SchedKey>) {
    let threads = threads.max(1);
    let w0 = build_in(mode, sp, true);
    if let Err(why) = alpha(&w0) {
        return (SchedRefProof::Incomplete { why: format!("the initial state has no abstraction: {why}") }, BTreeSet::new());
    }
    let mut visited = BTreeSet::new();
    visited.insert(key(&w0));
    let mut frontier: Vec<Vec<SchedOp>> = vec![vec![]];
    let mut steps = 0usize;
    let ops = menu(mode);
    for _ in 0..depth {
        let chunk = frontier.len().div_ceil(threads).max(1);
        let outcomes: Vec<EntryOutcome> = if threads == 1 || frontier.len() < 2 {
            frontier.iter().map(|t| check_entry(mode, sp, &ops, &visited, t)).collect()
        } else {
            let (visited_ref, ops_ref) = (&visited, &ops);
            std::thread::scope(|sc| {
                let handles: Vec<_> = frontier
                    .chunks(chunk)
                    .map(|part| sc.spawn(move || part.iter().map(|t| check_entry(mode, sp, ops_ref, visited_ref, t)).collect::<Vec<_>>()))
                    .collect();
                handles.into_iter().flat_map(|h| h.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload))).collect()
            })
        };
        // the merge: sequential, in frontier order, exactly the insertion order of the one-thread sweep
        let mut next = Vec::new();
        for (trace, outcome) in frontier.iter().zip(outcomes) {
            steps += outcome.steps;
            for found in outcome.found {
                match found {
                    Found::Stop(proof) => return (proof, visited),
                    Found::New { op, key } => {
                        if visited.insert(key) {
                            if visited.len() > SCHEDREF_CAP {
                                return (SchedRefProof::Incomplete { why: format!("more than {SCHEDREF_CAP} concrete states") }, visited);
                            }
                            let mut t = trace.clone();
                            t.push(op);
                            next.push(t);
                        }
                    }
                }
            }
        }
        frontier = next;
    }
    (SchedRefProof::Refines { states: visited.len(), steps, depth }, visited)
}

/// **THE REFERENCE**: the sweep exactly as it was before SUITE-SPEED-5 (one thread, a default-arena world rebuilt and the trace replayed for every step), kept as the oracle a test
/// pins [`explore_scheduler_refinement`] against. Slow by design; do not call it at [`SCHEDREF_DEPTH`].
pub fn explore_scheduler_refinement_reference(mode: SchedRefMode, sp: WeightedSpawners, depth: usize) -> (SchedRefProof, BTreeSet<SchedKey>) {
    let w0 = build(mode, sp);
    if let Err(why) = alpha(&w0) {
        return (SchedRefProof::Incomplete { why: format!("the initial state has no abstraction: {why}") }, BTreeSet::new());
    }
    let mut visited = BTreeSet::new();
    visited.insert(key(&w0));
    let mut frontier: Vec<Vec<SchedOp>> = vec![vec![]];
    let mut steps = 0usize;
    let ops = menu(mode);
    for _ in 0..depth {
        let mut next = Vec::new();
        for trace in &frontier {
            for &op in &ops {
                let mut w = replay(trace, mode, sp);
                let before = match alpha(&w) {
                    Ok(s) => s,
                    Err(why) => return (SchedRefProof::Incomplete { why }, visited),
                };
                let Some(label) = apply(&mut w, op) else { continue };
                steps += 1;
                let fail = |after: String, why: String| SchedRefProof::NonRefining {
                    trace: trace.clone(),
                    op,
                    before: live::show(&before),
                    after,
                    why,
                };
                let after = match alpha(&w) {
                    Ok(s) => s,
                    Err(why) => return (fail(String::new(), why), visited),
                };
                let succ = model_successors(mode, &before);
                let matched = match label {
                    Some(STUTTER) => after == before,
                    Some(l) => succ.iter().any(|(a, s)| *a == l && *s == after),
                    None => after == before && !succ.iter().any(|(a, _)| *a == live::DISPATCH_OTHER || *a == live::DISPATCH_WATCHED),
                };
                if !matched {
                    let allowed: Vec<String> = succ.iter().filter(|(a, _)| Some(*a) == label).map(|(_, s)| live::show(s)).collect();
                    return (fail(live::show(&after), format!("NO MODEL STEP: the model allows [{}] for this label", allowed.join(" | "))), visited);
                }
                let k = key(&w);
                if visited.insert(k) {
                    if visited.len() > SCHEDREF_CAP {
                        return (SchedRefProof::Incomplete { why: format!("more than {SCHEDREF_CAP} concrete states") }, visited);
                    }
                    let mut t = trace.clone();
                    t.push(op);
                    next.push(t);
                }
            }
        }
        frontier = next;
    }
    (SchedRefProof::Refines { states: visited.len(), steps, depth }, visited)
}

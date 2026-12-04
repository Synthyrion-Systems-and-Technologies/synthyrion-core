// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE IPC ENDPOINT MODEL, ITS REFINEMENT AND ITS LIVENESS** (KERNEL-MATH-3, 2026-10-09).
//!
//! V-546 (`crate::flow`) proves the capability rules of ONE `Send`/`Recv` at a time over every grant policy.
//! It does not say what SEQUENCES do: whether queued messages keep their order, whether a refused call ever
//! changes anything, what a revocation does to a cap already presented, what `Exit` does to a queue, whether
//! a delivery wakes its receiver. This module states the endpoint as a small model -- one FIFO queue per
//! task -- and checks:
//!
//! 1. **REFINEMENT** ([`prove_ipc_refinement`]): the REAL `Kernel::syscall_sealed` Send / Recv / Exit and
//!    `revoke_object_caps`, over every operation sequence of the stated domain, are each one of the model's
//!    steps -- the abstract state (every live task's queue, read through `Kernel::inbox_snapshot`, and its
//!    runnable bit) AND the returned `SysResult` must match;
//! 2. **LIVENESS** ([`prove_message_delivery`], over the model's own graph, with [`crate::fair`]): every
//!    message whose `Send` returned `Ok` is eventually received by its addressee, or BOUNCED back to its sender
//!    and read there as [`SysResult::Bounced`] -- assuming only that a task with a non-empty queue eventually
//!    calls `Recv` (weak fairness of each task's receive). Owner ruling RECOMMENDATIONS-ACCEPTED-1 (BOUNCE,
//!    lane KERNEL-NEXT, 2026-10-09): a receiver that exits with the message queued used to DISCARD it while the
//!    sender held an `Ok`; it now bounces it. The one case left is measured, not hidden: a sender that has
//!    itself exited cannot be told ([`message_delivery_without_the_orphan_clause`]).
//!
//! # The domain, stated
//!
//! Three unconfined tasks. Caps presented: freshly minted for the target with WRITE, READ or both; a cap
//! minted at boot for each target with both rights (stale once that target has been revoked); a cap from a
//! DIFFERENT kernel's authority (forged). Messages carry a small tag; a queue is offered new sends only while
//! it holds fewer than [`IPC_QUEUE_BOUND`] messages (the model's bound, so its graph is finite -- the kernel
//! itself has none). Every sequence breadth first to [`IPC_DEPTH`].
//!
//! First-party, std, no unsafe.

use std::collections::BTreeSet;

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::Kernel;

use crate::fair::{action_set, eventually, FairnessConstraint, LivenessOutcome, TemporalGraph};

/// Tasks in the model.
pub const IPC_TASKS: usize = 3;
/// Most messages a queue is offered while the domain is swept.
pub const IPC_QUEUE_BOUND: usize = 2;
/// Breadth-first depth of the refinement sweep.
pub const IPC_DEPTH: usize = 6;
/// Safety cap on distinct states.
pub const IPC_CAP: usize = 2_000_000;

/// The cap a `Send` or `Recv` presents.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum IpcCap {
    /// Minted now for the object, with these rights (READ = 1, WRITE = 2).
    Fresh(u32),
    /// Minted at boot for the object with READ|WRITE -- refused once the object has been revoked.
    Boot,
    /// Minted by another kernel's authority: never verifies.
    Forged,
}

/// One operation on the endpoint model.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum IpcOp {
    /// Task `from` sends message `tag` to task `to`'s endpoint, presenting `cap` for `to`.
    Send { from: usize, to: usize, cap: IpcCap, tag: u64 },
    /// Task `by` receives on endpoint `on`, presenting `cap` for `on`.
    Recv { by: usize, on: usize, cap: IpcCap },
    Exit(usize),
    Revoke(usize),
}

/// One queue entry: `(tag, Some(sender))` for a message sent to this task, `(tag, None)` for one of this task's
/// OWN messages bounced back to it (owner ruling BOUNCE).
pub type IpcEntry = (u64, Option<usize>);

/// The endpoint model's state: per task `None` once exited, else `(queue, runnable)`; and which objects have
/// been revoked at least once.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct IpcModelState {
    pub tasks: Vec<Option<(Vec<IpcEntry>, bool)>>,
    pub revoked: BTreeSet<usize>,
}

const READ: u32 = 1;
const WRITE: u32 = 2;

fn verifies(s: &IpcModelState, obj: usize, cap: IpcCap) -> Option<u32> {
    match cap {
        IpcCap::Fresh(r) => Some(r),
        // a REVOKED live object stales the boot capability (Denied); a DEAD object has no epoch slot, a revoke of it changes nothing, and its capability verifies and meets an empty id (Invalid): the kernel keeps its
        // revocation epochs in a bounded table with a slot per live object, and `revoke_object_caps` never creates one ('unreserved id: no-op').
        IpcCap::Boot if !s.revoked.contains(&obj) || matches!(s.tasks.get(obj), Some(None)) => Some(READ | WRITE),
        _ => None,
    }
}

/// **THE MODEL'S STEP**: the result the kernel must return and the state it must leave. `None` = the
/// operation is outside the model (a dead caller: the kernel is never asked to run a dead task).
pub fn ipc_step(s: &IpcModelState, op: IpcOp) -> Option<(SysResult, IpcModelState)> {
    let alive = |t: usize| s.tasks.get(t).is_some_and(|x| x.is_some());
    let mut n = s.clone();
    let r = match op {
        IpcOp::Send { from, to, cap, tag } => {
            if !alive(from) {
                return None;
            }
            match verifies(s, to, cap) {
                // Authority first (authorize_sealed): an unverifiable cap, or one without WRITE, is Denied.
                None => SysResult::Denied,
                Some(r) if r & WRITE == 0 => SysResult::Denied,
                // A dead target is Invalid -- nothing is queued anywhere.
                Some(_) if !alive(to) => SysResult::Invalid,
                Some(_) => {
                    if let Some(Some((q, runnable))) = n.tasks.get_mut(to) {
                        q.push((tag, Some(from)));
                        *runnable = true; // a delivery wakes its receiver
                    }
                    SysResult::Ok(0)
                }
            }
        }
        IpcOp::Recv { by, on, cap } => {
            if !alive(by) {
                return None;
            }
            match verifies(s, on, cap) {
                None => SysResult::Denied,
                Some(r) if r & READ == 0 => SysResult::Denied,
                // Owner-only: receiving on another task's endpoint is refused, granted READ or not.
                Some(_) if on != by => SysResult::Denied,
                Some(_) => match n.tasks.get_mut(by) {
                    Some(Some((q, _))) if !q.is_empty() => match q.remove(0) {
                        (tag, Some(_)) => SysResult::Ok(tag),
                        (tag, None) => SysResult::Bounced(tag),
                    },
                    _ => SysResult::WouldBlock,
                },
            }
        }
        IpcOp::Exit(t) => {
            if !alive(t) {
                return None;
            }
            // BOUNCE, NEVER DROP: every message still queued for `t` goes back, in order, to a live sender
            // (not `t` itself), waking it; `t`'s own pending bounces go with it.
            let queue = n.tasks[t].take().map(|(q, _)| q).unwrap_or_default();
            for (tag, from) in queue {
                let Some(from) = from.filter(|&f| f != t) else { continue };
                if let Some(Some((q, run))) = n.tasks.get_mut(from) {
                    q.push((tag, None));
                    *run = true;
                }
            }
            SysResult::Ok(0)
        }
        IpcOp::Revoke(t) => {
            n.revoked.insert(t);
            SysResult::Ok(0)
        }
    };
    Some((r, n))
}

/// Every operation of the refinement domain from `s` (tags are fresh: the next unused one).
fn ipc_menu(s: &IpcModelState, next_tag: u64) -> Vec<IpcOp> {
    let mut v = Vec::new();
    let caps = [IpcCap::Fresh(WRITE), IpcCap::Fresh(READ), IpcCap::Fresh(READ | WRITE), IpcCap::Boot, IpcCap::Forged];
    for from in 0..IPC_TASKS {
        if s.tasks[from].is_none() {
            continue;
        }
        for to in 0..IPC_TASKS {
            let room = s.tasks[to].as_ref().is_none_or(|(q, _)| q.len() < IPC_QUEUE_BOUND);
            if to != from && room {
                for cap in caps {
                    v.push(IpcOp::Send { from, to, cap, tag: next_tag });
                }
            }
            for cap in caps {
                v.push(IpcOp::Recv { by: from, on: to, cap });
            }
        }
        v.push(IpcOp::Exit(from));
    }
    for t in 0..IPC_TASKS {
        if !s.revoked.contains(&t) {
            v.push(IpcOp::Revoke(t));
        }
    }
    v
}

/// The task-spawning path (an unconfined first-party task), supplied by the caller.
pub type IpcSpawner = fn(&mut Kernel) -> u64;

struct IpcWorld {
    k: Kernel,
    ids: Vec<u64>,
    boot: Vec<SealedCap>,
    foreign: Kernel,
}

fn ipc_build(secret: [u8; 64], spawn: IpcSpawner) -> IpcWorld {
    let mut k = Kernel::with_secret(secret);
    let ids: Vec<u64> = (0..IPC_TASKS).map(|_| spawn(&mut k)).collect();
    let boot = ids.iter().map(|&t| k.sealed_endpoint_cap(t, Rights::READ.union(Rights::WRITE))).collect();
    // a DIFFERENT authority: the first byte flipped, so no capability of `k` verifies under it
    let mut other = secret;
    other[0] ^= 0xFF;
    let foreign = Kernel::with_secret(other);
    IpcWorld { k, ids, boot, foreign }
}

/// [`ipc_build`] on the smallest legal MODEL arena (`MIN_MODEL_ARENA_FRAMES`), for the sweep only (SUITE-SPEED-1). The sweep builds two kernels for every (state, operation) pair and the default model arena (65,536
/// frames) allocates and fills about 5 MiB of per-frame columns on EVERY build; the endpoint operations touch no frame. The arena is a configuration of the MODEL, as in `b13_objects`; the reference sweep below
/// still builds the default one, so a test can pin that this changes nothing.
fn ipc_build_lean(secret: [u8; 64], spawn: IpcSpawner) -> IpcWorld {
    // HEAPROW-INBOX unit 6: the world makes IPC_TASKS tasks before the hand-off, born in a boot-task reserve that lives INSIDE the lean arena: the arena is the smallest legal kernel plus exactly that reserve
    let mut k = Kernel::with_secret_model_boot_reserve(secret, microkernel::MIN_MODEL_ARENA_FRAMES + microkernel::boot_reserve_frames(IPC_TASKS), IPC_TASKS);
    let ids: Vec<u64> = (0..IPC_TASKS).map(|_| spawn(&mut k)).collect();
    let boot = ids.iter().map(|&t| k.sealed_endpoint_cap(t, Rights::READ.union(Rights::WRITE))).collect();
    let mut other = secret;
    other[0] ^= 0xFF;
    let foreign = Kernel::with_secret_and_arena_no_boot_reserve(other, microkernel::MIN_MODEL_ARENA_FRAMES); // the foreign kernel only mints capabilities: no task, no reserve
    IpcWorld { k, ids, boot, foreign }
}

fn cap_for(w: &IpcWorld, obj: usize, cap: IpcCap) -> SealedCap {
    let target = w.ids[obj];
    match cap {
        IpcCap::Fresh(r) => w.k.sealed_endpoint_cap(target, Rights::from_bits_truncate(r)),
        IpcCap::Boot => w.boot[obj],
        IpcCap::Forged => w.foreign.sealed_endpoint_cap(target, Rights::READ.union(Rights::WRITE)),
    }
}

fn ipc_apply(w: &mut IpcWorld, op: IpcOp) -> SysResult {
    match op {
        IpcOp::Send { from, to, cap, tag } => {
            let c = cap_for(w, to, cap);
            w.k.syscall_sealed(w.ids[from], SealedRequest { call: Syscall::Send, cap: c, args: [tag, 0, 0, 0] })
        }
        IpcOp::Recv { by, on, cap } => {
            let c = cap_for(w, on, cap);
            w.k.syscall_sealed(w.ids[by], SealedRequest { call: Syscall::Recv, cap: c, args: [0; 4] })
        }
        IpcOp::Exit(t) => {
            let c = w.k.sealed_task_cap(w.ids[t], Rights::EMPTY);
            w.k.syscall_sealed(w.ids[t], SealedRequest { call: Syscall::Exit, cap: c, args: [0; 4] })
        }
        IpcOp::Revoke(t) => {
            w.k.revoke_object_caps(w.ids[t]);
            SysResult::Ok(0)
        }
    }
}

/// **THE ABSTRACTION FUNCTION**: every task's queue (read, never consumed) and runnable bit; the revocation
/// history is the model's own (it is what the kernel's generation counter encodes).
fn ipc_alpha(w: &IpcWorld, revoked: &BTreeSet<usize>) -> IpcModelState {
    let run = w.k.stride_snapshot().2;
    let tasks = w
        .ids
        .iter()
        .map(|&id| {
            w.k.inbox_detail(id).map(|q| {
                // A sender id the model does not know reads as `usize::MAX`, which no model state holds -- so it
                // can only ever fail the comparison, never pass it.
                let q = q
                    .into_iter()
                    .map(|(from, m)| (m, from.map(|f| w.ids.iter().position(|&x| x == f).unwrap_or(usize::MAX))))
                    .collect();
                (q, run.iter().find(|t| t.0 == id).is_some_and(|t| t.3))
            })
        })
        .collect();
    IpcModelState { tasks, revoked: revoked.clone() }
}

/// The outcome of the IPC refinement sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IpcRefProof {
    Refines { states: usize, steps: usize, depth: usize },
    NonRefining { trace: Vec<IpcOp>, op: IpcOp, kernel: String, model: String },
    Incomplete { why: String },
}

/// **THE REFINEMENT SWEEP.** See the module header.
/// `secret` is the model-check kernel's capability-minting key; the caller says where it came from (a test passes a literal).
///
/// SUITE-SPEED-1: each breadth-first level is explored by several threads (the frontier is cut into contiguous chunks, one per thread) and merged IN FRONTIER ORDER, so the visited set, the step count, the frontier
/// order and the FIRST divergence reported are exactly those of the one-thread reference ([`explore_ipc_refinement_reference`]); a test pins that equality, and that a planted divergence is the same one.
pub fn prove_ipc_refinement(secret: [u8; 64], spawn: IpcSpawner) -> IpcRefProof {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).clamp(1, 16);
    explore_ipc_refinement(secret, spawn, IPC_DEPTH, threads).0
}

/// What one worker found for one frontier entry: for each operation of the menu that the model allows, either the divergence or the abstract state after it (only when that state was not already visited at the
/// start of the level: a state already visited can change nothing in the merge).
struct EntryOutcome {
    steps: usize,
    found: Vec<Found>,
}

enum Found {
    New { op: IpcOp, after: IpcModelState },
    Diverged(IpcRefProof),
}

/// The checks of one frontier entry: every model-allowed operation of its menu, in menu order, each on a freshly built world that replays the entry's trace first (the original loop body, unchanged in what it checks).
fn ipc_check_entry(
    secret: [u8; 64],
    spawn: IpcSpawner,
    visited: &BTreeSet<IpcModelState>,
    entry: &(Vec<IpcOp>, IpcModelState, u64),
) -> EntryOutcome {
    let (trace, s, tag) = entry;
    let mut out = EntryOutcome { steps: 0, found: Vec::new() };
    for op in ipc_menu(s, *tag) {
        let Some((want, model_after)) = ipc_step(s, op) else { continue };
        let mut w = ipc_build_lean(secret, spawn);
        let mut revoked = BTreeSet::new();
        for &o in trace {
            if let IpcOp::Revoke(t) = o {
                revoked.insert(t);
            }
            let _ = ipc_apply(&mut w, o);
        }
        let used_before = w.k.frames_in_use();
        let got = ipc_apply(&mut w, op);
        assert_eq!(w.k.frames_in_use(), used_before, "an IPC step touches no frame (the lean arena is only sound while this holds)");
        if let IpcOp::Revoke(t) = op {
            revoked.insert(t);
        }
        out.steps += 1;
        let after = ipc_alpha(&w, &revoked);
        if got != want || after != model_after {
            out.found.push(Found::Diverged(IpcRefProof::NonRefining {
                trace: trace.clone(),
                op,
                kernel: format!("{got:?} -> {after:?}"),
                model: format!("{want:?} -> {model_after:?}"),
            }));
            // the serial sweep stops at the first divergence, so nothing after it in this entry can matter
            return out;
        }
        if !visited.contains(&after) {
            out.found.push(Found::New { op, after });
        }
    }
    out
}

/// The refinement sweep to `depth` on `threads` threads: the proof and the whole visited set. `threads == 1` runs everything on the calling thread, in the original order.
pub fn explore_ipc_refinement(secret: [u8; 64], spawn: IpcSpawner, depth: usize, threads: usize) -> (IpcRefProof, BTreeSet<IpcModelState>) {
    let threads = threads.max(1);
    let w0 = ipc_build_lean(secret, spawn);
    let s0 = ipc_alpha(&w0, &BTreeSet::new());
    let mut visited: BTreeSet<IpcModelState> = BTreeSet::new();
    visited.insert(s0.clone());
    // (trace, abstract state, next tag)
    let mut frontier: Vec<(Vec<IpcOp>, IpcModelState, u64)> = vec![(vec![], s0, 1)];
    let mut steps = 0usize;
    for _ in 0..depth {
        let chunk = frontier.len().div_ceil(threads).max(1);
        let outcomes: Vec<EntryOutcome> = if threads == 1 || frontier.len() < 2 {
            frontier.iter().map(|e| ipc_check_entry(secret, spawn, &visited, e)).collect()
        } else {
            let visited_ref = &visited;
            std::thread::scope(|sc| {
                let handles: Vec<_> = frontier
                    .chunks(chunk)
                    .map(|part| sc.spawn(move || part.iter().map(|e| ipc_check_entry(secret, spawn, visited_ref, e)).collect::<Vec<_>>()))
                    .collect();
                handles.into_iter().flat_map(|h| h.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload))).collect()
            })
        };
        // the merge: sequential, in frontier order, exactly the insertion order of the one-thread sweep
        let mut next = Vec::new();
        for (entry, outcome) in frontier.iter().zip(outcomes) {
            steps += outcome.steps;
            for found in outcome.found {
                match found {
                    Found::Diverged(proof) => return (proof, visited),
                    Found::New { op, after } => {
                        if visited.insert(after.clone()) {
                            if visited.len() > IPC_CAP {
                                return (IpcRefProof::Incomplete { why: format!("more than {IPC_CAP} states") }, visited);
                            }
                            let mut t = entry.0.clone();
                            t.push(op);
                            let nt = if matches!(op, IpcOp::Send { .. }) { entry.2 + 1 } else { entry.2 };
                            next.push((t, after, nt));
                        }
                    }
                }
            }
        }
        frontier = next;
    }
    (IpcRefProof::Refines { states: visited.len(), steps, depth }, visited)
}

/// **THE REFERENCE**: the sweep exactly as it was before SUITE-SPEED-1 (one thread, one world rebuilt on the default model arena per step), kept so a test can pin that [`explore_ipc_refinement`] explores the same
/// set, counts the same steps and reports the same first divergence. It is slow by design; do not call it at [`IPC_DEPTH`].
pub fn explore_ipc_refinement_reference(secret: [u8; 64], spawn: IpcSpawner, depth: usize) -> (IpcRefProof, BTreeSet<IpcModelState>) {
    let w0 = ipc_build(secret, spawn);
    let s0 = ipc_alpha(&w0, &BTreeSet::new());
    let mut visited: BTreeSet<IpcModelState> = BTreeSet::new();
    visited.insert(s0.clone());
    // (trace, abstract state, next tag)
    let mut frontier: Vec<(Vec<IpcOp>, IpcModelState, u64)> = vec![(vec![], s0, 1)];
    let mut steps = 0usize;
    for _ in 0..depth {
        let mut next = Vec::new();
        for (trace, s, tag) in &frontier {
            for op in ipc_menu(s, *tag) {
                let Some((want, model_after)) = ipc_step(s, op) else { continue };
                let mut w = ipc_build(secret, spawn);
                let mut revoked = BTreeSet::new();
                for &o in trace {
                    if let IpcOp::Revoke(t) = o {
                        revoked.insert(t);
                    }
                    let _ = ipc_apply(&mut w, o);
                }
                let got = ipc_apply(&mut w, op);
                if let IpcOp::Revoke(t) = op {
                    revoked.insert(t);
                }
                steps += 1;
                let after = ipc_alpha(&w, &revoked);
                if got != want || after != model_after {
                    let proof = IpcRefProof::NonRefining {
                        trace: trace.clone(),
                        op,
                        kernel: format!("{got:?} -> {after:?}"),
                        model: format!("{want:?} -> {model_after:?}"),
                    };
                    return (proof, visited);
                }
                if visited.insert(after.clone()) {
                    if visited.len() > IPC_CAP {
                        return (IpcRefProof::Incomplete { why: format!("more than {IPC_CAP} states") }, visited);
                    }
                    let mut t = trace.clone();
                    t.push(op);
                    let nt = if matches!(op, IpcOp::Send { .. }) { tag + 1 } else { *tag };
                    next.push((t, after, nt));
                }
            }
        }
        frontier = next;
    }
    (IpcRefProof::Refines { states: visited.len(), steps, depth }, visited)
}

// ── LIVENESS over the model's own graph ──────────────────────────────────────────────────────────────────────

/// The watched message's fate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Fate {
    NotSent,
    Queued,
    Received,
    Refused,
    /// Its addressee exited with it queued and it was bounced: queued back at the sender, not yet read.
    BouncedPending,
    /// The sender read it back as `SysResult::Bounced`.
    BounceObserved,
    /// Its addressee exited with it queued while the sender was ALSO gone: nobody is left to tell.
    Orphaned,
    /// Its addressee exited with it queued, the sender is alive, and it did NOT come back -- a silent drop.
    Discarded,
}

const WATCHED: u64 = 1;
const OTHER: u64 = 2;
// Action labels: recv by task t = t; send = 8 + ...; everything else = 30+.
const IDLE: u32 = 40;
const fn recv_label(t: usize) -> u32 {
    t as u32
}

/// The delivery graph: from every live configuration, the watched message is sent once (task 0 to task 1,
/// with every cap kind), other messages fill queues up to the bound, receives use the owner's fresh READ
/// cap, any task may exit, any object may be revoked, and an always-enabled idle step makes every run
/// infinite.
fn delivery_graph() -> Result<TemporalGraph<(IpcModelState, Fate)>, usize> {
    let s0 = IpcModelState { tasks: vec![Some((vec![], true)); IPC_TASKS], revoked: BTreeSet::new() };
    let succ = |(s, fate): &(IpcModelState, Fate)| {
        let mut out = Vec::new();
        let push = |label: u32, op: IpcOp, out: &mut Vec<(u32, (IpcModelState, Fate))>| {
            if let Some((r, n)) = ipc_step(s, op) {
                let mut f = *fate;
                match op {
                    IpcOp::Send { tag: WATCHED, .. } => f = if r == SysResult::Ok(0) { Fate::Queued } else { Fate::Refused },
                    IpcOp::Recv { .. } if r == SysResult::Ok(WATCHED) => f = Fate::Received,
                    IpcOp::Recv { by: 0, .. } if r == SysResult::Bounced(WATCHED) => f = Fate::BounceObserved,
                    IpcOp::Exit(1) if f == Fate::Queued => {
                        f = match &n.tasks[0] {
                            None => Fate::Orphaned,
                            Some((q, _)) if q.contains(&(WATCHED, None)) => Fate::BouncedPending,
                            Some(_) => Fate::Discarded,
                        }
                    }
                    IpcOp::Exit(0) if f == Fate::BouncedPending => f = Fate::Orphaned,
                    _ => {}
                }
                out.push((label, (n, f)));
            }
        };
        if *fate == Fate::NotSent {
            for cap in [IpcCap::Fresh(WRITE), IpcCap::Fresh(READ), IpcCap::Boot, IpcCap::Forged] {
                push(10, IpcOp::Send { from: 0, to: 1, cap, tag: WATCHED }, &mut out);
            }
        }
        for from in 0..IPC_TASKS {
            for to in 0..IPC_TASKS {
                let room = s.tasks[to].as_ref().is_some_and(|(q, _)| q.len() < IPC_QUEUE_BOUND);
                if from != to && room {
                    push(20, IpcOp::Send { from, to, cap: IpcCap::Fresh(WRITE), tag: OTHER }, &mut out);
                }
            }
            if s.tasks[from].as_ref().is_some_and(|(q, _)| !q.is_empty()) {
                push(recv_label(from), IpcOp::Recv { by: from, on: from, cap: IpcCap::Fresh(READ) }, &mut out);
            }
            push(30, IpcOp::Exit(from), &mut out);
            if !s.revoked.contains(&from) {
                push(31, IpcOp::Revoke(from), &mut out);
            }
        }
        out.push((IDLE, (s.clone(), *fate)));
        out
    };
    TemporalGraph::explore_temporal(vec![(s0, Fate::NotSent)], succ, IPC_CAP)
}

/// The outcome of a delivery check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeliveryProof {
    Holds { states: usize, edges: usize },
    /// A fair run on which the message is neither received nor refused nor read back as bounced (nor orphaned,
    /// when that counts).
    Undelivered { prefix: Vec<String>, cycle: Vec<String> },
    Incomplete { explored: usize },
}

fn delivery(orphan_counts: bool) -> DeliveryProof {
    let g = match delivery_graph() {
        Ok(g) => g,
        Err(explored) => return DeliveryProof::Incomplete { explored },
    };
    // Once sent, the obligation is open until the fate settles. `NotSent` runs are not the property's concern
    // (nothing was sent), so they count as settled too.
    let settled = |(_, f): &(IpcModelState, Fate)| match f {
        Fate::Queued | Fate::BouncedPending | Fate::Discarded => false,
        Fate::Orphaned => orphan_counts,
        Fate::NotSent | Fate::Received | Fate::Refused | Fate::BounceObserved => true,
    };
    let fair: Vec<FairnessConstraint> =
        (0..IPC_TASKS).map(|t| FairnessConstraint::Weak(action_set(&[recv_label(t)]))).collect();
    let goal = |x: &(IpcModelState, Fate)| settled(x);
    // "eventually settled" from every state in which the watched message is queued: check from the
    // initial state, where the prefix may run through NotSent states (settled), so restart from each
    // Queued state instead -- every reachable Queued state becomes an initial node.
    let queued: Vec<usize> = (0..g.states.len()).filter(|&i| g.states[i].1 == Fate::Queued).collect();
    let mut from_queued = g.clone();
    from_queued.initial = queued;
    match eventually(&from_queued, &goal, &fair) {
        LivenessOutcome::Holds { states, edges } => DeliveryProof::Holds { states, edges },
        LivenessOutcome::Violated(l) => {
            let show = |steps: &[(usize, u32)]| -> Vec<String> {
                steps
                    .iter()
                    .map(|&(v, a)| format!("{:?} fate {:?} --{a}-->", from_queued.states[v].0.tasks, from_queued.states[v].1))
                    .collect()
            };
            DeliveryProof::Undelivered { prefix: show(&l.prefix), cycle: show(&l.cycle) }
        }
    }
}

/// **DELIVERY, as the kernel guarantees it.** Every message whose `Send` returned `Ok` is eventually received
/// by its addressee, or bounced back and read by its sender as `SysResult::Bounced` -- or, only if the sender
/// has itself exited, orphaned (nobody is left to tell) -- assuming only `WF(recv)` per task. A silent drop
/// (`Fate::Discarded`) never settles it.
pub fn prove_message_delivery() -> DeliveryProof {
    delivery(true)
}

/// **THE FORM WITHOUT THE ORPHAN CLAUSE, MEASURED** -- false, and only because a sender can exit: returned, not
/// asserted, so a test can pin that the one remaining counterexample is a message orphaned by its sender's own
/// exit (before the BOUNCE ruling it was any receiver's exit -- `Discarded`).
pub fn message_delivery_without_the_orphan_clause() -> DeliveryProof {
    delivery(false)
}

#[cfg(test)]
#[path = "ipcref_tests.rs"]
mod ipcref_tests;

/// **REPLAY ON THE REAL KERNEL** (SMP model, B15 / F23): build the real kernel with [`IPC_TASKS`] tasks and run `ops` on it in order. Returns the kernel's initial abstract state and,
/// for every operation, the `SysResult` it returned and the abstract state after it. The multi-core model's serial orders are checked against exactly this.
pub fn ipc_replay(secret: [u8; 64], spawn: IpcSpawner, ops: &[IpcOp]) -> (IpcModelState, Vec<(SysResult, IpcModelState)>) {
    let mut w = ipc_build_lean(secret, spawn);
    // SUITE-SPEED-5: the lean (minimal model arena) world is sound only because an IPC replay touches NO frame; that is asserted here, every time, so a replay that did
    // would fail loudly instead of running out of a small arena (or passing on a big one).
    let used0 = w.k.frames_in_use();
    let mut revoked = BTreeSet::new();
    let initial = ipc_alpha(&w, &revoked);
    let mut out = Vec::with_capacity(ops.len());
    for &op in ops {
        if let IpcOp::Revoke(t) = op {
            revoked.insert(t);
        }
        let r = ipc_apply(&mut w, op);
        out.push((r, ipc_alpha(&w, &revoked)));
    }
    assert_eq!(w.k.frames_in_use(), used0, "an IPC replay touches no frame (the lean arena is only sound while this holds)");
    (initial, out)
}

/// [`ipc_replay`] exactly as it was before SUITE-SPEED-5 (default model arena), kept as the ORACLE a test compares the lean replay against.
pub fn ipc_replay_reference(secret: [u8; 64], spawn: IpcSpawner, ops: &[IpcOp]) -> (IpcModelState, Vec<(SysResult, IpcModelState)>) {
    let mut w = ipc_build(secret, spawn);
    let mut revoked = BTreeSet::new();
    let initial = ipc_alpha(&w, &revoked);
    let mut out = Vec::with_capacity(ops.len());
    for &op in ops {
        if let IpcOp::Revoke(t) = op {
            revoked.insert(t);
        }
        let r = ipc_apply(&mut w, op);
        out.push((r, ipc_alpha(&w, &revoked)));
    }
    (initial, out)
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **SMP IN THE MODEL** (B15 / F23, owner ruling PARTIALS-FIRST-1, 2026-10-21): the kernel under a BIG KERNEL LOCK, on several cores, as a small model whose every
//! interleaving is explored, with the real single-core kernel then replayed in the serial order the model found.
//!
//! # What is modelled
//!
//! `N` cores each run a short SCRIPT of kernel operations (the IPC endpoint operations of [`crate::ipcref`]: Send, Recv, Revoke). One kernel entry is FOUR micro-steps:
//! `Acquire` (take the big lock), `Read` (take a snapshot of the kernel state: the read half of the operation), `Commit` (compute [`ipc_step`] on THAT SNAPSHOT and write the
//! result back as the kernel state: the write half) and `Release`. The micro-steps of different cores interleave in every possible way the lock discipline allows. Splitting the
//! operation into a read half and a write half is what makes a missing lock VISIBLE: a core that commits a result computed from a stale snapshot overwrites what another core
//! committed in between -- a LOST UPDATE, the data race in its simplest form (the QEMU and silicon `nolock` plants show it on real hardware: a counter of 20007 instead of 80000).
//!
//! # What is checked, at every micro-step of every interleaving
//!
//! * **I1 mutual exclusion**: at most one core is inside a kernel entry (holds the lock, or is between its first micro-step and its commit).
//! * **I2 serializability (no lost update)**: the kernel state equals the SERIAL replay of the committed operations in commit order, and each committed result equals the
//!   result that serial replay gives.
//! * **I3 message conservation** (the V-559 / V-546 line): every message whose Send returned Ok is, exactly once, either still queued or already received.
//! * **I4 per-sender FIFO**: the messages one core sent to one queue are still in send order there.
//!
//! At every TERMINAL state (all scripts done) the committed operations, in commit order, are REPLAYED ON THE REAL `Kernel` ([`serial_orders`] hands them out; the replay row lives in
//! `crates/microkernel/tests/kernel_math_smp.rs`, so an edit to the dispatcher stales it): every result and the final abstract state must match the model's. With the lock
//! discipline, every multi-core execution IS a serial execution, and the serial kernel is the one `ipcref` refines -- the multi-core claim reduces to the single-core one.
//!
//! # The claim, with its bounds (stated, never implied)
//!
//! Core counts and script lengths: 2 cores with scripts of 1..=3 operations each over a 5-operation menu (155 x 155 = 24,025 script pairs) and 3 cores with 1 operation each (125 script triples), i.e. 24,150 script combinations, measured 5,225,050 states and 385,300 distinct serial orders;
//! three tasks; core `c` runs as task `c`. The kernel is the endpoint model (queues, rights, revocation), NOT the scheduler, the capability space or the memory objects: those are
//! the next units. Not claimed: more than 3 cores, longer scripts, weak memory ordering (the model is sequentially consistent: the real lock's acquire/release is the ticket lock's
//! job, proven by `synthyrion_smp`'s host test and the QEMU/silicon runs, not here).
//!
//! # The plants (a [`Discipline`] other than `Correct`)
//!
//! `NoLock` (no acquire, no release), `EarlyRelease` (the lock is dropped between the read and the commit), `DoubleAcquire` (the acquire does not check that the lock is free).
//! Each must be CONVICTED by the invariants -- and `NoLock` and `EarlyRelease` also by the DATA invariants I2/I3 alone, with the mutual-exclusion check switched off, so the
//! conviction does not rest on the one check that mirrors the plant.
//!
//! First-party, std, no unsafe.

use std::collections::{BTreeMap, BTreeSet};

use synthyrion_abi::SysResult;

use crate::ipcref::{ipc_step, IpcCap, IpcModelState, IpcOp};

/// The cores of the 2-core sweep.
pub const SMP_CORES_2: usize = 2;
/// The cores of the 3-core sweep.
pub const SMP_CORES_3: usize = 3;
/// Longest script in the 2-core sweep.
pub const SMP_SCRIPT_MAX_2: usize = 3;
/// Safety cap on distinct states in one case.
pub const SMP_CASE_CAP: usize = 2_000_000;

/// How the cores use the big lock.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Discipline {
    /// Acquire, read, commit, release; the lock excludes.
    Correct,
    /// PLANT: no lock at all.
    NoLock,
    /// PLANT: the lock is released after the read and before the commit.
    EarlyRelease,
    /// PLANT: the acquire does not check that the lock is free.
    DoubleAcquire,
}

/// Which checks run (the data invariants always do).
#[derive(Clone, Copy, Debug)]
pub struct Checks {
    /// I1, the check that mirrors the lock itself.
    pub mutual_exclusion: bool,
}

const READ: u32 = 1;
const WRITE: u32 = 2;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Pc {
    Idle,
    Locked,
    Read(IpcModelState),
    Committed,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Core {
    next: usize,
    pc: Pc,
    held: bool,
}

/// A result in a form with a total order (the log is part of the explored state).
type Enc = (u8, u64);
fn enc(r: SysResult) -> Enc {
    match r {
        SysResult::Ok(n) => (0, n),
        SysResult::Denied => (1, 0),
        SysResult::Invalid => (2, 0),
        SysResult::WouldBlock => (3, 0),
        SysResult::Bounced(n) => (4, n),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct SmpState {
    k: IpcModelState,
    lock: Option<usize>,
    cores: Vec<Core>,
    /// Committed operations in commit order: (core, op, result).
    log: Vec<(usize, IpcOp, Enc)>,
}

/// One terminal execution: the committed operations in commit order with the results the model returned, and the final model state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terminal {
    pub ops: Vec<IpcOp>,
    pub results: Vec<SysResult>,
    pub final_state: IpcModelState,
}

/// What a sweep found.
#[derive(Clone, Debug)]
pub enum SmpOutcome {
    /// Every invariant held in every micro-step of every interleaving of every script combination of the stated domain.
    Holds { cases: usize, states: usize, terminals: Vec<Terminal> },
    /// An invariant failed: which, why, the scripts, and the micro-steps that led there.
    Violation { invariant: &'static str, detail: String, scripts: Vec<Vec<IpcOp>>, trace: Vec<String> },
}

fn dec(e: Enc) -> SysResult {
    match e.0 {
        0 => SysResult::Ok(e.1),
        1 => SysResult::Denied,
        2 => SysResult::Invalid,
        3 => SysResult::WouldBlock,
        _ => SysResult::Bounced(e.1),
    }
}

/// The model's initial kernel state for `tasks` tasks: every queue empty, every task runnable, nothing revoked. (The real kernel's own initial state is compared against it by the replay.)
pub fn initial_state(tasks: usize) -> IpcModelState {
    IpcModelState { tasks: (0..tasks).map(|_| Some((Vec::new(), true))).collect(), revoked: BTreeSet::new() }
}

fn menu(core: usize, tasks: usize) -> Vec<IpcOp> {
    // The five operations core `core` (task `core`) can be asked to run; tags are filled in per script position.
    let a = (core + 1) % tasks;
    let b = (core + 2) % tasks;
    vec![
        IpcOp::Send { from: core, to: a, cap: IpcCap::Fresh(WRITE), tag: 0 },
        IpcOp::Send { from: core, to: b, cap: IpcCap::Fresh(WRITE), tag: 0 },
        IpcOp::Recv { by: core, on: core, cap: IpcCap::Fresh(READ) },
        IpcOp::Send { from: core, to: a, cap: IpcCap::Forged, tag: 0 },
        IpcOp::Revoke(a),
    ]
}

fn with_tag(op: IpcOp, tag: u64) -> IpcOp {
    match op {
        IpcOp::Send { from, to, cap, .. } => IpcOp::Send { from, to, cap, tag },
        o => o,
    }
}

/// Every script of length `1..=max_len` over the core's menu, tags made unique (`100 * (core + 1) + position + 1`).
fn scripts_for(core: usize, tasks: usize, max_len: usize) -> Vec<Vec<IpcOp>> {
    let m = menu(core, tasks);
    let mut out: Vec<Vec<IpcOp>> = Vec::new();
    let mut frontier: Vec<Vec<IpcOp>> = vec![Vec::new()];
    for len in 1..=max_len {
        let mut next = Vec::new();
        for pre in &frontier {
            for op in &m {
                let mut s = pre.clone();
                s.push(with_tag(*op, 100 * (core as u64 + 1) + len as u64));
                next.push(s);
            }
        }
        out.extend(next.iter().cloned());
        frontier = next;
    }
    out
}

fn critical(c: &Core) -> bool {
    !matches!(c.pc, Pc::Idle)
}

/// The invariants of one state; `None` = all hold.
fn check(s: &SmpState, init: &IpcModelState, ck: Checks) -> Option<(&'static str, String)> {
    if ck.mutual_exclusion {
        let inside: Vec<usize> = s.cores.iter().enumerate().filter(|(_, c)| critical(c)).map(|(i, _)| i).collect();
        let holders: Vec<usize> = s.cores.iter().enumerate().filter(|(_, c)| c.held).map(|(i, _)| i).collect();
        if inside.len() > 1 || holders.len() > 1 {
            return Some(("I1 mutual exclusion", format!("cores {inside:?} are inside a kernel entry at once (lock holders {holders:?})")));
        }
    }
    // I2: serial replay of the committed operations
    let mut m = init.clone();
    for (core, op, res) in &s.log {
        match ipc_step(&m, *op) {
            Some((r, n)) => {
                if enc(r) != *res {
                    return Some(("I2 serializability", format!("core {core}'s {op:?} committed result {:?}, the serial replay gives {r:?}", dec(*res))));
                }
                m = n;
            }
            None => return Some(("I2 serializability", format!("core {core}'s {op:?} is not a step of the model at that point"))),
        }
    }
    if m != s.k {
        return Some(("I2 serializability", "lost update: the kernel state is not the serial replay of the committed operations".to_string()));
    }
    // I3: conservation of messages
    let mut sent: BTreeMap<u64, usize> = BTreeMap::new();
    let mut seen: BTreeMap<u64, usize> = BTreeMap::new();
    for (_, op, res) in &s.log {
        match (op, dec(*res)) {
            (IpcOp::Send { tag, .. }, SysResult::Ok(0)) => *sent.entry(*tag).or_default() += 1,
            (IpcOp::Recv { .. }, SysResult::Ok(t)) | (IpcOp::Recv { .. }, SysResult::Bounced(t)) => *seen.entry(t).or_default() += 1,
            _ => {}
        }
    }
    for (q, _) in s.k.tasks.iter().flatten() {
        for (tag, _) in q {
            *seen.entry(*tag).or_default() += 1;
        }
    }
    if sent != seen {
        return Some(("I3 conservation", format!("messages sent Ok {sent:?} are not exactly the queued-or-received ones {seen:?}")));
    }
    // I4: per-sender FIFO inside every queue
    for (q, _) in s.k.tasks.iter().flatten() {
        let mut last: BTreeMap<Option<usize>, u64> = BTreeMap::new();
        for (tag, from) in q {
            if let Some(prev) = last.insert(*from, *tag) {
                if prev > *tag {
                    return Some(("I4 per-sender FIFO", format!("tag {tag} from {from:?} is queued behind {prev}")));
                }
            }
        }
    }
    None
}

fn successors(s: &SmpState, scripts: &[Vec<IpcOp>], d: Discipline) -> Vec<(String, SmpState)> {
    let mut out = Vec::new();
    for (c, core) in s.cores.iter().enumerate() {
        let script = &scripts[c];
        match &core.pc {
            Pc::Idle if core.next < script.len() => {
                if d == Discipline::NoLock {
                    let mut n = s.clone();
                    n.cores[c].pc = Pc::Read(s.k.clone());
                    out.push((format!("core {c} reads (no lock)"), n));
                } else if d == Discipline::DoubleAcquire || s.lock.is_none() {
                    let mut n = s.clone();
                    n.lock = Some(c);
                    n.cores[c].held = true;
                    n.cores[c].pc = Pc::Locked;
                    out.push((format!("core {c} acquires"), n));
                }
            }
            Pc::Locked => {
                let mut n = s.clone();
                n.cores[c].pc = Pc::Read(s.k.clone());
                out.push((format!("core {c} reads"), n));
            }
            Pc::Read(snap) => {
                // the write half: the result is computed from the SNAPSHOT taken at the read
                if let Some((r, new)) = ipc_step(snap, script[core.next]) {
                    let mut n = s.clone();
                    n.k = new;
                    n.log.push((c, script[core.next], enc(r)));
                    n.cores[c].pc = Pc::Committed;
                    out.push((format!("core {c} commits {:?}", script[core.next]), n));
                }
                if d == Discipline::EarlyRelease && core.held {
                    let mut n = s.clone();
                    n.lock = None;
                    n.cores[c].held = false;
                    out.push((format!("core {c} releases EARLY (before its commit)"), n));
                }
            }
            Pc::Committed => {
                let mut n = s.clone();
                if n.cores[c].held {
                    n.lock = None;
                    n.cores[c].held = false;
                }
                n.cores[c].next += 1;
                n.cores[c].pc = Pc::Idle;
                out.push((format!("core {c} releases"), n));
            }
            Pc::Idle => {}
        }
    }
    out
}

fn done(s: &SmpState, scripts: &[Vec<IpcOp>]) -> bool {
    s.cores.iter().enumerate().all(|(c, k)| k.next >= scripts[c].len() && matches!(k.pc, Pc::Idle))
}

/// Explore every interleaving of one script combination. `Err` = the first violation with its trace.
fn explore_case(
    scripts: &[Vec<IpcOp>],
    tasks: usize,
    d: Discipline,
    ck: Checks,
    terminals: &mut BTreeSet<Vec<(IpcOp, Enc)>>,
    finals: &mut BTreeMap<Vec<(IpcOp, Enc)>, IpcModelState>,
) -> Result<usize, (&'static str, String, Vec<String>)> {
    let init = initial_state(tasks);
    let start = SmpState { k: init.clone(), lock: None, cores: vec![Core { next: 0, pc: Pc::Idle, held: false }; scripts.len()], log: Vec::new() };
    let mut seen: BTreeSet<SmpState> = BTreeSet::new();
    seen.insert(start.clone());
    // (state, trace back-pointer index) frontier for trace reconstruction
    let mut nodes: Vec<(SmpState, Option<usize>, String)> = vec![(start, None, String::new())];
    let mut head = 0usize;
    while head < nodes.len() {
        let (s, _, _) = nodes[head].clone();
        if let Some((inv, why)) = check(&s, &init, ck) {
            let mut trace = Vec::new();
            let mut cur = Some(head);
            while let Some(i) = cur {
                if !nodes[i].2.is_empty() {
                    trace.push(nodes[i].2.clone());
                }
                cur = nodes[i].1;
            }
            trace.reverse();
            return Err((inv, why, trace));
        }
        if done(&s, scripts) {
            let key: Vec<(IpcOp, Enc)> = s.log.iter().map(|(_, o, r)| (*o, *r)).collect();
            finals.insert(key.clone(), s.k.clone());
            terminals.insert(key);
        }
        for (label, n) in successors(&s, scripts, d) {
            if seen.insert(n.clone()) {
                if seen.len() > SMP_CASE_CAP {
                    return Err(("INCOMPLETE", format!("more than {SMP_CASE_CAP} states in one case"), Vec::new()));
                }
                nodes.push((n, Some(head), label));
            }
        }
        head += 1;
    }
    Ok(seen.len())
}

fn combinations(per_core: Vec<Vec<Vec<IpcOp>>>) -> Vec<Vec<Vec<IpcOp>>> {
    let mut out: Vec<Vec<Vec<IpcOp>>> = vec![Vec::new()];
    for core_scripts in per_core {
        let mut next = Vec::new();
        for pre in &out {
            for s in &core_scripts {
                let mut c = pre.clone();
                c.push(s.clone());
                next.push(c);
            }
        }
        out = next;
    }
    out
}

/// **THE SWEEP**: every script combination of the stated domain (see the module header), every interleaving, every invariant at every micro-step, under `d`.
pub fn prove_smp(d: Discipline, ck: Checks) -> SmpOutcome {
    let tasks = 3;
    let mut cases: Vec<Vec<Vec<IpcOp>>> = Vec::new();
    cases.extend(combinations((0..SMP_CORES_2).map(|c| scripts_for(c, tasks, SMP_SCRIPT_MAX_2)).collect()));
    cases.extend(combinations((0..SMP_CORES_3).map(|c| scripts_for(c, tasks, 1)).collect()));
    let mut terminals: BTreeSet<Vec<(IpcOp, Enc)>> = BTreeSet::new();
    let mut finals: BTreeMap<Vec<(IpcOp, Enc)>, IpcModelState> = BTreeMap::new();
    let mut states = 0usize;
    for scripts in &cases {
        match explore_case(scripts, tasks, d, ck, &mut terminals, &mut finals) {
            Ok(n) => states += n,
            Err((invariant, detail, trace)) => return SmpOutcome::Violation { invariant, detail, scripts: scripts.clone(), trace },
        }
    }
    let terminals = terminals
        .into_iter()
        .map(|key| {
            let final_state = finals[&key].clone();
            Terminal { ops: key.iter().map(|(o, _)| *o).collect(), results: key.iter().map(|(_, r)| dec(*r)).collect(), final_state }
        })
        .collect();
    SmpOutcome::Holds { cases: cases.len(), states, terminals }
}

/// The serial operation orders the multi-core model produced (each is a committed order), for the real-kernel replay.
pub fn serial_orders(outcome: &SmpOutcome) -> &[Terminal] {
    match outcome {
        SmpOutcome::Holds { terminals, .. } => terminals,
        SmpOutcome::Violation { .. } => &[],
    }
}

#[cfg(test)]
#[path = "smp_tests.rs"]
mod smp_tests;

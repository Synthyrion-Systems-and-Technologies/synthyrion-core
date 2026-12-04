// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **SMP IN THE MODEL, UNIT 2: SCHEDULING** (B15 / F23, PARTIALS-FIRST-1, 2026-10-21). Unit 1 ([`crate::smp`]) put the IPC endpoint operations under the big lock on several cores.
//! This unit does the same for the DISPATCHER, and unlike unit 1 it runs the REAL `Kernel` for every commit -- there is no separate abstract model to refine.
//!
//! # The per-core scheduling layer under test
//!
//! The kernel's per-core scheduling layer (`microkernel::smpcore`, B15 / F23), all under the big lock:
//! * `Dispatch(core)` -- `Kernel::dispatch_core`: if the core is idle the real tiers pick a task and the kernel CLAIMS it for the core (a task running on a core is off the run queue, so
//!   no other core can be handed it);
//! * `Yield(core)` -- `Kernel::yield_core`: the task goes back (the real join rule), the core is idle;
//! * `Block(core)` -- `Kernel::block_core`: the core's task stops (it stays blocked), the core is idle;
//! * `Wake(task)` -- `Kernel::wake_blocked`: refused for a task that runs on a core.
//!
//! # How the model runs the real kernel
//!
//! The kernel state is represented by the LIST of layer operations applied so far; a state's observable view is obtained by replaying that list on a freshly built real `Kernel`
//! (memoised, so each distinct list is replayed once). A kernel entry is four micro-steps as in unit 1 (acquire, READ a snapshot = the list at that moment, COMMIT = the snapshot
//! plus this operation, release): under the lock the snapshot is the current list; without it a core commits a list built from a STALE snapshot and the operations other cores committed
//! in between are LOST -- exactly the lost update of a data race.
//!
//! # Invariants, at every micro-step of every interleaving
//!
//! * **S1** no task is the current task of two cores. * **S2** a task running on a core is not runnable in the kernel (so a dispatch on another core cannot pick it).
//! * **S3 serializability**: the operation list equals the committed operations in commit order (no lost update).
//! * **S4 dispatch conservation**: the sum of the kernel's per-task `ran` counters equals the number of dispatches that returned a task.
//! * **S5 progress**: if a core is idle and some task is runnable, a dispatch on that core returns a task (the layer never idles a core next to runnable work).
//!
//! # The claim and its bounds
//!
//! 2 cores with scripts of 1..=2 operations over the 6-operation menu {Dispatch, Yield, Block, Wake(0), Wake(1), Wake(2)} (42 x 42 = 1,764 combinations) and 3 cores with one operation each
//! (216 combinations); three tasks of weights 1, 2, 4. THE WIDE DOMAIN, run to completion on 2026-10-21 (`kernel_math_smp_sched` test `three_cores_with_two_operations_each_keep_every_invariant`, `--ignored`, 399 s release):
//! 3 cores with scripts of TWO operations too -- 75,852 script combinations, 52,079,013 states, 5,056,745 distinct operation lists replayed on the real kernel, every invariant at every micro-step. The dispatcher is the stride tier of the real kernel (no real-time tasks, no time partitions): those are further units. Not
//! claimed: more cores, longer scripts, proportional-share fairness across cores (S5 is progress, not a share), weak memory ordering.
//!
//! # Plants
//!
//! A [`Discipline`] other than `Correct` (the same three as unit 1). Each must be convicted, `NoLock` and `EarlyRelease` also by the DATA invariants alone (I1-style mutual exclusion
//! off): a lost dispatch is a plain S3 violation.
//!
//! First-party, std, no unsafe.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use microkernel::{Dispatch, Kernel};

pub use crate::smp::Discipline;

/// Tasks of every run (weights [`SCHED_WEIGHTS`]).
pub const SCHED_TASKS: usize = 3;
/// Their stride weights.
pub const SCHED_WEIGHTS: [u64; SCHED_TASKS] = [1, 2, 4];
/// Safety cap on distinct states in one case.
pub const SCHED_CASE_CAP: usize = 2_000_000;

/// The task-creation path (an unconfined first-party task of the given weight), supplied by the caller.
pub type Spawner = fn(&mut Kernel, u64) -> u64;

/// One operation of the per-core scheduling layer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SchedOp {
    /// Core `c` takes the next task from the stride dispatcher.
    Dispatch(usize),
    /// Core `c` gives its task back (runnable again).
    Yield(usize),
    /// Core `c`'s task stops (blocked).
    Block(usize),
    /// Task `t` is woken (if it is blocked and not running on a core).
    Wake(usize),
}

/// What replaying an operation list on a fresh real kernel shows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct View {
    /// The task running on each core.
    pub current: Vec<Option<usize>>,
    /// Which tasks the kernel considers runnable.
    pub runnable: Vec<bool>,
    /// The kernel's per-task quantum counters.
    pub ran: Vec<u64>,
    /// Dispatches that returned a task.
    pub dispatches: u64,
    /// What the LAST operation was, if it was a dispatch: `Some(Some(task))` a task, `Some(None)` nothing runnable.
    pub last_dispatch: Option<Option<usize>>,
}

/// The replay engine: builds real kernels, memoises views.
pub struct Engine {
    spawn: Spawner,
    cores: usize,
    /// The capability-minting key of every kernel this engine builds: the caller says where it came from (a test passes a literal; a shipping caller must not).
    secret: [u8; 64],
    cache: RefCell<HashMap<Vec<SchedOp>, Rc<View>>>,
}

impl Engine {
    pub fn new(spawn: Spawner, cores: usize, secret: [u8; 64]) -> Self {
        Engine { spawn, cores, secret, cache: RefCell::new(HashMap::new()) }
    }

    /// The view after `ops`, by replay on a fresh real `Kernel`.
    pub fn view(&self, ops: &[SchedOp]) -> Rc<View> {
        if let Some(v) = self.cache.borrow().get(ops) {
            return v.clone();
        }
        // built INTO a slot (the construction path since the boot-stack work): the 51 KB kernel never lives in a local frame
        let mut slot: Option<Kernel> = None;
        let k = Kernel::init_in(&mut slot, self.secret);
        let ids: Vec<u64> = SCHED_WEIGHTS.iter().map(|&w| (self.spawn)(k, w)).collect();
        let runnable_of = |k: &Kernel| -> Vec<bool> {
            let snap = k.stride_snapshot().2;
            ids.iter().map(|id| snap.iter().find(|t| t.0 == *id).is_some_and(|t| t.3)).collect()
        };
        assert!(k.set_core_count(self.cores), "the kernel schedules this many cores");
        let (mut dispatches, mut last) = (0u64, None);
        for op in ops {
            last = None;
            match *op {
                SchedOp::Dispatch(c) => match k.dispatch_core(c) {
                    Some(Dispatch::RealTime(id) | Dispatch::BestEffort(id)) => {
                        let t = ids.iter().position(|&x| x == id).expect("a task the kernel was given");
                        dispatches += 1;
                        last = Some(Some(t));
                    }
                    Some(Dispatch::Idle) => last = Some(None),
                    None => {} // the core already runs a task: nothing happens
                },
                SchedOp::Yield(c) => {
                    k.yield_core(c);
                }
                SchedOp::Block(c) => {
                    k.block_core(c);
                }
                SchedOp::Wake(t) => {
                    k.wake_blocked(ids[t]);
                }
            }
        }
        let current: Vec<Option<usize>> = (0..self.cores).map(|c| k.core_current(c).and_then(|id| ids.iter().position(|&x| x == id))).collect();
        let v = Rc::new(View { runnable: runnable_of(k), ran: ids.iter().map(|&id| k.ran(id)).collect(), current, dispatches, last_dispatch: last });
        self.cache.borrow_mut().insert(ops.to_vec(), v.clone());
        v
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Pc {
    Idle,
    Locked,
    Read(Vec<SchedOp>),
    Committed,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Core {
    next: usize,
    pc: Pc,
    held: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct State {
    /// The kernel state, as the list of layer operations applied to it.
    k: Vec<SchedOp>,
    lock: Option<usize>,
    cores: Vec<Core>,
    /// The operations in the order they were committed.
    log: Vec<SchedOp>,
}

/// What a sweep found.
#[derive(Clone, Debug)]
pub enum SchedOutcome {
    /// Every invariant held in every micro-step of every interleaving of the stated domain.
    Holds { cases: usize, states: usize, replays: usize },
    /// An invariant failed.
    Violation { invariant: &'static str, detail: String, scripts: Vec<Vec<SchedOp>>, trace: Vec<String> },
}

fn menu(core: usize) -> Vec<SchedOp> {
    vec![SchedOp::Dispatch(core), SchedOp::Yield(core), SchedOp::Block(core), SchedOp::Wake(0), SchedOp::Wake(1), SchedOp::Wake(2)]
}

fn scripts_for(core: usize, max_len: usize) -> Vec<Vec<SchedOp>> {
    let m = menu(core);
    let mut out: Vec<Vec<SchedOp>> = Vec::new();
    let mut frontier: Vec<Vec<SchedOp>> = vec![Vec::new()];
    for _ in 1..=max_len {
        let mut next = Vec::new();
        for pre in &frontier {
            for op in &m {
                let mut s = pre.clone();
                s.push(*op);
                next.push(s);
            }
        }
        out.extend(next.iter().cloned());
        frontier = next;
    }
    out
}

fn check(e: &Engine, s: &State, mutual_exclusion: bool) -> Option<(&'static str, String)> {
    if mutual_exclusion {
        let inside = s.cores.iter().filter(|c| !matches!(c.pc, Pc::Idle)).count();
        let holders = s.cores.iter().filter(|c| c.held).count();
        if inside > 1 || holders > 1 {
            return Some(("S0 mutual exclusion", format!("{inside} cores are inside a kernel entry at once")));
        }
    }
    if s.k != s.log {
        return Some(("S3 serializability", format!("lost update: the kernel state {:?} is not the committed operations {:?}", s.k, s.log)));
    }
    let v = e.view(&s.k);
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    for t in v.current.iter().flatten() {
        if !seen.insert(*t) {
            return Some(("S1 one task, one core", format!("task {t} is the current task of two cores: {:?}", v.current)));
        }
        if v.runnable[*t] {
            return Some(("S2 claimed", format!("task {t} runs on a core and is still runnable in the kernel")));
        }
    }
    let ran: u64 = v.ran.iter().sum();
    if ran != v.dispatches {
        return Some(("S4 dispatch conservation", format!("the kernel counted {ran} quanta for {} dispatches", v.dispatches)));
    }
    if v.runnable.iter().any(|&r| r) {
        for (c, cur) in v.current.iter().enumerate() {
            if cur.is_none() {
                let mut ops = s.k.clone();
                ops.push(SchedOp::Dispatch(c));
                if !matches!(e.view(&ops).last_dispatch, Some(Some(_))) {
                    return Some(("S5 progress", format!("core {c} is idle next to runnable work and its dispatch returned nothing")));
                }
            }
        }
    }
    None
}

fn successors(s: &State, scripts: &[Vec<SchedOp>], d: Discipline, e: &Engine) -> Vec<(String, State)> {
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
                let op = script[core.next];
                let mut n = s.clone();
                let mut list = snap.clone();
                list.push(op); // the result is computed from the SNAPSHOT
                let _ = e.view(&list);
                n.k = list;
                n.log.push(op);
                n.cores[c].pc = Pc::Committed;
                out.push((format!("core {c} commits {op:?}"), n));
                if d == Discipline::EarlyRelease && core.held {
                    let mut n = s.clone();
                    n.lock = None;
                    n.cores[c].held = false;
                    out.push((format!("core {c} releases EARLY"), n));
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

fn explore_case(e: &Engine, scripts: &[Vec<SchedOp>], d: Discipline, mutual_exclusion: bool) -> Result<usize, (&'static str, String, Vec<String>)> {
    let start = State { k: Vec::new(), lock: None, cores: vec![Core { next: 0, pc: Pc::Idle, held: false }; scripts.len()], log: Vec::new() };
    let mut seen: BTreeSet<State> = BTreeSet::new();
    seen.insert(start.clone());
    let mut nodes: Vec<(State, Option<usize>, String)> = vec![(start, None, String::new())];
    let mut head = 0usize;
    while head < nodes.len() {
        let s = nodes[head].0.clone();
        if let Some((inv, why)) = check(e, &s, mutual_exclusion) {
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
        for (label, n) in successors(&s, scripts, d, e) {
            if seen.insert(n.clone()) {
                if seen.len() > SCHED_CASE_CAP {
                    return Err(("INCOMPLETE", format!("more than {SCHED_CASE_CAP} states in one case"), Vec::new()));
                }
                nodes.push((n, Some(head), label));
            }
        }
        head += 1;
    }
    Ok(seen.len())
}

fn combinations(per_core: Vec<Vec<Vec<SchedOp>>>) -> Vec<Vec<Vec<SchedOp>>> {
    let mut out: Vec<Vec<Vec<SchedOp>>> = vec![Vec::new()];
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

/// **THE SWEEP** over the stated domain under `d`; `mutual_exclusion` switches the check that mirrors the lock off (the plants are then convicted by the data invariants alone).
pub fn prove_smp_sched(secret: [u8; 64], spawn: Spawner, d: Discipline, mutual_exclusion: bool) -> SchedOutcome {
    prove_smp_sched_domain(secret, spawn, d, mutual_exclusion, 1)
}

/// The same sweep with the 3-core scripts `three_core_len` operations long (1 = the stated domain; 2 = 74,088 combinations, which takes far longer: run it on its own and claim it only if it finishes).
pub fn prove_smp_sched_domain(secret: [u8; 64], spawn: Spawner, d: Discipline, mutual_exclusion: bool, three_core_len: usize) -> SchedOutcome {
    let mut cases: Vec<(usize, Vec<Vec<SchedOp>>)> = Vec::new();
    cases.extend(combinations((0..2).map(|c| scripts_for(c, 2)).collect()).into_iter().map(|s| (2, s)));
    cases.extend(combinations((0..3).map(|c| scripts_for(c, three_core_len)).collect()).into_iter().map(|s| (3, s)));
    let engines: BTreeMap<usize, Engine> = [2usize, 3].iter().map(|&n| (n, Engine::new(spawn, n, secret))).collect();
    let mut states = 0usize;
    for (n, scripts) in &cases {
        match explore_case(&engines[n], scripts, d, mutual_exclusion) {
            Ok(k) => states += k,
            Err((invariant, detail, trace)) => return SchedOutcome::Violation { invariant, detail, scripts: scripts.clone(), trace },
        }
    }
    let replays = engines.values().map(|e| e.cache.borrow().len()).sum();
    SchedOutcome::Holds { cases: cases.len(), states, replays }
}

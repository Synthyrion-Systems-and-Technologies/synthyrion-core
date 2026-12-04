// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **CAPABILITY OPERATIONS UNDER THE BIG KERNEL LOCK** (B15 / F23, SMP model unit 3; owner ruling PARTIALS-FIRST-1, 2026-10-21).
//!
//! Units 1 and 2 ([`crate::smp`], [`crate::smpsched`]) put the IPC endpoints and the scheduler under the lock. This unit puts the CAPABILITY SPACE under it: several cores run
//! copy / mint / move / mutate / delete / budgeted-revoke on ONE CNode (the derivation forest of [`crate::cspace`]), each kernel entry is the same four micro-steps
//! (acquire, read a snapshot, commit the result computed from THAT snapshot, release), and every interleaving of the stated domain is explored.
//!
//! # Checked at every micro-step of every interleaving
//!
//! * **K1 mutual exclusion**: at most one core is inside a kernel entry.
//! * **K2 well-formed forest**: every slot holds at most one capability, no slot is out of range.
//! * **K3 no amplification**: a derived capability's rights are a subset of its parent's -- no interleaving may produce a child stronger than its parent.
//! * **K4 badge provenance**: a derived capability has its parent's badge, or the one badge the domain mints and only under an unbadged parent.
//! * **K5 serializability (no lost update)**: the forest equals the SERIAL replay of the committed operations in commit order, each committed result equals the serial one.
//!
//! K2..K4 are checked BEFORE K5, on the state alone, so they convict a capability bug without help from the reference replay.
//!
//! At every TERMINAL state the committed operations are replayed on the REAL `Kernel` ([`replay_on_kernel`]): every result, every slot's rights / badge / parent / ordered children, and
//! `Kernel::cspace_invariants` must match the model's. With the lock discipline every multi-core execution is that serial one, so the multi-core claim reduces to the single-core
//! refinement of [`crate::cspace`].
//!
//! # The claim, with its bounds (stated, never implied)
//!
//! One CNode of 4 slots, slot 0 an endpoint capability with READ, WRITE and GRANT. Menu of 8 operations (copy 0->1, narrowing copy 0->2, narrowing mint 1->2, delete 1, revoke 0
//! budget 1, move 1->3, mutate 0->3 narrowing with a badge, mutate 1->3 with a badge). 2 cores with scripts of 1..=3 operations over the first 5 of them, and 3 cores with 1 operation
//! over all 8; the counts are measured and asserted in the tests. Not claimed: more cores or longer scripts, a second CNode, a second badge value, the scheduler or endpoints in the
//! same run (units 1 and 2 are separate), weak memory ordering (sequentially consistent, as in unit 1).
//!
//! # The plants
//!
//! A [`Discipline`] other than `Correct` (no lock, early release, double acquire) is convicted by K1 and, with K1 switched off, by K5. [`CapPlant::Amplify`] is a capability bug, not a
//! lock bug: a derived capability is given every right. K3 convicts it with the lock fully correct.
//!
//! First-party, std, no unsafe.

use std::collections::BTreeSet;

use crate::cspace::{apply, build, find_mut, initial, model_obs, real_obs, step, CResult, COp, CState, Tree, CS_BADGE, CS_SLOTS};
use crate::smp::{Checks, Discipline};

/// Cores in the long-script sweep.
pub const CAP_CORES_2: usize = 2;
/// Cores in the wide sweep.
pub const CAP_CORES_3: usize = 3;
/// Longest script in the 2-core sweep.
pub const CAP_SCRIPT_MAX_2: usize = 3;
/// Safety cap on distinct states in one case.
pub const CAP_CASE_CAP: usize = 2_000_000;

/// A capability bug planted into the commit (on top of a correct lock).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapPlant {
    /// No bug.
    None,
    /// A copy or mint gives the new capability EVERY right, whatever the mask or the parent had.
    Amplify,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Pc {
    Idle,
    Locked,
    Read(CState),
    Committed,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Core {
    next: usize,
    pc: Pc,
    held: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct CapState {
    k: CState,
    lock: Option<usize>,
    cores: Vec<Core>,
    /// Committed operations in commit order: (core, op, result as text -- a total order for the state set).
    log: Vec<(usize, COp, String)>,
}

/// One terminal execution: the committed operations in commit order, the results the model returned, and the final model state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapTerminal {
    pub ops: Vec<COp>,
    pub results: Vec<String>,
    pub final_state: CState,
}

/// What a sweep found.
#[derive(Clone, Debug)]
pub enum CapOutcome {
    /// Every invariant held in every micro-step of every interleaving of every script combination of the stated domain.
    Holds { cases: usize, states: usize, terminals: Vec<CapTerminal> },
    /// An invariant failed: which, why, the scripts, and the micro-steps that led there.
    Violation { invariant: &'static str, detail: String, scripts: Vec<Vec<COp>>, trace: Vec<String> },
}

/// The operations a core can be asked to run (the same menu for every core: they share the one CNode and collide on its slots).
fn full_menu() -> Vec<COp> {
    vec![
        COp::Copy { src: 0, dst: 1, narrow: false },
        COp::Copy { src: 0, dst: 2, narrow: true },
        COp::Mint { src: 1, dst: 2, narrow: true },
        COp::Delete { slot: 1 },
        COp::Revoke { slot: 0, budget: 1 },
        COp::Move { src: 1, dst: 3 },
        COp::Mutate { src: 0, dst: 3, narrow: true, badge: true },
        COp::Mutate { src: 1, dst: 3, narrow: false, badge: true },
    ]
}

fn scripts_over(menu: &[COp], max_len: usize) -> Vec<Vec<COp>> {
    let mut out: Vec<Vec<COp>> = Vec::new();
    let mut frontier: Vec<Vec<COp>> = vec![Vec::new()];
    for _ in 1..=max_len {
        let mut next = Vec::new();
        for pre in &frontier {
            for op in menu {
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

fn critical(c: &Core) -> bool {
    !matches!(c.pc, Pc::Idle)
}

fn subset(child: u32, parent: u32) -> bool {
    child & !parent == 0
}

/// K2 / K3 / K4 on the forest alone.
fn structural(s: &CState) -> Option<(&'static str, String)> {
    fn walk(n: &Tree, parent: Option<&Tree>, seen: &mut BTreeSet<usize>) -> Option<(&'static str, String)> {
        if n.slot >= CS_SLOTS || !seen.insert(n.slot) {
            return Some(("K2 well-formed forest", format!("slot {} is out of range or holds two capabilities", n.slot)));
        }
        if let Some(p) = parent {
            if !subset(n.rights, p.rights) {
                return Some(("K3 no amplification", format!("slot {} has rights {:#x}, more than its parent slot {} ({:#x})", n.slot, n.rights, p.slot, p.rights)));
            }
            if n.badge != p.badge && !(p.badge == 0 && n.badge == CS_BADGE) {
                return Some(("K4 badge provenance", format!("slot {} has badge {} under slot {} with badge {}", n.slot, n.badge, p.slot, p.badge)));
            }
        }
        n.kids.iter().find_map(|k| walk(k, Some(n), seen))
    }
    let mut seen = BTreeSet::new();
    s.forest.iter().find_map(|r| walk(r, None, &mut seen))
}

fn check(s: &CapState, ck: Checks) -> Option<(&'static str, String)> {
    if ck.mutual_exclusion {
        let inside: Vec<usize> = s.cores.iter().enumerate().filter(|(_, c)| critical(c)).map(|(i, _)| i).collect();
        let holders: Vec<usize> = s.cores.iter().enumerate().filter(|(_, c)| c.held).map(|(i, _)| i).collect();
        if inside.len() > 1 || holders.len() > 1 {
            return Some(("K1 mutual exclusion", format!("cores {inside:?} are inside a kernel entry at once (lock holders {holders:?})")));
        }
    }
    if let Some(v) = structural(&s.k) {
        return Some(v);
    }
    // K5: serial replay of the committed operations on the reference model
    let mut m = initial();
    for (core, op, res) in &s.log {
        let (r, n) = step(&m, *op, false);
        if format!("{r:?}") != *res {
            return Some(("K5 serializability", format!("core {core}'s {op:?} committed result {res}, the serial replay gives {r:?}")));
        }
        m = n;
    }
    if m != s.k {
        return Some(("K5 serializability", "lost update: the capability space is not the serial replay of the committed operations".to_string()));
    }
    None
}

/// The commit: the model step on the SNAPSHOT, with the planted capability bug applied if asked.
fn commit(snap: &CState, op: COp, plant: CapPlant) -> (CResult, CState) {
    let (r, mut n) = step(snap, op, false);
    if plant == CapPlant::Amplify && matches!(r, CResult::Done) {
        if let COp::Copy { dst, .. } | COp::Mint { dst, .. } = op {
            if let Some(t) = find_mut(&mut n.forest, dst) {
                t.rights = !0u32;
            }
        }
    }
    (r, n)
}

fn successors(s: &CapState, scripts: &[Vec<COp>], d: Discipline, plant: CapPlant) -> Vec<(String, CapState)> {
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
                let (r, new) = commit(snap, op, plant);
                let mut n = s.clone();
                n.k = new;
                n.log.push((c, op, format!("{r:?}")));
                n.cores[c].pc = Pc::Committed;
                out.push((format!("core {c} commits {op:?}"), n));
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

fn done(s: &CapState, scripts: &[Vec<COp>]) -> bool {
    s.cores.iter().enumerate().all(|(c, k)| k.next >= scripts[c].len() && matches!(k.pc, Pc::Idle))
}

type Finals = std::collections::BTreeMap<Vec<(COp, String)>, CState>;

fn explore_case(scripts: &[Vec<COp>], d: Discipline, ck: Checks, plant: CapPlant, finals: &mut Finals) -> Result<usize, (&'static str, String, Vec<String>)> {
    let start = CapState { k: initial(), lock: None, cores: vec![Core { next: 0, pc: Pc::Idle, held: false }; scripts.len()], log: Vec::new() };
    let mut seen: BTreeSet<CapState> = BTreeSet::new();
    seen.insert(start.clone());
    let mut nodes: Vec<(CapState, Option<usize>, String)> = vec![(start, None, String::new())];
    let mut head = 0usize;
    while head < nodes.len() {
        let s = nodes[head].0.clone();
        if let Some((inv, why)) = check(&s, ck) {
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
            finals.insert(s.log.iter().map(|(_, o, r)| (*o, r.clone())).collect(), s.k.clone());
        }
        for (label, n) in successors(&s, scripts, d, plant) {
            if seen.insert(n.clone()) {
                if seen.len() > CAP_CASE_CAP {
                    return Err(("INCOMPLETE", format!("more than {CAP_CASE_CAP} states in one case"), Vec::new()));
                }
                nodes.push((n, Some(head), label));
            }
        }
        head += 1;
    }
    Ok(seen.len())
}

fn combinations(per_core: Vec<Vec<Vec<COp>>>) -> Vec<Vec<Vec<COp>>> {
    let mut out: Vec<Vec<Vec<COp>>> = vec![Vec::new()];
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

/// **THE SWEEP**: every script combination of the stated domain, every interleaving, every invariant at every micro-step, under `d` and `plant`.
pub fn prove_smp_caps(d: Discipline, ck: Checks, plant: CapPlant) -> CapOutcome {
    let menu = full_menu();
    let mut cases: Vec<Vec<Vec<COp>>> = Vec::new();
    cases.extend(combinations((0..CAP_CORES_2).map(|_| scripts_over(&menu[..5], CAP_SCRIPT_MAX_2)).collect()));
    cases.extend(combinations((0..CAP_CORES_3).map(|_| scripts_over(&menu, 1)).collect()));
    let mut finals: Finals = Finals::new();
    let mut states = 0usize;
    for scripts in &cases {
        match explore_case(scripts, d, ck, plant, &mut finals) {
            Ok(n) => states += n,
            Err((invariant, detail, trace)) => return CapOutcome::Violation { invariant, detail, scripts: scripts.clone(), trace },
        }
    }
    let terminals = finals
        .into_iter()
        .map(|(key, final_state)| CapTerminal { ops: key.iter().map(|(o, _)| *o).collect(), results: key.iter().map(|(_, r)| r.clone()).collect(), final_state })
        .collect();
    CapOutcome::Holds { cases: cases.len(), states, terminals }
}

/// Replay one committed order on the REAL `Kernel`: after every operation the result text and every slot must equal the model's step, and `cspace_invariants` must hold.
/// `Err` names the first operation where the kernel and the model differ.
pub fn replay_on_kernel(secret: [u8; 64], ops: &[COp], results: &[String]) -> Result<(), String> {
    let mut w = build(secret);
    let mut m = initial();
    for (i, op) in ops.iter().enumerate() {
        let (want, next) = step(&m, *op, false);
        let got = apply(&mut w, *op);
        if got != want || format!("{got:?}") != results[i] {
            return Err(format!("op {i} {op:?}: the kernel returned {got:?}, the model {want:?} (committed {})", results[i]));
        }
        if let Err(why) = w.k.cspace_invariants() {
            return Err(format!("op {i} {op:?}: cspace_invariants broken: {why}"));
        }
        if real_obs(&w) != model_obs(&next) {
            return Err(format!("op {i} {op:?}: the kernel's slots differ from the model's"));
        }
        m = next;
    }
    Ok(())
}

#[cfg(test)]
#[path = "smpcap_tests.rs"]
mod smpcap_tests;

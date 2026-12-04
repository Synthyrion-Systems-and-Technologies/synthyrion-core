// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE MULTIKERNEL PROTOCOL, RUN AND REFINED** (the "verified multikernel" pillar of L5; MULTIKERNEL-1 plan, `docs/kernel/SYNTHYRION_MULTIKERNEL_DESIGN.md`).
//!
//! `synthyrion_mkmodel` explores the protocol as a MODEL exhaustively. The node-side protocol itself -- the owner/epoch record word, the belief words, the one-writer ring arithmetic and the decision for every message --
//! is `synthyrion_mkproto`, and `boot_uefi/src/mk.rs` (the running multikernel) calls those same functions. This module is the ring and the node loop AROUND those functions, written in the shape `mk.rs` runs them (a ring
//! of `K` slots with head / tail sequence counters and a sequence number in every slot; the hand-off driven by ONE `Deliver` per message, an ACCEPT answered by the compare-and-set and the COMMIT in the same step, as
//! `mk.rs` does under its node lock), and a REFINEMENT check that it does exactly what the model does.
//!
//! # The method (the same shape as the SMP model's replay)
//!
//! Every reachable state of the implementation, in both configurations (ownership with a crash; delivery with a crash), is visited. For EVERY state `s` and EVERY action the model enables in it: the implementation
//! is put in the concrete state that represents `s` ([`concretize`], with the ring's head at a different offset per state so the slot indices wrap), the same action is applied, and the result must abstract
//! ([`abstract_of`]) to exactly the model's successor -- including its violation flag. The model has an ACCEPT and a COMMIT as two steps; `mk.rs` performs them as one under the node lock, so for a delivered ACCEPT the
//! expected successor is the model's delivery followed at once by that node's commit (a restriction of the model's behaviours: sound, and checked). The set of actions the implementation enables must equal the model's.
//! Because the check is made on every EDGE (not just along one path), a transition the implementation takes that the model does not, or the reverse, is found.
//!
//! The invariants (I2 / I3 no double ownership, S1 no stale epoch acted on, D1 ordered at-most-once delivery) are checked on every abstracted state with the model's own `invariant`, so a bug that the refinement
//! check would miss because the MODEL has it too is still convicted by the invariant on the implementation's states.
//!
//! # The claim, with its bounds
//!
//! 3 nodes, 1 resource, ring depth 2, epochs 0..=2, one node crash; ownership configuration (one data message per pair) and delivery configuration (three per pair); the counts are measured and asserted in the
//! tests. Not claimed: more nodes or resources (the model's own bound), several crashes, the machine-level behaviour of `mk.rs` (its atomics, memory ordering, interrupts, kernels: the QEMU runs show it works; what is
//! SHARED with this check is `synthyrion_mkproto`, not the loop around it), liveness. The DATA path is additionally replayed on the REAL kernel's IPC (`crates/microkernel/tests/kernel_math_mkproof.rs`).
//!
//! # The plants (an [`ImplBug`])
//!
//! `NoCas` (the commit writes the new owner whatever the record says, an ACCEPT is believed whatever the node has outstanding, the join trusts the message, a busy owner may offer again: `mk.rs`'s
//! `mk_plant_double_owner`), `Overwrite` (a full ring is written over), `ReclaimLive` (reclaim does not check the owner is dead), `JoinStale` (the joining node installs a COMMIT whatever its epoch). Each is convicted
//! by the refinement check, and the first three also by the invariant alone (refinement switched off); `JoinStale` by the refinement check alone: the model's exploration never produces a stale COMMIT (a commit is sent
//! only after the compare-and-set, and a crashed receiver's ring is dropped), so the sweep also delivers, from every state, a COMMIT at the wrong epoch (the stale-commit probe) and compares the outcome with the
//! model's -- measured: without that probe this plant is NOT convicted.
//!
//! First-party, std, no unsafe.
#![allow(clippy::needless_range_loop)] // the state is parallel fixed arrays indexed by node / resource: the index IS the identity

use std::collections::{HashMap, HashSet, VecDeque};

use synthyrion_mkmodel::{invariant, successors, Action, Bug, Cfg, Kind, Local, Msg, Record, State, CFG_DELIVERY, CFG_OWNERSHIP, EMAX, K, N, R};
use synthyrion_mkproto::{
    accept_answers_offer, b_epoch, b_state, b_to, belief, commit_words, join_current, may_offer, offer_reply, pack, rec_epoch, rec_owner, refuse_applies, ring_index, ring_may_push, ring_resync, B_NONE, B_OFFERED,
    B_OWNED, FREE, K_ACCEPT, K_COMMIT, K_DATA, K_OFFER, K_REFUSE,
};

/// Implementation faults.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImplBug {
    None,
    NoCas,
    Overwrite,
    ReclaimLive,
    JoinStale,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Slot {
    seq: u64,
    kind: u32,
    epoch: u32,
    res: u32,
    id: u32,
}
const EMPTY: Slot = Slot { seq: 0, kind: 0, epoch: 0, res: 0, id: 0 };

/// One-writer ring of `K` slots: `head` = next to pop, `tail` = next to push; a slot index is `ring_index(counter)` and every slot carries the sequence number it was written at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ring {
    head: u64,
    tail: u64,
    slots: [Slot; K],
}

impl Ring {
    fn new(head: u64) -> Ring {
        Ring { head, tail: head, slots: [EMPTY; K] }
    }
    fn push(&mut self, kind: u32, epoch: u32, res: u32, id: u32, overwrite: bool) -> bool {
        if !ring_may_push(self.tail, self.head, K, overwrite) {
            return false;
        }
        self.slots[ring_index(self.tail, K)] = Slot { seq: self.tail, kind, epoch, res, id };
        self.tail += 1;
        true
    }
    fn pop(&mut self) -> Option<Slot> {
        if self.head == self.tail {
            return None;
        }
        let s = self.slots[ring_index(self.head, K)];
        let (h, _lost) = ring_resync(self.head, s.seq);
        self.head = h + 1;
        Some(s)
    }
    fn clear(&mut self) {
        self.head = self.tail;
    }
}

/// The implementation's whole state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Impl {
    alive: [bool; N],
    record: [u64; R],
    belief: [[u64; R]; N],
    ring: [[Ring; N]; N],
    sent: [[u8; N]; N],
    delivered: [[u8; N]; N],
    violation: Option<&'static str>,
    crashes: u8,
}

fn owner_field(o: Option<u8>) -> u32 {
    o.map_or(FREE, u32::from)
}

/// The implementation state that represents model state `s` (`None` if `s` is one the implementation never builds: a node in the model's separate ACCEPTED state, which `mk.rs` never rests in). The rings start
/// at a head offset derived from the state, so the slot index wraps over the exploration.
pub fn concretize(s: &State) -> Option<Impl> {
    let mut ring = [[Ring::new(0); N]; N];
    let mut salt = 0u64;
    for a in 0..N {
        for b in 0..N {
            salt = salt * 5 + u64::from(s.sent[a][b]) + s.ring[a][b].len() as u64;
            let mut r = Ring::new(salt % 7);
            for m in &s.ring[a][b] {
                let kind = match m.kind {
                    Kind::Data => K_DATA,
                    Kind::Offer => K_OFFER,
                    Kind::Accept => K_ACCEPT,
                    Kind::Refuse => K_REFUSE,
                    Kind::Commit => K_COMMIT,
                };
                assert!(r.push(kind, u32::from(m.e), u32::from(m.r), u32::from(m.id), false));
            }
            ring[a][b] = r;
        }
    }
    let mut belief_w = [[B_NONE; R]; N];
    for n in 0..N {
        for r in 0..R {
            belief_w[n][r] = match s.local[n][r] {
                Local::None => B_NONE,
                Local::Owned(e) => belief(B_OWNED, u32::from(e), 0),
                Local::Offered(e, to) => belief(B_OFFERED, u32::from(e), usize::from(to)),
                Local::Accepted(..) => return None,
            };
        }
    }
    let mut record = [0u64; R];
    for r in 0..R {
        record[r] = pack(owner_field(s.table[r].owner), u32::from(s.table[r].epoch));
    }
    Some(Impl { alive: s.alive, record, belief: belief_w, ring, sent: s.sent, delivered: s.delivered, violation: s.violation, crashes: s.crashes })
}

/// The model state an implementation state stands for.
pub fn abstract_of(i: &Impl) -> State {
    let mut s = State::init();
    s.alive = i.alive;
    for r in 0..R {
        let o = rec_owner(i.record[r]);
        s.table[r] = Record { owner: if o == FREE { None } else { Some(o as u8) }, epoch: rec_epoch(i.record[r]) as u8 };
    }
    for n in 0..N {
        for r in 0..R {
            let b = i.belief[n][r];
            s.local[n][r] = match b_state(b) {
                B_OWNED => Local::Owned(b_epoch(b) as u8),
                B_OFFERED => Local::Offered(b_epoch(b) as u8, b_to(b) as u8),
                _ => Local::None,
            };
        }
    }
    for a in 0..N {
        for b in 0..N {
            let mut v = Vec::new();
            let mut ring = i.ring[a][b];
            while let Some(sl) = ring.pop() {
                let kind = match sl.kind {
                    K_DATA => Kind::Data,
                    K_OFFER => Kind::Offer,
                    K_ACCEPT => Kind::Accept,
                    K_REFUSE => Kind::Refuse,
                    _ => Kind::Commit,
                };
                v.push(Msg { kind, r: sl.res as u8, e: sl.epoch as u8, id: sl.id as u8 });
            }
            s.ring[a][b] = v;
        }
    }
    s.sent = i.sent;
    s.delivered = i.delivered;
    s.violation = i.violation;
    s.crashes = i.crashes;
    s
}

/// Apply `act` to the implementation. `None` = the action is not enabled in this state. (A model COMMIT action does not exist here: the commit is part of delivering the ACCEPT.)
pub fn impl_step(i: &Impl, act: &Action, bug: ImplBug, cfg: Cfg) -> Option<Impl> {
    let mut t = i.clone();
    let ow = bug == ImplBug::Overwrite;
    let nocas = bug == ImplBug::NoCas;
    match *act {
        Action::Send(a, b) => {
            let (a, b) = (a as usize, b as usize);
            if !t.alive[a] || !t.alive[b] || a == b || t.sent[a][b] >= cfg.data_cap {
                return None;
            }
            let id = t.sent[a][b] + 1;
            if !t.ring[a][b].push(K_DATA, 0, 0, u32::from(id), ow) {
                return None;
            }
            t.sent[a][b] = id;
        }
        Action::Offer(a, b, r) => {
            let (a, b, r) = (a as usize, b as usize, r as usize);
            if !cfg.protocol || !t.alive[a] || !t.alive[b] || a == b {
                return None;
            }
            let bl = t.belief[a][r];
            let e = b_epoch(bl);
            if !may_offer(bl, nocas) || e >= u32::from(EMAX) {
                return None;
            }
            if !t.ring[a][b].push(K_OFFER, e, r as u32, 0, ow) {
                return None;
            }
            t.belief[a][r] = belief(B_OFFERED, e, b);
        }
        Action::Commit(..) => return None, // fused into the delivery of the ACCEPT
        Action::Act(a, r) => {
            let (a, r) = (a as usize, r as usize);
            if !t.alive[a] || b_state(t.belief[a][r]) != B_OWNED {
                return None;
            }
            if t.record[r] != pack(a as u32, b_epoch(t.belief[a][r])) {
                t.violation = Some("S1 a node acted on a resource at a stale epoch");
            }
        }
        Action::Crash(a) => {
            let a = a as usize;
            if !t.alive[a] || t.crashes >= cfg.crash_budget {
                return None;
            }
            t.crashes += 1;
            t.alive[a] = false;
            for r in 0..R {
                t.belief[a][r] = B_NONE;
            }
            for x in 0..N {
                t.ring[a][x].clear();
                t.ring[x][a].clear();
            }
        }
        Action::Deliver(a, b) => {
            let (a, b) = (a as usize, b as usize);
            if a == b || !t.alive[b] {
                return None;
            }
            let m = t.ring[a][b].pop()?;
            let r = m.res as usize;
            match m.kind {
                K_DATA => {
                    if m.id != u32::from(t.delivered[a][b]) + 1 {
                        t.violation = Some("D1 a data message was lost, duplicated or reordered");
                    }
                    t.delivered[a][b] = m.id as u8;
                }
                K_OFFER => {
                    let kind = offer_reply(t.belief[b][r]);
                    if t.alive[a] {
                        let _ = t.ring[b][a].push(kind, m.epoch, m.res, 0, ow);
                    }
                }
                K_ACCEPT => {
                    // the offerer: commit (ONE compare-and-set on the record) and tell the new owner, in the same step
                    if accept_answers_offer(t.belief[b][r], a, m.epoch, nocas) {
                        let words = commit_words(b as u32, a as u32, m.epoch);
                        let ok = words.is_some_and(|(expect, _)| nocas || t.record[r] == expect);
                        if let (true, Some((_, new))) = (ok, words) {
                            t.record[r] = new;
                        }
                        t.belief[b][r] = B_NONE;
                        if ok && t.alive[a] {
                            let _ = t.ring[b][a].push(K_COMMIT, m.epoch + 1, m.res, 0, ow);
                        }
                    }
                }
                K_REFUSE => {
                    if refuse_applies(t.belief[b][r], a, m.epoch) {
                        t.belief[b][r] = belief(B_OWNED, m.epoch, 0);
                    }
                }
                _ => {
                    if join_current(t.record[r], b as u32, m.epoch, nocas || bug == ImplBug::JoinStale) {
                        t.belief[b][r] = belief(B_OWNED, m.epoch, 0);
                    }
                }
            }
        }
        Action::Reclaim(r) => {
            let r = r as usize;
            let o = rec_owner(t.record[r]);
            if o == FREE {
                return None;
            }
            let e = rec_epoch(t.record[r]);
            let dead = !t.alive[o as usize];
            if !(dead || bug == ImplBug::ReclaimLive) || e >= u32::from(EMAX) {
                return None;
            }
            t.record[r] = pack(FREE, e + 1);
        }
        Action::Assign(r, n) => {
            let (r, n) = (r as usize, n as usize);
            if rec_owner(t.record[r]) != FREE || !t.alive[n] {
                return None;
            }
            let e = rec_epoch(t.record[r]);
            t.belief[n][r] = belief(B_OWNED, e, 0);
            t.record[r] = pack(n as u32, e);
        }
    }
    Some(t)
}

/// Every action value the model can name (the candidate set the implementation's enabledness is read from).
fn all_actions() -> Vec<Action> {
    let mut v = Vec::new();
    for a in 0..N as u8 {
        for b in 0..N as u8 {
            v.push(Action::Send(a, b));
            v.push(Action::Deliver(a, b));
            for r in 0..R as u8 {
                v.push(Action::Offer(a, b, r));
            }
        }
        v.push(Action::Crash(a));
        for r in 0..R as u8 {
            v.push(Action::Act(a, r));
            v.push(Action::Assign(r, a));
        }
    }
    for r in 0..R as u8 {
        v.push(Action::Reclaim(r));
    }
    v
}

fn key(a: &Action) -> String {
    format!("{a:?}")
}

/// The model's successors in `s`, with the one fusion the implementation makes: delivering an ACCEPT that leaves the offerer in the model's ACCEPTED state is followed at once by that node's COMMIT; the model's own
/// COMMIT actions are dropped from the list (the implementation has no such step).
fn expected(s: &State, cfg: Cfg) -> Vec<(Action, State)> {
    let mut out = Vec::new();
    for (a, t) in successors(s, Bug::None, cfg) {
        match a {
            Action::Commit(..) => {}
            Action::Deliver(_, b) => {
                let acc = (0..R).find(|&r| matches!(t.local[b as usize][r], Local::Accepted(..)) && !matches!(s.local[b as usize][r], Local::Accepted(..)));
                match acc {
                    Some(r) => {
                        let commit = Action::Commit(b, r as u8);
                        let fused = successors(&t, Bug::None, cfg).into_iter().find(|(x, _)| *x == commit).map(|(_, u)| u);
                        out.push((a, fused.unwrap_or(t)));
                    }
                    None => out.push((a, t)),
                }
            }
            _ => out.push((a, t)),
        }
    }
    out
}

/// Which checks run.
#[derive(Clone, Copy, Debug)]
pub struct Checks {
    /// The implementation refines the model on every edge (same successor, same enabled actions).
    pub refinement: bool,
    /// The model's invariants hold on every abstracted implementation state.
    pub invariants: bool,
}

/// What the sweep found.
#[derive(Clone, Debug)]
pub enum MkProof {
    /// Every checked property held on every edge of the stated domain.
    Refines { states: usize, edges: usize },
    /// A property failed: which, the action, and a trace from the initial state to the state it was found in.
    Fails { what: String, action: String, trace: Vec<Action> },
}

fn trace_to(order: &[State], parent: &HashMap<State, Option<(usize, Action)>>, mut i: usize) -> Vec<Action> {
    let mut t = Vec::new();
    while let Some(Some((p, a))) = parent.get(&order[i]).cloned() {
        t.push(a);
        i = p;
    }
    t.reverse();
    t
}

fn sweep_cfg(bug: ImplBug, cfg: Cfg, ck: Checks, edges: &mut usize) -> Result<usize, MkProof> {
    // The refinement domain is every state the IMPLEMENTATION reaches (so a fault that leaves the model's reachable set is still explored); the model is the CORRECT protocol (Bug::None).
    let init = State::init();
    let mut order = vec![init.clone()];
    let mut parent: HashMap<State, Option<(usize, Action)>> = HashMap::new();
    parent.insert(init, None);
    let mut q: VecDeque<usize> = VecDeque::from([0]);
    let mut seen: HashSet<State> = HashSet::new();
    seen.insert(order[0].clone());
    let cands = all_actions();
    while let Some(ix) = q.pop_front() {
        let s = order[ix].clone();
        if ck.invariants {
            if let Some(w) = invariant(&s) {
                return Err(MkProof::Fails { what: format!("invariant on an implementation state: {w}"), action: String::new(), trace: trace_to(&order, &parent, ix) });
            }
        }
        let Some(ci) = concretize(&s) else { continue };
        let want = expected(&s, cfg);
        if ck.refinement {
            let mut ws: Vec<String> = want.iter().map(|(a, _)| key(a)).collect();
            ws.sort();
            let mut gs: Vec<String> = cands.iter().filter(|a| impl_step(&ci, a, bug, cfg).is_some()).map(key).collect();
            gs.sort();
            if ws != gs {
                return Err(MkProof::Fails { what: format!("the implementation enables {gs:?}, the model {ws:?}"), action: String::new(), trace: trace_to(&order, &parent, ix) });
            }
            for (a, expect) in &want {
                *edges += 1;
                match impl_step(&ci, a, bug, cfg) {
                    Some(got) if abstract_of(&got) == *expect => {}
                    Some(got) => {
                        return Err(MkProof::Fails {
                            what: format!("successor differs: implementation {:?}/{:?} model {:?}/{:?}", abstract_of(&got).local, abstract_of(&got).table, expect.local, expect.table),
                            action: key(a),
                            trace: trace_to(&order, &parent, ix),
                        })
                    }
                    None => return Err(MkProof::Fails { what: "the model enables an action the implementation refuses".into(), action: key(a), trace: trace_to(&order, &parent, ix) }),
                }
            }
        }
        if ck.refinement && s.ring[0][1].is_empty() && s.alive[1] {
            // THE STALE-COMMIT PROBE. The model's own exploration never produces a COMMIT whose epoch is not the record's (a commit is only sent after the compare-and-set, and a crashed receiver's ring is
            // dropped), so a join that forgot to check the epoch could never be seen on reachable states alone. For EVERY state, a COMMIT at the wrong epoch is placed at the front of ring 0 -> 1 and
            // its delivery is compared with the model's.
            let mut p = s.clone();
            let wrong = (p.table[0].epoch + 1).min(EMAX);
            let wrong = if wrong == p.table[0].epoch { wrong - 1 } else { wrong };
            p.ring[0][1].push(Msg { kind: Kind::Commit, r: 0, e: wrong, id: 0 });
            if invariant(&p).is_none() {
                let deliver = Action::Deliver(0, 1);
                let exp = expected(&p, cfg).into_iter().find(|(a, _)| *a == deliver).map(|(_, t)| t);
                *edges += 1;
                let got = concretize(&p).and_then(|c| impl_step(&c, &deliver, bug, cfg)).map(|g| abstract_of(&g));
                if got != exp {
                    return Err(MkProof::Fails { what: "a stale COMMIT (wrong epoch) is handled differently from the model".into(), action: key(&deliver), trace: trace_to(&order, &parent, ix) });
                }
            }
        }
        // explore by the implementation's own steps
        for a in &cands {
            if let Some(g) = impl_step(&ci, a, bug, cfg) {
                let n = abstract_of(&g);
                if seen.insert(n.clone()) {
                    order.push(n.clone());
                    parent.insert(n, Some((ix, a.clone())));
                    q.push_back(order.len() - 1);
                }
            }
        }
    }
    Ok(order.len())
}

/// **THE SWEEP**: both configurations, every reachable implementation state, every enabled action.
pub fn prove_mk_refinement(bug: ImplBug, ck: Checks) -> MkProof {
    let mut edges = 0usize;
    let mut states = 0usize;
    for cfg in [CFG_OWNERSHIP, CFG_DELIVERY] {
        match sweep_cfg(bug, cfg, ck, &mut edges) {
            Ok(n) => states += n,
            Err(f) => return f,
        }
    }
    MkProof::Refines { states, edges }
}

#[cfg(test)]
#[path = "mkproof_tests.rs"]
mod mkproof_tests;

/// The numbers of messages a pair's ring has DELIVERED over every reachable state of the delivery configuration (the prefixes `1..=n` of data ids the real-kernel replay re-drives).
pub fn delivered_prefixes() -> Vec<u8> {
    let init = State::init();
    let mut seen: HashSet<State> = HashSet::new();
    seen.insert(init.clone());
    let mut q = VecDeque::from([init]);
    let mut out: HashSet<u8> = HashSet::new();
    while let Some(s) = q.pop_front() {
        for a in 0..N {
            for b in 0..N {
                out.insert(s.delivered[a][b]);
            }
        }
        for (_, t) in successors(&s, Bug::None, CFG_DELIVERY) {
            if seen.insert(t.clone()) {
                q.push_back(t);
            }
        }
    }
    let mut v: Vec<u8> = out.into_iter().collect();
    v.sort_unstable();
    v
}

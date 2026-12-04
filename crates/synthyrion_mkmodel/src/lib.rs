// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The multikernel protocol model.** TLA+-style: a state, a set of actions, invariants; the explorer visits every reachable state (breadth first, a hash set
//! of seen states) up to a bound on the number of epochs, and returns either the number of states checked or the SHORTEST trace to a violation.
//!
//! The model is deliberately small and exact rather than large and sampled: `N` nodes, `R` resources (cores or partitions: the protocol does not tell them apart),
//! one ring per ordered node pair of depth `K`, epochs bounded by `EMAX`. Every number is printed by [`Report`], so a result is read as "no violation among
//! these many states with these parameters", never as an unbounded claim.
//!
//! What the actions are (one-to-one with section 7 and 5 of the design document):
//! * `Send` / `Deliver`: data messages on a ring. Delivery pops the front; the receiver checks that the id is exactly the next one (D1).
//! * `Offer(a,b,r)`: node `a`, which owns `r`, quiesces it and sends `OFFER(r,e)` to `b`.
//! * `Accept`: `b` receives the offer and answers `ACCEPT`/`REFUSE`.
//! * `Commit`: `a` receives `ACCEPT` and performs THE decision point, a compare-and-set on the table record `(owner, epoch)`; on success the owner becomes `b`
//!   with `epoch + 1` and `COMMIT` is sent to `b`.
//! * `Join`: `b` receives `COMMIT` and installs the resource if the epoch is current (S1).
//! * `Crash(n)`: node `n` dies: everything it held is forgotten, its rings are dropped. `Reclaim(r)`: the supervisor frees a resource whose owner is dead
//!   (`epoch + 1`), `Assign(r,n)` gives a free resource to a live node (`epoch + 1`).
//! * `Act(n,r)`: node `n` uses a resource it believes it owns; the invariant says that belief is current.
#![forbid(unsafe_code)]

use std::collections::{HashMap, VecDeque};

pub const N: usize = 3;
pub const R: usize = 1; // one resource suffices for ownership (I2/I3); the protocol does not couple resources
pub const K: usize = 2; // ring depth
pub const EMAX: u8 = 2; // epochs explored: 0..=EMAX

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bug {
    /// The protocol as designed.
    None,
    /// The commit does not compare-and-set: it writes `owner = b` whatever the record says, and `a` may be offered again while already offered.
    NoCas,
    /// A full ring overwrites its oldest slot instead of refusing.
    Overwrite,
    /// Reclaim frees a resource without checking the owner is dead (so the live owner keeps using it while it is re-issued).
    ReclaimLive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Data,
    Offer,
    Accept,
    Refuse,
    Commit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Msg {
    pub kind: Kind,
    pub r: u8,
    pub e: u8,
    pub id: u8, // data id; 0 for protocol messages
}

/// What node `n` believes about resource `r`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Local {
    None,
    Owned(u8),        // epoch
    Offered(u8, u8),  // epoch, to
    Accepted(u8, u8), // epoch, to: the answer came back, the commit is next
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Record {
    pub owner: Option<u8>, // None = free
    pub epoch: u8,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct State {
    pub alive: [bool; N],
    pub table: [Record; R],
    pub local: [[Local; R]; N],
    /// ring[a][b] : messages from a to b, oldest first
    pub ring: [[Vec<Msg>; N]; N],
    pub sent: [[u8; N]; N],      // data ids handed out per pair
    pub delivered: [[u8; N]; N], // last data id delivered per pair
    pub violation: Option<&'static str>,
    pub crashes: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    Send(u8, u8),
    Deliver(u8, u8),
    Offer(u8, u8, u8),
    Commit(u8, u8),
    Crash(u8),
    Reclaim(u8),
    Assign(u8, u8),
    Act(u8, u8),
}

impl State {
    pub fn init() -> State {
        let mut table = [Record { owner: None, epoch: 0 }; R];
        let mut local = [[Local::None; R]; N];
        // resource r starts owned by node r % N, epoch 0
        for (r, rec) in table.iter_mut().enumerate() {
            let o = r % N;
            rec.owner = Some(o as u8);
            local[o][r] = Local::Owned(0);
        }
        State {
            alive: [true; N],
            table,
            local,
            ring: std::array::from_fn(|_| std::array::from_fn(|_| Vec::new())),
            sent: [[0; N]; N],
            delivered: [[0; N]; N],
            violation: None,
            crashes: 0,
        }
    }
}

/// The invariants. `None` = all hold. These are what a QEMU or silicon run is also checked against.
pub fn invariant(s: &State) -> Option<&'static str> {
    if let Some(v) = s.violation {
        return Some(v);
    }
    for r in 0..R {
        // I2: at most one node believes it owns r with an epoch it may act on; and it is the table's owner at the table's epoch
        let owners: Vec<usize> = (0..N).filter(|&n| matches!(s.local[n][r], Local::Owned(_))).collect();
        if owners.len() > 1 {
            return Some("I3 double ownership: two nodes both hold the resource as Owned");
        }
        if let Some(&n) = owners.first() {
            if let Local::Owned(e) = s.local[n][r] {
                if s.table[r].owner != Some(n as u8) || s.table[r].epoch != e {
                    return Some("I2 a node holds the resource at an epoch/owner the table does not record");
                }
            }
        }
    }
    for n in 0..N {
        if !s.alive[n] && (0..R).any(|r| s.local[n][r] != Local::None) {
            return Some("a dead node still holds a resource");
        }
    }
    None
}

fn push(ring: &mut Vec<Msg>, m: Msg, bug: Bug) -> bool {
    if ring.len() >= K {
        if bug == Bug::Overwrite {
            ring.remove(0);
            ring.push(m);
            return true;
        }
        return false; // full: refuse, never overwrite
    }
    ring.push(m);
    true
}

/// Every action enabled in `s`, with its successor.
pub fn successors(s: &State, bug: Bug, cfg: Cfg) -> Vec<(Action, State)> {
    let mut out = Vec::new();
    for a in 0..N {
        if !s.alive[a] {
            continue;
        }
        // Send a data message a -> b
        for b in 0..N {
            if a == b || !s.alive[b] {
                continue;
            }
            if s.sent[a][b] < cfg.data_cap {
                let mut t = s.clone();
                let id = t.sent[a][b] + 1;
                if push(&mut t.ring[a][b], Msg { kind: Kind::Data, r: 0, e: 0, id }, bug) {
                    t.sent[a][b] = id;
                    out.push((Action::Send(a as u8, b as u8), t));
                }
            }
        }
        // Offer
        for r in 0..R {
            if !cfg.protocol {
                break;
            }
            let offerable = matches!(s.local[a][r], Local::Owned(_)) || (bug == Bug::NoCas && matches!(s.local[a][r], Local::Offered(..)));
            if !offerable {
                continue;
            }
            let e = match s.local[a][r] {
                Local::Owned(e) | Local::Offered(e, _) => e,
                _ => continue,
            };
            for b in 0..N {
                if a == b || !s.alive[b] || e >= EMAX {
                    continue;
                }
                let mut t = s.clone();
                if push(&mut t.ring[a][b], Msg { kind: Kind::Offer, r: r as u8, e, id: 0 }, bug) {
                    t.local[a][r] = Local::Offered(e, b as u8);
                    out.push((Action::Offer(a as u8, b as u8, r as u8), t));
                }
            }
        }
        // Commit (the decision point) once the accept came back
        for r in 0..R {
            if let Local::Accepted(e, b) = s.local[a][r] {
                let mut t = s.clone();
                let rec = t.table[r];
                let cas_ok = rec.owner == Some(a as u8) && rec.epoch == e;
                if cas_ok || bug == Bug::NoCas {
                    t.table[r] = Record { owner: Some(b), epoch: e + 1 };
                    t.local[a][r] = Local::None;
                    if t.alive[b as usize] {
                        let _ = push(&mut t.ring[a][b as usize], Msg { kind: Kind::Commit, r: r as u8, e: e + 1, id: 0 }, bug);
                    }
                    out.push((Action::Commit(a as u8, r as u8), t));
                } else {
                    // the compare-and-set failed: the offer is void, the node gives up its claim and keeps nothing
                    t.local[a][r] = Local::None;
                    out.push((Action::Commit(a as u8, r as u8), t));
                }
            }
        }
        // Act on a resource it holds
        for r in 0..R {
            if let Local::Owned(e) = s.local[a][r] {
                let mut t = s.clone();
                if t.table[r].owner != Some(a as u8) || t.table[r].epoch != e {
                    t.violation = Some("S1 a node acted on a resource at a stale epoch");
                }
                out.push((Action::Act(a as u8, r as u8), t));
            }
        }
        // Crash (at most one per run: the bound that keeps the exploration finite and readable)
        if s.crashes < cfg.crash_budget {
            let mut t = s.clone();
            t.crashes += 1;
            t.alive[a] = false;
            for r in 0..R {
                t.local[a][r] = Local::None;
            }
            for x in 0..N {
                t.ring[a][x].clear();
                t.ring[x][a].clear();
            }
            out.push((Action::Crash(a as u8), t));
        }
    }
    // Deliver the front of ring a -> b
    for a in 0..N {
        for b in 0..N {
            if a == b || s.ring[a][b].is_empty() || !s.alive[b] {
                continue;
            }
            let mut t = s.clone();
            let m = t.ring[a][b].remove(0);
            match m.kind {
                Kind::Data => {
                    if m.id != t.delivered[a][b] + 1 {
                        t.violation = Some("D1 a data message was lost, duplicated or reordered");
                    }
                    t.delivered[a][b] = m.id;
                }
                Kind::Offer => {
                    // b accepts if it is alive and the resource is not one it already holds; it replies on the ring b -> a
                    let r = m.r as usize;
                    let ok = t.local[b][r] == Local::None;
                    let kind = if ok { Kind::Accept } else { Kind::Refuse };
                    if t.alive[a] {
                        let _ = push(&mut t.ring[b][a], Msg { kind, r: m.r, e: m.e, id: 0 }, bug);
                    }
                }
                Kind::Accept => {
                    let r = m.r as usize;
                    // b is the OFFERER here (the message came from the accepter a)
                    if let Local::Offered(e, to) = t.local[b][r] {
                        if e == m.e && to as usize == a {
                            t.local[b][r] = Local::Accepted(e, to);
                        }
                    } else if bug == Bug::NoCas {
                        // the bug: an ACCEPT is believed whatever the offerer's own record says (a second accept for an offer already committed)
                        t.local[b][r] = Local::Accepted(m.e, a as u8);
                    }
                }
                Kind::Refuse => {
                    let r = m.r as usize;
                    if let Local::Offered(e, to) = t.local[b][r] {
                        if e == m.e && to as usize == a {
                            t.local[b][r] = Local::Owned(e); // back to Owned at the same epoch
                        }
                    }
                }
                Kind::Commit => {
                    let r = m.r as usize;
                    let current = t.table[r].owner == Some(b as u8) && t.table[r].epoch == m.e;
                    if current {
                        t.local[b][r] = Local::Owned(m.e);
                    } // else: stale, dropped
                }
            }
            out.push((Action::Deliver(a as u8, b as u8), t));
        }
    }
    // Reclaim and Assign (the supervisor)
    for r in 0..R {
        if let Some(o) = s.table[r].owner {
            let dead = !s.alive[o as usize];
            if (dead || bug == Bug::ReclaimLive) && s.table[r].epoch < EMAX {
                let mut t = s.clone();
                t.table[r] = Record { owner: None, epoch: s.table[r].epoch + 1 };
                out.push((Action::Reclaim(r as u8), t));
            }
        } else {
            for n in 0..N {
                if s.alive[n] {
                    let mut t = s.clone();
                    t.table[r] = Record { owner: Some(n as u8), epoch: s.table[r].epoch };
                    t.local[n][r] = Local::Owned(s.table[r].epoch);
                    out.push((Action::Assign(r as u8, n as u8), t));
                }
            }
        }
    }
    out
}

#[derive(Debug)]
pub struct Report {
    pub states: usize,
    pub bug: Bug,
    pub n: usize,
    pub r: usize,
    pub k: usize,
    pub emax: u8,
}

#[derive(Debug)]
pub struct Counterexample {
    pub what: &'static str,
    pub trace: Vec<Action>,
    pub states_visited: usize,
}

/// What one exploration enables.
#[derive(Clone, Copy, Debug)]
pub struct Cfg {
    /// data messages each ordered pair may send
    pub data_cap: u8,
    /// the ownership protocol (offer / accept / commit) on or off
    pub protocol: bool,
    /// node crashes allowed in a run
    pub crash_budget: u8,
}

/// The two explorations a result is made of: the OWNERSHIP protocol (one data message per pair, one crash) and DELIVERY (no ownership traffic, three data messages
/// per pair through a ring of depth 2, one crash). Splitting them keeps each exhaustive and small.
pub const CFG_OWNERSHIP: Cfg = Cfg { data_cap: 1, protocol: true, crash_budget: 1 };
pub const CFG_DELIVERY: Cfg = Cfg { data_cap: 3, protocol: false, crash_budget: 1 };

/// Visit every reachable state under `bug` in both configurations. `Ok` = no invariant violated in any reachable state; `Err` = the shortest trace to a violation.
pub fn explore(bug: Bug) -> Result<Report, Counterexample> {
    let a = explore_cfg(bug, CFG_OWNERSHIP)?;
    let b = explore_cfg(bug, CFG_DELIVERY)?;
    Ok(Report { states: a.states + b.states, ..a })
}

/// Visit every reachable state of one configuration.
pub fn explore_cfg(bug: Bug, cfg: Cfg) -> Result<Report, Counterexample> {
    let init = State::init();
    let mut seen: HashMap<State, (Option<usize>, Option<Action>)> = HashMap::new();
    let mut order: Vec<State> = vec![init.clone()];
    seen.insert(init.clone(), (None, None));
    let mut q: VecDeque<usize> = VecDeque::new();
    q.push_back(0);
    if let Some(w) = invariant(&init) {
        return Err(Counterexample { what: w, trace: vec![], states_visited: 1 });
    }
    while let Some(i) = q.pop_front() {
        let s = order[i].clone();
        for (act, t) in successors(&s, bug, cfg) {
            if seen.contains_key(&t) {
                continue;
            }
            seen.insert(t.clone(), (Some(i), Some(act)));
            order.push(t.clone());
            let idx = order.len() - 1;
            if let Some(w) = invariant(&t) {
                // rebuild the trace
                let mut trace = Vec::new();
                let mut cur = idx;
                loop {
                    let (p, a) = seen[&order[cur]].clone();
                    match (p, a) {
                        (Some(p), Some(a)) => {
                            trace.push(a);
                            cur = p;
                        }
                        _ => break,
                    }
                }
                trace.reverse();
                return Err(Counterexample { what: w, trace, states_visited: order.len() });
            }
            q.push_back(idx);
        }
    }
    Ok(Report { states: order.len(), bug, n: N, r: R, k: K, emax: EMAX })
}

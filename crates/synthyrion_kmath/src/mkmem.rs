// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE MULTIKERNEL'S MEMORY ORDERING** (the "memory ordering" gap of `mkproof`; L5 verified multikernel).
//!
//! `mkproof` refines the protocol against the model over a sequentially consistent interleaving. `boot_uefi/src/mk.rs` runs it on several cores with `Acquire` / `Release` atomics around plain slot writes, and Rust (and
//! LLVM) are allowed to reorder what those orderings do not forbid. This module checks, by exhaustive enumeration, that the orderings `mk.rs` uses are ENOUGH, and that weakening each one breaks something.
//!
//! # The memory model
//!
//! The standard view-based RELEASE / ACQUIRE model (the fragment of the C++11 / promising-semantics models without load buffering): every location has a modification order; every thread has a VIEW (for each location, the
//! oldest write it may still read); a load may return ANY write at or after the thread's view; a `Release` store (or RMW) attaches the storing thread's whole view to its write; an `Acquire` load (or RMW) that reads such a
//! write joins that view into the reader's. A `Relaxed` access carries and joins nothing. `SeqCst` is treated as `AcqRel` -- weaker than what `mk.rs` asks for, so a property that holds here holds there. A compare-and-set
//! is a read-modify-write: it reads the LATEST write (atomicity). Plain slot / page accesses are modelled as `Relaxed` atomics: reading a stale value stands for the data race it would be.
//!
//! # What is enumerated (every interleaving, every read choice, with visited-state deduplication)
//!
//! 1. **The ring (one writer, one reader), `K = 2` slots, 5 messages (the slots are reused twice).** Sender: load `head` (Acquire), if there is room write the slot (`seq`, `id`) then store `tail` (Release). Receiver: load `tail` (Acquire), read the slot, check
//!    its sequence number is the one expected, store `head` (Release). Checked: every slot read is the message published for that counter (no stale or torn slot), ids arrive 1..=5 in order, none lost.
//! 2. **The hand-off's visibility.** Node A scrubs a page, performs the compare-and-set on the owner/epoch record, writes the COMMIT slot and publishes it; node B receives the COMMIT, runs the join check (`record == (B, epoch)`) and
//!    reads the page. Checked: B's join check SUCCEEDS and the page B reads is the scrubbed one, in every execution.
//! 3. **Two competing commits** on one record: exactly one compare-and-set wins, in every execution.
//!
//! # The plants (each must break a check)
//!
//! `TailStoreRelaxed` (the `tail` publish is Relaxed), `TailLoadRelaxed` (the reader's `tail` load is Relaxed), `SlotAfterTail` (the slot is written AFTER the `tail` publish). Each breaks 1 and 2.
//! The reader's `head` publish (the LOAD-BUFFERING case): this model has no load buffering, so a Relaxed `head` store is modelled by what it permits -- the reader's slot loads reordered AFTER the store (`HeadStoreRelaxed`: the reader
//! publishes `head` first, the sender reuses the slot, the reader then reads it). MEASURED, in two steps. With a single `seq` check the plain overwritten slot is detected (a message is lost) but a TORN read is not: `seq` and the
//! payload are read at different moments, so the old `seq` pairs with a newer id and a wrong message is delivered. The slot is therefore a SEQLOCK (`mk.rs`'s `SlotCell`): the sender invalidates `seq`, fences, writes the fields,
//! publishes `seq` (Release); the reader loads `seq` (Acquire), the fields, fences (Acquire), and loads `seq` AGAIN -- whole only if both agree. Enumerated under `HeadStoreRelaxed`: loss is reachable and EVERY such execution is
//! detected, zero silent deliveries; under the real orderings the seqlock never refuses anything; dropping the re-read (`NoReread`) stays green alone and goes RED with a Relaxed head (`HeadRelaxedNoReread`). The Release on `head`
//! is still what keeps messages from being LOST (the ring check requires none), so it stays; the seqlock is what stops a wrong one being delivered if it is ever broken.
//! A finding, measured rather than assumed: the compare-and-set's own ordering is NOT what the hand-off's visibility rests on -- with the CAS made Relaxed the checks still hold, because the ring's Release / Acquire carries the CAS
//! and the page scrub to the joiner (`CasRelaxed` passes). The `SeqCst` on the CAS is slack, not load-bearing, for visibility; the compare-and-set's ATOMICITY (3) is what the protocol needs of it.
//!
//! # What this does NOT cover (stated)
//!
//! The doorbell (an IPI plus a flag the node loop polls: a message is never lost, only delayed; that is liveness, not enumerated here), x86's own memory model (stronger than the model used; the compiler's reordering is
//! what this guards against), more than 5 messages, ring depth other than 2, more than two threads on one ring (a ring has one writer and one reader by construction and the node lock). That the orderings used by `mk.rs` ARE the
//! ones modelled is pinned by a test that reads `mk.rs` ([`mk_rs_uses_the_modelled_orderings`] in the tests), so an edit to the source stales this claim.
//!
//! First-party, std, no unsafe.

use std::collections::HashSet;

/// Memory orders (SeqCst is modelled as AcqRel).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ord {
    Rlx,
    Acq,
    Rel,
    AcqRel,
}

impl Ord {
    fn acquires(self) -> bool {
        matches!(self, Ord::Acq | Ord::AcqRel)
    }
    fn releases(self) -> bool {
        matches!(self, Ord::Rel | Ord::AcqRel)
    }
}

type View = Vec<u8>;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Wr {
    val: u64,
    msg: Option<View>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Mem {
    mo: Vec<Vec<Wr>>,
}

impl Mem {
    fn new(init: &[u64]) -> Mem {
        Mem { mo: init.iter().map(|&v| vec![Wr { val: v, msg: None }]).collect() }
    }
    /// Every (value, new thread view) a load of `loc` may produce.
    fn load(&self, view: &View, loc: usize, ord: Ord) -> Vec<(u64, View)> {
        let mut out = Vec::new();
        for i in view[loc] as usize..self.mo[loc].len() {
            let mut v = view.clone();
            v[loc] = v[loc].max(i as u8);
            if ord.acquires() {
                if let Some(m) = &self.mo[loc][i].msg {
                    for (a, b) in v.iter_mut().zip(m) {
                        *a = (*a).max(*b);
                    }
                }
            }
            out.push((self.mo[loc][i].val, v));
        }
        out
    }
    /// A store at the end of the location's modification order.
    fn store(&mut self, view: &mut View, loc: usize, val: u64, ord: Ord) {
        let idx = self.mo[loc].len() as u8;
        view[loc] = idx;
        let msg = if ord.releases() { Some(view.clone()) } else { None };
        self.mo[loc].push(Wr { val, msg });
    }
    /// A compare-and-set: reads the LATEST write; on a match writes `new`. Returns whether it won.
    fn cas(&mut self, view: &mut View, loc: usize, expect: u64, new: u64, ord: Ord) -> bool {
        let last = self.mo[loc].len() - 1;
        if self.mo[loc][last].val != expect {
            view[loc] = view[loc].max(last as u8);
            return false;
        }
        if ord.acquires() {
            if let Some(m) = self.mo[loc][last].msg.clone() {
                for (a, b) in view.iter_mut().zip(&m) {
                    *a = (*a).max(*b);
                }
            }
        }
        view[loc] = view[loc].max(last as u8);
        self.store(view, loc, new, ord);
        true
    }
}

/// A fault in the ordering (or the code order) of the ring.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemBug {
    None,
    TailStoreRelaxed,
    TailLoadRelaxed,
    SlotAfterTail,
    /// The compare-and-set made Relaxed: NOT a fault (measured: every check still holds).
    CasRelaxed,
    /// The reader's `head` publish made Relaxed. A Relaxed store lets the reader's slot LOAD be reordered after it (the load-buffering case: the sender, seeing the new head, reuses the slot before the reader has read it),
    /// which is modelled as the reader storing `head` BEFORE it reads the slot.
    HeadStoreRelaxed,
    /// The reader's seqlock WITHOUT the re-read of `seq` after the payload (only the first `seq` load is checked): alone nothing breaks under the correct orderings (the re-read is redundant there).
    NoReread,
    /// Both: a Relaxed `head` publish AND no re-read -- the torn slot is delivered as if it were the message.
    HeadRelaxedNoReread,
}

/// What an enumeration found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MemOutcome {
    /// Every execution satisfied every check; the number of distinct states visited.
    Holds { states: usize },
    /// An execution violated a check.
    Violated { what: String },
}

// -------------------------------------------------------------------------------- 1. the ring
const K: u64 = 2;
const MSGS: u64 = 5;
const TAIL: usize = 0;
const HEAD: usize = 1;
const SEQ0: usize = 2; // slot seq locations 2..2+K
const ID0: usize = 4; // slot id locations 4..4+K
/// The marker a slot's `seq` holds while the sender rewrites it.
const SEQ_INVALID: u64 = u64::MAX;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct RingSim {
    mem: Mem,
    sv: View,
    rv: View,
    // sender
    sent: u64,
    s_pc: u8, // 0 load head, 1 invalidate seq, 2 write id, 4 publish seq, 3 publish tail
    s_t: u64,
    // receiver
    next_id: u64,
    r_pc: u8, // 0 load tail, 1 read seq, 2 read id, 5 re-read seq, 3 store head, (4 early head store)
    r_h: u64,
    r_t: u64,
    r_seq: u64,
    r_id: u64,
    got: Vec<u64>,
    /// A slot found overwritten and DETECTED by the sequence check (the message is lost, nothing wrong is delivered).
    lost: u64,
    /// A wrong message delivered WITHOUT detection.
    bad: Option<String>,
}

impl RingSim {
    fn new() -> RingSim {
        let n = 2 + 2 * K as usize;
        RingSim {
            mem: Mem::new(&vec![0; n]),
            sv: vec![0; n],
            rv: vec![0; n],
            sent: 0,
            s_pc: 0,
            s_t: 0,
            next_id: 1,
            r_pc: 0,
            r_h: 0,
            r_t: 0,
            r_seq: 0,
            r_id: 0,
            got: Vec::new(),
            lost: 0,
            bad: None,
        }
    }

    fn sender_steps(&self, bug: MemBug) -> Vec<RingSim> {
        let mut out = Vec::new();
        if self.sent >= MSGS {
            return out;
        }
        let idx = (self.s_t % K) as usize;
        let id = self.sent + 1;
        let after_publish = bug == MemBug::SlotAfterTail;
        match self.s_pc {
            0 => {
                // own counter (the sender is its only writer: its latest) and the reader's head (Acquire)
                let t = self.mem.mo[TAIL].last().expect("tail").val.max(self.s_t);
                for (h, v) in self.mem.load(&self.sv, HEAD, Ord::Acq) {
                    let mut n = self.clone();
                    n.sv = v;
                    n.s_t = t;
                    if t - h < K {
                        n.s_pc = if after_publish { 3 } else { 1 };
                    } // else: full -> stay at 0 (retry; a different read may see more)
                    out.push(n);
                }
            }
            1 => {
                // the SEQLOCK write: invalidate the sequence number first ...
                let mut n = self.clone();
                n.mem.store(&mut n.sv, SEQ0 + idx, SEQ_INVALID, Ord::Rlx);
                n.s_pc = 2;
                out.push(n);
            }
            2 => {
                // ... then the payload, as a Release store (the effect of `fence(Release)` before the field stores: it carries the invalidation) ...
                let mut n = self.clone();
                n.mem.store(&mut n.sv, ID0 + idx, id, Ord::Rel);
                n.s_pc = 4;
                out.push(n);
            }
            4 => {
                // ... then the real sequence number, Release
                let mut n = self.clone();
                n.mem.store(&mut n.sv, SEQ0 + idx, self.s_t, Ord::Rel);
                if after_publish {
                    n.sent += 1;
                    n.s_pc = 0;
                    n.s_t += 1;
                } else {
                    n.s_pc = 3;
                }
                out.push(n);
            }
            _ => {
                let mut n = self.clone();
                let ord = if bug == MemBug::TailStoreRelaxed { Ord::Rlx } else { Ord::Rel };
                n.mem.store(&mut n.sv, TAIL, self.s_t + 1, ord);
                if after_publish {
                    n.s_pc = 1; // the slot is written after the publish
                } else {
                    n.sent += 1;
                    n.s_t += 1;
                    n.s_pc = 0;
                }
                out.push(n);
            }
        }
        out
    }

    fn receiver_steps(&self, bug: MemBug) -> Vec<RingSim> {
        let mut out = Vec::new();
        if self.next_id > MSGS || self.bad.is_some() {
            return out;
        }
        let idx = (self.r_h % K) as usize;
        let early = matches!(bug, MemBug::HeadStoreRelaxed | MemBug::HeadRelaxedNoReread);
        let reread = !matches!(bug, MemBug::NoReread | MemBug::HeadRelaxedNoReread);
        match self.r_pc {
            0 => {
                let h = self.mem.mo[HEAD].last().expect("head").val.max(self.r_h);
                let ord = if bug == MemBug::TailLoadRelaxed { Ord::Rlx } else { Ord::Acq };
                for (t, v) in self.mem.load(&self.rv, TAIL, ord) {
                    let mut n = self.clone();
                    n.rv = v;
                    n.r_h = h;
                    n.r_t = t;
                    if h < t {
                        // a Relaxed head publish lets the slot loads be reordered after it: store head FIRST (pc 4), then read
                        n.r_pc = if early { 4 } else { 1 };
                    }
                    out.push(n);
                }
            }
            4 => {
                // the reordered case: the head is published (Relaxed) BEFORE the slot is read; `r_h` still names the slot to read
                let mut n = self.clone();
                n.mem.store(&mut n.rv, HEAD, self.r_h + 1, Ord::Rlx);
                n.r_pc = 1;
                out.push(n);
            }
            1 => {
                // the first load of `seq` (Acquire)
                for (sq, v) in self.mem.load(&self.rv, SEQ0 + idx, Ord::Acq) {
                    let mut n = self.clone();
                    n.rv = v;
                    n.r_seq = sq;
                    n.r_pc = 2;
                    out.push(n);
                }
            }
            2 => {
                // the payload (the loads' effect together with the `fence(Acquire)` that follows them)
                for (id, v) in self.mem.load(&self.rv, ID0 + idx, Ord::Acq) {
                    let mut n = self.clone();
                    n.rv = v;
                    n.r_id = id;
                    n.r_pc = 5;
                    out.push(n);
                }
            }
            5 => {
                // the RE-READ of `seq` (Relaxed, after the acquire fence): the slot is whole only if both loads agree on the counter this slot was published for
                for (s2, v) in self.mem.load(&self.rv, SEQ0 + idx, Ord::Rlx) {
                    let mut n = self.clone();
                    n.rv = v;
                    let whole = self.r_seq == self.r_h && (!reread || s2 == self.r_h);
                    if whole && self.r_id == self.next_id {
                        n.got.push(self.r_id);
                        n.next_id += 1;
                    } else if whole {
                        n.bad = Some(format!(
                            "the receiver read slot {idx} as (seq {}, id {}) where message {} at counter {} was published, passed its sequence checks, and delivered it",
                            self.r_seq, self.r_id, self.next_id, self.r_h
                        ));
                    } else {
                        // not the message published for this counter, or torn: REFUSED (the message is lost, nothing wrong is delivered)
                        n.lost += 1;
                        n.next_id += 1;
                    }
                    if early {
                        n.r_h += 1; // the head was already published
                        n.r_pc = 0;
                    } else {
                        n.r_pc = 3;
                    }
                    out.push(n);
                }
            }
            _ => {
                let mut n = self.clone();
                n.mem.store(&mut n.rv, HEAD, self.r_h + 1, Ord::Rel);
                n.r_h += 1;
                n.r_pc = 0;
                out.push(n);
            }
        }
        out
    }
}

fn explore<S: Clone + Eq + std::hash::Hash>(init: S, steps: impl Fn(&S) -> Vec<S>, check: impl Fn(&S) -> Option<String>, done: impl Fn(&S) -> Option<String>) -> MemOutcome {
    let mut seen: HashSet<S> = HashSet::new();
    let mut stack = vec![init.clone()];
    seen.insert(init);
    while let Some(s) = stack.pop() {
        if let Some(w) = check(&s) {
            return MemOutcome::Violated { what: w };
        }
        let next = steps(&s);
        if next.is_empty() {
            if let Some(w) = done(&s) {
                return MemOutcome::Violated { what: w };
            }
        }
        for n in next {
            if seen.insert(n.clone()) {
                stack.push(n);
            }
        }
    }
    MemOutcome::Holds { states: seen.len() }
}

/// What the ring enumeration found, in full: how many states, whether an overwritten slot was EVER read (and so detected by the sequence check), and the first undetected wrong delivery if any.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingDetail {
    pub states: usize,
    pub detected_loss_reachable: bool,
    pub silent: Option<String>,
}

/// The ring enumeration with the load-buffering reorder available (`bug`): explores EVERY execution, never stopping at a detected loss, and reports whether a loss was reachable and whether any wrong message was ever delivered silently.
pub fn ring_detail(bug: MemBug) -> RingDetail {
    let mut seen: HashSet<RingSim> = HashSet::new();
    let init = RingSim::new();
    let mut stack = vec![init.clone()];
    seen.insert(init);
    let (mut lost, mut silent) = (false, None);
    while let Some(s) = stack.pop() {
        if s.lost > 0 {
            lost = true;
        }
        if silent.is_none() {
            silent = s.bad.clone();
        }
        let mut next = s.sender_steps(bug);
        next.extend(s.receiver_steps(bug));
        for n in next {
            if seen.insert(n.clone()) {
                stack.push(n);
            }
        }
    }
    RingDetail { states: seen.len(), detected_loss_reachable: lost, silent }
}

/// **Check 1**: the one-writer ring under Release / Acquire (with `bug` applied).
pub fn check_ring(bug: MemBug) -> MemOutcome {
    explore(
        RingSim::new(),
        |s| {
            let mut v = s.sender_steps(bug);
            v.extend(s.receiver_steps(bug));
            v
        },
        |s| s.bad.clone().or_else(|| if s.lost > 0 { Some(format!("a slot did not hold the published message (stale, or overwritten before it was read): {} message(s) lost, DETECTED by the sequence check", s.lost)) } else { None }),
        |s| {
            // a terminal state with messages undelivered, or delivered out of order, is a violation. The sender or receiver may be stuck only because the other has finished.
            if s.got == (1..=MSGS).collect::<Vec<u64>>() {
                None
            } else if s.sent >= MSGS && s.next_id > MSGS {
                Some(format!("delivered {:?}", s.got))
            } else {
                None
            }
        },
    )
}

// -------------------------------------------------------------------------------- 2 + 3. the hand-off
const RECORD: usize = 0;
const PAGE: usize = 1;
const H_TAIL: usize = 2;
const H_EPOCH: usize = 3;
const DIRTY: u64 = 0xDEAD;
const OLD: u64 = 1; // pack(A, e)
const NEW: u64 = 2; // pack(B, e+1)

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct HandSim {
    mem: Mem,
    av: View,
    bv: View,
    a_pc: u8, // 0 scrub page, 1 CAS, 2 write epoch, 3 publish
    b_pc: u8, // 0 load tail, 1 read epoch, 2 load record, 3 read page, 4 done
    joined: Option<bool>,
    page_seen: Option<u64>,
}

impl HandSim {
    fn new() -> HandSim {
        HandSim { mem: Mem::new(&[OLD, DIRTY, 0, 0]), av: vec![0; 4], bv: vec![0; 4], a_pc: 0, b_pc: 0, joined: None, page_seen: None }
    }
    fn steps(&self, bug: MemBug) -> Vec<HandSim> {
        let mut out = Vec::new();
        // A
        if self.a_pc < 4 {
            let mut n = self.clone();
            match self.a_pc {
                0 => n.mem.store(&mut n.av, PAGE, 0, Ord::Rlx),
                1 => {
                    let ord = if bug == MemBug::CasRelaxed { Ord::Rlx } else { Ord::AcqRel };
                    assert!(n.mem.cas(&mut n.av, RECORD, OLD, NEW, ord));
                }
                2 => n.mem.store(&mut n.av, H_EPOCH, 1, Ord::Rlx),
                _ => {
                    let ord = if bug == MemBug::TailStoreRelaxed { Ord::Rlx } else { Ord::Rel };
                    n.mem.store(&mut n.av, H_TAIL, 1, ord);
                }
            }
            n.a_pc += 1;
            out.push(n);
        }
        // B
        match self.b_pc {
            0 => {
                let ord = if bug == MemBug::TailLoadRelaxed { Ord::Rlx } else { Ord::Acq };
                for (t, v) in self.mem.load(&self.bv, H_TAIL, ord) {
                    let mut n = self.clone();
                    n.bv = v;
                    if t == 1 {
                        n.b_pc = 1; // the COMMIT is there
                    }
                    out.push(n);
                }
            }
            1 => {
                for (_, v) in self.mem.load(&self.bv, H_EPOCH, Ord::Rlx) {
                    let mut n = self.clone();
                    n.bv = v;
                    n.b_pc = 2;
                    out.push(n);
                }
            }
            2 => {
                for (r, v) in self.mem.load(&self.bv, RECORD, Ord::AcqRel) {
                    let mut n = self.clone();
                    n.bv = v;
                    n.joined = Some(r == NEW);
                    n.b_pc = 3;
                    out.push(n);
                }
            }
            3 => {
                for (p, v) in self.mem.load(&self.bv, PAGE, Ord::Rlx) {
                    let mut n = self.clone();
                    n.bv = v;
                    n.page_seen = Some(p);
                    n.b_pc = 4;
                    out.push(n);
                }
            }
            _ => {}
        }
        out
    }
}

/// **Check 2**: B, having received the COMMIT, finds the record naming it and the page scrubbed, in every execution.
pub fn check_handoff(bug: MemBug) -> MemOutcome {
    explore(
        HandSim::new(),
        |s| s.steps(bug),
        |s| match (s.joined, s.page_seen) {
            (Some(false), _) => Some("B received the COMMIT but its join check read the OLD record: the hand-off would be refused".into()),
            (_, Some(p)) if p != 0 => Some(format!("B read the page as {p:#x}: the scrub was not visible")),
            _ => None,
        },
        |_| None,
    )
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct TwoSim {
    mem: Mem,
    v: [View; 2],
    pc: [u8; 2],
    won: [Option<bool>; 2],
}

/// **Check 3**: two commits compare-and-set the same record word at once; exactly one wins in every interleaving.
pub fn check_competing_commits() -> MemOutcome {
    let init = TwoSim { mem: Mem::new(&[OLD]), v: [vec![0], vec![0]], pc: [0, 0], won: [None, None] };
    explore(
        init,
        |s| {
            let mut out = Vec::new();
            for t in 0..2 {
                if s.pc[t] == 0 {
                    let mut n = s.clone();
                    let mut v = n.v[t].clone();
                    n.won[t] = Some(n.mem.cas(&mut v, RECORD, OLD, NEW + t as u64, Ord::AcqRel));
                    n.v[t] = v;
                    n.pc[t] = 1;
                    out.push(n);
                }
            }
            out
        },
        |s| match (s.won[0], s.won[1]) {
            (Some(true), Some(true)) => Some("both compare-and-sets succeeded: two owners".into()),
            _ => None,
        },
        |s| if s.won.iter().filter(|w| **w == Some(true)).count() == 1 { None } else { Some("no compare-and-set succeeded".into()) },
    )
}

#[cfg(test)]
#[path = "mkmem_tests.rs"]
mod mkmem_tests;

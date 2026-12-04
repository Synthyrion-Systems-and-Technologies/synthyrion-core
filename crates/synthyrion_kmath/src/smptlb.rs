// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **TLB SHOOTDOWN IN THE MODEL** (F23 unit 2, 2026-10-24): no core keeps a stale translation after an unmap has RETURNED, and no frame is reused while a core can still reach it
//! through the old translation. Cores cache translations (a TLB), user code on a core fills and uses its TLB at any moment, and the cores that change a mapping do it under the big
//! kernel lock with the protocol of [`synthyrion_smp::shootdown`].
//!
//! # The model runs the REAL sequence
//!
//! The initiator executes [`synthyrion_smp::shootdown::unmap_steps`] and every target [`synthyrion_smp::shootdown::handler_steps`], one step at a time, interleaved in every possible way; the
//! target set, the mask updates, the acknowledgement test and "may a lock waiter take interrupts" are the real `synthyrion_smp::shootdown` functions. `boot_uefi/src/smp.rs` runs the SAME
//! step lists. What is modelled (not shared) is the machine: one page, two frames, a page-table entry `(frame, generation)`, a TLB entry per core, the pending bitmap, the lock.
//!
//! * **Cores**: `Idle` (running user code in the space or not), a kernel entry (`Kern`: takes the lock, holds it one step, releases), an unmap (`Op`, one at a time), or inside the IPI handler.
//!   User code on a core in the space can FILL its TLB from the page table at any time (`Touch`); a core may `Enter` the space, and `Leave` it with its TLB flushed or, tagged-TLB
//!   (PCID) style, WITHOUT a flush -- its entries then stay live and come back on the next `Enter`, which does not flush.
//! * **The lock** is abstract here (mutual exclusion and FIFO of the real ticket lock are `smplock`'s claim).
//! * **Interrupts**: a core takes the shootdown IPI when it is `Idle`, or spinning for the lock and [`spin_services_ipis`]; a lock HOLDER does not (it is in the kernel). A holder waiting for
//!   an acknowledgement from a core that cannot take the IPI is a DEADLOCK, found by L5.
//!
//! # Checks
//!
//! * **T1 no stale translation after the unmap returned**: no core's TLB holds an entry of a generation whose unmap has released the lock.
//! * **T3 no frame reuse behind a live translation**: when the frame is handed back to the allocator no TLB holds it under the unmapped generation.
//! * **T4 the mask covers every holder** (a lemma, switchable off so a plant is convicted by T1 alone): a core whose TLB holds an entry is in the active mask.
//! * **L5 no deadlock, no livelock trap**: from EVERY reachable state a quiescent state (all cores idle, lock free, nothing pending) is reachable.
//!
//! # The claim, with its bounds (stated, never implied)
//!
//! [`DOMAINS`]: 2 cores with 2 unmaps, 2 maps and 2 kernel entries; 3 cores with 1 unmap, 1 map and 1 kernel entry; 3 cores with 2 unmaps, 2 maps and 1 kernel entry; 4 cores with 1 unmap and 1 map. ONE page, TWO frames, one
//! unmap in flight at a time (the big lock serialises them). **Model-checked at those bounds, sequentially consistent.** NOT claimed: more cores or pages, ranges and huge pages,
//! concurrent unmaps (they cannot run: one lock), weak memory ordering, an IPI that is lost or delayed forever by the machine (the model delivers it once the target takes interrupts), PCID
//! generations other than "entries kept across a switch", the real kernel's page-table code.
//!
//! First-party, std, no unsafe.

use std::collections::{HashMap, VecDeque};

use synthyrion_smp::shootdown::{ack, complete, handler_steps, mask_enter, mask_leave, spin_services_ipis, targets, unmap_steps, HandlerStep, UnmapStep};

/// One sweep domain.
#[derive(Clone, Copy, Debug)]
pub struct Domain {
    pub cores: usize,
    pub unmaps: u8,
    pub maps: u8,
    pub kerns: u8,
}

/// The stated domains.
pub const DOMAINS: [Domain; 4] = [
    Domain { cores: 2, unmaps: 2, maps: 2, kerns: 2 },
    Domain { cores: 3, unmaps: 1, maps: 1, kerns: 1 },
    Domain { cores: 3, unmaps: 2, maps: 2, kerns: 1 },
    Domain { cores: 4, unmaps: 1, maps: 1, kerns: 0 },
];

/// Which lemma checks run (T1, T3 and L5 always do).
#[derive(Clone, Copy, Debug)]
pub struct Checks {
    pub mask_covers: bool,
}

/// An entry: (frame, generation of the mapping).
type E = (u8, u8);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Pc {
    Idle,
    /// A kernel entry: 0 = waiting for the lock, 1 = holds it.
    Kern(u8),
    /// An unmap at step index `idx` of [`unmap_steps`], with the entry it removed (frame, gen; (255, 0) before ChangePt).
    Op { idx: u8, frame: u8, gen: u8 },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct S {
    pt: Option<E>,
    tlb: Vec<Option<E>>,
    in_space: Vec<bool>,
    active: u32,
    pending: u32,
    lock: Option<u8>,
    pcs: Vec<Pc>,
    /// 0 = not in the handler; k = about to run `handler_steps()[k - 1]`.
    h: Vec<u8>,
    free: u8,
    next_gen: u8,
    /// Bit g: the unmap of generation g has returned.
    retired: u8,
    unmaps_left: u8,
    maps_left: u8,
    kerns_left: u8,
}

/// What a sweep found.
#[derive(Clone, Debug)]
pub enum TlbOutcome {
    Holds { states: usize, edges: usize, quiescent: usize },
    Violation { invariant: &'static str, detail: String, trace: Vec<String> },
}

fn quiescent(s: &S) -> bool {
    s.pcs.iter().all(|p| *p == Pc::Idle) && s.h.iter().all(|h| *h == 0) && s.lock.is_none() && s.pending == 0
}

fn check_state(s: &S, ck: Checks) -> Result<(), (&'static str, String)> {
    for (c, e) in s.tlb.iter().enumerate() {
        if let Some((f, g)) = e {
            if s.retired & (1 << g) != 0 {
                return Err(("T1 no stale translation after the unmap returned", format!("core {c} still caches frame {f} generation {g}, whose unmap has returned")));
            }
            if ck.mask_covers && s.active & (1 << c) == 0 {
                return Err(("T4 the mask covers every holder", format!("core {c} caches ({f},{g}) but is not in the active mask {:#b}", s.active)));
            }
        }
    }
    Ok(())
}

type Step = Result<Vec<(S, String)>, (&'static str, String)>;

/// Every enabled step of core `c`.
fn steps(s: &S, c: usize) -> Step {
    let mut out: Vec<(S, String)> = Vec::new();
    let hs = handler_steps();
    // Inside the handler: run its next step.
    if s.h[c] != 0 {
        let k = s.h[c] as usize - 1;
        let mut n = s.clone();
        let label = match hs[k] {
            HandlerStep::Flush => {
                n.tlb[c] = None;
                format!("core {c}: handler flushes")
            }
            HandlerStep::Ack => {
                n.pending = ack(n.pending, c);
                format!("core {c}: handler acknowledges")
            }
        };
        n.h[c] = if k + 1 == hs.len() { 0 } else { s.h[c] + 1 };
        out.push((n, label));
        return Ok(out);
    }
    // May this core take the shootdown IPI now?
    let spinning = match s.pcs[c] {
        Pc::Idle => true,
        Pc::Kern(0) => spin_services_ipis(),
        Pc::Op { idx, .. } => unmap_steps()[idx as usize] == UnmapStep::Acquire && spin_services_ipis(),
        _ => false,
    };
    if spinning && s.pending & (1 << c) != 0 {
        let mut n = s.clone();
        n.h[c] = 1;
        out.push((n, format!("core {c}: takes the shootdown IPI")));
    }
    match s.pcs[c] {
        Pc::Idle => {
            // User code in the space fills its TLB from the page table.
            if s.in_space[c] && s.tlb[c].is_none() {
                if let Some(e) = s.pt {
                    let mut n = s.clone();
                    n.tlb[c] = Some(e);
                    out.push((n, format!("core {c}: user access fills the TLB with {e:?}")));
                }
            }
            if s.lock.is_none() {
                if !s.in_space[c] {
                    let mut n = s.clone();
                    n.in_space[c] = true;
                    n.active = mask_enter(n.active, c);
                    out.push((n, format!("core {c}: enters the space (no TLB flush)")));
                } else {
                    for flushed in [true, false] {
                        let mut n = s.clone();
                        n.in_space[c] = false;
                        if flushed {
                            n.tlb[c] = None;
                        }
                        n.active = mask_leave(n.active, c, flushed);
                        out.push((n, format!("core {c}: leaves the space, TLB {}", if flushed { "flushed" } else { "kept (tagged)" })));
                    }
                }
                // Map: None -> Some(free frame), no shootdown needed (a non-present entry is never cached).
                if s.maps_left > 0 && s.pt.is_none() && s.free != 0 && s.pcs.iter().all(|p| !matches!(p, Pc::Op { .. })) {
                    let f = s.free.trailing_zeros() as u8;
                    let mut n = s.clone();
                    n.pt = Some((f, s.next_gen));
                    n.free &= !(1 << f);
                    n.next_gen += 1;
                    n.maps_left -= 1;
                    out.push((n, format!("core {c}: maps frame {f} generation {}", s.next_gen)));
                }
            }
            if s.kerns_left > 0 {
                let mut n = s.clone();
                n.pcs[c] = Pc::Kern(0);
                n.kerns_left -= 1;
                out.push((n, format!("core {c}: starts a kernel entry")));
            }
            if s.unmaps_left > 0 && s.pt.is_some() && s.pcs.iter().all(|p| !matches!(p, Pc::Op { .. })) {
                let mut n = s.clone();
                n.pcs[c] = Pc::Op { idx: 0, frame: 255, gen: 0 };
                n.unmaps_left -= 1;
                out.push((n, format!("core {c}: starts an unmap")));
            }
        }
        Pc::Kern(0) => {
            if s.lock.is_none() {
                let mut n = s.clone();
                n.lock = Some(c as u8);
                n.pcs[c] = Pc::Kern(1);
                out.push((n, format!("core {c}: kernel entry takes the lock")));
            }
        }
        Pc::Kern(_) => {
            let mut n = s.clone();
            n.lock = None;
            n.pcs[c] = Pc::Idle;
            out.push((n, format!("core {c}: kernel entry releases the lock")));
        }
        Pc::Op { idx, frame, gen } => {
            let st = unmap_steps()[idx as usize];
            let mut n = s.clone();
            let mut fr = frame;
            let mut ge = gen;
            let label;
            match st {
                UnmapStep::Acquire => {
                    if s.lock.is_some() {
                        return Ok(out);
                    }
                    n.lock = Some(c as u8);
                    label = format!("core {c}: unmap takes the lock");
                }
                UnmapStep::ChangePt => {
                    let Some((f, g)) = s.pt else {
                        return Err(("model", "an unmap found no mapping (only one unmap runs at a time, so this cannot happen)".into()));
                    };
                    n.pt = None;
                    fr = f;
                    ge = g;
                    label = format!("core {c}: unmap clears the page-table entry (frame {f} generation {g})");
                }
                UnmapStep::FlushLocal => {
                    n.tlb[c] = None;
                    label = format!("core {c}: unmap flushes its own TLB");
                }
                UnmapStep::Post => {
                    n.pending = targets(n.active, c);
                    label = format!("core {c}: unmap posts the shootdown to {:#b}", n.pending);
                }
                UnmapStep::WaitAcks => {
                    if !complete(s.pending) {
                        return Ok(out);
                    }
                    label = format!("core {c}: unmap sees the acknowledgements complete");
                }
                UnmapStep::Release => {
                    n.lock = None;
                    n.retired |= 1 << gen;
                    label = format!("core {c}: unmap releases the lock -- it RETURNS (generation {gen} retired)");
                }
                UnmapStep::FreeFrame => {
                    if let Some(h) = (0..s.tlb.len()).find(|&k| s.tlb[k] == Some((frame, gen))) {
                        return Err(("T3 no frame reuse behind a live translation", format!("frame {frame} is freed while core {h} still caches it under generation {gen}")));
                    }
                    n.free |= 1 << frame;
                    label = format!("core {c}: unmap frees frame {frame}");
                }
            }
            n.pcs[c] = if idx as usize + 1 == unmap_steps().len() { Pc::Idle } else { Pc::Op { idx: idx + 1, frame: fr, gen: ge } };
            out.push((n, label));
        }
    }
    Ok(out)
}

fn fail(inv: &'static str, detail: String, trace: Vec<String>) -> TlbOutcome {
    TlbOutcome::Violation { invariant: inv, detail, trace }
}

/// Sweep one domain.
pub fn sweep(d: Domain, ck: Checks) -> TlbOutcome {
    let init = S {
        pt: Some((0, 0)),
        tlb: vec![None; d.cores],
        in_space: vec![true; d.cores],
        active: (1u32 << d.cores) - 1,
        pending: 0,
        lock: None,
        pcs: vec![Pc::Idle; d.cores],
        h: vec![0; d.cores],
        free: 0b10,
        next_gen: 1,
        retired: 0,
        unmaps_left: d.unmaps,
        maps_left: d.maps,
        kerns_left: d.kerns,
    };
    let mut ix: HashMap<S, u32> = HashMap::new();
    let mut states: Vec<(S, u32, String)> = vec![(init.clone(), u32::MAX, String::new())];
    ix.insert(init, 0);
    let mut preds: Vec<Vec<u32>> = vec![Vec::new()];
    let mut q: VecDeque<u32> = VecDeque::from([0]);
    let mut edges = 0usize;
    let trace_of = |states: &Vec<(S, u32, String)>, mut i: u32| -> Vec<String> {
        let mut t = Vec::new();
        while i != u32::MAX {
            if !states[i as usize].2.is_empty() {
                t.push(states[i as usize].2.clone());
            }
            i = states[i as usize].1;
        }
        t.reverse();
        t
    };
    while let Some(i) = q.pop_front() {
        let s = states[i as usize].0.clone();
        if let Err((inv, det)) = check_state(&s, ck) {
            return fail(inv, det, trace_of(&states, i));
        }
        for c in 0..d.cores {
            let succ = match steps(&s, c) {
                Ok(v) => v,
                Err((inv, det)) => return fail(inv, det, trace_of(&states, i)),
            };
            for (n, label) in succ {
                edges += 1;
                let j = match ix.get(&n) {
                    Some(&j) => j,
                    None => {
                        let j = states.len() as u32;
                        ix.insert(n.clone(), j);
                        states.push((n, i, label));
                        preds.push(Vec::new());
                        q.push_back(j);
                        j
                    }
                };
                preds[j as usize].push(i);
            }
        }
    }
    // L5: every state reaches a quiescent one.
    let mut reach = vec![false; states.len()];
    let mut stack: Vec<u32> = (0..states.len() as u32).filter(|&i| quiescent(&states[i as usize].0)).collect();
    let nq = stack.len();
    for &i in &stack {
        reach[i as usize] = true;
    }
    while let Some(i) = stack.pop() {
        for &p in &preds[i as usize] {
            if !reach[p as usize] {
                reach[p as usize] = true;
                stack.push(p);
            }
        }
    }
    if let Some(bad) = reach.iter().position(|r| !r) {
        let s = &states[bad].0;
        return fail(
            "L5 no deadlock, no livelock trap",
            format!("from this state no quiescent state is reachable: pcs {:?} h {:?} lock {:?} pending {:#b} active {:#b}", s.pcs, s.h, s.lock, s.pending, s.active),
            trace_of(&states, bad as u32),
        );
    }
    TlbOutcome::Holds { states: states.len(), edges, quiescent: nq }
}

/// Every domain; the totals or the first violation.
pub fn prove_tlb(ck: Checks) -> TlbOutcome {
    let (mut st, mut ed, mut qu) = (0, 0, 0);
    for d in DOMAINS {
        match sweep(d, ck) {
            TlbOutcome::Holds { states, edges, quiescent } => {
                st += states;
                ed += edges;
                qu += quiescent;
            }
            v => return v,
        }
    }
    TlbOutcome::Holds { states: st, edges: ed, quiescent: qu }
}

#[cfg(test)]
#[path = "smptlb_tests.rs"]
mod smptlb_tests;

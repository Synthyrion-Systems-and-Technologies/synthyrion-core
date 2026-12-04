// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE BIG LOCK ITSELF, MODEL-CHECKED** (F23 unit 1, 2026-10-24). `smp` models the lock as "an `Option<core>`"; this module checks the lock AS IMPLEMENTED: the REAL
//! [`synthyrion_smp::lock::TicketLock`] methods, driven one atomic access at a time by `N` cores over EVERY interleaving, against an oracle that does not use the lock's arithmetic.
//!
//! # What a core does (one step = one atomic access of the real code)
//!
//! `rounds` times: either `lock()` = `take` (fetch-add on `next`) then `ready` polls (load of `serving`) until true, or `try_lock()` = `try_read` (load) then `try_cas`
//! (compare-and-set on `next`: ANOTHER core can take a ticket between the two); then it is in the critical section; then `unlock`. A `ready` poll that says "not yet" is
//! not a step (it changes nothing), so a state with no enabled step that is not a final state IS a deadlock.
//!
//! # The oracle
//!
//! A FIFO queue of core ids in the order tickets were taken. It never looks at a counter. At every state the checks are:
//!
//! * **L1 mutual exclusion**: at most one core is in the critical section.
//! * **L2 FIFO admission**: the core entering the critical section is the head of the oracle queue (the lock admits in ticket-take order).
//! * **L3 bounded waiting**: between taking a ticket and entering, at most `cores - 1` OTHER entries happen (no starvation). It is IMPLIED by L2; it is checked on its own and its
//!   measured maximum is reported (a bound that is never reached would be a bound that cannot fail: the test asserts it IS reached, `cores - 1`).
//! * **L4 counter consistency**: `next - serving` (wrapping) equals the number of tickets taken and not yet released, i.e. the oracle queue's length -- so the counters
//!   neither lose nor invent a ticket, also across `u32::MAX -> 0`.
//! * **L5 deadlock freedom**: every non-final state has an enabled step.
//! * **L6 termination with a free lock**: every final state has every core done, the oracle queue empty and `next == serving` (the lock is free), and the explored graph is
//!   finite (every step makes progress, so "every state reaches a final state under any scheduler that keeps scheduling enabled cores" is what L5 plus finiteness give).
//!
//! * **L7 hint neutrality** (F23 item 4, 2026-11-04): on every waiting state the REAL `wait_poll` (the waiter's yield hint) is driven at a poll that only pauses and at one that offers the CPU; the lock
//!   must come out unchanged, the answer must equal `ready`'s, and the offer must be made exactly when `wait_action` says so. Code-side plant: `synthyrion_smp/plant_wait_hint_bumps_serving`.
//!
//! The counters start at several places, including next to `u32::MAX`, so the wraparound arithmetic is crossed in every sweep.
//!
//! # The claim, with its bounds (stated, never implied)
//!
//! [`DOMAINS`]: 2 cores x 3 rounds, 3 cores x 2 rounds and 4 cores x 1 round with `lock()` and `try_lock()` rounds mixed, and 3 cores x 2 rounds and 4 cores x 2 rounds with `lock()` only, from 4 starting counters. **Model-checked at those bounds,
//! sequentially consistent.** NOT claimed: more cores or rounds, memory ordering (Acquire / Release pairs are tested in `synthyrion_smp` and run in QEMU and on silicon), a
//! waiter that loses its CPU (a virtualisation property: the lock is fair, hence collapses behind a descheduled waiter, see the equivalence doc 1c KNOWN DESIGN ITEM).
//!
//! # Plants (each must be CONVICTED by the NAMED invariant)
//!
//! [`Plant`] is a model-side fault (a core that skips the wait; a release done twice). The code-side plants are `synthyrion_smp` features (`plant_ticket_*`, `plant_lock_noop`), run
//! as `cargo test -p synthyrion_kmath --features synthyrion_smp/plant_...`: the same sweep must then fail.
//!
//! First-party, std, no unsafe.

use std::collections::{BTreeSet, VecDeque};

use synthyrion_smp::lock::TicketLock;

/// One sweep domain: `cores` cores each doing `rounds` acquisitions, and the starting `(next, serving)` values.
#[derive(Clone, Copy, Debug)]
pub struct Domain {
    pub cores: usize,
    pub rounds: u8,
    /// Odd cores use `try_lock()` and even cores `lock()`, alternating each round; otherwise every core uses `lock()` every round.
    pub mixed: bool,
}

/// The stated domains.
pub const DOMAINS: [Domain; 5] = [
    Domain { cores: 2, rounds: 3, mixed: true },
    Domain { cores: 3, rounds: 2, mixed: true },
    Domain { cores: 4, rounds: 1, mixed: true },
    Domain { cores: 3, rounds: 2, mixed: false },
    Domain { cores: 4, rounds: 2, mixed: false },
];

/// Starting counters (both equal: the lock is free): the origin, one ticket before the wrap, at the wrap edge, and mid-range.
pub const STARTS: [u32; 4] = [0, u32::MAX - 1, u32::MAX, 0x8000_0000];

/// A fault the model injects on one core (the code-side faults are `synthyrion_smp` features).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// A core enters the critical section without waiting for its turn.
    SkipWait,
    /// A core calls `unlock` twice.
    DoubleUnlock,
    /// Core 0 never leaves the critical section (a holder that hangs): every waiter waits forever.
    HoldForever,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Pc {
    /// Between acquisitions. `lock_next`: this round uses `lock()` (else `try_lock()`).
    Idle,
    /// Holds a ticket from `take`, polling `ready`.
    Waiting,
    /// `try_read` done, value in `seen`; the compare-and-set is next.
    TryRead,
    InCs,
    Done,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct C {
    pc: Pc,
    /// Rounds still to start.
    left: u8,
    /// The ticket (Waiting / InCs) or the serving value read by `try_read` (TryRead).
    val: u32,
    /// Other entries seen since this core took its ticket.
    overtaken: u8,
    /// Which style the CURRENT round uses (alternates, so both styles occur in every domain).
    use_lock: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct S {
    next: u32,
    serving: u32,
    cores: Vec<C>,
    /// The oracle: core ids in ticket-take order, not yet released.
    q: VecDeque<u8>,
}

/// What a sweep found.
#[derive(Clone, Debug)]
pub enum LockOutcome {
    Holds { states: usize, edges: usize, finals: usize, max_wait: u8 },
    Violation { invariant: &'static str, detail: String, trace: Vec<String> },
}

fn fail(inv: &'static str, detail: String, trace: &[String]) -> LockOutcome {
    LockOutcome::Violation { invariant: inv, detail, trace: trace.to_vec() }
}

fn check_state(s: &S, n: usize) -> Result<(), (&'static str, String)> {
    let in_cs = s.cores.iter().filter(|c| c.pc == Pc::InCs).count();
    if in_cs > 1 {
        return Err(("L1 mutual exclusion", format!("{in_cs} cores are in the critical section")));
    }
    let outstanding = s.next.wrapping_sub(s.serving) as usize;
    if outstanding != s.q.len() {
        return Err(("L4 counter consistency", format!("next {} - serving {} = {outstanding}, but {} tickets are outstanding", s.next, s.serving, s.q.len())));
    }
    for c in &s.cores {
        if c.overtaken as usize > n - 1 {
            return Err(("L3 bounded waiting", format!("a core was overtaken {} times with {n} cores", c.overtaken)));
        }
    }
    Ok(())
}

/// Every enabled step of core `i` in `s`: the successor state and a label. Drives the REAL lock for every effect.
fn steps(s: &S, i: usize, plant: Plant, d_mixed: bool) -> Result<Vec<(S, String)>, (&'static str, String)> {
    let c = &s.cores[i];
    let mut out = Vec::new();
    let lock = TicketLock::from_parts(s.next, s.serving);
    match c.pc {
        Pc::Idle if c.left > 0 => {
            if c.use_lock {
                let t = lock.take();
                let mut n = s.clone();
                (n.next, n.serving) = lock.snapshot();
                n.q.push_back(i as u8);
                n.cores[i] = C { pc: Pc::Waiting, val: t, overtaken: 0, ..c.clone() };
                out.push((n, format!("core {i}: take -> ticket {t}")));
            } else {
                let seen = lock.try_read();
                let mut n = s.clone();
                n.cores[i] = C { pc: Pc::TryRead, val: seen, ..c.clone() };
                out.push((n, format!("core {i}: try_read serving {seen}")));
            }
        }
        Pc::TryRead => {
            let mut n = s.clone();
            // The REAL compare-and-set on the REAL `next`.
            match lock.try_cas(c.val) {
                Some(t) => {
                    (n.next, n.serving) = lock.snapshot();
                    n.q.push_back(i as u8);
                    // try_cas succeeding means nobody held or waited: the oracle queue must be exactly this core.
                    if n.q.len() != 1 {
                        return Err(("L2 FIFO admission", format!("core {i}'s try_lock succeeded with {} tickets ahead of it", n.q.len() - 1)));
                    }
                    n.cores[i] = C { pc: Pc::InCs, val: t, overtaken: 0, ..c.clone() };
                    out.push((n, format!("core {i}: try_cas ok -> ticket {t}, in the critical section")));
                }
                None => {
                    n.cores[i] = C { pc: if c.left <= 1 { Pc::Done } else { Pc::Idle }, left: c.left - 1, use_lock: !d_mixed || !c.use_lock, ..c.clone() };
                    out.push((n, format!("core {i}: try_cas failed (a ticket was taken in between), gives up this round")));
                }
            }
        }
        Pc::Waiting => {
            // L7 hint neutrality (F23 item 4): the waiter's yield hint writes nothing and answers what `ready` answers. The REAL `wait_poll` is driven at a poll count that only pauses and at one that
            // offers the CPU (the offer is counted, not performed); the lock must come out unchanged either way, and the offer must be made exactly when the schedule says so.
            for polls_before in [0u32, synthyrion_smp::lock::YIELD_AFTER_POLLS - 1] {
                let probe = TicketLock::from_parts(s.next, s.serving);
                let before = probe.snapshot();
                let (mut polls, mut offers) = (polls_before, 0u32);
                let got = probe.wait_poll(c.val, &mut polls, &mut || offers += 1);
                // the schedule is restated here from its definition (an offer every YIELD_AFTER_POLLS polls that said no, never the first), NOT read back from `wait_action`: the oracle must not share the code under test
                let want_offer = !got && (polls_before + 1) % synthyrion_smp::lock::YIELD_AFTER_POLLS == 0;
                if probe.snapshot() != before || got != lock.ready(c.val) || (offers == 1) != want_offer || offers > 1 {
                    return Err(("L7 hint neutrality", format!("core {i}: wait_poll at poll {} left {:?} from {before:?}, answered {got} (ready says {}), offers {offers}", polls_before + 1, probe.snapshot(), lock.ready(c.val))));
                }
            }
            let ready = lock.ready(c.val) || plant == Plant::SkipWait;
            if ready {
                // L2: it must be this core's turn by the ORACLE's reckoning.
                if s.q.front().copied() != Some(i as u8) && plant != Plant::SkipWait {
                    return Err(("L2 FIFO admission", format!("core {i} was admitted but the oracle queue is {:?}", s.q)));
                }
                let mut n = s.clone();
                for (j, o) in n.cores.iter_mut().enumerate() {
                    if j != i && o.pc == Pc::Waiting {
                        o.overtaken = o.overtaken.saturating_add(1);
                    }
                }
                n.cores[i].pc = Pc::InCs;
                out.push((n, format!("core {i}: ready({}) -> enters the critical section", c.val)));
            }
        }
        Pc::InCs if plant == Plant::HoldForever && i == 0 => {}
        Pc::InCs => {
            let mut n = s.clone();
            lock.unlock();
            if plant == Plant::DoubleUnlock && i == 0 {
                lock.unlock();
            }
            (n.next, n.serving) = lock.snapshot();
            if n.q.front().copied() != Some(i as u8) && plant == Plant::None {
                return Err(("L2 FIFO admission", format!("core {i} released but the oracle head is {:?}", n.q.front())));
            }
            n.q.pop_front();
            n.cores[i] = C { pc: if c.left <= 1 { Pc::Done } else { Pc::Idle }, left: c.left - 1, use_lock: !d_mixed || !c.use_lock, ..c.clone() };
            out.push((n, format!("core {i}: unlock")));
        }
        _ => {}
    }
    Ok(out)
}

/// Sweep one domain from one starting counter value.
pub fn sweep(d: Domain, start: u32, plant: Plant) -> LockOutcome {
    let init = S {
        next: start,
        serving: start,
        cores: (0..d.cores).map(|k| C { pc: Pc::Idle, left: d.rounds, val: 0, overtaken: 0, use_lock: !d.mixed || k % 2 == 0 }).collect(),
        q: VecDeque::new(),
    };
    let mut seen: BTreeSet<S> = BTreeSet::new();
    // Depth-first with the path kept for the trace.
    let mut stack: Vec<(S, Vec<String>)> = vec![(init.clone(), Vec::new())];
    seen.insert(init);
    let (mut edges, mut finals, mut max_wait) = (0usize, 0usize, 0u8);
    while let Some((s, trace)) = stack.pop() {
        if let Err((inv, det)) = check_state(&s, d.cores) {
            return fail(inv, det, &trace);
        }
        for c in &s.cores {
            max_wait = max_wait.max(c.overtaken);
        }
        let mut any = false;
        for i in 0..d.cores {
            let succ = match steps(&s, i, plant, d.mixed) {
                Ok(v) => v,
                Err((inv, det)) => return fail(inv, det, &trace),
            };
            for (n, label) in succ {
                any = true;
                edges += 1;
                if seen.insert(n.clone()) {
                    let mut t = trace.clone();
                    t.push(label);
                    stack.push((n, t));
                }
            }
        }
        if !any {
            if s.cores.iter().all(|c| c.pc == Pc::Done) {
                finals += 1;
                if !s.q.is_empty() || s.next != s.serving {
                    return fail("L6 termination with a free lock", format!("final state with queue {:?}, next {} serving {}", s.q, s.next, s.serving), &trace);
                }
            } else {
                return fail("L5 deadlock freedom", format!("no core can step; pcs {:?}, next {} serving {}", s.cores.iter().map(|c| c.pc).collect::<Vec<_>>(), s.next, s.serving), &trace);
            }
        }
    }
    LockOutcome::Holds { states: seen.len(), edges, finals, max_wait }
}

/// Every domain from every starting counter. Returns the totals, or the first violation.
pub fn prove_lock(plant: Plant) -> LockOutcome {
    let (mut st, mut ed, mut fi, mut mw) = (0, 0, 0, 0);
    for d in DOMAINS {
        for s in STARTS {
            match sweep(d, s, plant) {
                LockOutcome::Holds { states, edges, finals, max_wait } => {
                    st += states;
                    ed += edges;
                    fi += finals;
                    mw = mw.max(max_wait);
                }
                v => return v,
            }
        }
    }
    LockOutcome::Holds { states: st, edges: ed, finals: fi, max_wait: mw }
}

#[cfg(test)]
#[path = "smplock_tests.rs"]
mod smplock_tests;

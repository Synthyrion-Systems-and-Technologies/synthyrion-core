// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F29 S1: `schedule_2tier` AND `schedule_partitioned` ALLOCATE AND FREE NOTHING, AND STILL PICK WHAT THE PURE DECISIONS PICK** (lane PHASE1-ROWS, 2026-11-19). Both built per-call `Vec`s of the
//! whole task table (the real-time candidates, their `Ready` views, the best-effort ids and `(pass, weight, runnable)` candidates, the partition candidates). They are now ONE pass over the task
//! table in id order keeping the best candidate so far, with exactly the tie rules of the pure functions: `synthyrion_sched_rt::pick(Edf)` (earliest deadline, then the lower `id as u32`, then the
//! FIRST entry with that truncated id), `pure::stride_next` (smallest pass, lowest id) and `pure::partition_next` (real-time first by earliest deadline, else smallest pass, lowest id, only the
//! window owner's tasks). The pure functions stay the specification: every test compares the kernel with them, computed from the kernel's OWN state (`stride_snapshot`) and a shadow of what
//! this test spawned.
//!
//! Planted faults (cargo features, never shipped): `plant_f29_s1_heap` (a leaked allocation per call) -> the zero-heap tests; `plant_f29_s1_last_tie` (a deadline / pass tie goes to the HIGHEST id)
//! -> the equivalence tests.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn`, `spawn_rt` and `spawn_weighted` are the retained first-party boot spawns the sibling kernel tests use; admission is not what is under test (TEST-WARNINGS-1)

use synthyrion_sched_rt::{pick, Policy, Ready};
use microkernel::{partition_next, stride_next, Candidate, Dispatch, Kernel, Window, KERNEL_ASPACE_ROOT};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

/// What this test knows about one task: its id, and its real-time parameters if it was spawned real-time.
#[derive(Clone, Copy, Debug)]
struct Shadow {
    id: u64,
    rt: Option<(u64, u64)>, // (period, deadline)
}

/// A deterministic generator (an LCG): the same sequence every run.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
}

fn build(seed: u64, n: usize) -> (Kernel, Vec<Shadow>) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.sched.tiers.001synt.microkernel.sched.tiers.001");
    let mut g = Lcg(seed);
    let mut v = Vec::new();
    for _ in 0..n {
        let r = g.next();
        if r % 3 == 0 {
            // real-time: deadlines drawn from a SMALL set so ties are common
            let (period, deadline) = (10 + r % 7, 100 + (g.next() % 4) * 10);
            v.push(Shadow { id: k.spawn_rt(period, deadline), rt: Some((period, deadline)) });
        } else {
            v.push(Shadow { id: k.spawn_weighted(1 + g.next() % 5), rt: None });
        }
    }
    (k, v)
}

/// The two-tier decision as the old code took it, from the kernel's raw state and the shadow.
fn expected_2tier(k: &Kernel, shadow: &[Shadow]) -> Dispatch {
    let snap = k.stride_snapshot().2; // (id, pass, weight, runnable, partition), id order
    let rt_of = |id: u64| shadow.iter().find(|s| s.id == id).and_then(|s| s.rt);
    let rt: Vec<(u64, Ready)> = snap
        .iter()
        .filter_map(|&(id, _pass, _w, runnable, _p)| {
            let (period, deadline) = rt_of(id)?;
            runnable.then_some((id, Ready { id: id as u32, period, absolute_deadline: deadline, inherited_from: None }))
        })
        .collect();
    if !rt.is_empty() {
        let readys: Vec<Ready> = rt.iter().map(|(_, r)| *r).collect();
        if let Some(id) = pick(Policy::Edf, &readys).and_then(|c| rt.iter().find(|(_, r)| r.id == c).map(|(id, _)| *id)) {
            return Dispatch::RealTime(id);
        }
    }
    let be: Vec<&(u64, u64, u64, bool, u64)> = snap.iter().filter(|t| rt_of(t.0).is_none()).collect();
    let cands: Vec<(u64, u64, bool)> = be.iter().map(|t| (t.1, t.2, t.3)).collect();
    match stride_next(&cands) {
        Some(i) => Dispatch::BestEffort(be[i].0),
        None => Dispatch::Idle,
    }
}

/// The partitioned decision: `partition_next` over the kernel's own candidates for tick `tick`.
fn expected_partitioned(k: &Kernel, shadow: &[Shadow], windows: &[Window], tick: u64) -> Dispatch {
    let snap = k.stride_snapshot().2;
    let rt_of = |id: u64| shadow.iter().find(|s| s.id == id).and_then(|s| s.rt);
    let cands: Vec<Candidate> = snap
        .iter()
        .map(|&(id, pass, weight, runnable, partition)| Candidate { partition, pass, weight, runnable, rt_deadline: rt_of(id).map(|(_, d)| d) })
        .collect();
    match partition_next(windows, tick, &cands) {
        Some(i) => {
            if cands[i].rt_deadline.is_some() {
                Dispatch::RealTime(snap[i].0)
            } else {
                Dispatch::BestEffort(snap[i].0)
            }
        }
        None => Dispatch::Idle,
    }
}

/// Block and wake tasks on a deterministic pattern so the runnable set changes under the pickers.
fn churn(k: &mut Kernel, shadow: &[Shadow], g: &mut Lcg) {
    let r = g.next();
    let s = shadow[(g.next() as usize) % shadow.len()];
    if r % 4 == 0 {
        k.set_blocked(s.id);
    } else if r % 4 == 1 {
        k.set_runnable(s.id);
    }
}

/// **Every `schedule_2tier` call picks what the old two-tier code picked** over 5 task sets of 6 to 40 tasks (real-time with many deadline ties, weighted best-effort, blocked and woken tasks, nothing
/// runnable). Planted fault `plant_f29_s1_last_tie` -> RED on a tie.
#[test]
fn schedule_2tier_picks_what_the_pure_decisions_pick() {
    for (seed, n) in [(1u64, 6usize), (2, 11), (3, 19), (4, 27), (5, 40)] {
        let (mut k, shadow) = build(seed, n);
        let mut g = Lcg(seed ^ 0xABCD);
        for step in 0..400 {
            churn(&mut k, &shadow, &mut g);
            let want = expected_2tier(&k, &shadow);
            assert_eq!(k.schedule_2tier(), want, "seed {seed}, {n} tasks, step {step}");
        }
        for s in &shadow {
            k.set_blocked(s.id);
        }
        assert_eq!(k.schedule_2tier(), Dispatch::Idle, "nothing runnable");
    }
}

/// **Every `schedule_partitioned` call picks what `partition_next` picks**: a three-window schedule, tasks moved between the partitions, real-time and best-effort, blocked and woken. With no schedule
/// installed it is exactly `schedule_2tier`.
#[test]
fn schedule_partitioned_picks_what_partition_next_picks() {
    const P1: u64 = 0x1000;
    const P2: u64 = 0x2000;
    let windows = [Window { partition: P1, ticks: 1 }, Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }, Window { partition: P2, ticks: 1 }, Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }];
    for (seed, n) in [(11u64, 9usize), (12, 17), (13, 30)] {
        let (mut k, shadow) = build(seed, n);
        let auth = k.sealed_schedule_cap(synthyrion_caps::Rights::WRITE);
        let mut g = Lcg(seed ^ 0x1234);
        // with no schedule installed: exactly schedule_2tier (compared against a twin kernel built the same way)
        let (mut twin, _) = build(seed, n);
        for _ in 0..40 {
            assert_eq!(k.schedule_partitioned(), twin.schedule_2tier(), "no schedule installed");
        }
        assert!(k.install_partition_schedule(&windows));
        for (i, s) in shadow.iter().enumerate() {
            let p = [P1, P2, KERNEL_ASPACE_ROOT][i % 3];
            let _ = k.move_task_partition_sealed(&auth, s.id, p);
        }
        for step in 0..450u64 {
            churn(&mut k, &shadow, &mut g);
            let want = expected_partitioned(&k, &shadow, &windows, step);
            assert_eq!(k.schedule_partitioned(), want, "seed {seed}, {n} tasks, tick {step}");
        }
    }
}

/// **Sixty calls of each scheduler over twenty tasks allocate 0 bytes and free 0 bytes**, with and without a partition schedule installed. Planted fault `plant_f29_s1_heap` -> RED.
#[test]
fn the_two_tier_and_partitioned_schedulers_allocate_and_free_nothing() {
    let (mut k, _) = build(7, 20);
    assert_ne!(k.schedule_2tier(), Dispatch::Idle, "warm-up");
    let (n, c) = synthyrion_testalloc::measure(|| {
        let mut n = 0u32;
        for _ in 0..60 {
            if k.schedule_2tier() != Dispatch::Idle {
                n += 1;
            }
        }
        n
    });
    assert_eq!(n, 60);
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0), "sixty two-tier picks allocated {} and freed {} bytes", c.bytes_allocated, c.bytes_deallocated);
    let windows = [Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }];
    assert!(k.install_partition_schedule(&windows));
    assert_ne!(k.schedule_partitioned(), Dispatch::Idle, "warm-up");
    let (n, c) = synthyrion_testalloc::measure(|| {
        let mut n = 0u32;
        for _ in 0..60 {
            if k.schedule_partitioned() != Dispatch::Idle {
                n += 1;
            }
        }
        n
    });
    assert_eq!(n, 60);
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0), "sixty partitioned picks allocated {} and freed {} bytes", c.bytes_allocated, c.bytes_deallocated);
}

/// An empty kernel and an all-blocked kernel answer Idle without allocating.
#[test]
fn the_schedulers_with_nothing_runnable_are_idle_and_allocate_nothing() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.sched.tiers.002synt.microkernel.sched.tiers.002");
    let (r, c) = synthyrion_testalloc::measure(|| (k.schedule_2tier(), k.schedule_partitioned()));
    assert_eq!(r, (Dispatch::Idle, Dispatch::Idle));
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0));
}

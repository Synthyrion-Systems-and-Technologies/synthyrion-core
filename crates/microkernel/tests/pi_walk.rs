// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F29 S2 (PI-BOUND-1): THE PRIORITY TIER ALLOCATES NOTHING AND KEEPS EXACT TRANSITIVE PRIORITY INHERITANCE.** `pick_priority` built, per call, a `Vec` of every task, the effective priorities
//! (`inherited_priorities`, a fixed point over a SORTED per-call edge list `call_edges`), and a candidate `Vec`. It is now a WALK: a call chain is a path in a graph where every task has at most
//! ONE outgoing edge (the slot in its own row), so each task that has an own priority walks its chain (at most `MAX_TASKS` visits, which also ends a cycle) and offers `(priority, stamp, id)`
//! to every task the chain reaches; the best offer is the decision. PI-BOUND-1 (coordinator 2026-11-19): REJECTED a depth cap that drops inheritance past a depth; ALLOWED a chain walk bounded by
//! `MAX_TASKS`. The old decision stays as the audit hook `priority_pick_spec` (it allocates) and `effective_priority` (the fixed point); every test below compares the walk with them.
//!
//! Planted faults (cargo features, never shipped): `plant_f29_s2_truncate` (the walk gives up after 32 steps: the deep-chain test) , `plant_f29_s2_partition` (inheritance crosses a partition: the
//! generated-worlds test), `plant_f29_s2_heap` (a leaked allocation per call: the zero-heap test).
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{Dispatch, Kernel, Window};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const P1: u64 = 0xA000_0000;
const P2: u64 = 0xB000_0000;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
}

/// A kernel with a root task standing for the boot-time authority (blocked forever, MCP 255) and `n` workers.
fn world(n: usize) -> (Kernel, u64, Vec<u64>) {
    let mut k = Kernel::with_secret_model_boot_reserve(*b"synt.microkernel.f29.s2.piwalk.1synt.microkernel.f29.s2.piwalk.2", microkernel::DEFAULT_MODEL_ARENA_FRAMES, n + 1); // HEAPROW-INBOX unit 6: the world makes a root and n workers before the hand-off: the reserve names n + 1 boot tasks (a chain of more than 64 is deeper than the 16-task default)
    let root = k.spawn();
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_task_mcp_sealed(&sched, root, 255), SysResult::Ok(0));
    k.set_blocked(root);
    let ws = (0..n).map(|_| k.spawn()).collect();
    (k, root, ws)
}

fn prio(k: &mut Kernel, root: u64, t: u64, p: u8) {
    let a = k.sealed_task_cap(root, Rights::WRITE);
    let c = k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(k.set_task_priority(root, &a, &c, p), SysResult::Ok(u64::from(p)));
}

fn call(k: &mut Kernel, from: u64, to: u64) -> bool {
    let ep = k.sealed_endpoint_cap(to, Rights::WRITE);
    k.call(from, &ep, 7, &[]) == SysResult::Ok(0)
}

/// The walk and the old decision agree on every question we can ask of the kernel's current state: the task each partition filter would run, and every task's effective priority.
/// Returns how many tasks have an effective priority above their own (lending happened).
fn agree(k: &Kernel, ws: &[u64], what: &str) -> usize {
    for part in [None, Some(P1), Some(P2)] {
        assert_eq!(k.priority_pick_walk(part), k.priority_pick_spec(part), "{what}: the tier's pick, partition filter {part:?}");
    }
    let mut lent = 0;
    for &t in ws {
        let want = k.effective_priority(t);
        assert_eq!(k.priority_effective_walk(t), want, "{what}: effective priority of task {t}");
        if want > k.task_priority(t) {
            lent += 1;
        }
    }
    lent
}

/// **Generated worlds: the walk equals the fixed point.** 60 worlds of 3 to 40 tasks: own priorities none or 1..4 (many ties), two partitions (tasks moved between them and the kernel's own),
/// random calls in random order (chains, fan-in, cycles: a task may call a task that is calling it), then blocked tasks and a round of dispatches changing the round-robin stamps. After
/// every step the pick for each partition filter and every task's effective priority are compared with the old decision. The count of tasks that inherited is checked, so the test cannot pass
/// on worlds with no lending. Planted faults: `plant_f29_s2_partition` (a call across partitions lends), `plant_f29_s2_truncate` is for the deep chain.
#[test]
fn the_walk_equals_the_old_decision_over_generated_worlds() {
    let windows = [Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }];
    let mut lent_total = 0usize;
    let mut cross = 0usize;
    for seed in 1..=60u64 {
        let mut g = Lcg(seed.wrapping_mul(7919));
        let n = 3 + (g.next() as usize) % 38;
        let (mut k, root, ws) = world(n);
        assert!(k.install_partition_schedule(&windows));
        let auth = k.sealed_schedule_cap(Rights::WRITE);
        let mut part_of = Vec::new();
        for &t in &ws {
            let p = [P1, P1, P1, P2][(g.next() % 4) as usize];
            assert!(matches!(k.move_task_partition_sealed(&auth, t, p), SysResult::Ok(_)));
            part_of.push(p);
            let r = g.next() % 6;
            if r > 0 {
                prio(&mut k, root, t, r.min(4) as u8);
            }
        }
        agree(&k, &ws, &format!("seed {seed} before any call"));
        // calls, each task at most once, in a shuffled order
        let mut order: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            order.swap(i, (g.next() as usize) % (i + 1));
        }
        for &i in &order {
            if g.next() % 2 == 0 && n > 1 {
                let mut j = (g.next() as usize) % n;
                if j == i {
                    j = (j + 1) % n;
                }
                if call(&mut k, ws[i], ws[j]) && part_of[i] != part_of[j] {
                    cross += 1;
                }
            }
        }
        lent_total += agree(&k, &ws, &format!("seed {seed} after the calls"));
        // block some tasks, then dispatch a few times so the stamps change under the pickers
        for &t in &ws {
            if g.next() % 5 == 0 {
                k.set_blocked(t);
            }
        }
        agree(&k, &ws, &format!("seed {seed} after blocking"));
        for step in 0..12 {
            let _ = k.schedule_partitioned();
            agree(&k, &ws, &format!("seed {seed} after dispatch {step}"));
        }
    }
    assert!(lent_total > 100, "{lent_total} tasks inherited a priority across the generated worlds ({cross} calls crossed a partition): the test saw lending");
    assert!(cross > 30, "{cross} calls crossed a partition: the test saw refused lending");
}

/// **A chain deeper than 64 is followed to its END** (PI-BOUND-1 rejected a depth cap). 130 tasks in one chain, `t[0]` (priority 10) calls `t[1]` (1) which calls `t[2]` ... `t[129]`; a
/// medium task M (5) is runnable. The end of the chain inherits 10 across 129 hops and runs; M does not. Both the walk and the old decision say so. Planted fault `plant_f29_s2_truncate`
/// (the walk gives up after 32 steps): the end reads 1, M runs.
#[test]
fn a_chain_deeper_than_64_lends_to_its_end() {
    const N: usize = 130;
    let (mut k, root, ws) = world(N + 1);
    let m = ws[N];
    prio(&mut k, root, ws[0], 10);
    for &t in &ws[1..N] {
        prio(&mut k, root, t, 1);
    }
    prio(&mut k, root, m, 5);
    // back to front, so every later call lands on a task already blocked in its own call
    for i in (0..N - 1).rev() {
        assert!(call(&mut k, ws[i], ws[i + 1]), "task {i} calls task {}", i + 1);
    }
    let end = ws[N - 1];
    assert_eq!(k.effective_priority(end), Some(10), "the fixed point (the old decision) lends 10 to the end of a 130-task chain");
    assert_eq!(k.priority_effective_walk(end), Some(10), "the walk follows the chain to its end");
    // every task of the chain except the end is blocked in its call; the end is runnable, and so is M
    assert_eq!(k.priority_pick_walk(None), Some(end), "the end of the chain (effective 10) outranks M (5)");
    assert_eq!(k.priority_pick_spec(None), Some(end));
    assert_eq!(k.schedule_2tier(), Dispatch::BestEffort(end));
    agree(&k, &ws, "the 130-task chain");
}

/// **Cycles end.** A calls B, B calls A (a deadlock), a high client H (9) calls A, and C calls B: every task of the cycle and its tributaries gets the fixed point's answer, and the walk
/// terminates (the step count ends a cycle). Compared with the old decision for each task and each partition filter.
#[test]
fn a_cycle_of_calls_gets_the_fixed_points_answer_and_ends() {
    let (mut k, root, ws) = world(6);
    let (a, b, c, h, m, z) = (ws[0], ws[1], ws[2], ws[3], ws[4], ws[5]);
    for (t, p) in [(a, 3), (b, 1), (c, 2), (h, 9), (m, 5), (z, 4)] {
        prio(&mut k, root, t, p);
    }
    assert!(call(&mut k, a, b));
    assert!(call(&mut k, b, a));
    assert!(call(&mut k, h, a));
    assert!(call(&mut k, c, b));
    assert_eq!(k.effective_priority(a), Some(9), "H lends 9 into the cycle");
    assert_eq!(k.effective_priority(b), Some(9), "and around it");
    assert_eq!(k.priority_effective_walk(a), Some(9));
    assert_eq!(k.priority_effective_walk(b), Some(9));
    assert_eq!(k.priority_effective_walk(c), Some(2), "a task blocked calling INTO the cycle receives nothing from it");
    agree(&k, &ws, "the cycle");
    // a longer cycle of five, nothing else: every member inherits the highest of the five
    let (mut k, root, ws) = world(5);
    for (i, &t) in ws.iter().enumerate() {
        prio(&mut k, root, t, 1 + i as u8);
    }
    for i in 0..5 {
        assert!(call(&mut k, ws[i], ws[(i + 1) % 5]));
    }
    for &t in &ws {
        assert_eq!(k.priority_effective_walk(t), Some(5), "every member of a five-cycle holds the highest priority in it");
    }
    agree(&k, &ws, "the five-cycle");
}

/// **The priority tier allocates and frees NOTHING**: sixty `schedule_2tier` calls over a world with priorities and a three-deep call chain, and sixty `priority_pick_walk` calls, 0 bytes in and
/// out. The control: the old decision (`priority_pick_spec`) DOES allocate, so the measure sees allocation when there is some. Planted fault `plant_f29_s2_heap` -> RED.
#[test]
fn the_priority_tier_allocates_and_frees_nothing() {
    let (mut k, root, ws) = world(8);
    for (i, &t) in ws.iter().enumerate() {
        prio(&mut k, root, t, 1 + (i as u8 % 3));
    }
    assert!(call(&mut k, ws[0], ws[1]));
    assert!(call(&mut k, ws[1], ws[2]));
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
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0), "sixty tier dispatches allocated {} and freed {} bytes", c.bytes_allocated, c.bytes_deallocated);
    let (picked, c) = synthyrion_testalloc::measure(|| (0..60).filter_map(|_| k.priority_pick_walk(None)).count());
    assert_eq!(picked, 60);
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0), "sixty walk decisions allocated {} and freed {} bytes", c.bytes_allocated, c.bytes_deallocated);
    let (_, c) = synthyrion_testalloc::measure(|| k.priority_pick_spec(None));
    assert!(c.bytes_allocated > 0, "the control: the old decision allocates, so the measure can see an allocation");
}

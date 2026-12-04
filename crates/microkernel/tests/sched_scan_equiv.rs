// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **SCHED-FRAME-SCAN-1: THE PARTITIONED SCAN PICKS WHAT THE SPECIFICATION PICKS ON FRAME ROWS, AND `sched_partition_of` AGREES WITH THE SNAPSHOT** (lane HEAPROW-INBOX, 2026-11-26).
//! A frame-backed task costs one sealed-piece read per piece, so the dispatch scan was made to read the scalar piece (`x`) only for a task that could be picked (runnable), and `sched_partition_of`
//! to read the core piece once. The decision must not move: every pick is compared with `partition_next` (the pure specification) computed from the kernel's own state, over randomized task-state
//! sequences (real-time and best-effort tasks, blocked and woken, moved between partitions, cores ticking), on FRAME boot rows (`boot_reserve`), the rows the scene kernels run on.
//! CASES: 4 task sets (6, 17, 30, 48 tasks) x 600 steps = 2,400 dispatch decisions, and every step also compares `sched_partition_of` of EVERY task with the snapshot's partition
//! (6+17+30+48 = 101 tasks x 600 = 60,600 partition reads).
//! Planted fault `plant_sched_scan_skips_rt` (the early exit drops real-time tasks) -> RED by name.
#![cfg(feature = "boot_reserve")]
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn`, `spawn_rt` and `spawn_weighted` are the retained first-party boot spawns the sibling kernel tests use; admission is not what is under test (TEST-WARNINGS-1)

use microkernel::{partition_next, Candidate, Dispatch, Kernel, Window, KERNEL_ASPACE_ROOT};

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
}

const P1: u64 = 0x1000;
const P2: u64 = 0x2000;

fn build(seed: u64, n: usize) -> (Kernel, Vec<(u64, Option<u64>)>) {
    let mut k = Kernel::with_secret_model_boot_reserve(*b"synt.microkernel.sched.scan.0001synt.microkernel.sched.scan.0001", microkernel::DEFAULT_MODEL_ARENA_FRAMES, n);
    let mut g = Lcg(seed);
    let mut v = Vec::new();
    for _ in 0..n {
        let r = g.next();
        if r % 3 == 0 {
            let (period, deadline) = (10 + r % 7, 100 + (g.next() % 4) * 10);
            v.push((k.spawn_rt(period, deadline), Some(deadline)));
        } else {
            v.push((k.spawn_weighted(1 + g.next() % 5), None));
        }
    }
    (k, v)
}

fn expected(k: &Kernel, shadow: &[(u64, Option<u64>)], windows: &[Window], tick: u64) -> Dispatch {
    let snap = k.stride_snapshot().2; // (id, pass, weight, runnable, partition), id order
    let rt_of = |id: u64| shadow.iter().find(|s| s.0 == id).and_then(|s| s.1);
    let cands: Vec<Candidate> = snap.iter().map(|&(id, pass, weight, runnable, partition)| Candidate { partition, pass, weight, runnable, rt_deadline: rt_of(id) }).collect();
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

#[test]
fn the_partitioned_scan_on_frame_rows_picks_what_partition_next_picks() {
    let windows = [Window { partition: P1, ticks: 1 }, Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }, Window { partition: P2, ticks: 1 }, Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }];
    let mut decisions = 0usize;
    let mut partition_reads = 0usize;
    for (seed, n) in [(21u64, 6usize), (22, 17), (23, 30), (24, 48)] {
        let (mut k, shadow) = build(seed, n);
        assert_eq!(k.task_rows_by_home().0, 0, "no heap boot row: these are frame rows");
        let auth = k.sealed_schedule_cap(synthyrion_caps::Rights::WRITE);
        assert!(k.install_partition_schedule(&windows));
        let mut g = Lcg(seed ^ 0x77);
        for (i, s) in shadow.iter().enumerate() {
            let p = [P1, P2, KERNEL_ASPACE_ROOT][i % 3];
            let _ = k.move_task_partition_sealed(&auth, s.0, p);
        }
        for step in 0..600u64 {
            // churn: block, wake or move one task
            let r = g.next();
            let s = shadow[(g.next() as usize) % shadow.len()];
            match r % 5 {
                0 => k.set_blocked(s.0),
                1 | 2 => k.set_runnable(s.0),
                3 => {
                    let _ = k.move_task_partition_sealed(&auth, s.0, [P1, P2, KERNEL_ASPACE_ROOT][(g.next() % 3) as usize]);
                }
                _ => {}
            }
            let snap = k.stride_snapshot().2;
            for &(id, _, _, _, partition) in &snap {
                assert_eq!(k.sched_partition_of(id), Some(partition), "seed {seed}, step {step}: sched_partition_of({id}) agrees with the snapshot");
                partition_reads += 1;
            }
            let want = expected(&k, &shadow, &windows, step);
            assert_eq!(k.schedule_partitioned(), want, "seed {seed}, {n} tasks, tick {step}");
            decisions += 1;
        }
    }
    assert_eq!(decisions, 2400);
    assert_eq!(partition_reads, 60_600);
}

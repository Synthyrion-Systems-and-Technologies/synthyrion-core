// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F29 A1: `Kernel::schedule_weighted` ALLOCATES AND FREES NOTHING, AND STILL PICKS WHAT THE PURE DECISION PICKS** (lane PHASE1-ROWS, 2026-11-16). `schedule_weighted` built two `Vec`s per call
//! (every task id, then every `(pass, weight, runnable)` candidate) and indexed the first with the result of `stride_next`; a free is allocator work with no cost model, so the entry was PENDING.
//! It is now ONE pass over the task table in id order that keeps the best runnable candidate so far (smallest pass; ties to the LOWEST id, the first seen: `stride_next`'s tie rule).
//! `pure::stride_next` stays the specification: the second test compares the kernel with it, for every call, over weighted and blocked tasks.
//!
//! Planted faults (cargo features, never shipped): `plant_f29_sw_heap` (a leaked allocation per call) -> `schedule_weighted_allocates_and_frees_nothing`; `plant_f29_sw_last_tie` (ties go to the
//! HIGHEST id) -> `schedule_weighted_picks_what_stride_next_picks`.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn`, `spawn_rt` and `spawn_weighted` are the retained first-party boot spawns the sibling kernel tests use; admission is not what is under test (TEST-WARNINGS-1)

use microkernel::{stride_next, Kernel};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

fn kernel_with(weights: &[u64]) -> (Kernel, Vec<u64>) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.sched.weighted1synt.microkernel.sched.weighted1");
    let ids = weights.iter().map(|&w| k.spawn_weighted(w)).collect();
    (k, ids)
}

/// What the pure decision says, from the kernel's own raw state (`stride_snapshot`, tasks in id order).
fn expected(k: &Kernel) -> Option<u64> {
    let snap = k.stride_snapshot().2;
    let cands: Vec<(u64, u64, bool)> = snap.iter().map(|&(_, pass, weight, runnable, _)| (pass, weight, runnable)).collect();
    stride_next(&cands).map(|i| snap[i].0)
}

/// **Sixty calls over sixteen weighted tasks allocate 0 bytes and free 0 bytes.** Planted fault `plant_f29_sw_heap` (a leaked 512-byte allocation per call) -> RED.
#[test]
fn schedule_weighted_allocates_and_frees_nothing() {
    let (mut k, _) = kernel_with(&[1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 3, 4, 5, 6, 7, 8]);
    assert!(k.schedule_weighted().is_some(), "warm-up");
    let (picked, c) = synthyrion_testalloc::measure(|| {
        let mut n = 0u32;
        for _ in 0..60 {
            if k.schedule_weighted().is_some() {
                n += 1;
            }
        }
        n
    });
    assert_eq!(picked, 60, "every call picked a task");
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0), "sixty picks allocated {} and freed {} bytes", c.bytes_allocated, c.bytes_deallocated);
}

/// **Every call picks exactly what `stride_next` picks over the kernel's own state**: equal weights (all ties at the start, so the lowest id first), unequal weights, blocked tasks, a woken
/// task, and nothing runnable (None). Planted fault `plant_f29_sw_last_tie` (the highest id wins a tie) -> RED on the very first call.
#[test]
fn schedule_weighted_picks_what_stride_next_picks() {
    for weights in [vec![1u64, 1, 1, 1], vec![1, 2, 3, 5, 8, 13], vec![7], vec![3, 3, 1, 1, 2, 2, 5]] {
        let (mut k, ids) = kernel_with(&weights);
        for step in 0..300 {
            // a deterministic pattern of blocking and waking, so the runnable set changes under the picker
            if step % 17 == 5 {
                k.set_blocked(ids[step % ids.len()]);
            }
            if step % 23 == 11 {
                k.set_runnable(ids[(step / 3) % ids.len()]);
            }
            let want = expected(&k);
            assert_eq!(k.schedule_weighted(), want, "weights {weights:?}, step {step}");
        }
        for &id in &ids {
            k.set_blocked(id);
        }
        assert_eq!(k.schedule_weighted(), None, "nothing runnable");
    }
}

/// With no task at all the answer is None and nothing is allocated.
#[test]
fn schedule_weighted_with_no_tasks_is_none_and_allocates_nothing() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.sched.weighted2synt.microkernel.sched.weighted2");
    let (r, c) = synthyrion_testalloc::measure(|| k.schedule_weighted());
    assert_eq!(r, None);
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0));
}

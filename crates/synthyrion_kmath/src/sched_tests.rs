// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests for `sched`. The first is the row's proof test; the rest pin that the checker can fail and that
//! the REAL `Kernel` applies the same rules the sweep drives (the glue, not only the pure functions).
#![allow(deprecated)] // `Kernel::new` / `spawn_weighted` are the reviewed unadmitted surfaces used by kernel tests
use super::*;
use microkernel::Kernel;

/// **THE ROW'S PROOF TEST.** No trace to `DEPTH` lets a runnable task wait past its bound. The planted
/// fault (the join rule returning the stale pass unchanged) makes block-then-wake starve the others,
/// which this sweep refutes.
#[test]
fn every_runnable_task_is_scheduled_within_its_bound() {
    match prove_stride_liveness() {
        SchedProof::Proven { states, depth } => {
            assert!(states > 1_000, "a sweep over {states} states is too small to be the domain claimed");
            assert_eq!(depth, DEPTH);
        }
        other => panic!("expected the stride wait bound to hold over every trace: {other:?}"),
    }
}

/// The bound is a function of the weights only, and is what the module header says.
#[test]
fn the_bound_matches_its_formula() {
    // equal weights: each other task can be ahead once, plus the tie => 2 per other task
    assert_eq!(bound(&[1, 1], 0), 2);
    assert_eq!(bound(&[1, 1, 1], 2), 4);
    // a weight-1 task (stride S) against a weight-3 task (stride S/3): floor(S / (S/3)) + 1 = 4
    assert_eq!(bound(&[1, 3], 0), 4);
    // the heavy task waits at most floor((S/3) / S) + 1 = 1 behind the light one
    assert_eq!(bound(&[1, 3], 1), 1);
}

/// The checker CONVICTS a starving trace: a stale pass (what the planted fault produces) is caught.
#[test]
fn a_stale_pass_on_wake_is_refuted() {
    let mut s = Sys {
        tasks: vec![
            Task { pass: 0, weight: 1, runnable: true, waited: 0 },
            Task { pass: 10 * STRIDE1, weight: 1, runnable: true, waited: 0 },
        ],
        vtime: 10 * STRIDE1,
    };
    // task 0 kept a pass ten strides stale: it is picked repeatedly and task 1 waits past its bound (2)
    let mut refuted = false;
    for _ in 0..5 {
        match apply(&s, Event::Dispatch).expect("something is runnable") {
            Ok(n) => s = n,
            Err(_) => {
                refuted = true;
                break;
            }
        }
    }
    assert!(refuted, "a ten-stride-stale pass must starve the other task past its bound");
}

/// THE REAL KERNEL'S GLUE: spawning late or waking after a long block gives a bounded run, at every
/// uptime. Before `stride_join` these were 500 and 1001 consecutive quanta at N = 1000.
#[test]
fn the_real_kernel_bounds_late_joiners_and_long_sleepers_at_every_uptime() {
    fn longest_run(k: &mut Kernel, who: u64, quanta: usize) -> usize {
        let (mut best, mut cur) = (0, 0);
        for _ in 0..quanta {
            if k.schedule_weighted() == Some(who) {
                cur += 1;
                best = best.max(cur);
            } else {
                cur = 0;
            }
        }
        best
    }
    for uptime in [10usize, 100, 1000] {
        let mut k = Kernel::new();
        k.spawn_weighted(1);
        k.spawn_weighted(1);
        for _ in 0..uptime {
            k.schedule_weighted();
        }
        let late = k.spawn_weighted(1);
        assert!(longest_run(&mut k, late, 50) <= 2, "late joiner monopolised at uptime {uptime}");

        let mut k = Kernel::new();
        let sleeper = k.spawn_weighted(1);
        k.spawn_weighted(1);
        k.set_blocked(sleeper);
        for _ in 0..uptime {
            k.schedule_weighted();
        }
        k.set_runnable(sleeper);
        assert!(longest_run(&mut k, sleeper, 50) <= 2, "woken sleeper monopolised at uptime {uptime}");
    }
}

/// An IPC delivery that wakes a task applies the same join rule (the third join point).
#[test]
fn an_ipc_wake_does_not_monopolise() {
    use microkernel::Kernel;
    let mut k = Kernel::new();
    let sender = k.spawn_weighted(1);
    let target = k.spawn_weighted(1);
    k.set_blocked(target);
    for _ in 0..500 {
        k.schedule_weighted();
    }
    let cap = k.sealed_endpoint_cap(target, synthyrion_caps::Rights::WRITE);
    let r = k.syscall_sealed(sender, synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::Send, cap, args: [7, 0, 0, 0] });
    assert_eq!(r, synthyrion_abi::SysResult::Ok(0));
    let (mut best, mut cur) = (0, 0);
    for _ in 0..50 {
        if k.schedule_weighted() == Some(target) {
            cur += 1;
            best = best.max(cur);
        } else {
            cur = 0;
        }
    }
    assert!(best <= 2, "an IPC-woken task ran {best} consecutive quanta");
}

/// **ROW TEST (real-time precedence).** No runnable real-time task ever loses a quantum to best-effort
/// work, and the earliest deadline wins. The planted fault (the RT tier skipped in `schedule_2tier`) lets a
/// best-effort task run while a real-time one waits, which this sweep refutes.
#[test]
fn a_runnable_realtime_task_always_preempts_best_effort() {
    match prove_rt_precedence() {
        RtProof::Proven { configs } => assert_eq!(configs, 3 * 3 * 16),
        other => panic!("expected real-time precedence over every configuration: {other:?}"),
    }
}

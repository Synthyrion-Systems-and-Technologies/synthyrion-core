// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F10 PER-CORE SchedControl: a configured scheduling context runs on ONE core** (lane SMP+SCHED, 2026-10-30). In seL4 every core has its own SchedControl capability and a
//! context configured through it runs only on that core. Here `configure_sched_context_on(ctl, sc, core, budget, period)` (and gate selector 101's `core` argument) places the
//! context on `core`; the dispatch decision for a core (`dispatch_core`) then never picks a task whose context lives on another core, so the budget is spent where it was granted.
//! A context given its budget at boot (heap `create_sched_context`, a retype before the seal) has no core and runs anywhere; the single-core paths are core 0. The core is a
//! guarded scalar of the context record (self-heal word 3). Differs from seL4: ONE schedule authority with a core argument, not one capability per core.
//!
//! Strength: HOST-TESTED (the SMP model `smpcore.rs`; no VM run of two cores here). Planted faults (`90_support/parity/sel4test/plants_sched_core_affinity.py`): the dispatch
//! ignores the core; configure accepts a core the kernel does not schedule; the gate row ignores the core argument.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_caps::Rights;
use microkernel::{Dispatch, Kernel, ObjError};

fn id(d: Option<Dispatch>) -> Option<u64> {
    match d {
        Some(Dispatch::BestEffort(i) | Dispatch::RealTime(i)) => Some(i),
        _ => None,
    }
}

/// **On two cores, a task whose context is on core 0 runs only on core 0 and one on core 1 only on core 1; a boot context runs on both.**
/// Planted fault: the dispatch ignores the core -> this goes RED.
#[test]
fn a_context_configured_on_a_core_runs_only_on_that_core() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.sc.affinity.001synt.microkernel.sc.affinity.001");
    assert!(k.set_core_count(2));
    let (a, b, free) = (k.spawn(), k.spawn(), k.spawn());
    let ctl = k.sealed_schedule_cap(Rights::WRITE);
    for (t, core) in [(a, 0u64), (b, 1u64)] {
        let sc = k.create_sched_context(&ctl, 1000, 1000).expect("a context");
        assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(t, Rights::WRITE)), Ok(()));
        assert_eq!(k.configure_sched_context_on(&ctl, &sc, core, 1000, 1000), Ok(()));
        assert_eq!(k.sched_context_core(k.sched_context_of_task(t).expect("bound")), Some(core));
    }
    let boot = k.create_sched_context(&ctl, 1000, 1000).expect("a boot context");
    assert_eq!(k.bind_sched_context(&boot, &k.sealed_task_cap(free, Rights::WRITE)), Ok(()));
    let mut seen = [[0u32; 3]; 2];
    for _ in 0..60 {
        for core in 0..2usize {
            if let Some(t) = id(k.dispatch_core(core)) {
                if let Some(i) = [a, b, free].iter().position(|&x| x == t) {
                    seen[core][i] += 1;
                }
            }
        }
        for core in 0..2usize {
            let _ = k.yield_core(core);
        }
    }
    assert_eq!(seen[1][0], 0, "the task on a core-0 context never ran on core 1: {seen:?}");
    assert_eq!(seen[0][1], 0, "the task on a core-1 context never ran on core 0: {seen:?}");
    assert!(seen[0][0] > 0 && seen[1][1] > 0, "each ran on its own core: {seen:?}");
    assert!(seen[0][2] > 0 && seen[1][2] > 0, "a boot context runs on any core: {seen:?}");
}

/// **The core is checked**: a core the kernel does not schedule is INVALID and changes nothing; the authority is still required; the plain `configure_sched_context` is core 0.
/// Planted fault: configure accepts any core -> this goes RED.
#[test]
fn configuring_on_a_core_the_kernel_does_not_schedule_is_refused() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.sc.affinity.002synt.microkernel.sc.affinity.002");
    assert!(k.set_core_count(2));
    let t = k.spawn();
    let ctl = k.sealed_schedule_cap(Rights::WRITE);
    let sc = k.create_sched_context(&ctl, 2, 10).expect("a context");
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(t, Rights::WRITE)), Ok(()));
    let sid = k.sched_context_of_task(t).expect("bound");
    assert_eq!(k.configure_sched_context_on(&ctl, &sc, 2, 3, 10), Err(ObjError::Invalid), "core 2 of 2");
    assert_eq!(k.configure_sched_context_on(&ctl, &sc, u64::MAX, 3, 10), Err(ObjError::Invalid));
    assert_eq!(k.sched_context_core(sid), None, "nothing changed");
    assert_eq!(k.sched_context_budget(sid), Some(2), "not even the budget");
    assert_eq!(k.configure_sched_context_on(&k.sealed_schedule_cap(Rights::READ), &sc, 1, 3, 10), Err(ObjError::Denied), "still the SchedControl");
    assert_eq!(k.configure_sched_context_on(&ctl, &sc, 1, 3, 10), Ok(()));
    assert_eq!(k.sched_context_core(sid), Some(1));
    assert_eq!(k.configure_sched_context(&ctl, &sc, 3, 10), Ok(()));
    assert_eq!(k.sched_context_core(sid), Some(0), "the plain configure is core 0");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B15 / F23: PER-CORE SCHEDULING IN THE KERNEL (`src/smpcore.rs`): a current task per core, a dispatch that claims the task it hands out, yield / block / wake per core, a tick that
//! preempts, and a position of its own in the partition schedule for every core (SCHED-DOMAIN-1 per core). The SMP model `synthyrion_kmath::smpsched` replays its operation lists through the same API
//! (`tests/kernel_math_smp_sched.rs`); these are the direct tests. Plants (cargo features, never shipped): `plant_smp_noclaim`, `plant_smp_partition_leak` -- each must turn tests here RED.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn_weighted` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use microkernel::{window_at, Dispatch, Kernel, Window};

fn kernel(cores: usize) -> Kernel {
    let mut k = Kernel::with_secret(*b"synt.microkernel.smpcores.test.1synt.microkernel.smpcores.test.1");
    assert!(k.set_core_count(cores));
    k
}

fn task_of(d: Option<Dispatch>) -> Option<u64> {
    match d {
        Some(Dispatch::RealTime(id) | Dispatch::BestEffort(id)) => Some(id),
        _ => None,
    }
}

/// **Two cores never run one task.** With two runnable tasks, two idle cores are handed DIFFERENT tasks; a third dispatch (no idle core left to take it) is refused; a core that yields gives its
/// task back and the next dispatch may pick it up on ANY core.
/// (With two tasks the stride rotation alone would hand them out differently even without the claim, so this test does not convict `plant_smp_noclaim`; the next one does.)
#[test]
fn two_idle_cores_get_two_different_tasks_and_a_running_task_is_nobodys_candidate() {
    let mut k = kernel(2);
    let (a, b) = (k.spawn(), k.spawn());
    let c0 = task_of(k.dispatch_core(0)).expect("a task for core 0");
    let c1 = task_of(k.dispatch_core(1)).expect("a task for core 1");
    assert_ne!(c0, c1, "the same task on two cores");
    assert!([a, b].contains(&c0) && [a, b].contains(&c1));
    assert_eq!((k.core_current(0), k.core_current(1)), (Some(c0), Some(c1)));
    assert_eq!((k.running_on(c0), k.running_on(c1)), (Some(0), Some(1)));
    assert_eq!(k.dispatch_core(0), None, "a core that runs a task is not dispatched again");
    assert_eq!(k.yield_core(0), Some(c0));
    assert_eq!(k.core_current(0), None);
    // core 1 still runs c1; core 0 is handed what is left: c0 again (c1 is claimed)
    assert_eq!(task_of(k.dispatch_core(0)), Some(c0));
}

/// A core with nothing to run IDLES (it is never handed a task another core is running); a blocked task is woken, but a task that is RUNNING on a core cannot be woken (it is not blocked).
/// Planted fault (`plant_smp_noclaim`): a dispatched task stays on the run queue -> core 1 is handed the task core 0 is running, and this goes RED.
#[test]
fn a_core_next_to_only_running_tasks_idles_and_a_running_task_cannot_be_woken() {
    let mut k = kernel(2);
    let a = k.spawn();
    assert_eq!(task_of(k.dispatch_core(0)), Some(a));
    assert_eq!(k.dispatch_core(1), Some(Dispatch::Idle), "the only task runs on core 0");
    assert!(!k.wake_blocked(a), "a running task is not blocked: waking it would let core 1 take it");
    assert_eq!(k.dispatch_core(1), Some(Dispatch::Idle), "still nothing for core 1");
    assert_eq!(k.block_core(0), Some(a), "the task stops");
    assert_eq!(k.dispatch_core(1), Some(Dispatch::Idle), "blocked tasks are nobody's candidate");
    assert!(k.wake_blocked(a));
    assert_eq!(task_of(k.dispatch_core(1)), Some(a), "woken, it runs on the other core");
    assert_eq!(k.running_on(a), Some(1));
}

/// A tick is a preemption: the task goes back and the real policy picks the next one for THAT core, so the share between tasks follows their stride weights across the cores together. (Four
/// tasks on two cores: with only as many tasks as cores nothing could ever be preempted in favour of anything else.)
#[test]
fn ticks_on_two_cores_share_the_dispatches_by_weight() {
    let mut k = kernel(2);
    let light: Vec<u64> = (0..2).map(|_| k.spawn_weighted(1)).collect();
    let heavy: Vec<u64> = (0..2).map(|_| k.spawn_weighted(4)).collect();
    let (mut l, mut h) = (0u32, 0u32);
    for i in 0..600 {
        let core = i % 2;
        match task_of(k.tick_core(core)) {
            Some(t) if light.contains(&t) => l += 1,
            Some(t) if heavy.contains(&t) => h += 1,
            _ => {}
        }
        // never both cores on one task
        if let (Some(x), Some(y)) = (k.core_current(0), k.core_current(1)) {
            assert_ne!(x, y);
        }
    }
    assert!(l + h == 600, "every tick dispatched something: {l} + {h}");
    assert!(h > 2 * l, "the heavier tasks ran well over twice as often: light {l}, heavy {h}");
}

/// An exiting task leaves its core idle (no core runs a task that no longer exists).
#[test]
fn a_task_that_exits_while_running_frees_its_core() {
    let mut k = kernel(2);
    let a = k.spawn();
    assert_eq!(task_of(k.dispatch_core(1)), Some(a));
    let cap = k.sealed_task_cap(a, Rights::EMPTY);
    assert_eq!(k.syscall_sealed(a, SealedRequest { call: Syscall::Exit, cap, args: [0; 4] }), SysResult::Ok(0));
    assert_eq!(k.core_current(1), None);
    assert_eq!(k.running_on(a), None);
    assert_eq!(k.dispatch_core(1), Some(Dispatch::Idle));
}

/// The core count: 1 by default, refused at 0 and above the maximum, and a core with a current task cannot be removed.
#[test]
fn the_core_count_is_validated_and_a_busy_core_cannot_be_removed() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.smpcores.test.2synt.microkernel.smpcores.test.2");
    assert_eq!(k.core_count(), 1);
    assert!(!k.set_core_count(0) && !k.set_core_count(17));
    assert!(k.set_core_count(4));
    let _ = k.spawn();
    assert!(task_of(k.dispatch_core(3)).is_some());
    assert!(!k.set_core_count(2), "core 3 runs a task");
    assert_eq!(k.core_count(), 4, "nothing changed");
    assert_eq!(k.dispatch_core(4), None, "no such core");
    assert!(k.yield_core(3).is_some());
    assert!(k.set_core_count(2));
}

const P1: u64 = 0xA000_0000;
const P2: u64 = 0xB000_0000;

/// **SCHED-DOMAIN-1 PER CORE.** Two partitions P1, P2 with 1-tick windows, three tasks in each. Core 0 starts in P1's window and core 1 in P2's, so at every tick the two cores run tasks of
/// DIFFERENT partitions, and each core runs only the partition its OWN window names -- a window is never lent to the other partition on any core.
/// Planted fault (`plant_smp_partition_leak`): every core reads core 0's window position -> core 1 runs a P1 task in a P2 window and this goes RED.
#[test]
fn every_core_runs_only_the_partition_its_own_window_names() {
    let mut k = kernel(2);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sched = vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }];
    assert_eq!(k.set_partition_schedule_sealed(&auth, sched.clone()), SysResult::Ok(2));
    let mut tasks = Vec::new();
    for i in 0..6u64 {
        let t = k.spawn();
        assert!(matches!(k.move_task_partition_sealed(&auth, t, if i < 3 { P1 } else { P2 }), SysResult::Ok(_)));
        tasks.push(t);
    }
    assert!(k.set_core_phase(0, 0) && k.set_core_phase(1, 1) && !k.set_core_phase(2, 0));
    for i in 0..40u64 {
        for core in 0..2usize {
            let own_tick = i + core as u64; // core 0 starts at 0 (P1), core 1 at 1 (P2)
            let want = window_at(&sched, own_tick).expect("a window");
            let d = k.tick_core(core);
            let t = task_of(d).unwrap_or_else(|| panic!("tick {i} core {core}: nothing ran in a window with runnable tasks: {d:?}"));
            assert_eq!(k.sched_partition_of(t), Some(want), "tick {i}: core {core} ran a task of partition {:#x} in a window of {want:#x}", k.sched_partition_of(t).unwrap_or(0));
        }
        let (a, b) = (k.core_current(0).unwrap(), k.core_current(1).unwrap());
        assert_ne!(k.sched_partition_of(a), k.sched_partition_of(b), "the two cores run the same partition at once");
    }
}

/// **TIME PROTECTION, the call-out (TIME-PROT-1).** A dispatch that moves a core from one domain to another is reported as a domain switch; the first dispatch, a dispatch within the same domain and an idle window are not. Over
/// the two-partition schedule every core alternates domains each tick, so every dispatch after its first is a switch.
/// Planted fault (`plant_smp_noswitchflag`): a switch is never reported -> the caller would never flush, and this goes RED.
#[test]
fn a_dispatch_across_domains_is_reported_as_a_domain_switch_and_nothing_else_is() {
    let mut k = kernel(2);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sched = vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }];
    assert_eq!(k.set_partition_schedule_sealed(&auth, sched), SysResult::Ok(2));
    for i in 0..4u64 {
        let t = k.spawn();
        assert!(matches!(k.move_task_partition_sealed(&auth, t, if i < 2 { P1 } else { P2 }), SysResult::Ok(_)));
    }
    assert!(k.set_core_phase(0, 0));
    // first dispatch: core 0 runs a P1 task -- no switch
    assert!(task_of(k.tick_core(0)).is_some());
    assert!(!k.core_switched_domain(0), "the first task a core runs is not a switch");
    for i in 1..10 {
        assert!(task_of(k.tick_core(0)).is_some());
        assert!(k.core_switched_domain(0), "tick {i}: P1 -> P2 -> P1: every dispatch after the first crosses domains");
    }
    assert_eq!(k.core_domain_switches(0), 9);
    assert_eq!(k.core_domain_switches(1), 0, "core 1 never ran");
    // a single-domain kernel never switches
    let mut one = kernel(1);
    let (_a, _b) = (one.spawn(), one.spawn());
    for _ in 0..6 {
        assert!(task_of(one.tick_core(0)).is_some());
        assert!(!one.core_switched_domain(0));
    }
}

/// A window whose partition has no runnable task IDLES on that core only: the other core's window is unaffected, and nothing is lent.
#[test]
fn an_empty_window_idles_its_core_and_lends_nothing() {
    let mut k = kernel(2);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sched = vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }];
    assert_eq!(k.set_partition_schedule_sealed(&auth, sched), SysResult::Ok(2));
    let t = k.spawn();
    assert!(matches!(k.move_task_partition_sealed(&auth, t, P1), SysResult::Ok(_)));
    assert!(k.set_core_phase(1, 1)); // core 0 in P1's window, core 1 in P2's (empty)
    assert_eq!(task_of(k.dispatch_core(0)), Some(t));
    assert_eq!(k.dispatch_core(1), Some(Dispatch::Idle), "P2's window is empty: core 1 idles; P1's task is running on core 0 and is not lent");
}

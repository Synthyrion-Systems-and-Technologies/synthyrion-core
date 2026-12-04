// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)] // the fixture spawns through the same admitted-task path the other kernel tests use.
//! **A POISONED SPACE IS EMPTIED BY A JOB, ONE TASK A STEP, AND NO TASK OF IT RUNS AFTER DETECTION** (F29-HEAL 2b-iii part 2, SELFHEAL-STEP-PLAN-1 (2)). `selfheal_step` used to retire every task of a poisoned
//! space inline (a collected `Vec`, a walk of the whole task table, one call): a tick-driven step must never do global work. Now the step that finds the space poisoned only MARKS it in its own root record
//! (O(1)); from that moment its tasks are not dispatched (the scheduler's candidate tests), make no call (the syscall entry answers `Denied`) and take no message (`deliver` refuses), and a retirement job
//! retires ONE task per step (one retire unit) until the space is empty.
//!
//! Planted faults (cargo features, never shipped): `plant_poisoned_task_dispatched` (the predicate says no), `plant_retire_job_multi_unit` (a step retires every victim it scans, not one),
//! `plant_selfheal_no_contain` (the victims are never retired) turn these RED, each in its own named test.
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_appreg::{Admitted, KernelAdmit};
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_kheal::Target;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::KernelPlace;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use microkernel::selfheal::RETIRE_SCAN_PER_STEP;
use microkernel::Kernel;
use std::collections::BTreeSet;

const PAGE: u64 = 4096;
/// The tasks placed in the box that gets poisoned.
const N: usize = 5;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.selfheal.pj.t01synt.microkernel.selfheal.pj.t01")
}

fn open(sb: &mut Sandboxer) -> SessionBox {
    sb.open_session(&[Permission::Storage, Permission::Cookies], &[Permission::Storage], ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 })
}

fn task_in(k: &mut Kernel, b: &SessionBox) -> u64 {
    let id = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    assert!(k.place(id, &b.placement().expect("live box")));
    k.set_runnable(id);
    id
}

fn map(k: &mut Kernel, id: u64, virt: u64, len: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args: [virt, len, 0, 0] })
}

/// Three boxes: A with N tasks (it will be poisoned), B and C with one task each. Each box has 8 pages mapped at the same virtual address.
fn world() -> (Kernel, Vec<u64>, u64, u64, u64) {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let (a, b, c) = (open(&mut sb), open(&mut sb), open(&mut sb));
    let ta: Vec<u64> = (0..N).map(|_| task_in(&mut k, &a)).collect();
    let (tb, tc) = (task_in(&mut k, &b), task_in(&mut k, &c));
    for t in [ta[0], tb, tc] {
        assert!(matches!(map(&mut k, t, 0x40_0000, 8 * PAGE), SysResult::Ok(_)));
    }
    let ra = k.selfheal_root_of(ta[0]).unwrap();
    for t in &ta {
        assert_eq!(k.selfheal_root_of(*t), Some(ra), "every task of the box is in the box's space");
    }
    assert_ne!(ra, k.selfheal_root_of(tb).unwrap());
    assert_ne!(ra, k.selfheal_root_of(tc).unwrap());
    (k, ta, tb, tc, ra)
}

fn leaf_table(k: &Kernel, task: u64, root: u64, virt: u64) -> u64 {
    assert!(k.translate(task, virt).0.is_some());
    let frames = k.selfheal_pt_frames(root);
    assert_eq!(frames.len(), 4, "one mapped region: PML4 + PDPT + PD + PT");
    let idx = ((virt >> 12) & 0x1FF) as usize;
    let data = k.translate(task, virt).0.expect("mapped").0 & !0xFFF;
    frames.iter().copied().find(|f| k.table_window_word(root, *f, idx).is_some_and(|w| w & 1 != 0 && (w & 0x000F_FFFF_FFFF_F000) == data)).expect("one of the four tables is the leaf table")
}

/// Poison box A's space: two bad words in one leaf table (not repairable), then step until the scrub has found it. Returns the number of steps.
fn poison(k: &mut Kernel, ta0: u64, ra: u64) -> usize {
    let t = leaf_table(k, ta0, ra, 0x40_0000);
    assert!(k.selfheal_inject_pt(ra, t, Target::Word(((0x40_0000 >> 12) & 0x1FF) as usize), 14));
    assert!(k.selfheal_inject_pt(ra, t, Target::Word(400), 30));
    for n in 1..=1000 {
        k.selfheal_step(256);
        if k.selfheal_space_poisoned(ra) {
            return n;
        }
    }
    panic!("the scrub never found the poisoned table");
}

/// The ids `schedule` and `schedule_weighted` return over `rounds` calls each.
fn dispatched(k: &mut Kernel, rounds: usize) -> BTreeSet<u64> {
    let mut seen = BTreeSet::new();
    for _ in 0..rounds {
        if let Some(id) = k.schedule() {
            seen.insert(id);
        }
        if let Some(id) = k.schedule_weighted() {
            seen.insert(id);
        }
    }
    seen
}

/// **After the DETECTING call no task of the poisoned space is dispatched, can make a call, or can be sent a message**, although none of them is retired yet (the job retires one a step from the NEXT
/// step). A box that is not poisoned runs as before (the control: the scheduler still dispatches it, its syscalls are served, it takes messages).
/// Planted fault `plant_poisoned_task_dispatched` -> RED (the predicate never refuses).
#[test]
fn after_detection_no_task_of_a_poisoned_space_is_dispatched_or_reachable() {
    let (mut k, ta, tb, tc, ra) = world();
    // before: every task is schedulable (the control that the checks below can fail)
    let n_tasks = k.task_count();
    let before = dispatched(&mut k, 4 * n_tasks);
    for t in ta.iter().chain([&tb, &tc]) {
        assert!(before.contains(t), "task {t} runs before the poisoning");
    }
    let count = k.task_count();
    poison(&mut k, ta[0], ra);
    assert_eq!(k.task_count(), count, "detection retires nothing: the job's first step is the NEXT step");
    let seen = dispatched(&mut k, 4 * count);
    for t in &ta {
        assert!(!seen.contains(t), "task {t} of the poisoned space was dispatched after detection");
    }
    assert!(seen.contains(&tb) && seen.contains(&tc), "the other boxes still run");
    // no call: the syscall entry refuses a task of the poisoned space and serves another
    let call = |k: &mut Kernel, who: u64| k.syscall(who, Request { call: Syscall::Yield, cap: Cap::new(ObjKind::Endpoint, who, Rights::WRITE), args: [0; 4] });
    assert_eq!(call(&mut k, ta[1]), SysResult::Denied, "a task of the poisoned space makes no call");
    assert_ne!(call(&mut k, tb), SysResult::Denied, "a task of a healthy space is served");
    // no message: a send to a task of the poisoned space is not accepted; to a healthy one it is
    let send = |k: &mut Kernel, from: u64, to: u64| k.syscall(from, Request { call: Syscall::Send, cap: Cap::new(ObjKind::Endpoint, to, Rights::WRITE), args: [7, 0, 0, 0] });
    assert!(!matches!(send(&mut k, tb, ta[2]), SysResult::Ok(_)), "a message to a task of the poisoned space is refused");
    assert!(matches!(send(&mut k, tb, tc), SysResult::Ok(_)), "a message to a healthy task is delivered");
}

/// **The job retires ONE task per step and finishes within the derived step count.** A poisoned space with N tasks among T: every step retires at most one (the task count falls by at most 1 a step),
/// the space is empty within `ceil(T / RETIRE_SCAN_PER_STEP) + N + 1` steps (a step scans at most RETIRE_SCAN_PER_STEP ids and retires the first victim; the last step finds the table exhausted), the
/// other boxes' tasks are untouched, and the containment is logged once.
/// Planted faults: `plant_retire_job_multi_unit` -> RED (a step retires several), `plant_selfheal_no_contain` -> RED (never emptied).
#[test]
fn a_poisoned_space_is_emptied_one_task_a_step_within_the_derived_count() {
    let (mut k, ta, tb, tc, ra) = world();
    let total = k.task_count();
    poison(&mut k, ta[0], ra);
    let cap = total.div_ceil(RETIRE_SCAN_PER_STEP) + N + 1;
    let (mut steps, mut left) = (0usize, k.task_count());
    while k.task_count() > total - N {
        k.selfheal_step(256);
        steps += 1;
        let now = k.task_count();
        assert!(left - now <= 1, "step {steps} retired {} tasks: the job takes one retire unit a step", left - now);
        left = now;
        assert!(steps <= cap, "the poisoned space still holds tasks after the derived {cap} steps");
    }
    assert!(steps >= N, "N tasks cannot go in fewer than N one-task steps ({steps})");
    for t in &ta {
        assert!(k.translate(*t, 0x40_0000).0.is_none(), "the retired task translates nothing");
    }
    assert!(k.translate(tb, 0x40_0000).0.is_some() && k.translate(tc, 0x40_0000).0.is_some(), "the other boxes are untouched");
    let (_, _, contained) = k.selfheal_counters();
    assert_eq!(contained, 1, "one containment, logged once");
    for _ in 0..(total.div_ceil(RETIRE_SCAN_PER_STEP) + 2) {
        k.selfheal_step(256);
    }
    assert_eq!(k.selfheal_counters().2, 1, "acted on once: more steps do not contain it again");
    assert_eq!(k.task_count(), total - N, "and retire nothing more");
}

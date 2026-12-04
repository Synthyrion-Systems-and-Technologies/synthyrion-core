// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test
use synthyrion_sched_rt::{rms_schedulable, edf_schedulable, Policy, pick, PriorityInheritance, check_completion, RtTask, Ready, Violation};
use synthyrion_task::{TaskState, TaskTable};

#[test]
fn test_rms_schedulable() {
    let tasks = [
        RtTask::bounding(1, 100, 20, "function1", "ms"),
        RtTask::bounding(2, 50, 10, "function2", "ms"),
        RtTask::bounding(3, 200, 40, "function3", "ms"),
    ];
    assert!(rms_schedulable(&tasks).is_ok(), "admissible under RMS");
}

#[test]
fn test_edf_schedulable() {
    let tasks = [
        RtTask::bounding(1, 100, 20, "function1", "ms"),
        RtTask::bounding(2, 50, 10, "function2", "ms"),
        RtTask::bounding(3, 200, 40, "function3", "ms"),
    ];
    assert!(edf_schedulable(&tasks).is_ok(), "admissible under EDF");
}

#[test]
fn test_pick() {
    let tasks = [
        RtTask::bounding(1, 100, 20, "function1", "ms"),
        RtTask::bounding(2, 50, 10, "function2", "ms"),
        RtTask::bounding(3, 200, 40, "function3", "ms"),
    ];
    let ready = tasks.iter().map(|t| Ready { id: t.id, period: t.period, absolute_deadline: t.deadline, inherited_from: None }).collect::<Vec<_>>();
    let chosen = pick(Policy::RateMonotonic, &ready).expect("a runnable task");
    assert_eq!(chosen, 2);
}

#[test]
fn test_priority_inheritance() {
    let mut pi = PriorityInheritance::new();
    pi.acquire(1, 30, 30);
    pi.acquire(2, 20, 20);
    pi.acquire(3, 10, 10);
    pi.block_on(1, 300, 1); // task 300 (most urgent) blocks on A -> 30 boosted to 1
    pi.block_on(2, 301, 5); // task 301 blocks on B -> 20 boosted to 5
    assert_eq!(pi.effective_priority(30, 30), 1);
    assert_eq!(pi.effective_priority(20, 20), 5);
    assert_eq!(pi.effective_priority(10, 10), 10);
    pi.release(1, 30);
    assert_eq!(pi.effective_priority(30, 30), 30);
}

#[test]
fn test_check_completion() {
    let task = RtTask::bounding(1, 100, 20, "function1", "ms");
    let released_at = 0;
    let finished_at = 20;
    let consumed = 20;
    assert!(check_completion(&task, released_at, finished_at, consumed).is_none(), "task completed within its WCET");
}

#[test]
fn test_check_completion_deadline_miss() {
    let task = RtTask::bounding(1, 100, 20, "function1", "ms");
    let released_at = 0;
    let finished_at = 120;
    let consumed = 20;
    let violation = check_completion(&task, released_at, finished_at, consumed).expect("deadline missed");
    assert!(matches!(violation, Violation::DeadlineMissed { id: 1, deadline: _, finished: _ }));
}

#[test]
fn test_check_completion_wcet_overrun() {
    let task = RtTask::bounding(1, 100, 20, "function1", "ms");
    let released_at = 0;
    let finished_at = 20;
    let consumed = 30;
    let violation = check_completion(&task, released_at, finished_at, consumed).expect("WCET overrun");
    assert!(matches!(violation, Violation::WcetOverrun { id: 1, declared: 20, actual: 30 }));
}

#[test]
fn the_rt_policy_selects_which_tcb_runs() {
    let set = [RtTask::unbacked(1, 100, 20), RtTask::unbacked(2, 50, 10), RtTask::unbacked(3, 200, 40)];
    assert!(rms_schedulable(&set).is_ok(), "admissible under RMS");
    let mut tt = TaskTable::new();
    let map: Vec<(u32, u64)> = set.iter().map(|t| (t.id, tt.spawn(0x1000, 0x9000, 0))).collect();
    for &(_, tid) in &map {
        tt.transition(tid, TaskState::Ready);
    }
    let ready = [
        Ready { id: 1, period: 100, absolute_deadline: 100, inherited_from: None },
        Ready { id: 2, period: 50, absolute_deadline: 50, inherited_from: None },
        Ready { id: 3, period: 200, absolute_deadline: 200, inherited_from: None },
    ];
    let chosen = pick(Policy::RateMonotonic, &ready).expect("a runnable task");
    assert_eq!(chosen, 2);
    let tid = map.iter().find(|(rt, _)| *rt == chosen).unwrap().1;
    assert!(tt.transition(tid, TaskState::Running), "the chosen TCB runs");
    assert_eq!(tt.get(tid).unwrap().state, TaskState::Running);
}

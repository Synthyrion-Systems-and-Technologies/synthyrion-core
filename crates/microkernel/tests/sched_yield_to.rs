// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F10 YIELD-TO** (lane SMP+SCHED, 2026-10-30; seL4 MCS `SchedContext_YieldTo`). The holder of a scheduling-context capability (WRITE) asks that the task running on that
//! context run next: `sched_context_yield_to` / gate selector 105. As in seL4 the target goes to the HEAD of its priority's queue: the next priority-tier decision runs it first among
//! the tasks at the priority being served, never ahead of a higher priority. The caller may only yield to a task at most at its own maximum controlled priority (seL4's rule) and,
//! by SCHED-DOMAIN-1, only inside its own scheduling partition. One-shot: the decision after that is the ordinary one.
//!
//! Strength: HOST-TESTED (`schedule_2tier`, the priority tier). Planted faults (`90_support/parity/sel4test/plants_sched_yield_to.py`): the yield is ignored; the target is run
//! ahead of a higher priority; the MCP check skipped; the partition check skipped.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{Dispatch, Kernel, Window};

/// A root (blocked, the authority, MCP `mcp`), and three workers at priority 5, each with its own scheduling context of a generous budget. Returns the kernel, the root and the
/// workers with their context capabilities.
fn world(mcp: u8) -> (Kernel, u64, Vec<(u64, synthyrion_capauth::SealedCap)>) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.sc.yieldto.0001synt.microkernel.sc.yieldto.0001");
    let root = k.spawn();
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_task_mcp_sealed(&sched, root, mcp), SysResult::Ok(0));
    k.set_blocked(root);
    let mut ws = Vec::new();
    for _ in 0..3 {
        let t = k.spawn();
        prio(&mut k, root, t, 5);
        let sc = k.create_sched_context(&sched, 1000, 1000).expect("a context");
        assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(t, Rights::WRITE)), Ok(()));
        ws.push((t, sc));
    }
    (k, root, ws)
}

fn prio(k: &mut Kernel, root: u64, t: u64, p: u8) {
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    let _ = k.set_task_mcp_sealed(&sched, root, 255);
    let a = k.sealed_task_cap(root, Rights::WRITE);
    let c = k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(k.set_task_priority(root, &a, &c, p), SysResult::Ok(u64::from(p)));
}

fn next(k: &mut Kernel) -> Option<u64> {
    match k.schedule_2tier() {
        Dispatch::BestEffort(i) | Dispatch::RealTime(i) => Some(i),
        Dispatch::Idle => None,
    }
}

/// **The task yielded to runs next among its priority, once; the order then goes on as before.** Without the yield the round order is fixed, so the yielded-to task is one that
/// would NOT have been next.
/// Planted fault: the yield is ignored -> this goes RED.
#[test]
fn the_task_yielded_to_runs_first_at_its_priority_and_only_once() {
    let (mut k, root, ws) = world(255);
    let (a, b, c) = (ws[0].0, ws[1].0, ws[2].0);
    // the control: the round order without any yield
    let (mut k2, _, ws2) = world(255);
    let order: Vec<u64> = (0..6).filter_map(|_| next(&mut k2)).collect();
    let idx = |t: u64| ws2.iter().position(|w| w.0 == t).expect("a worker");
    let first = order[0];
    // pick the worker that would run LAST of the three: yielding to it must change the decision
    let last = ws2.iter().map(|w| w.0).find(|&t| t != order[0] && t != order[1]).expect("a third worker");
    let target = [a, b, c][idx(last)];
    let target_sc = ws[idx(last)].1;
    assert_eq!(k.sched_context_yield_to(root, &target_sc), SysResult::Ok(0));
    assert_eq!(k.yield_to_pending(), Some(target));
    assert_eq!(next(&mut k), Some(target), "the task yielded to runs first");
    assert_eq!(k.yield_to_pending(), None, "one-shot");
    let after: Vec<u64> = (0..3).filter_map(|_| next(&mut k)).collect();
    assert!(after.contains(&[a, b, c][idx(first)]), "the others still run");
    assert_eq!(after.iter().filter(|&&t| t == target).count(), 1, "and the target is not favoured again: {after:?}");
}

/// **A yield never puts a task ahead of a higher priority**: with a priority-7 task runnable, the priority-5 task yielded to waits.
/// Planted fault: the target is run ahead of the higher priority -> this goes RED.
#[test]
fn a_yield_never_overtakes_a_higher_priority() {
    let (mut k, root, ws) = world(255);
    let high = k.spawn();
    prio(&mut k, root, high, 7);
    assert_eq!(k.sched_context_yield_to(root, &ws[2].1), SysResult::Ok(0));
    assert_eq!(next(&mut k), Some(high), "the higher priority runs");
}

/// **Who may yield to whom**: the context capability needs WRITE; the target's priority must be at most the caller's MCP; the target must be in the caller's partition and in
/// the priority tier; a context that runs nothing, or the caller itself, is INVALID.
/// Planted faults: the MCP check skipped / the partition check skipped -> this goes RED.
#[test]
fn a_yield_needs_the_context_capability_the_callers_mcp_and_its_partition() {
    let (mut k, root, ws) = world(255);
    let low = k.spawn();
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_task_mcp_sealed(&sched, low, 3), SysResult::Ok(0));
    assert_eq!(k.sched_context_yield_to(root, &ws[0].1.attenuate(Rights::READ)), SysResult::Denied, "READ is not enough");
    assert_eq!(k.sched_context_yield_to(root, &k.sealed_task_cap(ws[0].0, Rights::WRITE)), SysResult::Denied, "a Task capability is not a context");
    assert_eq!(k.sched_context_yield_to(low, &ws[0].1), SysResult::Denied, "priority 5 is above the caller's MCP of 3");
    assert_eq!(k.yield_to_pending(), None, "nothing was recorded");
    assert_eq!(k.sched_context_yield_to(ws[0].0, &ws[0].1), SysResult::Invalid, "a task does not yield to itself");
    let unbound = k.create_sched_context(&sched, 1, 2).expect("a context");
    assert_eq!(k.sched_context_yield_to(root, &unbound), SysResult::Invalid, "a context that runs nothing");
    // another partition
    let (mut k, root, ws) = world(255);
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_partition_schedule_sealed(&sched, vec![Window { partition: 0xA000_0000, ticks: 1 }, Window { partition: 0xB000_0000, ticks: 1 }]), SysResult::Ok(2));
    assert!(matches!(k.move_task_partition_sealed(&sched, root, 0xA000_0000), SysResult::Ok(_)));
    assert!(matches!(k.move_task_partition_sealed(&sched, ws[0].0, 0xA000_0000), SysResult::Ok(_)));
    assert!(matches!(k.move_task_partition_sealed(&sched, ws[1].0, 0xB000_0000), SysResult::Ok(_)));
    assert_eq!(k.sched_context_yield_to(root, &ws[0].1), SysResult::Ok(0), "control: inside the caller's partition the yield is accepted");
    assert_ne!(k.sched_partition_of(root), k.sched_partition_of(ws[1].0), "the premise: different partitions");
    assert_eq!(k.sched_context_yield_to(root, &ws[1].1), SysResult::Denied, "a yield never moves time across partitions");
    assert_eq!(k.yield_to_pending(), Some(ws[0].0), "the refused yield changed nothing (the control's stays)");
}

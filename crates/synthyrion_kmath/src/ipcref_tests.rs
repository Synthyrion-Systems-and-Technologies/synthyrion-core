// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Row V-560 and its disclosure: delivery liveness over the endpoint model (`ipc_step`, which row V-559 proves
//! the real kernel refines).
use super::*;

/// **Row V-560** -- every message whose Send returned Ok is eventually received by its addressee, or BOUNCED back
/// to its sender and read there as `SysResult::Bounced` (or orphaned, only when the sender has itself exited),
/// assuming only that a task with a queued message eventually receives (WF(recv)). Owner ruling BOUNCE (lane
/// KERNEL-NEXT, 2026-10-09): before it, a receiver's exit DISCARDED the message while the sender held an Ok.
#[test]
fn every_sent_message_is_eventually_received_or_bounced_to_its_sender() {
    match prove_message_delivery() {
        DeliveryProof::Holds { states, edges } => {
            eprintln!("V-560: {states} states, {edges} edges");
            assert!(states > 100 && edges > states);
        }
        other => panic!("a sent message can be neither received nor bounced back: {other:#?}"),
    }
}

/// Without the orphan clause the property is FALSE, and the counterexample must be exactly a message orphaned by
/// its SENDER's exit -- never a silent drop by a receiver's exit (`Discarded`), which the BOUNCE ruling removed.
#[test]
fn the_only_undelivered_message_is_one_whose_sender_exited() {
    match message_delivery_without_the_orphan_clause() {
        DeliveryProof::Undelivered { prefix, cycle } => {
            let all = [prefix, cycle].concat().join("\n");
            eprintln!("{all}");
            assert!(all.contains("Orphaned"), "the counterexample must be a sender that exited:\n{all}");
            assert!(!all.contains("Discarded"), "a receiver's exit must never drop a message silently:\n{all}");
        }
        other => panic!("expected the orphan counterexample, got {other:?}"),
    }
}

/// The model's bounce, step by step: task 0 sends to task 1, task 1 exits, task 0's Recv returns Bounced.
#[test]
fn a_receivers_exit_bounces_its_queue_to_the_sender() {
    let s0 = IpcModelState { tasks: vec![Some((vec![], true)); IPC_TASKS], revoked: BTreeSet::new() };
    let (r, s1) = ipc_step(&s0, IpcOp::Send { from: 0, to: 1, cap: IpcCap::Fresh(2), tag: 7 }).expect("send");
    assert_eq!(r, SysResult::Ok(0));
    let (_, s2) = ipc_step(&s1, IpcOp::Exit(1)).expect("exit");
    assert_eq!(s2.tasks[0].as_ref().map(|(q, run)| (q.clone(), *run)), Some((vec![(7, None)], true)));
    let (r, _) = ipc_step(&s2, IpcOp::Recv { by: 0, on: 0, cap: IpcCap::Fresh(1) }).expect("recv");
    assert_eq!(r, SysResult::Bounced(7));
}

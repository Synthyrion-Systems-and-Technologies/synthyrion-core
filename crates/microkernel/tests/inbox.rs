// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F6/F7-a2: the task inbox is part of the task OBJECT and is charged with it ("no dynamic kernel allocation: every kernel byte charged to an untyped region").
//!
//! Before: a task's queue of incoming deliveries was an unbounded `VecDeque`, so the one frame a retyped task was charged did not cover what the task could make the kernel
//! hold. Now the inbox has a fixed number of slots (`INBOX_CAP` incoming deliveries plus `MAX_OUTSTANDING_SENDS` slots reserved for the bounces of the sender's own
//! messages), is allocated once at that size, and is charged to the task object (`TASK_OBJECT_FRAMES`). A full inbox REFUSES (`WouldBlock`) instead of growing.

#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task; these tests are about the inbox, not admission

use synthyrion_abi::{Syscall, SysResult};
use synthyrion_abi::SealedRequest;
use synthyrion_caps::Rights;
use microkernel::{FaultDisposition, Kernel, Received, RetypeKind, INBOX_BYTES, INBOX_CAP, INBOX_SLOTS, MAX_OUTSTANDING_SENDS, TASK_LAYOUT_WORDS, TASK_OBJECT_FRAMES};

fn kernel() -> Kernel {
    Kernel::with_secret_model_boot_reserve(*b"synt.microkernel.inbox.tests.001synt.microkernel.inbox.tests.001", microkernel::DEFAULT_MODEL_ARENA_FRAMES, INBOX_CAP + 16) // HEAPROW-INBOX unit 6: the fault test makes INBOX_CAP + 9 tasks before the hand-off
}

fn send(k: &mut Kernel, from: u64, to: u64, msg: u64) -> SysResult {
    let cap = k.sealed_endpoint_cap(to, Rights::WRITE);
    k.syscall_sealed(from, SealedRequest { call: Syscall::Send, cap, args: [msg, 0, 0, 0] })
}

fn recv(k: &mut Kernel, who: u64) -> SysResult {
    let cap = k.sealed_endpoint_cap(who, Rights::READ);
    k.syscall_sealed(who, SealedRequest { call: Syscall::Recv, cap, args: [0; 4] })
}

fn exit(k: &mut Kernel, id: u64) {
    let cap = k.sealed_task_cap(id, Rights::EMPTY);
    assert_eq!(k.syscall_sealed(id, SealedRequest { call: Syscall::Exit, cap, args: [0; 4] }), SysResult::Ok(0));
}

/// **The charge covers the inbox.** The frames a task object is charged hold its whole inbox at the largest delivery size, and a retyped task is charged exactly that.
/// Planted fault: a task is charged one frame again -> this goes RED.
#[test]
fn a_task_object_is_charged_for_its_whole_inbox() {
    assert!(TASK_OBJECT_FRAMES * 4096 >= INBOX_BYTES, "{TASK_OBJECT_FRAMES} frames cannot hold {INBOX_BYTES} bytes of inbox");
    // (was: the charge is not padded by whole frames beyond the heap row; now the row, the ring and the rest live in the frames, so the same claim is: the charge is exactly the frames the LAYOUT touches)
    assert!((TASK_OBJECT_FRAMES - 1) * 512 < TASK_LAYOUT_WORDS && TASK_LAYOUT_WORDS <= TASK_OBJECT_FRAMES * 512, "the charge is not padded by whole frames beyond the layout ({TASK_LAYOUT_WORDS} words in {TASK_OBJECT_FRAMES} frames)");
    assert_eq!(INBOX_SLOTS, INBOX_CAP + MAX_OUTSTANDING_SENDS);
    let mut k = kernel();
    let ut = k.create_root_untyped_for(TASK_OBJECT_FRAMES + 3, 1).unwrap();
    assert!(k.retype(&ut, RetypeKind::Task, 1).is_ok());
    assert_eq!(k.untyped_free_frames(&ut), Some(3), "a task object is charged TASK_OBJECT_FRAMES");
}

/// **A full inbox refuses; the queue never grows.** `INBOX_CAP` messages fit, the next is `WouldBlock` and queues nothing, one read makes room for exactly one more, and the
/// heap capacity of the inbox is the one it was built with after all of it.
/// Planted faults: the cap is not enforced / the room test counts the wrong thing / the queue is allowed to grow -> this goes RED.
#[test]
fn a_full_inbox_refuses_and_the_queue_never_grows() {
    let mut k = kernel();
    let rx = k.spawn();
    let senders: Vec<u64> = (0..4).map(|_| k.spawn()).collect();
    let built = k.inbox_capacity(rx).unwrap();
    assert!(built >= INBOX_SLOTS, "the inbox is allocated once, for every slot it can ever hold");
    // four senders, 8 messages each = INBOX_CAP
    for round in 0..(INBOX_CAP / 4) {
        for (i, &s) in senders.iter().enumerate() {
            assert_eq!(send(&mut k, s, rx, (round * 4 + i) as u64), SysResult::Ok(0));
        }
    }
    assert_eq!(k.inbox_snapshot(rx).unwrap().len(), INBOX_CAP);
    assert_eq!(send(&mut k, senders[0], rx, 999), SysResult::WouldBlock, "the inbox is full");
    assert_eq!(k.inbox_snapshot(rx).unwrap().len(), INBOX_CAP, "and the refused message was not queued");
    assert_eq!(recv(&mut k, rx), SysResult::Ok(0), "the oldest is read");
    assert_eq!(send(&mut k, senders[0], rx, 1000), SysResult::Ok(0), "one read made room for exactly one more");
    assert_eq!(send(&mut k, senders[1], rx, 1001), SysResult::WouldBlock);
    assert_eq!(k.inbox_capacity(rx), Some(built), "the queue never reallocated");
}

/// **A sender may have only `MAX_OUTSTANDING_SENDS` messages outstanding**, and reading one frees its sender's slot. This is what lets every bounce find the room that was
/// reserved for it.
/// Planted fault: the outstanding count is not released on a read (or not enforced) -> this goes RED.
#[test]
fn a_sender_has_a_bounded_number_of_messages_outstanding_and_a_read_frees_one() {
    let mut k = kernel();
    let (s, a, b) = (k.spawn(), k.spawn(), k.spawn());
    for i in 0..MAX_OUTSTANDING_SENDS {
        assert_eq!(send(&mut k, s, if i % 2 == 0 { a } else { b }, i as u64), SysResult::Ok(0));
    }
    assert_eq!(send(&mut k, s, a, 777), SysResult::WouldBlock, "the sender's budget of outstanding messages is spent");
    assert_eq!(recv(&mut k, a), SysResult::Ok(0));
    assert_eq!(send(&mut k, s, b, 778), SysResult::Ok(0), "a read frees one");
    assert_eq!(send(&mut k, s, a, 779), SysResult::WouldBlock);
}

/// **Bounce, never drop, under pressure.** The sender has MAX_OUTSTANDING_SENDS messages queued at a receiver while its OWN inbox is full of incoming messages; the receiver
/// exits; every one of the sender's messages comes back, in order, as `Bounced`, and the sender's inbox never holds more than `INBOX_SLOTS`.
/// Planted faults: bounces compete for the incoming slots (dropped when full) / the bounce is not counted against the sender -> this goes RED.
#[test]
fn bounces_always_fit_even_when_the_senders_inbox_is_full() {
    let mut k = kernel();
    let (s, r) = (k.spawn(), k.spawn());
    let fillers: Vec<u64> = (0..4).map(|_| k.spawn()).collect();
    for round in 0..(INBOX_CAP / 4) {
        for &f in &fillers {
            assert_eq!(send(&mut k, f, s, 5000 + round as u64), SysResult::Ok(0));
        }
    }
    assert_eq!(send(&mut k, fillers[0], s, 1), SysResult::WouldBlock, "the sender's inbox is full of incoming messages");
    for i in 0..MAX_OUTSTANDING_SENDS {
        assert_eq!(send(&mut k, s, r, i as u64), SysResult::Ok(0));
    }
    exit(&mut k, r);
    let held = k.inbox_snapshot(s).unwrap();
    assert!(held.len() <= INBOX_SLOTS, "{} deliveries in an inbox of {INBOX_SLOTS} slots", held.len());
    assert_eq!(held.len(), INBOX_CAP + MAX_OUTSTANDING_SENDS, "every bounce arrived");
    // the incoming messages come first (queue order); then the bounces, in the order they were sent
    for _ in 0..INBOX_CAP {
        assert!(matches!(recv(&mut k, s), SysResult::Ok(m) if m >= 5000));
    }
    for i in 0..MAX_OUTSTANDING_SENDS {
        assert_eq!(recv(&mut k, s), SysResult::Bounced(i as u64), "bounce {i}");
    }
    assert_eq!(send(&mut k, s, fillers[0], 42), SysResult::Ok(0), "reading the bounces freed the sender's slots");
}

/// **A call to a full inbox is refused before anything happens**: the caller is not blocked, no reply slot exists, nothing is queued.
/// Planted fault: the call checks the room after it has blocked the caller -> this goes RED.
#[test]
fn a_call_to_a_full_inbox_is_refused_and_blocks_nobody() {
    let mut k = kernel();
    let (callee, caller) = (k.spawn(), k.spawn());
    let fillers: Vec<u64> = (0..4).map(|_| k.spawn()).collect();
    for round in 0..(INBOX_CAP / 4) {
        for &f in &fillers {
            assert_eq!(send(&mut k, f, callee, round as u64), SysResult::Ok(0));
        }
    }
    let ep = k.sealed_endpoint_cap(callee, Rights::WRITE);
    assert_eq!(k.call(caller, &ep, 5, &[]), SysResult::WouldBlock);
    assert!(!k.is_waiting_reply(caller), "the caller was not blocked");
    assert_eq!(k.open_calls(), 0, "no reply slot was made");
    assert_eq!(k.inbox_snapshot(callee).unwrap().len(), INBOX_CAP, "nothing was queued");
    assert_eq!(recv(&mut k, callee), SysResult::Ok(0));
    assert_eq!(k.call(caller, &ep, 6, &[]), SysResult::Ok(0), "with room the same call goes through");
    let _ = Received::Empty;
}

/// **A fault report never uses the handler's inbox, so nobody can fill that inbox to make another task's fault fail.** Any holder of a send capability to the handler can fill its inbox;
/// if a fault needed room there, flooding the handler would kill every task that faulted afterwards (a cross-task denial of service). The report waits in the faulting task's OWN reply
/// slot: the task stays suspended (as seL4 blocks the faulting thread until the handler receives), the handler's queue does not grow, the handler is woken, and its next `receive` returns
/// the fault before the flood.
/// Planted faults: a full inbox kills the faulting task again / `receive` does not look at pending fault reports / the handler is not woken -> this goes RED.
#[test]
fn a_fault_for_a_handler_with_a_full_inbox_is_delivered_not_killed() {
    use microkernel::{Fault, FaultKind};
    let mut k = kernel();
    let (handler, victim) = (k.spawn(), k.spawn());
    let fillers: Vec<u64> = (0..4).map(|_| k.spawn()).collect();
    assert_eq!(
        k.set_fault_handler(&k.sealed_task_cap(victim, Rights::WRITE), &k.sealed_endpoint_cap(handler, Rights::WRITE)),
        SysResult::Ok(0)
    );
    for round in 0..(INBOX_CAP / 4) {
        for &f in &fillers {
            assert_eq!(send(&mut k, f, handler, round as u64), SysResult::Ok(0));
        }
    }
    assert_eq!(send(&mut k, fillers[0], handler, 99), SysResult::WouldBlock, "control: the handler's inbox is full");
    let fault = Fault { kind: FaultKind::PageRead, addr: 0x1000, ip: 0x2000 };
    assert_eq!(k.raise_fault(victim, fault), FaultDisposition::Delivered { handler }, "a flooded inbox does not kill the faulting task");
    assert_eq!(k.faulted(victim), Some(fault), "it stays suspended until the handler answers");
    assert_eq!(k.inbox_snapshot(handler).unwrap().len(), INBOX_CAP, "the handler's queue did not grow");
    let ep = k.sealed_endpoint_cap(handler, Rights::READ);
    match k.receive(handler, &ep) {
        Ok(Received::Fault { task, fault: got, reply }) => {
            assert_eq!((task, got), (victim, fault), "the handler's next receive is the fault, before the flood");
            assert_eq!(k.reply(handler, &reply, 5, &[]), SysResult::Ok(0));
        }
        other => panic!("expected the fault report, got {other:?}"),
    }
    assert_eq!(k.faulted(victim), None, "the reply resumed it");
    assert!(matches!(k.receive(handler, &ep), Ok(Received::Msg { .. })), "and the flood is still there, unread");
}

/// **Many tasks faulting at one handler all stay suspended and are all delivered, in the order they faulted** (no queue to overflow: each report lives in its own task's slot), and
/// a restart before the handler read the report takes it back.
/// Planted fault: reports are read newest first / a restart leaves the unread report behind -> this goes RED.
#[test]
fn many_faults_at_one_handler_are_delivered_in_order_and_a_restart_withdraws_an_unread_one() {
    use microkernel::{Fault, FaultKind};
    let mut k = kernel();
    let handler = k.spawn();
    let victims: Vec<u64> = (0..(INBOX_CAP + 8)).map(|_| k.spawn()).collect();
    let fault = |i: u64| Fault { kind: FaultKind::PageWrite, addr: 0x1000 * (i + 1), ip: 0x2000 + i };
    for (i, &v) in victims.iter().enumerate() {
        assert_eq!(k.set_fault_handler(&k.sealed_task_cap(v, Rights::WRITE), &k.sealed_endpoint_cap(handler, Rights::WRITE)), SysResult::Ok(0));
        assert_eq!(k.raise_fault(v, fault(i as u64)), FaultDisposition::Delivered { handler }, "fault {i}");
    }
    assert_eq!(k.inbox_snapshot(handler).unwrap().len(), 0, "none of them used the inbox");
    assert_eq!(k.restart_task(&k.sealed_task_cap(victims[1], Rights::WRITE)), SysResult::Ok(0));
    let ep = k.sealed_endpoint_cap(handler, Rights::READ);
    assert_eq!(recv(&mut k, handler), SysResult::Denied, "the word-only Recv leaves a fault report for `receive`");
    for (i, &v) in victims.iter().enumerate() {
        if i == 1 {
            continue;
        }
        match k.receive(handler, &ep) {
            Ok(Received::Fault { task, fault: got, reply }) => {
                assert_eq!((task, got), (v, fault(i as u64)), "report {i} in the order the faults happened");
                assert_eq!(k.reply(handler, &reply, 0, &[]), SysResult::Ok(0));
            }
            other => panic!("expected fault {i}, got {other:?}"),
        }
    }
    assert!(matches!(k.receive(handler, &ep), Ok(Received::Empty)), "the restarted task's report was withdrawn");
}

/// **A bounce read through `receive` frees the sender's slot too** (the word-only `Recv` and the rich `receive` are two readers of one queue and must account the same).
/// Planted fault: `receive` does not release the slot of a bounce it hands back -> this goes RED.
#[test]
fn a_bounce_read_through_receive_frees_the_senders_slot() {
    let mut k = kernel();
    let (s, r) = (k.spawn(), k.spawn());
    for i in 0..MAX_OUTSTANDING_SENDS {
        assert_eq!(send(&mut k, s, r, i as u64), SysResult::Ok(0));
    }
    assert_eq!(send(&mut k, s, r, 99), SysResult::WouldBlock, "the budget of outstanding messages is spent");
    exit(&mut k, r);
    let own = k.sealed_endpoint_cap(s, Rights::READ);
    for i in 0..MAX_OUTSTANDING_SENDS {
        match k.receive(s, &own) {
            Ok(Received::Bounced(m)) => assert_eq!(m, i as u64),
            other => panic!("bounce {i}: {other:?}"),
        }
    }
    let peer = k.spawn();
    assert_eq!(send(&mut k, s, peer, 5), SysResult::Ok(0), "every bounce read freed one slot of the sender");
}

/// **F29-LIMITS-1: THE INBOX AND THE OUTSTANDING-SEND BUDGET ARE ENFORCED MAXIMA WITH COUNTED REFUSALS.** A full inbox counts under `Limit::Inbox`, a spent send budget under
/// `Limit::OutstandingSends`; a refusal counts exactly once; filling to the cap is not a refusal; a success counts nothing.
/// Planted faults (features `plant_f29_inbox_uncounted`, `plant_f29_sends_uncounted`): the refusal is not counted -> this goes RED.
#[test]
fn inbox_and_send_budget_refusals_are_counted() {
    use microkernel::Limit;
    let mut k = kernel();
    let rx = k.spawn();
    let senders: Vec<u64> = (0..4).map(|_| k.spawn()).collect();
    for round in 0..(INBOX_CAP / 4) {
        for (i, &s) in senders.iter().enumerate() {
            assert_eq!(send(&mut k, s, rx, (round * 4 + i) as u64), SysResult::Ok(0));
        }
    }
    assert_eq!(k.limit_refusals(Limit::Inbox), 0, "filling to the cap is not a refusal");
    assert_eq!(send(&mut k, senders[0], rx, 999), SysResult::WouldBlock);
    assert_eq!(k.limit_refusals(Limit::Inbox), 1, "a full inbox is a counted refusal");
    assert_eq!(k.limit_refusals(Limit::OutstandingSends), 0);
    // a sender with a spent budget is refused under its own counter and NOT under the inbox's
    let (s, a, b) = (k.spawn(), k.spawn(), k.spawn());
    for i in 0..MAX_OUTSTANDING_SENDS {
        assert_eq!(send(&mut k, s, if i % 2 == 0 { a } else { b }, i as u64), SysResult::Ok(0));
    }
    assert_eq!(send(&mut k, s, a, 777), SysResult::WouldBlock);
    assert_eq!(k.limit_refusals(Limit::OutstandingSends), 1, "a spent send budget is a counted refusal");
    assert_eq!(k.limit_refusals(Limit::Inbox), 1, "and it is not mistaken for a full inbox");
}

/// **A caller that exits takes its own queued call back out of the callee's inbox, and only that one** (F29-HEAL 2b-iii part B, U1: `drop_reply_slot` removes it through the inline, counted
/// `Task::inbox_remove_reply` pass). The callee holds a word message, then the caller's call, then another word message; the caller exits; the callee's inbox keeps the two words in order
/// and the dead caller's call is gone, so the callee can never answer a reply slot that no longer exists.
/// Planted fault `plant_remove_reply_removes_nothing`: every delivery is kept, the dead caller's call too -> this goes RED.
#[test]
fn an_exiting_caller_takes_its_queued_call_out_of_the_callee_inbox_and_nothing_else() {
    let mut k = kernel();
    let (callee, caller, other) = (k.spawn(), k.spawn(), k.spawn());
    assert_eq!(send(&mut k, other, callee, 111), SysResult::Ok(0));
    let ep = k.sealed_endpoint_cap(callee, Rights::WRITE);
    assert_eq!(k.call(caller, &ep, 222, &[]), SysResult::Ok(0));
    assert_eq!(send(&mut k, other, callee, 333), SysResult::Ok(0));
    assert_eq!(k.inbox_snapshot(callee).unwrap().len(), 3, "two words and the call are queued");
    assert_eq!(k.open_calls(), 1);
    exit(&mut k, caller);
    assert_eq!(k.open_calls(), 0, "the dead caller's reply slot is gone");
    assert_eq!(k.inbox_snapshot(callee).unwrap().len(), 2, "its queued call left the callee's inbox");
    assert_eq!(recv(&mut k, callee), SysResult::Ok(111));
    assert_eq!(recv(&mut k, callee), SysResult::Ok(333), "the other deliveries kept their order");
    assert_eq!(recv(&mut k, callee), SysResult::WouldBlock, "nothing else is queued");
}

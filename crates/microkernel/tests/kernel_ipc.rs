// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-IPC (owner ruling SEL4-FEATURES-1, 2026-10-19): fail-first tests for the kernel features built from the seL4 comparison's
//! MISSING-FEATURE list. Each test names the sel4test row(s) whose PROPERTY it checks (ids and one-line titles are facts; no sel4test code
//! is used) and the planted fault that turns it RED (`90_support/parity/sel4test/plants_ipcx.py` runs every plant and restores the exact
//! bytes, checked by SHA-512).
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{Dispatch, Kernel, Window, KERNEL_ASPACE_ROOT, SCHEDULE_OBJECT};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001")
}

/// The ordinary word-only send / receive, through the authenticated dispatcher.
fn send(k: &mut Kernel, from: u64, to: u64, rights: Rights, msg: u64) -> SysResult {
    let cap = k.sealed_endpoint_cap(to, rights);
    k.syscall_sealed(from, synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::Send, cap, args: [msg, 0, 0, 0] })
}

fn recv(k: &mut Kernel, who: u64, rights: Rights) -> SysResult {
    let cap = k.sealed_endpoint_cap(who, rights);
    k.syscall_sealed(who, synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::Recv, cap, args: [0; 4] })
}

// ───────────────────────── feature #5: partition-schedule reset (PARTITION-RESET-1) ─────────────────────────

/// **DOMAINS9999 -- reset the domain schedule.** After a schedule is installed, a reset returns the kernel to unscheduled: a window that
/// named a partition nobody runs in used to idle every tick (and lend nothing); after the reset the same kernel dispatches the task, exactly
/// as `schedule_2tier` would. The reset reports how many windows it removed; a second reset finds nothing to reset and says so; a new schedule
/// can be installed afterwards and starts at its first window.
/// Planted fault: the reset reports success but leaves the schedule installed -> the post-reset dispatch is still Idle and this goes RED.
#[test]
fn domains9999_a_reset_returns_the_kernel_to_unscheduled_and_a_new_schedule_can_follow() {
    let mut k = kernel();
    let t = k.spawn();
    let cap = k.sealed_schedule_cap(Rights::WRITE);
    let windows = vec![Window { partition: 0xDEAD_0000, ticks: 2 }, Window { partition: 0xBEEF_0000, ticks: 1 }];
    assert_eq!(k.set_partition_schedule_sealed(&cap, windows), SysResult::Ok(2));
    for _ in 0..6 {
        assert_eq!(k.schedule_partitioned(), Dispatch::Idle, "control: while scheduled, windows nobody owns idle");
    }
    assert_eq!(k.ran(t), 0);

    assert_eq!(k.reset_partition_schedule_sealed(&cap), SysResult::Ok(2), "the reset reports the windows it removed");
    for _ in 0..4 {
        assert_eq!(k.schedule_partitioned(), Dispatch::BestEffort(t), "unscheduled again: the task runs (the 2-tier path)");
    }
    assert_eq!(k.ran(t), 4);
    assert_eq!(k.reset_partition_schedule_sealed(&cap), SysResult::Invalid, "nothing is installed: nothing to reset, and it says so");

    // a schedule installed after the reset starts at ITS first window, not wherever the old tick counter was
    assert_eq!(k.set_partition_schedule_sealed(&cap, vec![Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }]), SysResult::Ok(1));
    assert_eq!(k.schedule_partitioned(), Dispatch::BestEffort(t));
    assert_eq!(k.ran(t), 5);
}

/// **DOMAINS9999 (authority) -- the reset needs the SAME capability as installing a schedule, and nothing weaker.** A forged-looking
/// capability for another object, one with the wrong rights, and one revoked after minting are each refused for BOTH the install and the
/// reset, and a refused reset leaves the installed schedule running. The capability that installs is the one that resets.
/// Planted fault: the reset skips the authority check -> a task holding no schedule authority resets the schedule and this goes RED.
#[test]
fn domains9999_install_and_reset_need_the_same_capability_and_a_refusal_changes_nothing() {
    let mut k = kernel();
    let t = k.spawn();
    let other = k.spawn();
    let good = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_partition_schedule_sealed(&good, vec![Window { partition: 0xDEAD_0000, ticks: 1 }]), SysResult::Ok(1));

    let revoked = k.sealed_schedule_cap(Rights::WRITE);
    k.revoke_object_caps(SCHEDULE_OBJECT);
    // minted AFTER the revoke, so each is refused for the one reason it names and not because it was swept up in the revocation
    let read_only = k.sealed_schedule_cap(Rights::READ);
    let wrong_object = k.sealed_task_cap(other, Rights::WRITE); // a real, valid task capability: authority over ANOTHER object
    let wrong_kind = k.sealed_endpoint_cap(SCHEDULE_OBJECT, Rights::WRITE); // object 0 but an endpoint, not the scheduler
    for (name, cap) in [("read-only", read_only), ("another object", wrong_object), ("an endpoint", wrong_kind), ("revoked", revoked)] {
        assert_eq!(k.reset_partition_schedule_sealed(&cap), SysResult::Denied, "reset must refuse a {name} capability");
        assert_eq!(k.set_partition_schedule_sealed(&cap, vec![Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }]), SysResult::Denied, "install must refuse a {name} capability");
    }
    assert_eq!(k.schedule_partitioned(), Dispatch::Idle, "the refusals left the installed schedule in force");
    assert_eq!(k.ran(t), 0);

    // `good` was minted before the revoke and is revoked with the rest: a FRESH capability is the one that works, for install and reset alike
    assert_eq!(k.reset_partition_schedule_sealed(&good), SysResult::Denied, "revocation reaches copies minted earlier");
    let fresh = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.reset_partition_schedule_sealed(&fresh), SysResult::Ok(1));
    assert!(matches!(k.schedule_partitioned(), Dispatch::BestEffort(x) if x == t || x == other), "unscheduled: a task runs");
}

// ───────────────────── features #1 + #8: call/reply with a one-shot reply capability; capabilities carried in messages ─────────────────────

use synthyrion_abi::{SealedRequest, Syscall};
use synthyrion_capauth::SealedCap;
use microkernel::{CallResult, Received, MAX_XFER_CAPS};

fn ep(k: &Kernel, to: u64, rights: Rights) -> SealedCap {
    k.sealed_endpoint_cap(to, rights)
}

fn grant_ep(k: &Kernel, to: u64) -> SealedCap {
    k.sealed_endpoint_cap(to, Rights::WRITE.union(Rights::GRANT))
}

fn rx(k: &mut Kernel, who: u64) -> Result<Received, SysResult> {
    let cap = k.sealed_endpoint_cap(who, Rights::READ);
    k.receive(who, &cap)
}

/// Receive and require a CALL; returns (from, msg, reply capability, carried capabilities).
fn rx_call(k: &mut Kernel, who: u64) -> (u64, u64, SealedCap, Vec<SealedCap>) {
    match rx(k, who) {
        Ok(Received::Call { from, msg, reply, caps }) => (from, msg, reply, caps.to_vec()),
        other => panic!("expected a call at task {who}, got {other:?}"),
    }
}

fn exit_task(k: &mut Kernel, id: u64) {
    let cap = k.sealed_task_cap(id, Rights::EMPTY);
    assert_eq!(k.syscall_sealed(id, SealedRequest { call: Syscall::Exit, cap, args: [0; 4] }), SysResult::Ok(0));
}

/// **IPC0002 / IPC0003 (the property, single core) -- a call blocks its caller until the callee answers, and the answer wakes it.** While the
/// call is outstanding the caller is never dispatched however many ticks pass, and merely RECEIVING the call does not wake it; the reply does,
/// delivering the answer word, and the scheduler runs the caller again. No call is left open afterwards.
/// Planted fault: `call` leaves the caller runnable -> the caller is dispatched while it should be blocked and this goes RED.
#[test]
fn ipc0002_a_call_blocks_the_caller_until_the_reply_and_the_reply_wakes_it() {
    let mut k = kernel();
    let a = k.spawn();
    let b = k.spawn();
    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 7, &[]), SysResult::Ok(0));
    assert!(k.is_waiting_reply(a), "the caller is blocked in the call");
    let ran = k.ran(a);
    for _ in 0..6 {
        assert_eq!(k.schedule(), Some(b), "only the callee may run while the call is outstanding");
    }
    assert_eq!(k.ran(a), ran);
    assert_eq!(k.call_result(a), None, "no answer yet");

    let (from, msg, reply, caps) = rx_call(&mut k, b);
    assert_eq!((from, msg), (a, 7));
    assert!(caps.is_empty());
    assert!(k.is_waiting_reply(a), "receiving the call does not answer it");

    assert_eq!(k.reply(b, &reply, 8, &[]), SysResult::Ok(0));
    assert!(!k.is_waiting_reply(a));
    assert_eq!(k.call_result(a), Some(CallResult::Replied { msg: 8, caps: [].into() }));
    let mut seen = [false, false];
    for _ in 0..4 {
        match k.schedule() {
            Some(x) if x == a => seen[0] = true,
            Some(x) if x == b => seen[1] = true,
            other => panic!("unexpected dispatch {other:?}"),
        }
    }
    assert!(seen[0] && seen[1], "after the reply the caller runs again");
    assert_eq!(k.take_call_result(a), Some(CallResult::Replied { msg: 8, caps: [].into() }));
    assert_eq!(k.take_call_result(a), None, "an outcome is collected once");
    assert_eq!(k.open_calls(), 0, "no reply slot is left behind");
}

/// **IPC0003 -- the reply capability is SINGLE-USE.** The first reply consumes it; a copy of the capability (they are values) is dead
/// afterwards and cannot answer again, and it cannot answer a LATER call either (slots are never reused), so a stale copy can never reach a
/// caller that was not the one it was issued for.
/// Planted fault: `reply` leaves the slot in place -> the second use is answered Ok and this goes RED.
#[test]
fn ipc0003_a_reply_capability_is_single_use_and_a_stale_copy_never_answers_a_later_call() {
    let mut k = kernel();
    let a = k.spawn();
    let b = k.spawn();
    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 1, &[]), SysResult::Ok(0));
    let (_, _, reply, _) = rx_call(&mut k, b);
    let copy = reply;
    assert_eq!(k.reply(b, &reply, 10, &[]), SysResult::Ok(0));
    assert_eq!(k.reply(b, &copy, 11, &[]), SysResult::Invalid, "the copy is dead after the first use");
    assert_eq!(k.take_call_result(a), Some(CallResult::Replied { msg: 10, caps: [].into() }), "the second use delivered nothing");

    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 2, &[]), SysResult::Ok(0));
    assert_eq!(k.reply(b, &copy, 12, &[]), SysResult::Invalid, "a stale copy cannot answer a later call");
    assert!(k.is_waiting_reply(a), "the later call is still outstanding");
    let (_, _, reply2, _) = rx_call(&mut k, b);
    assert_eq!(k.reply(b, &reply2, 13, &[]), SysResult::Ok(0));
    assert_eq!(k.take_call_result(a), Some(CallResult::Replied { msg: 13, caps: [].into() }));
}

/// **A reply capability belongs to the task it was issued to.** A third task holding a copy cannot answer the call (and a forged capability
/// over the same slot number cannot either); the refusal consumes nothing, so the real callee can still answer.
/// Planted fault: `reply` stops comparing the replier with the slot's receiver -> the third task answers and this goes RED.
#[test]
fn a_reply_capability_answers_only_for_the_task_it_was_issued_to() {
    let mut k = kernel();
    let a = k.spawn();
    let b = k.spawn();
    let c = k.spawn();
    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 1, &[]), SysResult::Ok(0));
    let (_, _, reply, _) = rx_call(&mut k, b);
    assert_eq!(k.reply(c, &reply, 99, &[]), SysResult::Denied, "a copy in the wrong hands is refused");
    assert!(k.is_waiting_reply(a), "and the call is still outstanding");
    assert_eq!(k.open_calls(), 1, "the refusal consumed nothing");
    // an ordinary endpoint capability is not a reply capability, whatever its rights
    assert_eq!(k.reply(b, &ep(&k, b, Rights::WRITE), 5, &[]), SysResult::Denied);
    assert_eq!(k.reply(b, &reply, 3, &[]), SysResult::Ok(0));
    assert_eq!(k.take_call_result(a), Some(CallResult::Replied { msg: 3, caps: [].into() }));
}

/// **The reply capability is REVOKED when the caller dies, and a call the callee never got is taken back.** The caller exits while its call is
/// being served: the callee's later reply is `Invalid` and delivers nothing; a caller that exits with its call still queued unread leaves nothing
/// in the callee's inbox. No slot is left open in either case.
/// Planted fault: a dying task's reply slots are not removed -> the reply is answered Ok (a dangling slot) and this goes RED.
#[test]
fn a_callers_death_revokes_its_reply_capability_and_takes_back_a_queued_call() {
    let mut k = kernel();
    let (a1, a2, b) = (k.spawn(), k.spawn(), k.spawn());
    // served call: the caller dies before the answer
    assert_eq!(k.call(a1, &ep(&k, b, Rights::WRITE), 1, &[]), SysResult::Ok(0));
    let (_, _, reply, _) = rx_call(&mut k, b);
    exit_task(&mut k, a1);
    assert_eq!(k.reply(b, &reply, 2, &[]), SysResult::Invalid, "nobody is left to answer");
    assert_eq!(k.open_calls(), 0);
    // queued call: the caller dies before the callee reads it
    assert_eq!(k.call(a2, &ep(&k, b, Rights::WRITE), 3, &[]), SysResult::Ok(0));
    assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(1));
    exit_task(&mut k, a2);
    assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(0), "a dead caller's queued call is taken back");
    assert_eq!(rx(&mut k, b), Ok(Received::Empty));
    assert_eq!(k.open_calls(), 0);
}

/// **A callee that exits with a call unanswered does NOT leave its caller blocked forever.** Whether the call was still queued or already
/// received, the caller is woken with `Aborted` and runs again (the BOUNCE ruling, "never drop", applied to a call).
/// Planted fault: the callee's exit does not settle the calls it owed -> the caller stays blocked and this goes RED.
#[test]
fn a_callees_death_wakes_its_blocked_caller_with_aborted() {
    let mut k = kernel();
    let (a1, a2, b1, b2) = (k.spawn(), k.spawn(), k.spawn(), k.spawn());
    assert_eq!(k.call(a1, &ep(&k, b1, Rights::WRITE), 1, &[]), SysResult::Ok(0)); // b1 exits without reading it
    assert_eq!(k.call(a2, &ep(&k, b2, Rights::WRITE), 2, &[]), SysResult::Ok(0)); // b2 reads it, then exits
    let _ = rx_call(&mut k, b2);
    exit_task(&mut k, b1);
    exit_task(&mut k, b2);
    for a in [a1, a2] {
        assert!(!k.is_waiting_reply(a), "task {a} must not stay blocked");
        assert_eq!(k.take_call_result(a), Some(CallResult::Aborted));
    }
    assert_eq!(k.open_calls(), 0);
    let mut seen = vec![];
    for _ in 0..4 {
        seen.push(k.schedule().expect("a runnable task"));
    }
    assert!(seen.contains(&a1) && seen.contains(&a2), "both callers run again");
}

/// **IPCRIGHTS0004 -- a call carries capabilities only over an endpoint capability that holds GRANT, and only genuine ones.** Without GRANT the call
/// is refused (nothing queued, the caller not blocked); with a forged capability, or more than the maximum, it is refused even WITH grant; with
/// GRANT and a genuine capability the callee receives exactly that capability and can use it.
/// Planted fault: the GRANT requirement is dropped -> the no-grant call is accepted and this goes RED.
#[test]
fn ipcrights0004_a_call_carries_capabilities_only_over_a_grant_endpoint_and_only_genuine_ones() {
    let mut k = kernel();
    let (a, b, c) = (k.spawn(), k.spawn(), k.spawn());
    let to_c = ep(&k, c, Rights::WRITE);
    let nothing_changed = |k: &Kernel| {
        assert!(!k.is_waiting_reply(a), "a refused call must not block the caller");
        assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(0), "a refused call queues nothing");
        assert_eq!(k.open_calls(), 0, "a refused call opens no reply slot");
    };

    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 1, &[to_c]), SysResult::Denied, "no GRANT: no capability may travel");
    nothing_changed(&k);

    let stranger = Kernel::with_secret(*b"another.kernel.secret.not.ours!!another.kernel.secret.not.ours!!");
    let forged_cap = stranger.sealed_endpoint_cap(c, Rights::WRITE);
    assert_eq!(k.call(a, &grant_ep(&k, b), 1, &[forged_cap]), SysResult::Denied, "a capability this kernel did not mint cannot travel");
    nothing_changed(&k);

    let too_many = vec![to_c; MAX_XFER_CAPS + 1];
    assert_eq!(k.call(a, &grant_ep(&k, b), 1, &too_many), SysResult::Invalid, "more than the maximum is a malformed message");
    nothing_changed(&k);

    assert_eq!(k.call(a, &grant_ep(&k, b), 1, &[to_c]), SysResult::Ok(0));
    let (_, _, _, caps) = rx_call(&mut k, b);
    assert_eq!(caps, vec![to_c], "the callee receives exactly the capability that was sent");
    // and it is live authority: the callee can now send to c with it
    let sent = k.syscall_sealed(b, SealedRequest { call: Syscall::Send, cap: caps[0], args: [42, 0, 0, 0] });
    assert_eq!(sent, SysResult::Ok(0));
    assert_eq!(recv(&mut k, c, Rights::READ), SysResult::Ok(42));
}

/// **IPCRIGHTS0003 -- a one-way send carries capabilities only over a GRANT endpoint.** Same rules as a call; with no capabilities a
/// `send_caps` is a plain word message the ordinary `Recv` reads.
/// Planted fault: `send_caps` skips the GRANT test -> the no-grant send queues the capability and this goes RED.
#[test]
fn ipcrights0003_a_send_carries_capabilities_only_over_a_grant_endpoint() {
    let mut k = kernel();
    let (a, b, c) = (k.spawn(), k.spawn(), k.spawn());
    let to_c = ep(&k, c, Rights::WRITE);
    assert_eq!(k.send_caps(a, &ep(&k, b, Rights::WRITE), 5, &[to_c]), SysResult::Denied);
    assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(0), "nothing was queued");
    assert_eq!(k.send_caps(a, &ep(&k, b, Rights::READ), 5, &[]), SysResult::Denied, "and a send still needs WRITE");
    assert_eq!(k.send_caps(a, &ep(&k, 9_999, Rights::WRITE), 5, &[]), SysResult::Invalid, "to a task that exists");

    assert_eq!(k.send_caps(a, &ep(&k, b, Rights::WRITE), 6, &[]), SysResult::Ok(0), "no capabilities: a plain send");
    assert_eq!(recv(&mut k, b, Rights::READ), SysResult::Ok(6));

    assert_eq!(k.send_caps(a, &grant_ep(&k, b), 7, &[to_c]), SysResult::Ok(0));
    assert_eq!(rx(&mut k, b), Ok(Received::Msg { from: a, msg: 7, caps: [to_c].into() }));
}

/// **F29 -- a send and a call carry the MAXIMUM number of capabilities, every one of them, in order.** The queued message holds its capabilities in a fixed list of
/// `MAX_XFER_CAPS` (no allocation per message); the receiver must get all three, unchanged.
/// Planted fault: the list copy stops one entry early (`while i + 1 < MAX_XFER_CAPS`) -> only two arrive and this goes RED.
#[test]
fn f29_a_send_and_a_call_carry_the_maximum_number_of_capabilities_all_of_them_in_order() {
    let mut k = kernel();
    let (a, b, c, d, e) = (k.spawn(), k.spawn(), k.spawn(), k.spawn(), k.spawn());
    let caps = [ep(&k, c, Rights::WRITE), ep(&k, d, Rights::WRITE), ep(&k, e, Rights::WRITE)];
    assert_eq!(caps.len(), MAX_XFER_CAPS);
    assert_eq!(k.send_caps(a, &grant_ep(&k, b), 11, &caps), SysResult::Ok(0));
    assert_eq!(rx(&mut k, b), Ok(Received::Msg { from: a, msg: 11, caps: caps.into() }));
    assert_eq!(k.call(a, &grant_ep(&k, b), 12, &caps), SysResult::Ok(0));
    let (_, _, _, got) = rx_call(&mut k, b);
    assert_eq!(got, caps.to_vec(), "the callee receives all three, in order");
}

/// **IPCRIGHTS0005 -- a reply carries capabilities only if the call could.** A call made over a GRANT endpoint hands the callee a reply
/// capability that holds GRANT, and its reply may carry a capability to the caller. A call over a plain WRITE endpoint hands over a reply
/// capability without GRANT: a reply that tries to carry a capability is refused, the call stays outstanding, and a capability-free reply
/// still works.
/// Planted fault: `reply` ignores GRANT -> the non-grant reply delivers the capability and this goes RED.
#[test]
fn ipcrights0005_a_reply_carries_capabilities_only_if_the_call_could() {
    let mut k = kernel();
    let (a, b, c) = (k.spawn(), k.spawn(), k.spawn());
    let to_c = ep(&k, c, Rights::WRITE);

    assert_eq!(k.call(a, &grant_ep(&k, b), 1, &[]), SysResult::Ok(0));
    let (_, _, reply, _) = rx_call(&mut k, b);
    assert!(reply.allows(Rights::GRANT), "the reply capability inherits GRANT from the call's endpoint capability");
    assert_eq!(k.reply(b, &reply, 2, &[to_c]), SysResult::Ok(0));
    assert_eq!(k.take_call_result(a), Some(CallResult::Replied { msg: 2, caps: [to_c].into() }));

    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 3, &[]), SysResult::Ok(0));
    let (_, _, plain, _) = rx_call(&mut k, b);
    assert!(!plain.allows(Rights::GRANT));
    assert_eq!(k.reply(b, &plain, 4, &[to_c]), SysResult::Denied, "the call could not carry capabilities, so neither can its reply");
    assert!(k.is_waiting_reply(a), "the refused reply left the call outstanding");
    assert_eq!(k.reply(b, &plain, 4, &[]), SysResult::Ok(0));
    assert_eq!(k.take_call_result(a), Some(CallResult::Replied { msg: 4, caps: [].into() }));
}

/// **A capability revoked while it sits in a queue is not delivered.** The message itself arrives; the capability it carried no longer
/// verifies, so the receiver is not handed authority the kernel has withdrawn.
/// Planted fault: the receive stops re-checking carried capabilities -> the revoked capability is delivered and this goes RED.
#[test]
fn a_capability_revoked_in_transit_is_not_delivered() {
    let mut k = kernel();
    let (a, b, c) = (k.spawn(), k.spawn(), k.spawn());
    let to_c = ep(&k, c, Rights::WRITE);
    assert_eq!(k.send_caps(a, &grant_ep(&k, b), 9, &[to_c]), SysResult::Ok(0));
    k.revoke_object_caps(c);
    assert_eq!(rx(&mut k, b), Ok(Received::Msg { from: a, msg: 9, caps: [].into() }), "the word arrives, the withdrawn authority does not");
}

/// **A word-only `Recv` never consumes a message it cannot carry.** A queued message that carries capabilities, and a queued call, are
/// answered `Denied` by the ordinary `Recv` and stay exactly where they are for `receive`.
/// Planted fault: `Recv` pops a rich message anyway -> the message is lost to the word-only path and this goes RED.
#[test]
fn a_word_only_recv_never_consumes_a_message_it_cannot_carry() {
    let mut k = kernel();
    let (a, b, c) = (k.spawn(), k.spawn(), k.spawn());
    let to_c = ep(&k, c, Rights::WRITE);
    assert_eq!(k.send_caps(a, &grant_ep(&k, b), 5, &[to_c]), SysResult::Ok(0));
    assert_eq!(recv(&mut k, b, Rights::READ), SysResult::Denied);
    assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(1), "the message is still queued");
    assert_eq!(rx(&mut k, b), Ok(Received::Msg { from: a, msg: 5, caps: [to_c].into() }));

    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 6, &[]), SysResult::Ok(0));
    assert_eq!(recv(&mut k, b, Rights::READ), SysResult::Denied, "a call cannot be taken without its reply capability");
    assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(1));
    let _ = rx_call(&mut k, b);
}

/// **A task blocked in a call is not woken by anything but the answer.** A message sent to it meanwhile is queued, not delivered into a running
/// task; an explicit `set_runnable` does not wake it; after the reply it runs and finds the message waiting.
/// Planted fault: queueing a message wakes the blocked caller -> the scheduler dispatches it mid-call and this goes RED.
#[test]
fn a_task_blocked_in_a_call_is_not_woken_by_other_messages_or_a_plain_wakeup() {
    let mut k = kernel();
    let (a, b, c) = (k.spawn(), k.spawn(), k.spawn());
    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 1, &[]), SysResult::Ok(0));
    assert_eq!(send(&mut k, c, a, Rights::WRITE, 77), SysResult::Ok(0));
    k.set_runnable(a);
    for _ in 0..8 {
        assert_ne!(k.schedule(), Some(a), "a task blocked in a call must not be dispatched");
    }
    assert!(k.is_waiting_reply(a));
    assert_eq!(k.inbox_snapshot(a).map(|v| v.len()), Some(1), "the message waits in its queue");
    let (_, _, reply, _) = rx_call(&mut k, b);
    assert_eq!(k.reply(b, &reply, 2, &[]), SysResult::Ok(0));
    assert!(k.take_call_result(a).is_some());
    assert_eq!(recv(&mut k, a, Rights::READ), SysResult::Ok(77), "the queued message is there when the caller runs again");
}

/// **A refused call changes nothing.** A capability without WRITE, a revoked one, a call to oneself, to a task that does not exist, from a task
/// that does not exist, and a second call while one is outstanding are each refused; no message is queued, no slot is opened, nobody is blocked.
/// Planted fault: `call` stops requiring WRITE on the endpoint capability -> the read-only call is accepted and this goes RED.
#[test]
fn a_refused_call_changes_nothing() {
    let mut k = kernel();
    let (a, b) = (k.spawn(), k.spawn());
    let revoked = ep(&k, b, Rights::WRITE);
    k.revoke_object_caps(b);
    let read_only = ep(&k, b, Rights::READ);
    let ok = ep(&k, b, Rights::WRITE);
    let cases: [(&str, u64, SealedCap, SysResult); 6] = [
        ("read-only capability", a, read_only, SysResult::Denied),
        ("revoked capability", a, revoked, SysResult::Denied),
        ("call to oneself", b, ep(&k, b, Rights::WRITE), SysResult::Invalid),
        ("callee that does not exist", a, ep(&k, 9_999, Rights::WRITE), SysResult::Invalid),
        ("caller that does not exist", 9_998, ok, SysResult::Invalid),
        ("endpoint over another object kind", a, k.sealed_task_cap(b, Rights::WRITE), SysResult::Denied),
    ];
    for (name, who, cap, want) in cases {
        assert_eq!(k.call(who, &cap, 1, &[]), want, "{name}");
        assert!(!k.is_waiting_reply(a) && !k.is_waiting_reply(b), "{name}: nobody may be blocked");
        assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(0), "{name}: nothing queued");
        assert_eq!(k.open_calls(), 0, "{name}: no slot opened");
    }
    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 1, &[]), SysResult::Ok(0));
    assert_eq!(k.call(a, &ep(&k, b, Rights::WRITE), 2, &[]), SysResult::Invalid, "a second call while one is outstanding");
    assert_eq!(k.open_calls(), 1);
    assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(1));
}

// ───────────── inter-address-space: tasks in two boxes (IPC1002 / IPC1003 in SYNTHYRION's terms) ─────────────

use synthyrion_appreg::Admitted;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::Sandboxer;

fn confined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1)
}

fn live_box(sb: &mut Sandboxer) -> synthyrion_sandbox::SessionBox {
    sb.open_session(&[Permission::Storage, Permission::Cookies], &[Permission::Storage], ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 })
}

/// **IPC1002 / IPC1003 (the property, in SYNTHYRION's terms) -- calls and replies work across address spaces, and a server that replies then receives
/// again serves each client its own answer.** A server in one box serves two clients in another (their address-space roots differ): each client
/// blocks, the server answers them in turn (reply, then receive the next call), and each client gets ITS answer, never the other's.
/// Planted fault: `reply` wakes the wrong task (the last caller rather than the slot's caller) -> the answers cross and this goes RED.
#[test]
fn ipc1002_calls_across_two_address_spaces_and_a_server_that_replies_then_receives_again() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let (b_srv, b_cli) = (live_box(&mut sb), live_box(&mut sb));
    let (srv, c1, c2) = (confined(&mut k), confined(&mut k), confined(&mut k));
    assert!(k.place(srv, &b_srv.placement().expect("live")));
    assert!(k.place(c1, &b_cli.placement().expect("live")));
    assert!(k.place(c2, &b_cli.placement().expect("live")));
    assert_ne!(k.partition_of(srv), k.partition_of(c1), "the server and its clients are in different address spaces");

    assert_eq!(k.call(c1, &ep(&k, srv, Rights::WRITE), 100, &[]), SysResult::Ok(0));
    assert_eq!(k.call(c2, &ep(&k, srv, Rights::WRITE), 200, &[]), SysResult::Ok(0));
    assert!(k.is_waiting_reply(c1) && k.is_waiting_reply(c2));

    let (from1, msg1, r1, _) = rx_call(&mut k, srv);
    assert_eq!((from1, msg1), (c1, 100), "calls are served in arrival order");
    assert_eq!(k.reply(srv, &r1, msg1 + 1, &[]), SysResult::Ok(0));
    assert!(!k.is_waiting_reply(c1) && k.is_waiting_reply(c2), "answering one client does not release the other");
    let (from2, msg2, r2, _) = rx_call(&mut k, srv);
    assert_eq!((from2, msg2), (c2, 200));
    assert_eq!(k.reply(srv, &r2, msg2 + 1, &[]), SysResult::Ok(0));

    assert_eq!(k.take_call_result(c1), Some(CallResult::Replied { msg: 101, caps: [].into() }));
    assert_eq!(k.take_call_result(c2), Some(CallResult::Replied { msg: 201, caps: [].into() }));
    assert_eq!(k.open_calls(), 0);
}

// ───────────────────── feature #2: notification objects, bound to a task; IRQs reach a driver as badge bits ─────────────────────

/// Run the plain round-robin scheduler `n` ticks and list who was dispatched.
fn ticks(k: &mut Kernel, n: usize) -> Vec<u64> {
    (0..n).filter_map(|_| k.schedule()).collect()
}

/// **BIND0001 -- a task bound to a notification receives BOTH ordinary messages and notifications through its one receive.** A message to its
/// endpoint arrives as a message; a signal arrives as the badge word; an unbound task is told nothing of the signal. A bound task that
/// blocked waiting for work is woken by either.
/// Planted fault: `receive` never looks at the bound notification -> the signal is not delivered and this goes RED.
#[test]
fn bind0001_a_bound_task_receives_messages_and_notifications_through_one_receive() {
    let mut k = kernel();
    let (t, other, src) = (k.spawn(), k.spawn(), k.spawn());
    let n = k.create_notification();
    let sig = k.sealed_signal_cap(n, 0b100).expect("a notification that exists");
    assert_eq!(k.bind_notification(&k.sealed_task_cap(t, Rights::WRITE), &k.sealed_wait_cap(n)), SysResult::Ok(0));
    assert_eq!(k.bound_notification(t), Some(n));

    assert_eq!(send(&mut k, src, t, Rights::WRITE, 11), SysResult::Ok(0));
    assert_eq!(rx(&mut k, t), Ok(Received::Msg { from: src, msg: 11, caps: [].into() }), "a normal message still arrives as a message");
    assert_eq!(rx(&mut k, t), Ok(Received::Empty));

    assert_eq!(k.signal(src, &sig), SysResult::Ok(0));
    assert_eq!(rx(&mut k, other), Ok(Received::Empty), "an unbound task is told nothing of the signal");
    assert_eq!(rx(&mut k, t), Ok(Received::Signal(0b100)), "the bound task receives the badge word");
    assert_eq!(rx(&mut k, t), Ok(Received::Empty), "and receiving it cleared it");

    k.set_blocked(t);
    assert!(!ticks(&mut k, 6).contains(&t), "control: blocked, it is not dispatched");
    assert_eq!(k.signal(src, &sig), SysResult::Ok(0));
    assert!(ticks(&mut k, 6).contains(&t), "a signal wakes the bound task");
    assert_eq!(rx(&mut k, t), Ok(Received::Signal(0b100)));
    k.set_blocked(t);
    assert_eq!(send(&mut k, src, t, Rights::WRITE, 12), SysResult::Ok(0));
    assert!(ticks(&mut k, 6).contains(&t), "and so does a message");
}

/// **BIND0002 -- a task waiting on its notification is blocked until a signal, and then collects it.** `wait` with nothing pending blocks the task
/// (it is not dispatched); a signal wakes it; the next `wait` returns the badge word and clears it, so a further `wait` blocks again.
/// Planted fault: a signal does not wake the task waiting on the notification -> it stays blocked and this goes RED.
#[test]
fn bind0002_a_task_waiting_on_its_notification_blocks_until_signalled_then_collects_the_word() {
    let mut k = kernel();
    let (t, src) = (k.spawn(), k.spawn());
    let n = k.create_notification();
    let (wc, sig) = (k.sealed_wait_cap(n), k.sealed_signal_cap(n, 1).unwrap());
    assert_eq!(k.bind_notification(&k.sealed_task_cap(t, Rights::WRITE), &wc), SysResult::Ok(0));
    assert_eq!(k.wait(t, &wc), SysResult::WouldBlock);
    assert!(k.is_waiting_notification(t));
    assert!(!ticks(&mut k, 6).contains(&t), "a waiting task is not dispatched");
    assert_eq!(k.signal(src, &sig), SysResult::Ok(0));
    assert!(!k.is_waiting_notification(t));
    assert!(ticks(&mut k, 6).contains(&t), "the signal woke it");
    assert_eq!(k.wait(t, &wc), SysResult::Ok(1), "it collects the badge");
    assert_eq!(k.notification_word(n), Some(0));
    assert_eq!(k.wait(t, &wc), SysResult::WouldBlock, "the word was cleared: it blocks again");
}

/// **A notification word is OR-merged: signals are bits, not counts, and the signaller cannot choose its badge.** Three signals (two different
/// badges, one repeated) collect as one word; the same bit signalled many times is one bit. A zero badge or an unknown notification gets no
/// capability; a capability that is forged, revoked, a wait capability used to signal, or a signal capability used to wait is refused and
/// changes nothing.
/// Planted fault: a signal REPLACES the word instead of OR-ing into it -> the merged word is wrong and this goes RED.
#[test]
fn a_notification_word_is_or_merged_and_a_signaller_cannot_choose_its_badge() {
    let mut k = kernel();
    let (t, src) = (k.spawn(), k.spawn());
    let n = k.create_notification();
    let wc = k.sealed_wait_cap(n);
    let (s1, s2) = (k.sealed_signal_cap(n, 0b001).unwrap(), k.sealed_signal_cap(n, 0b010).unwrap());
    for s in [&s1, &s2, &s1] {
        assert_eq!(k.signal(src, s), SysResult::Ok(0));
    }
    assert_eq!(k.wait(t, &wc), SysResult::Ok(0b011), "one wait collects every badge signalled");
    for _ in 0..3 {
        assert_eq!(k.signal(src, &s1), SysResult::Ok(0));
    }
    assert_eq!(k.wait(t, &wc), SysResult::Ok(0b001), "the same bit three times is one bit, not a count of three");

    assert_eq!(k.sealed_signal_cap(n, 0), None, "a signal that changes nothing gets no capability");
    assert_eq!(k.sealed_signal_cap(9_999, 1), None, "nor one for a notification that does not exist");

    let stranger_secret = *b"another.kernel.secret.not.ours!!another.kernel.secret.not.ours!!";
    let mut stranger = Kernel::with_secret(stranger_secret);
    let sn = stranger.create_notification();
    assert_eq!(sn, n, "fixture: the stranger's first notification has the same id as ours");
    let forged = stranger.sealed_signal_cap(sn, 0b1000).unwrap();
    assert_eq!(k.signal(src, &forged), SysResult::Denied, "a signal capability this kernel did not mint is refused");
    assert_eq!(k.signal(src, &wc), SysResult::Denied, "a wait capability cannot signal");
    assert_eq!(k.wait(t, &s1), SysResult::Denied, "a signal capability cannot wait");
    let revoked = k.sealed_signal_cap(n, 0b100).unwrap();
    k.revoke_object_caps(revoked.object());
    assert_eq!(k.signal(src, &revoked), SysResult::Denied, "a revoked signal capability is refused");
    assert_eq!(k.signal(9_999, &s1), SysResult::Invalid, "an unknown signaller is refused");
    assert_eq!(k.notification_word(n), Some(0), "none of the refusals changed the word");
}

/// **BIND0003 / BIND0004 (ordering, in SYNTHYRION's terms) -- a pending signal is delivered AHEAD of queued messages, which keep their order and are never lost.**
/// A message, then a signal, then another message arrive in that order; the bound task receives the signal first, then the two messages in
/// their sending order. A signal arriving between two receives is delivered before the message still queued.
/// Planted fault: the queued messages are served before the pending signal -> the first receive is a message and this goes RED.
#[test]
fn bind0003_a_pending_signal_is_delivered_ahead_of_queued_messages_which_keep_their_order() {
    let mut k = kernel();
    let (t, src) = (k.spawn(), k.spawn());
    let n = k.create_notification();
    let sig = k.sealed_signal_cap(n, 0b10).unwrap();
    assert_eq!(k.bind_notification(&k.sealed_task_cap(t, Rights::WRITE), &k.sealed_wait_cap(n)), SysResult::Ok(0));
    assert_eq!(send(&mut k, src, t, Rights::WRITE, 1), SysResult::Ok(0));
    assert_eq!(k.signal(src, &sig), SysResult::Ok(0));
    assert_eq!(send(&mut k, src, t, Rights::WRITE, 2), SysResult::Ok(0));
    assert_eq!(rx(&mut k, t), Ok(Received::Signal(0b10)), "the signal comes first");
    assert_eq!(rx(&mut k, t), Ok(Received::Msg { from: src, msg: 1, caps: [].into() }));
    assert_eq!(k.signal(src, &sig), SysResult::Ok(0));
    assert_eq!(rx(&mut k, t), Ok(Received::Signal(0b10)), "a later signal still goes ahead of the message left in the queue");
    assert_eq!(rx(&mut k, t), Ok(Received::Msg { from: src, msg: 2, caps: [].into() }));
    assert_eq!(rx(&mut k, t), Ok(Received::Empty), "nothing was lost and nothing duplicated");
}

/// **A task waiting on a notification is woken ONLY by a signal.** A message sent to its endpoint meanwhile is queued and does not wake it, and a
/// plain `set_runnable` does not either; the signal does, and the message is still waiting afterwards.
/// Planted fault: queueing a message wakes a task that is blocked on a notification -> it is dispatched early and this goes RED.
#[test]
fn a_task_waiting_on_a_notification_is_woken_only_by_a_signal() {
    let mut k = kernel();
    let (t, src) = (k.spawn(), k.spawn());
    let n = k.create_notification();
    let (wc, sig) = (k.sealed_wait_cap(n), k.sealed_signal_cap(n, 1).unwrap());
    assert_eq!(k.wait(t, &wc), SysResult::WouldBlock);
    assert_eq!(send(&mut k, src, t, Rights::WRITE, 5), SysResult::Ok(0));
    k.set_runnable(t);
    assert!(!ticks(&mut k, 8).contains(&t), "neither a message nor a plain wakeup ends a notification wait");
    assert_eq!(k.inbox_snapshot(t).map(|v| v.len()), Some(1));
    assert_eq!(k.signal(src, &sig), SysResult::Ok(0));
    assert!(ticks(&mut k, 6).contains(&t));
    assert_eq!(k.wait(t, &wc), SysResult::Ok(1));
    assert_eq!(recv(&mut k, t, Rights::READ), SysResult::Ok(5), "the message waited for it");
}

/// **BIND005 -- a notification binding can be passed from one task to another.** One notification per task and one task per notification (a
/// second bind either way is refused); after an unbind the binding is bound to a second task, and signals reach only the second.
/// Binding and unbinding need a Task capability with WRITE and a genuine wait capability.
/// Planted fault: `bind_notification` forgets that the notification is already bound -> two tasks share it and this goes RED.
#[test]
fn bind005_a_notification_binding_is_one_to_one_and_can_be_passed_to_another_task() {
    let mut k = kernel();
    let (t1, t2, src) = (k.spawn(), k.spawn(), k.spawn());
    let (n, m) = (k.create_notification(), k.create_notification());
    let (wn, wm) = (k.sealed_wait_cap(n), k.sealed_wait_cap(m));
    let sig = k.sealed_signal_cap(n, 1).unwrap();
    let tc = |k: &Kernel, t| k.sealed_task_cap(t, Rights::WRITE);

    assert_eq!(k.bind_notification(&k.sealed_task_cap(t1, Rights::READ), &wn), SysResult::Denied, "binding needs WRITE on the task");
    assert_eq!(k.bind_notification(&tc(&k, t1), &sig), SysResult::Denied, "and a wait capability, not a signal capability");
    assert_eq!(k.bind_notification(&tc(&k, t1), &wn), SysResult::Ok(0));
    assert_eq!(k.bind_notification(&tc(&k, t1), &wm), SysResult::Invalid, "a task has one bound notification");
    assert_eq!(k.bind_notification(&tc(&k, t2), &wn), SysResult::Invalid, "a notification has one bound task");
    assert_eq!(k.unbind_notification(&tc(&k, t2)), SysResult::Invalid, "t2 has nothing to unbind");
    assert_eq!(k.unbind_notification(&k.sealed_task_cap(t1, Rights::READ)), SysResult::Denied);

    assert_eq!(k.unbind_notification(&tc(&k, t1)), SysResult::Ok(0));
    assert_eq!(k.bound_notification(t1), None);
    assert_eq!(k.bind_notification(&tc(&k, t2), &wn), SysResult::Ok(0), "the binding was passed to t2");
    assert_eq!(k.signal(src, &sig), SysResult::Ok(0));
    assert_eq!(rx(&mut k, t1), Ok(Received::Empty), "t1 no longer hears it");
    assert_eq!(rx(&mut k, t2), Ok(Received::Signal(1)));
}

/// **A task that exits leaves every notification clean.** A waiter that exits is taken out of the wait queue (the next signal wakes the live waiter
/// behind it, not the dead one ahead of it); a bound task that exits frees the notification to be bound again.
/// Planted fault: an exiting task is left in the wait queue -> the signal is spent on the dead task, the live waiter stays blocked, RED.
#[test]
fn an_exiting_task_leaves_the_wait_queue_and_unbinds() {
    let mut k = kernel();
    let (w, v, bound, src) = (k.spawn(), k.spawn(), k.spawn(), k.spawn());
    let n = k.create_notification();
    let (wc, sig) = (k.sealed_wait_cap(n), k.sealed_signal_cap(n, 1).unwrap());
    assert_eq!(k.wait(w, &wc), SysResult::WouldBlock);
    assert_eq!(k.wait(v, &wc), SysResult::WouldBlock);
    exit_task(&mut k, w);
    assert_eq!(k.signal(src, &sig), SysResult::Ok(0));
    assert!(!k.is_waiting_notification(v), "the live waiter behind the dead one was woken");
    assert!(ticks(&mut k, 6).contains(&v));

    let m = k.create_notification();
    assert_eq!(k.bind_notification(&k.sealed_task_cap(bound, Rights::WRITE), &k.sealed_wait_cap(m)), SysResult::Ok(0));
    exit_task(&mut k, bound);
    assert_eq!(k.bind_notification(&k.sealed_task_cap(src, Rights::WRITE), &k.sealed_wait_cap(m)), SysResult::Ok(0), "the dead task's binding is gone");
}

/// **A hardware IRQ reaches a ring-3 driver as a badge bit.** An interrupt line is bound to a signal capability (needing the line's Device
/// capability); when the line fires the bound driver, blocked idle, is woken and receives the badge. Two lines that fire before it runs arrive as
/// ONE word with both bits. An unbound line does nothing; a line bound twice, bound without WRITE on the line, or bound to a forged signal
/// capability is refused; a revoked signal capability stops delivering and its binding is dropped; unbinding frees the line.
/// Planted fault: `irq_fired` reports the interrupt but raises no signal -> the driver never hears it and this goes RED.
#[test]
fn an_irq_line_bound_to_a_signal_wakes_the_driver_with_its_badge_bit() {
    let mut k = kernel();
    let driver = k.spawn();
    let _filler = k.spawn();
    let n = k.create_notification();
    let (s11, s12) = (k.sealed_signal_cap(n, 1 << 0).unwrap(), k.sealed_signal_cap(n, 1 << 1).unwrap());
    assert_eq!(k.bind_notification(&k.sealed_task_cap(driver, Rights::WRITE), &k.sealed_wait_cap(n)), SysResult::Ok(0));

    assert_eq!(k.bind_irq(&k.sealed_irq_cap(11, Rights::READ), &s11), SysResult::Denied, "binding a line needs WRITE on it");
    let mut stranger = Kernel::with_secret(*b"another.kernel.secret.not.ours!!another.kernel.secret.not.ours!!");
    let sn = stranger.create_notification();
    let forged = stranger.sealed_signal_cap(sn, 1).unwrap();
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(11, Rights::WRITE), &forged), SysResult::Denied, "a forged signal capability is refused");
    assert!(!k.irq_bound(11));
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(11, Rights::WRITE), &s11), SysResult::Ok(0));
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(11, Rights::WRITE), &s12), SysResult::Invalid, "a line has one binding");
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(12, Rights::WRITE), &s12), SysResult::Ok(0));

    assert!(!k.irq_fired(99), "an unbound line signals nothing");
    k.set_blocked(driver);
    assert!(!ticks(&mut k, 6).contains(&driver), "control: the idle driver is not running");
    assert!(k.irq_fired(11));
    assert!(ticks(&mut k, 6).contains(&driver), "the interrupt woke the driver");
    assert_eq!(rx(&mut k, driver), Ok(Received::Signal(0b01)), "and told it which line");
    assert!(k.irq_fired(11) && k.irq_fired(12));
    assert_eq!(rx(&mut k, driver), Ok(Received::Signal(0b11)), "two lines before it ran: one word, both bits");

    k.revoke_object_caps(s11.object());
    assert!(!k.irq_fired(11), "a revoked signal capability stops delivering");
    assert!(!k.irq_bound(11), "and its binding is dropped");
    assert_eq!(rx(&mut k, driver), Ok(Received::Empty));
    assert_eq!(k.unbind_irq(&k.sealed_irq_cap(12, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.unbind_irq(&k.sealed_irq_cap(12, Rights::WRITE)), SysResult::Invalid);
    assert!(!k.irq_fired(12), "an unbound line signals nothing");
}

// ───────────────────── feature #3: fault delivery to a handler in another address space ─────────────────────

use microkernel::{Fault, FaultDisposition, FaultKind};

fn fault(kind: FaultKind) -> Fault {
    Fault { kind, addr: 0xDEAD_0000, ip: 0x40_1234 }
}

fn rx_fault(k: &mut Kernel, who: u64) -> (u64, Fault, SealedCap) {
    match rx(k, who) {
        Ok(Received::Fault { task, fault, reply }) => (task, fault, reply),
        other => panic!("expected a fault report at task {who}, got {other:?}"),
    }
}

/// A faulting task `f` in one box, its handler `h` in another, registered through the capability interface.
fn supervised(k: &mut Kernel, sb: &mut Sandboxer) -> (u64, u64, synthyrion_sandbox::SessionBox, synthyrion_sandbox::SessionBox) {
    let (bf, bh) = (live_box(sb), live_box(sb));
    let (f, h) = (confined(k), confined(k));
    assert!(k.place(f, &bf.placement().expect("live")));
    assert!(k.place(h, &bh.placement().expect("live")));
    assert_ne!(k.partition_of(f), k.partition_of(h), "the faulting task and its handler are in different address spaces");
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(f, Rights::WRITE), &ep(k, h, Rights::WRITE)), SysResult::Ok(0));
    (f, h, bf, bh)
}

/// **PAGEFAULT1001..1005 -- a fault of each kind is delivered to the handler in another address space, and the faulting task is suspended
/// until the handler answers.** For a read fault, a write fault, an execute fault, an unknown system call and an undefined instruction: the
/// task stops being dispatched (and stays stopped however many ticks pass), the handler receives exactly (task, kind, address, instruction
/// pointer), and the handler's reply resumes the task and hands it the resume word.
/// Planted fault: `raise_fault` leaves the task runnable -> it is dispatched while suspended and this goes RED.
#[test]
fn pagefault1001_each_kind_of_fault_reaches_a_handler_in_another_address_space_and_suspends_the_task_until_it_answers() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let (f, h, _bf, _bh) = supervised(&mut k, &mut sb);
    for (i, kind) in [FaultKind::PageRead, FaultKind::PageWrite, FaultKind::PageExec, FaultKind::UnknownSyscall, FaultKind::UndefinedInstruction, FaultKind::CpuException].into_iter().enumerate() {
        let report = Fault { kind, addr: 0x1000 * (i as u64 + 1), ip: 0x40_0000 + i as u64 };
        assert!(ticks(&mut k, 4).contains(&f), "control: {kind:?}: the task runs before it faults");
        assert_eq!(k.raise_fault(f, report), FaultDisposition::Delivered { handler: h });
        assert_eq!(k.faulted(f), Some(report));
        assert!(!ticks(&mut k, 8).contains(&f), "{kind:?}: a faulted task must not be dispatched");

        let (task, got, reply) = rx_fault(&mut k, h);
        assert_eq!((task, got), (f, report), "{kind:?}: the handler receives the whole fault message");
        assert!(!ticks(&mut k, 4).contains(&f), "{kind:?}: reading the report does not resume the task");
        assert_eq!(k.reply(h, &reply, 100 + i as u64, &[]), SysResult::Ok(0));
        assert_eq!(k.faulted(f), None);
        assert!(ticks(&mut k, 4).contains(&f), "{kind:?}: the reply resumed the task");
        assert_eq!(k.take_fault_resume(f), Some(100 + i as u64), "{kind:?}: and handed it the resume word");
        assert_eq!(k.open_calls(), 0);
    }
}

/// **The supervisor can RESTART a faulted task.** Restarting needs a Task capability with WRITE (a read-only one is refused and the task stays
/// suspended); it ends the suspension, kills the fault's reply capability (a late reply is `Invalid`), counts the restart, and the task runs
/// again; restarting a task that is not suspended is `Invalid`. A fault report the handler never read is taken back out of its queue.
/// Planted fault: a restart does not wake the task -> it stays suspended and this goes RED.
#[test]
fn a_supervisor_restarts_a_faulted_task_and_the_old_reply_capability_dies() {
    let mut k = kernel();
    let (f, h, g) = (k.spawn(), k.spawn(), k.spawn());
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(f, Rights::WRITE), &ep(&k, h, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.restart_task(&k.sealed_task_cap(f, Rights::WRITE)), SysResult::Invalid, "a running task cannot be restarted");

    assert_eq!(k.raise_fault(f, fault(FaultKind::PageWrite)), FaultDisposition::Delivered { handler: h });
    let (_, _, reply) = rx_fault(&mut k, h);
    assert_eq!(k.restart_task(&k.sealed_task_cap(f, Rights::READ)), SysResult::Denied, "restarting needs WRITE on the task");
    assert!(k.faulted(f).is_some(), "the refused restart left it suspended");
    assert_eq!(k.restart_task(&k.sealed_task_cap(f, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.restarts(f), 1);
    assert_eq!(k.faulted(f), None);
    assert!(ticks(&mut k, 6).contains(&f), "the restarted task runs");
    assert_eq!(k.reply(h, &reply, 1, &[]), SysResult::Invalid, "the fault's reply capability died with the suspension");
    assert_eq!(k.take_fault_resume(f), None, "a restart is not a reply: no resume word");

    // a fault report the handler never read (it waits in the faulting task's own slot, not in the handler's queue) is withdrawn by the restart
    assert_eq!(k.raise_fault(f, fault(FaultKind::PageRead)), FaultDisposition::Delivered { handler: h });
    assert_eq!(k.inbox_snapshot(h).map(|v| v.len()), Some(0), "the report is not in the handler's queue");
    assert_eq!(k.restart_task(&k.sealed_task_cap(f, Rights::WRITE)), SysResult::Ok(0));
    assert!(matches!(rx(&mut k, h), Ok(Received::Empty)), "and nothing is left to read");
    assert_eq!(k.restarts(f), 2);
    assert_eq!(k.open_calls(), 0);
    let _ = g;
}

/// **No handler, no stranded task.** A task with no registered handler that faults is killed (and reported as such); a handler that has since
/// exited counts as none; and a handler that exits while tasks are suspended on it kills them, instead of leaving them suspended forever.
/// Planted fault: a handler's exit does not settle the tasks suspended on it -> they stay suspended and this goes RED.
#[test]
fn a_task_with_no_live_handler_is_killed_and_a_dying_handler_strands_nobody() {
    let mut k = kernel();
    let (a, b, h, c) = (k.spawn(), k.spawn(), k.spawn(), k.spawn());
    // no handler at all
    assert_eq!(k.raise_fault(a, fault(FaultKind::UndefinedInstruction)), FaultDisposition::Killed);
    assert!(k.faulted(a).is_none());
    assert_eq!(k.raise_fault(a, fault(FaultKind::PageRead)), FaultDisposition::NotRunning, "the task is gone");
    // a handler that exits while b is suspended on it
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(b, Rights::WRITE), &ep(&k, h, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(c, Rights::WRITE), &ep(&k, h, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.raise_fault(b, fault(FaultKind::PageExec)), FaultDisposition::Delivered { handler: h });
    exit_task(&mut k, h);
    assert!(k.faulted(b).is_none() && ticks(&mut k, 4).iter().all(|&t| t != b), "the suspended task was killed, not left hanging");
    assert_eq!(k.task_count(), 1, "only c is left");
    assert_eq!(k.fault_handler_of(c), None, "c's registration to the dead handler is gone");
    assert_eq!(k.raise_fault(c, fault(FaultKind::PageRead)), FaultDisposition::Killed, "so its next fault is a kill, not a message to nobody");
    assert_eq!(k.open_calls(), 0);
}

/// **Registering a fault handler needs authority over BOTH ends, and a refusal changes nothing.** A Task capability without WRITE, an endpoint
/// capability without WRITE, a forged capability, an unknown handler, a task as its own handler: each refused; afterwards a fault of the task is
/// still a kill, proving no registration slipped in.
/// Planted fault: the registration stops checking the Task capability's rights -> a read-only capability registers a handler and this goes RED.
#[test]
fn registering_a_fault_handler_needs_authority_over_both_ends() {
    let mut k = kernel();
    let (f, h) = (k.spawn(), k.spawn());
    let stranger = Kernel::with_secret(*b"another.kernel.secret.not.ours!!another.kernel.secret.not.ours!!");
    let cases: [(&str, SealedCap, SealedCap, SysResult); 6] = [
        ("task capability without WRITE", k.sealed_task_cap(f, Rights::READ), ep(&k, h, Rights::WRITE), SysResult::Denied),
        ("endpoint capability without WRITE", k.sealed_task_cap(f, Rights::WRITE), ep(&k, h, Rights::READ), SysResult::Denied),
        ("forged task capability", stranger.sealed_task_cap(f, Rights::WRITE), ep(&k, h, Rights::WRITE), SysResult::Denied),
        ("handler that does not exist", k.sealed_task_cap(f, Rights::WRITE), ep(&k, 9_999, Rights::WRITE), SysResult::Invalid),
        ("a task as its own handler", k.sealed_task_cap(f, Rights::WRITE), ep(&k, f, Rights::WRITE), SysResult::Invalid),
        ("a task that does not exist", k.sealed_task_cap(9_998, Rights::WRITE), ep(&k, h, Rights::WRITE), SysResult::Invalid),
    ];
    for (name, task_cap, handler_cap, want) in cases {
        assert_eq!(k.set_fault_handler(&task_cap, &handler_cap), want, "{name}");
        assert_eq!(k.fault_handler_of(f), None, "{name}: nothing was registered");
    }
    assert_eq!(k.raise_fault(f, fault(FaultKind::PageRead)), FaultDisposition::Killed);
    // and a registration can be cleared again
    let g = k.spawn();
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(g, Rights::WRITE), &ep(&k, h, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.clear_fault_handler(&k.sealed_task_cap(g, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.clear_fault_handler(&k.sealed_task_cap(g, Rights::WRITE)), SysResult::Invalid);
}

/// **A suspended task is woken by nothing but its handler, and a task that is not running cannot fault.** A message to it and a plain wakeup
/// leave it suspended (the message waits in its queue); a task blocked in a call or waiting on a notification is `NotRunning` if reported
/// faulted, and nothing about it changes.
/// Planted fault: a fault suspension does not count as a held state -> a message wakes the suspended task and this goes RED.
#[test]
fn a_faulted_task_is_woken_by_nothing_but_its_handler() {
    let mut k = kernel();
    let (f, h, src, w) = (k.spawn(), k.spawn(), k.spawn(), k.spawn());
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(f, Rights::WRITE), &ep(&k, h, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.raise_fault(f, fault(FaultKind::PageRead)), FaultDisposition::Delivered { handler: h });
    assert_eq!(send(&mut k, src, f, Rights::WRITE, 9), SysResult::Ok(0));
    k.set_runnable(f);
    assert!(!ticks(&mut k, 8).contains(&f), "neither a message nor a plain wakeup resumes a faulted task");
    assert_eq!(k.inbox_snapshot(f).map(|v| v.len()), Some(1));
    assert_eq!(k.raise_fault(f, fault(FaultKind::PageWrite)), FaultDisposition::NotRunning, "a suspended task cannot fault again");
    assert_eq!(k.open_calls(), 1, "the second report opened no second slot");

    let n = k.create_notification();
    assert_eq!(k.wait(w, &k.sealed_wait_cap(n)), SysResult::WouldBlock);
    assert_eq!(k.raise_fault(w, fault(FaultKind::PageRead)), FaultDisposition::NotRunning, "a task blocked on a notification is not running");
    assert!(k.is_waiting_notification(w));
}

/// **One handler serving two faulted tasks answers each its own.** Both tasks fault; the handler answers the SECOND report first; only that task
/// resumes (with its own word) and the first stays suspended until its own answer.
/// Planted fault: a fault reply resumes the wrong task (the most recently faulted other than the one named) -> the answers cross and this goes RED.
#[test]
fn one_handler_serving_two_faulted_tasks_answers_each_its_own() {
    let mut k = kernel();
    let (f1, f2, h) = (k.spawn(), k.spawn(), k.spawn());
    for f in [f1, f2] {
        assert_eq!(k.set_fault_handler(&k.sealed_task_cap(f, Rights::WRITE), &ep(&k, h, Rights::WRITE)), SysResult::Ok(0));
        assert_eq!(k.raise_fault(f, fault(FaultKind::PageRead)), FaultDisposition::Delivered { handler: h });
    }
    let (t1, _, r1) = rx_fault(&mut k, h);
    let (t2, _, r2) = rx_fault(&mut k, h);
    assert_eq!((t1, t2), (f1, f2), "reports arrive in fault order");
    assert_eq!(k.reply(h, &r2, 22, &[]), SysResult::Ok(0));
    assert!(k.faulted(f1).is_some() && k.faulted(f2).is_none(), "only the task whose report was answered resumes");
    assert!(ticks(&mut k, 6).contains(&f2) && !ticks(&mut k, 6).contains(&f1));
    assert_eq!(k.take_fault_resume(f2), Some(22));
    assert_eq!(k.take_fault_resume(f1), None);
    assert_eq!(k.reply(h, &r1, 11, &[]), SysResult::Ok(0));
    assert_eq!(k.take_fault_resume(f1), Some(11));
}

/// **IPC-INFRAME3: the schedule-change prune is pinned.** `prune_sched_partitions` (its window scan is now the function `window_owned`) returns to its home
/// partition exactly the tasks whose scheduling partition no installed window owns, on a schedule change AND on a reset, and leaves every other task's move
/// alone. Behaviour is the one before the split.
/// Planted fault: `plant_prune_owned_inverted` keeps the tasks nobody owns and returns the owned ones -> this goes RED.
#[test]
fn a_schedule_change_returns_exactly_the_tasks_whose_window_owner_is_gone_to_their_home() {
    let (pa, pb) = (0x1000_0000u64, 0x2000_0000u64);
    let mut k = kernel();
    let (a, b, c) = (k.spawn(), k.spawn(), k.spawn());
    let cap = k.sealed_schedule_cap(Rights::WRITE);
    let w = |p: u64| Window { partition: p, ticks: 1 };
    assert_eq!(k.set_partition_schedule_sealed(&cap, vec![w(pa), w(pb)]), SysResult::Ok(2));
    assert!(matches!(k.move_task_partition_sealed(&cap, a, pa), SysResult::Ok(_)));
    assert!(matches!(k.move_task_partition_sealed(&cap, b, pb), SysResult::Ok(_)));
    assert_eq!(k.sched_partition_of(a), Some(pa));
    assert_eq!(k.sched_partition_of(b), Some(pb));
    assert_eq!(k.sched_partition_of(c), Some(KERNEL_ASPACE_ROOT), "control: an unmoved task sits in its home partition");

    // a schedule that still owns `pa` but not `pb`: b is sent home, a keeps its move, c is untouched
    assert_eq!(k.set_partition_schedule_sealed(&cap, vec![w(pa)]), SysResult::Ok(1));
    assert_eq!(k.sched_partition_of(a), Some(pa), "its window owner is still installed");
    assert_eq!(k.sched_partition_of(b), Some(KERNEL_ASPACE_ROOT), "its window owner is gone: back home");
    assert_eq!(k.sched_partition_of(c), Some(KERNEL_ASPACE_ROOT));

    // the owner is the LAST window of a longer schedule: still found
    assert_eq!(k.set_partition_schedule_sealed(&cap, vec![w(0x3000_0000), w(0x4000_0000), w(pa)]), SysResult::Ok(3));
    assert_eq!(k.sched_partition_of(a), Some(pa), "an owner in the last window is found");

    // a reset removes every owner: a goes home too
    assert_eq!(k.reset_partition_schedule_sealed(&cap), SysResult::Ok(3));
    assert_eq!(k.sched_partition_of(a), Some(KERNEL_ASPACE_ROOT));
}

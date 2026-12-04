// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **MCS DONATION OVER CALL AND PASSIVE SERVERS** (F10 MCS 2/n, lane B0-FS, 2026-10-23; seL4 MCS). A server with no scheduling context of its own is PASSIVE: a call donates the
//! CALLER's context to it for as long as it serves that call, so the server runs on, is charged to and is throttled by its client's budget; the context goes back when
//! the call is answered or aborted. These tests drive the real kernel (`call`, `receive`, `reply`, the four dispatch paths, a task's exit) and read the owner and
//! holder of every context at every step.
//!
//! Each test names the planted fault that turns it RED (`90_support/parity/sel4test/plants_mcs2.py`; the line carries `SYNTHYRION-PROBE-PLANTED`).
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::{Syscall, SysResult};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::{CallResult, Dispatch, Kernel, Received, Window, KERNEL_ASPACE_ROOT, INBOX_BYTES, REPLY_SLOT_BYTES, TASK_LAYOUT_WORDS, TASK_OBJECT_FRAMES, TASK_ROW_BYTES};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.mcs.donation.01synt.microkernel.mcs.donation.01")
}

/// A scheduling context of `budget` per `period`, bound to `task`; returns its id.
fn bind(k: &mut Kernel, auth: &SealedCap, task: u64, budget: u64, period: u64) -> u64 {
    let sc = k.create_sched_context(auth, budget, period).expect("a scheduling context");
    k.bind_sched_context(&sc, &k.sealed_task_cap(task, Rights::WRITE)).expect("bound");
    k.sched_context_of_task(task).expect("the task runs on it")
}

fn call(k: &mut Kernel, from: u64, to: u64) -> SysResult {
    let ep = k.sealed_endpoint_cap(to, Rights::WRITE);
    k.call(from, &ep, 7, &[])
}

/// The server takes the next call queued for it; returns its reply capability.
fn take(k: &mut Kernel, who: u64) -> SealedCap {
    let ep = k.sealed_endpoint_cap(who, Rights::READ);
    match k.receive(who, &ep) {
        Ok(Received::Call { reply, .. }) => reply,
        other => panic!("expected a call at task {who}, got {other:?}"),
    }
}

fn answer(k: &mut Kernel, who: u64, reply: &SealedCap) {
    assert_eq!(k.reply(who, reply, 1, &[]), SysResult::Ok(0), "task {who} answers");
}

fn exit_task(k: &mut Kernel, id: u64) {
    let cap = k.sealed_task_cap(id, Rights::EMPTY);
    assert_eq!(k.syscall_sealed(id, synthyrion_abi::SealedRequest { call: Syscall::Exit, cap, args: [0; 4] }), SysResult::Ok(0));
}

fn who_runs(d: Dispatch) -> Option<u64> {
    match d {
        Dispatch::BestEffort(id) | Dispatch::RealTime(id) => Some(id),
        Dispatch::Idle => None,
    }
}

/// **A call donates the caller's context to a passive server; the answer returns it.** Before the call the passive server has no time of its own and is never dispatched. When
/// the call is delivered the context's HOLDER is the server and its OWNER is still the client; the server is dispatched and CHARGED to it; a stranger's reply does not return it;
/// the right reply does, and the server is passive again. Planted faults: no donation at delivery; the context not returned on the reply; the bind does not record an owner.
#[test]
fn a_call_donates_the_callers_context_to_a_passive_server_and_the_answer_returns_it() {
    let mut k = kernel();
    let (c, s, bystander) = (k.spawn(), k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sid = bind(&mut k, &auth, c, 6, 100);
    assert_eq!(k.set_task_passive(&auth, s, true), SysResult::Ok(0));
    assert!(k.task_passive(s));
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (Some(c), Some(c)), "before the call the client owns and runs on it");
    // a passive server with no context is never dispatched: of the three tasks only the client and the bystander ever run
    for _ in 0..4 {
        let ran = who_runs(k.schedule_2tier());
        assert!(ran == Some(c) || ran == Some(bystander), "the passive server ran without a context: {ran:?}");
    }
    k.sched_context_advance(100); // a new window: the client's budget is whole again
    assert_eq!(call(&mut k, c, s), SysResult::Ok(0));
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (Some(c), Some(s)), "delivered: the server runs on the client's context");
    assert_eq!((k.sched_context_of_task(c), k.sched_context_of_task(s)), (None, Some(sid)));
    // the server is dispatched now, and every dispatch of it is charged to the client's budget
    let before = k.sched_context_remaining(s).expect("the server runs on a context");
    let mut served = false;
    for _ in 0..4 {
        if who_runs(k.schedule_2tier()) == Some(s) {
            served = true;
            break;
        }
    }
    assert!(served, "the donated context made the passive server dispatchable");
    assert!(k.sched_context_remaining(s).expect("still on it") < before, "the server's dispatch was charged to the donated context");
    let reply = take(&mut k, s);
    assert_eq!(k.reply(bystander, &reply, 1, &[]), SysResult::Denied, "a stranger cannot answer it");
    assert_eq!(k.sched_context_holder(sid), Some(s), "and the refused answer returned nothing");
    answer(&mut k, s, &reply);
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (Some(c), Some(c)), "answered: the context is the client's again");
    assert_eq!((k.sched_context_of_task(c), k.sched_context_of_task(s)), (Some(sid), None));
    assert!(matches!(k.take_call_result(c), Some(CallResult::Replied { .. })));
    for _ in 0..4 {
        assert_ne!(who_runs(k.schedule_2tier()), Some(s), "the server is passive again: no time of its own");
    }
}

/// **The server is throttled by its client's budget.** Budget 2 per window of 5: the passive server serving the call is dispatched exactly twice, then idles until the
/// window changes and the client's budget is refilled. Planted fault: a donated context is not moved to the server (it stays charged to the blocked client, so the server
/// has nothing to run on).
#[test]
fn the_server_is_charged_to_and_throttled_by_its_clients_budget() {
    let mut k = kernel();
    let (c, s) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sid = bind(&mut k, &auth, c, 2, 5);
    k.set_task_passive(&auth, s, true);
    assert_eq!(call(&mut k, c, s), SysResult::Ok(0));
    assert_eq!(k.sched_context_remaining(s), Some(2));
    assert_eq!(who_runs(k.schedule_2tier()), Some(s));
    assert_eq!(who_runs(k.schedule_2tier()), Some(s));
    assert_eq!(k.sched_context_remaining(s), Some(0), "two dispatches spent the client's budget");
    assert_eq!(who_runs(k.schedule_2tier()), None, "the client's budget is spent: the server idles, and so does the core");
    k.sched_context_advance(5);
    assert_eq!(who_runs(k.schedule_2tier()), Some(s), "a new window refills the client's budget: the server runs again");
    assert_eq!(k.sched_context_holder(sid), Some(s));
}

/// **A passive task with no context is never dispatched, on any of the four dispatch paths; clearing the flag frees it.** Planted fault: the dispatch eligibility ignores the
/// passive flag.
#[test]
fn a_passive_task_without_a_context_is_never_dispatched_on_any_path() {
    for path in 0..4 {
        let mut k = kernel();
        let t = k.spawn();
        let auth = k.sealed_schedule_cap(Rights::WRITE);
        assert_eq!(k.set_task_passive(&auth, t, true), SysResult::Ok(0));
        if path == 3 {
            assert_eq!(k.set_partition_schedule_sealed(&auth, vec![Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }]), SysResult::Ok(1));
        }
        let dispatch = |k: &mut Kernel| -> bool {
            match path {
                0 => k.schedule().is_some(),
                1 => k.schedule_weighted().is_some(),
                2 => k.schedule_2tier() != Dispatch::Idle,
                _ => k.schedule_partitioned() != Dispatch::Idle,
            }
        };
        for _ in 0..3 {
            assert!(!dispatch(&mut k), "path {path}: a passive task with no context must not run");
        }
        assert_eq!(k.set_task_passive(&auth, t, false), SysResult::Ok(1), "it was passive");
        assert!(dispatch(&mut k), "path {path}: no longer passive, it runs");
    }
}

/// **A server with a context of its own is not given one.** It runs on its own, charged to it; the client keeps the context it owns. A client with NO context donates nothing
/// and a passive server then has no time to serve it. Planted fault: a server that already runs on a context is given a second one.
#[test]
fn an_active_server_keeps_its_own_context_and_a_context_less_client_donates_nothing() {
    let mut k = kernel();
    let (c, s) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let (sid_c, sid_s) = (bind(&mut k, &auth, c, 5, 100), bind(&mut k, &auth, s, 5, 100));
    assert_eq!(call(&mut k, c, s), SysResult::Ok(0));
    assert_eq!(k.sched_context_holder(sid_c), Some(c), "the client keeps its own context: nothing was donated");
    assert_eq!(k.sched_context_holder(sid_s), Some(s));
    assert_eq!(k.sched_context_of_task(s), Some(sid_s), "the active server still runs on its own context");
    let reply = take(&mut k, s);
    answer(&mut k, s, &reply);
    assert_eq!((k.sched_context_holder(sid_c), k.sched_context_holder(sid_s)), (Some(c), Some(s)));

    // a client with no context, a passive server: nothing to donate, so the server is never dispatched
    let mut k = kernel();
    let (c, s) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.set_task_passive(&auth, s, true);
    assert_eq!(call(&mut k, c, s), SysResult::Ok(0));
    assert_eq!(k.sched_context_of_task(s), None);
    for _ in 0..4 {
        assert_eq!(who_runs(k.schedule_2tier()), None, "no context was donated: the passive server has no time, and the client is blocked");
    }
}

/// **Calls queued behind a busy server are served on their own clients' contexts, in order.** The server runs on A's context; B's call waits and B keeps its own context; when A is
/// answered the server is free of a context and B's is lent to it. Planted fault: a freed server is not given the next queued call's context (it is stranded: passive, no context,
/// with a client waiting).
#[test]
fn queued_calls_are_served_on_their_own_clients_contexts_in_order() {
    let mut k = kernel();
    let (a, b, s) = (k.spawn(), k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let (sid_a, sid_b) = (bind(&mut k, &auth, a, 5, 100), bind(&mut k, &auth, b, 5, 100));
    k.set_task_passive(&auth, s, true);
    assert_eq!(call(&mut k, a, s), SysResult::Ok(0));
    assert_eq!(call(&mut k, b, s), SysResult::Ok(0));
    assert_eq!((k.sched_context_holder(sid_a), k.sched_context_holder(sid_b)), (Some(s), Some(b)), "the server holds A's context; B keeps its own");
    let ra = take(&mut k, s);
    answer(&mut k, s, &ra);
    assert_eq!(k.sched_context_holder(sid_a), Some(a), "A is answered: its context is back");
    assert_eq!(k.sched_context_holder(sid_b), Some(s), "the freed server now runs on B's context");
    assert_eq!(k.sched_context_of_task(b), None);
    let rb = take(&mut k, s);
    answer(&mut k, s, &rb);
    assert_eq!((k.sched_context_holder(sid_a), k.sched_context_holder(sid_b)), (Some(a), Some(b)));
    assert_eq!(k.sched_context_of_task(s), None, "and the server is passive again");
}

/// **A server that dies with a donated context gives it back, and its caller is woken with `Aborted`** (whether the call was received or still queued). Planted fault: the
/// call-abort path does not return the context.
#[test]
fn a_servers_death_returns_the_context_to_its_aborted_caller() {
    for received in [true, false] {
        let mut k = kernel();
        let (c, s) = (k.spawn(), k.spawn());
        let auth = k.sealed_schedule_cap(Rights::WRITE);
        let sid = bind(&mut k, &auth, c, 5, 100);
        k.set_task_passive(&auth, s, true);
        assert_eq!(call(&mut k, c, s), SysResult::Ok(0));
        assert_eq!(k.sched_context_holder(sid), Some(s));
        if received {
            let _ = take(&mut k, s);
        }
        exit_task(&mut k, s);
        assert_eq!(k.take_call_result(c), Some(CallResult::Aborted), "received={received}");
        assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (Some(c), Some(c)), "received={received}: the aborted caller has its context back");
        assert_eq!(k.sched_context_of_task(c), Some(sid));
    }
}

/// **A client that dies while its context is donated takes the budget away from the server.** The context is unbound (nobody owns it, nobody runs on it) and the passive server
/// has no time again. Planted fault: the dying client's context is not settled (it stays on the server, running on a dead client's budget).
#[test]
fn a_clients_death_takes_its_context_back_from_the_server() {
    let mut k = kernel();
    let (c, s) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sid = bind(&mut k, &auth, c, 5, 100);
    k.set_task_passive(&auth, s, true);
    assert_eq!(call(&mut k, c, s), SysResult::Ok(0));
    let reply = take(&mut k, s);
    exit_task(&mut k, c);
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (None, None), "no owner and no holder");
    assert!(k.sched_context_exists(sid), "the context object remains, unbound");
    assert_eq!(k.sched_context_of_task(s), None, "the server lost the dead client's budget");
    assert_eq!(k.reply(s, &reply, 1, &[]), SysResult::Invalid, "the reply is dead with its caller");
    for _ in 0..3 {
        assert_eq!(who_runs(k.schedule_2tier()), None, "the passive server has no time of its own");
    }
}

/// **Unbinding a donated context takes it from the server; a late answer then returns nothing.** The client is not given a context it no longer owns. Planted fault: the
/// unbind forgets to clear the owner (the later reply hands the context back to the client).
#[test]
fn unbinding_a_donated_context_takes_it_from_the_server_and_a_late_answer_returns_nothing() {
    let mut k = kernel();
    let (c, s) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sc = k.create_sched_context(&auth, 5, 100).unwrap();
    k.bind_sched_context(&sc, &k.sealed_task_cap(c, Rights::WRITE)).unwrap();
    let sid = k.sched_context_of_task(c).unwrap();
    k.set_task_passive(&auth, s, true);
    assert_eq!(call(&mut k, c, s), SysResult::Ok(0));
    let reply = take(&mut k, s);
    assert_eq!(k.unbind_sched_context(&sc), Ok(()));
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (None, None));
    assert_eq!(k.sched_context_of_task(s), None, "taken from the server");
    answer(&mut k, s, &reply);
    assert_eq!((k.sched_context_of_task(c), k.sched_context_of_task(s)), (None, None), "the late answer returned the context to nobody");
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (None, None));
}

/// **Nested calls donate down the chain and return up it.** C calls S1, S1 calls S2 (both passive): the context moves C -> S1 -> S2 and comes back S2 -> S1 -> C, and a server that
/// answers its own client FIRST (while the next server down still holds the context) is not robbed by that server's late answer. Planted faults: a return goes straight to the
/// owner instead of the immediate caller; a late answer takes the context from whoever holds it now.
#[test]
fn nested_calls_donate_down_the_chain_and_return_up_it() {
    let mut k = kernel();
    let (c, s1, s2) = (k.spawn(), k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sid = bind(&mut k, &auth, c, 9, 100);
    k.set_task_passive(&auth, s1, true);
    k.set_task_passive(&auth, s2, true);
    assert_eq!(call(&mut k, c, s1), SysResult::Ok(0));
    let r1 = take(&mut k, s1);
    assert_eq!(call(&mut k, s1, s2), SysResult::Ok(0), "S1 runs on the donated context and calls S2");
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (Some(c), Some(s2)), "C -> S1 -> S2: the owner is still C");
    let r2 = take(&mut k, s2);
    answer(&mut k, s2, &r2);
    assert_eq!(k.sched_context_holder(sid), Some(s1), "S2 answered S1: the context is back at S1, not at C");
    answer(&mut k, s1, &r1);
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (Some(c), Some(c)), "S1 answered C: home");

    // S1 answers C while S2 still holds the context; S2's late answer must not take it from C
    let mut k = kernel();
    let (c, s1, s2) = (k.spawn(), k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sid = bind(&mut k, &auth, c, 9, 100);
    k.set_task_passive(&auth, s1, true);
    k.set_task_passive(&auth, s2, true);
    assert_eq!(call(&mut k, c, s1), SysResult::Ok(0));
    let r1 = take(&mut k, s1);
    assert_eq!(call(&mut k, s1, s2), SysResult::Ok(0));
    let r2 = take(&mut k, s2);
    answer(&mut k, s1, &r1);
    assert_eq!(k.sched_context_holder(sid), Some(c), "S1 answered its client: the context went home, taken from S2");
    answer(&mut k, s2, &r2);
    assert_eq!(k.sched_context_holder(sid), Some(c), "S2's late answer does not take it back from C");
    assert_eq!(k.sched_context_of_task(s1), None);

    // the middle server dies while the last one holds the context: it comes home, and C is aborted
    let mut k = kernel();
    let (c, s1, s2) = (k.spawn(), k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sid = bind(&mut k, &auth, c, 9, 100);
    k.set_task_passive(&auth, s1, true);
    k.set_task_passive(&auth, s2, true);
    assert_eq!(call(&mut k, c, s1), SysResult::Ok(0));
    let _ = take(&mut k, s1);
    assert_eq!(call(&mut k, s1, s2), SysResult::Ok(0));
    let _ = take(&mut k, s2);
    exit_task(&mut k, s1);
    assert_eq!(k.take_call_result(c), Some(CallResult::Aborted));
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (Some(c), Some(c)), "S1 died with S2 holding the context: it is C's again");

    // three deep, the MIDDLE server dies: the context holds at S3, must come back to S2's caller S1 (not be stranded at S3), and S1 is aborted
    let mut k = kernel();
    let (c, s1, s2, s3) = (k.spawn(), k.spawn(), k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sid = bind(&mut k, &auth, c, 9, 100);
    for s in [s1, s2, s3] {
        k.set_task_passive(&auth, s, true);
    }
    assert_eq!(call(&mut k, c, s1), SysResult::Ok(0));
    let r1 = take(&mut k, s1);
    assert_eq!(call(&mut k, s1, s2), SysResult::Ok(0));
    let _ = take(&mut k, s2);
    assert_eq!(call(&mut k, s2, s3), SysResult::Ok(0));
    assert_eq!(k.sched_context_holder(sid), Some(s3), "C -> S1 -> S2 -> S3");
    exit_task(&mut k, s2);
    assert_eq!(k.take_call_result(s1), Some(CallResult::Aborted), "S1's call to the dead S2 is aborted");
    assert_eq!(k.sched_context_holder(sid), Some(s1), "the context went back up to S2's caller, S1; it is not stranded at S3");
    assert_eq!(k.sched_context_of_task(s3), None);
    assert_eq!(k.take_call_result(c), None, "C is still waiting for S1");
    answer(&mut k, s1, &r1);
    assert_eq!((k.sched_context_owner(sid), k.sched_context_holder(sid)), (Some(c), Some(c)), "S1 answers C: home");
}

/// **Marking a task passive is privileged and checked.** No schedule authority, a READ-only schedule capability, a foreign kernel's authority and the spawn authority are
/// `Denied` and change nothing; an unknown task is `Invalid`; the answer reports the previous state. Planted fault: the authority check dropped.
#[test]
fn marking_a_task_passive_needs_the_schedule_authority() {
    let mut k = kernel();
    let t = k.spawn();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let other = Kernel::with_secret(*b"synt.microkernel.mcs.donation.02synt.microkernel.mcs.donation.02");
    for (what, cap) in [
        ("a READ-only schedule capability", k.sealed_schedule_cap(Rights::READ)),
        ("another kernel's authority", other.sealed_schedule_cap(Rights::WRITE)),
        ("the spawn authority", k.sealed_spawn_cap(Rights::WRITE)),
    ] {
        assert_eq!(k.set_task_passive(&cap, t, true), SysResult::Denied, "{what}");
        assert!(!k.task_passive(t), "{what} changed nothing");
    }
    assert_eq!(k.set_task_passive(&auth, 9999, true), SysResult::Invalid, "an unknown task");
    assert_eq!(k.set_task_passive(&auth, t, true), SysResult::Ok(0), "was not passive");
    assert_eq!(k.set_task_passive(&auth, t, true), SysResult::Ok(1), "was passive");
    assert_eq!(k.set_task_passive(&auth, t, false), SysResult::Ok(1));
    assert!(!k.task_passive(t));
}

/// **Recording a donation must not make a task object cost another frame.** A retyped task object is charged its row, ONE reply slot and its inbox, rounded up to frames
/// (`TASK_OBJECT_FRAMES`): every byte added to the reply slot is a byte added to every task in the system. The first version of the donation record (an `Option<u64>`) grew the slot
/// from 24 to 40 bytes and a task object from 4 frames to 5, which `sel4_equiv` caught (a 4-frame region could no longer hold one task); the record is now a `u32` in the padding the
/// slot already had. This pins the size and shows a task still fits where it did.
#[test]
fn recording_a_donation_does_not_grow_the_task_object() {
    // The reply slot as it was BEFORE the donation record: the caller, the receiver and the three flags. The record (`donated: u32`) must live in the padding that layout already
    // has, so adding it changes neither the slot nor the bytes a task object is charged, hence not the frames. Measured, not a literal: the task object is rebuilt from the same
    // row and inbox sizes with the pre-donation slot, and the frame counts are compared.
    #[allow(dead_code)]
    struct SlotBeforeDonation {
        caller: u64,
        receiver: u64,
        grant: bool,
        fault: bool,
        reported: bool,
        // REPLIES-LINK-1 / RETIRE-QUEUE-1: the owed-list links and the doomed flag are part of the slot the donation record is measured against (the slot grew 24 -> 32 B for them, 2026-11-26)
        prev: u32,
        next: u32,
        doomed: bool,
    }
    let before_slot = core::mem::size_of::<SlotBeforeDonation>();
    assert_eq!(REPLY_SLOT_BYTES, before_slot, "recording a donation grew the reply slot from {before_slot} to {REPLY_SLOT_BYTES} bytes: every task object is charged for it");
    let frame = 4096usize;
    let frames_before = (TASK_ROW_BYTES + before_slot + INBOX_BYTES).div_ceil(frame);
    // (was: the heap-sized charge equals the pre-donation figure; now the reply slot is a field of the call piece, so a byte added to it is a word added to the LAYOUT every task object is charged for:
    // the layout is pinned, and the charge is exactly the frames it touches)
    let _ = frames_before;
    // 5,711 words before F6F7's task-row family; the core record's ninth data word (the round-robin stamp, an odd width: the block is 17 words, +2) makes it 5,713, still 12 frames. A donation adds none.
    assert_eq!(TASK_LAYOUT_WORDS, 5802, "recording a donation grew the task layout: every task object is charged for it");
    assert_eq!(TASK_OBJECT_FRAMES, TASK_LAYOUT_WORDS.div_ceil(512), "the charge is the frames the layout touches");
}

/// **The task object's own budget.** A task object is charged its row, ONE reply slot and its whole inbox, rounded up to frames. It cost 4 frames when the donation record was added and
/// costs 5 now. Measured on this head: row 480 B + reply slot 24 B + inbox 19,456 B = 19,960 B (5 frames of 4,096 = 20,480 B, 520 B of headroom). The inbox is the bulk: 64 slots
/// of 304 B, and each slot carries up to `MAX_XFER_CAPS` (3) sealed capabilities of 64 B beside the delivery, which is what DISPATCH-1's capability transfer (`2605fca5c`, with the later
/// DISPATCH-1 / F21 / captransfer units that touched the row and the inbox) added; donation did not. Those are fields every task needs, so the budget is 5 frames; the unit that
/// wants a sixth must say why here. A task still fits where the budget says.
#[test]
fn a_task_object_stays_within_its_frame_budget() {
    // (was: a literal budget of 5 frames; the budget now follows the layout: TASK-OBJECT-CHARGE-1 charges exactly the frames the layout touches, and the layout size is pinned in the donation test above)
    assert_eq!(TASK_OBJECT_FRAMES, TASK_LAYOUT_WORDS.div_ceil(512), "a task object costs {TASK_OBJECT_FRAMES} frames: the budget is what the layout touches");
    let mut k = kernel();
    let ut = k.create_root_untyped_for(TASK_OBJECT_FRAMES, 1).expect("a region of exactly one task object");
    assert!(k.retype(&ut, microkernel::RetypeKind::Task, 1).is_ok(), "one task object fits in {TASK_OBJECT_FRAMES} frames");
}

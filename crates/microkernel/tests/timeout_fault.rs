// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F10 TIMEOUT FAULTS** (lane SMP+SCHED, 2026-10-29; seL4 MCS `TimeoutFault`). A task whose scheduling context runs out of budget was only throttled: nobody was told. Now a
//! task can name a TIMEOUT HANDLER (`set_timeout_handler`, gate selector 102; seL4 `TCB_SetTimeoutEndpoint`), and when a dispatch spends the last of its budget the next
//! scheduling decision suspends it and reports a [`FaultKind::Timeout`] (addr = the scheduling context, ip = its budget) to that handler through the fault path (a reply slot,
//! never the inbox). The handler's reply or a restart ends the suspension; the task then runs again only when its refills come back (a reply grants no time). Without a timeout
//! handler, or with one that is gone, the task is only throttled: a timeout never kills.
//!
//! Strength: HOST-TESTED, on every dispatch path that charges a context (`schedule`, `schedule_weighted`, `schedule_2tier`, `schedule_partitioned` share `sc_charge_task`).
//! Planted faults (`90_support/parity/sel4test/plants_timeout_fault.py`): the charge never notes the timeout; the report goes to the FAULT handler; a timeout is delivered
//! while budget remains; the gate row skips WRITE on the task.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{Fault, FaultKind, Kernel, Received};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.timeout.fault.1synt.microkernel.timeout.fault.1")
}

/// The worker `t` on a context of `budget` in `period`, its timeout handler `h`, a separate fault handler `fh`, and a free-running `other` task.
fn world(budget: u64, period: u64) -> (Kernel, u64, u64, u64, u64, u64) {
    let mut k = kernel();
    let (t, h, fh, other) = (k.spawn(), k.spawn(), k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sc = k.create_sched_context(&auth, budget, period).expect("a context");
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(t, Rights::WRITE)), Ok(()));
    let sid = k.sched_context_of_task(t).expect("bound");
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(t, Rights::WRITE), &k.sealed_endpoint_cap(fh, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.set_timeout_handler(&k.sealed_task_cap(t, Rights::WRITE), &k.sealed_endpoint_cap(h, Rights::WRITE)), SysResult::Ok(0));
    (k, t, h, fh, other, sid)
}

fn rx(k: &mut Kernel, who: u64) -> Result<Received, SysResult> {
    let cap = k.sealed_endpoint_cap(who, Rights::READ);
    k.receive(who, &cap)
}

/// **The dispatch that spends the last of the budget is followed by a TIMEOUT FAULT at the timeout handler**, never at the fault handler; the task is suspended until the handler
/// replies; the reply grants no time (the task waits for its refill), and after the refill it runs again.
/// Planted faults: no timeout noted / reported to the fault handler -> this goes RED.
#[test]
fn an_exhausted_budget_is_reported_to_the_timeout_handler_and_suspends_the_task_until_it_answers() {
    let (mut k, t, h, fh, _other, sid) = world(2, 10);
    let mut runs = 0;
    for _ in 0..12 {
        if k.schedule() == Some(t) {
            runs += 1;
        }
        if k.faulted(t).is_some() {
            break;
        }
    }
    assert_eq!(runs, 2, "the task ran its whole budget");
    assert_eq!(k.faulted(t), Some(Fault { kind: FaultKind::Timeout, addr: sid, ip: 2 }), "and was suspended on a timeout fault");
    assert_eq!(FaultKind::Timeout.code(), 8, "the stable message word");
    assert!(matches!(rx(&mut k, fh), Ok(Received::Empty) | Err(SysResult::WouldBlock)), "the FAULT handler is told nothing");
    let reply = match rx(&mut k, h) {
        Ok(Received::Fault { task, fault, reply }) => {
            assert_eq!((task, fault.kind, fault.addr), (t, FaultKind::Timeout, sid), "the timeout handler receives the report");
            reply
        }
        other => panic!("expected the timeout report at the timeout handler, got {other:?}"),
    };
    for _ in 0..6 {
        assert_ne!(k.schedule(), Some(t), "a suspended task is not dispatched");
    }
    assert_eq!(k.reply(h, &reply, 0, &[]), SysResult::Ok(0));
    assert_eq!(k.faulted(t), None, "the reply ended the suspension");
    for _ in 0..6 {
        assert_ne!(k.schedule(), Some(t), "but granted no time: the budget is still spent");
    }
    assert_eq!(k.faulted(t), None, "and no second report for the same exhaustion");
    k.sched_context_advance(10);
    assert!((0..6).any(|_| k.schedule() == Some(t)), "after the refill it runs again");
}

/// **No timeout handler, or one that is gone: the task is only throttled**, never killed, never reported anywhere; and while budget remains nothing is reported.
/// Planted fault: a timeout is delivered while budget remains -> this goes RED.
#[test]
fn without_a_live_timeout_handler_an_exhausted_task_is_only_throttled_and_budget_left_reports_nothing() {
    // budget left: three dispatches of a five-tick budget report nothing
    let (mut k, t, h, _fh, _other, _sid) = world(5, 10);
    let mut runs = 0;
    while runs < 3 {
        if k.schedule() == Some(t) {
            runs += 1;
        }
    }
    let _ = k.schedule();
    assert_eq!(k.faulted(t), None, "budget remains: no timeout");
    assert!(matches!(rx(&mut k, h), Ok(Received::Empty) | Err(SysResult::WouldBlock)));
    // the budget came back between the exhausting dispatch and the next decision: no timeout is reported for time the task has again
    let (mut k, t, h, _fh, _other, _sid) = world(1, 4);
    while k.schedule() != Some(t) {}
    k.sched_context_advance(4);
    let _ = k.schedule();
    assert_eq!(k.faulted(t), None, "refilled before the next decision: no timeout");
    assert!(matches!(rx(&mut k, h), Ok(Received::Empty) | Err(SysResult::WouldBlock)));
    // no handler: cleared
    let (mut k, t, _h, fh, _other, _sid) = world(1, 10);
    assert_eq!(k.clear_timeout_handler(&k.sealed_task_cap(t, Rights::READ)), SysResult::Denied, "clearing needs WRITE");
    assert_eq!(k.clear_timeout_handler(&k.sealed_task_cap(t, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.clear_timeout_handler(&k.sealed_task_cap(t, Rights::WRITE)), SysResult::Invalid, "nothing left to clear");
    for _ in 0..8 {
        let _ = k.schedule();
    }
    assert_eq!(k.faulted(t), None, "no handler: throttled only");
    assert_eq!(k.task_count(), 4, "and alive");
    assert!(matches!(rx(&mut k, fh), Ok(Received::Empty) | Err(SysResult::WouldBlock)), "the fault handler is not used instead");
    // a handler that is gone: the same
    let (mut k, t, h, _fh, _other, _sid) = world(1, 10);
    let cap = k.sealed_task_cap(h, Rights::EMPTY);
    assert_eq!(k.syscall_sealed(h, synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::Exit, cap, args: [0; 4] }), SysResult::Ok(0));
    for _ in 0..8 {
        let _ = k.schedule();
    }
    assert_eq!(k.faulted(t), None, "a dead timeout handler is no handler");
    assert_eq!(k.task_count(), 3, "and a timeout never kills (only the handler left)");
}

/// **Setting the timeout handler needs WRITE on both capabilities**, and a task cannot be its own.
#[test]
fn the_timeout_handler_needs_write_on_the_task_and_the_handler_endpoint() {
    let mut k = kernel();
    let (t, h) = (k.spawn(), k.spawn());
    assert_eq!(k.set_timeout_handler(&k.sealed_task_cap(t, Rights::READ), &k.sealed_endpoint_cap(h, Rights::WRITE)), SysResult::Denied);
    assert_eq!(k.set_timeout_handler(&k.sealed_task_cap(t, Rights::WRITE), &k.sealed_endpoint_cap(h, Rights::READ)), SysResult::Denied);
    assert_eq!(k.set_timeout_handler(&k.sealed_task_cap(t, Rights::WRITE), &k.sealed_endpoint_cap(t, Rights::WRITE)), SysResult::Invalid, "its own handler");
    assert_eq!(k.timeout_handler_of(t), None);
    assert_eq!(k.set_timeout_handler(&k.sealed_task_cap(t, Rights::WRITE), &k.sealed_endpoint_cap(h, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(k.timeout_handler_of(t), Some(h));
}

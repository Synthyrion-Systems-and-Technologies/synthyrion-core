// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **NOTIFICATION-SIDE DONATION** (F10 MCS 4/n, lane B0-FS, 2026-10-23; seL4 MCS). A scheduling context can be bound to a NOTIFICATION. A PASSIVE task that a signal on that notification
//! wakes (as a waiter, or as the task the notification is bound to) is lent the context: it runs on, is charged to and is throttled by it, until it WAITS again, exits, or the
//! notification is destroyed. These tests drive the real kernel (`signal`, `wait`, `bind_notification`, `irq_fired`, the dispatch paths, `Exit`, a destroyed notification) and read the
//! holder of the context at every step.
//!
//! Each test names the planted faults that turn it RED (`90_support/parity/sel4test/plants_mcs4.py`; the line carries `SYNTHYRION-PROBE-PLANTED`).
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::{Syscall, SysResult};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Dispatch, Kernel, RetypeKind};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.mcs.notif.00001synt.microkernel.mcs.notif.00001")
}

fn who_runs(d: Dispatch) -> Option<u64> {
    match d {
        Dispatch::BestEffort(id) | Dispatch::RealTime(id) => Some(id),
        Dispatch::Idle => None,
    }
}

fn exit_task(k: &mut Kernel, id: u64) {
    let cap = k.sealed_task_cap(id, Rights::EMPTY);
    assert_eq!(k.syscall_sealed(id, synthyrion_abi::SealedRequest { call: Syscall::Exit, cap, args: [0; 4] }), SysResult::Ok(0));
}

struct W {
    k: Kernel,
    auth: SealedCap,
    n: u64,
    wait: SealedCap,
    signal: SealedCap,
    signaller: u64,
}

fn world() -> W {
    let mut k = kernel();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let n = k.create_notification();
    let wait = k.sealed_wait_cap(n);
    let signal = k.sealed_signal_cap(n, 1).expect("a signal capability");
    let signaller = k.spawn();
    assert_eq!(k.set_task_passive(&auth, signaller, true), SysResult::Ok(0), "the signaller is never dispatched: it only exists to signal");
    W { k, auth, n, wait, signal, signaller }
}

impl W {
    /// A scheduling context of `budget` per `period`, bound to the notification; returns its id.
    fn ctx(&mut self, budget: u64, period: u64) -> u64 {
        let sc = self.k.create_sched_context(&self.auth, budget, period).expect("a scheduling context");
        let sid = sc.object();
        assert_eq!(self.k.bind_sched_context_notification(&self.auth, sid, self.n), SysResult::Ok(0));
        sid
    }

    fn passive(&mut self) -> u64 {
        let t = self.k.spawn();
        assert_eq!(self.k.set_task_passive(&self.auth, t, true), SysResult::Ok(0));
        t
    }

    fn signal(&mut self) {
        assert_eq!(self.k.signal(self.signaller, &self.signal), SysResult::Ok(0));
    }

    fn bind_task(&mut self, t: u64) {
        assert_eq!(self.k.bind_notification(&self.k.sealed_task_cap(t, Rights::WRITE), &self.wait), SysResult::Ok(0));
    }
}

/// **A passive task bound to the notification runs on the notification's context after a signal, and gives it back when it waits again.** Before the signal the task has no time
/// and is never dispatched. The signal lends it the context (HOLDER the task, no owner); it is dispatched; collecting the pending word keeps the context; waiting with nothing
/// pending blocks and returns the context; a second signal lends it again. Planted faults: no lend at the signal (the bound task); no return when the task waits.
#[test]
fn a_signal_lends_the_notifications_context_to_the_passive_bound_task_and_waiting_again_returns_it() {
    let mut w = world();
    let t = w.passive();
    w.bind_task(t);
    let sid = w.ctx(2, 5);
    assert_eq!((w.k.sched_context_holder(sid), w.k.sched_context_owner(sid), w.k.sched_context_notification(sid)), (None, None, Some(w.n)));
    assert_eq!(who_runs(w.k.schedule_2tier()), None, "a passive task with no context is never dispatched");
    w.signal();
    assert_eq!((w.k.sched_context_holder(sid), w.k.sched_context_owner(sid)), (Some(t), None), "lent, not owned");
    assert_eq!(w.k.sched_context_of_task(t), Some(sid));
    assert_eq!(who_runs(w.k.schedule_2tier()), Some(t), "it runs on the notification's context");
    assert_eq!(w.k.wait(t, &w.wait), SysResult::Ok(1), "the pending word is collected and the task keeps running on the context");
    assert_eq!(w.k.sched_context_holder(sid), Some(t));
    assert_eq!(w.k.wait(t, &w.wait), SysResult::WouldBlock);
    assert_eq!((w.k.sched_context_holder(sid), w.k.sched_context_of_task(t)), (None, None), "waiting again returns the context");
    assert_eq!(who_runs(w.k.schedule_2tier()), None);
    w.signal();
    assert_eq!(w.k.sched_context_holder(sid), Some(t), "the next signal lends it again");
    assert_eq!(who_runs(w.k.schedule_2tier()), Some(t));
}

/// **A passive WAITER (not bound) is lent the context too.** Planted fault: no lend for the waiter the signal pops.
#[test]
fn a_passive_waiter_is_lent_the_context_when_a_signal_wakes_it() {
    let mut w = world();
    let t = w.passive();
    let sid = w.ctx(2, 5);
    assert_eq!(w.k.wait(t, &w.wait), SysResult::WouldBlock);
    assert_eq!(who_runs(w.k.schedule_2tier()), None);
    w.signal();
    assert_eq!(w.k.sched_context_holder(sid), Some(t));
    assert_eq!(who_runs(w.k.schedule_2tier()), Some(t));
}

/// **The task is charged to, and throttled by, the notification's context.** Budget 2 per period 5: dispatched twice, then idle (while it still holds the context), and runs
/// again once the first spent ticks return, at 5. Planted faults: the context is not recorded as the task's (`sc_of`), so it is never eligible; the charge is dropped.
#[test]
fn the_woken_task_is_throttled_by_the_notifications_budget() {
    let mut w = world();
    let t = w.passive();
    w.bind_task(t);
    let sid = w.ctx(2, 5);
    w.signal();
    assert_eq!(who_runs(w.k.schedule_2tier()), Some(t));
    assert_eq!(who_runs(w.k.schedule_2tier()), Some(t));
    assert_eq!(who_runs(w.k.schedule_2tier()), None, "the context's budget is spent");
    assert_eq!(w.k.sched_context_holder(sid), Some(t), "it still holds the context: throttled, not returned");
    w.k.sched_context_advance(4);
    assert_eq!(who_runs(w.k.schedule_2tier()), None, "tick 4: nothing has returned");
    w.k.sched_context_advance(1);
    assert_eq!(who_runs(w.k.schedule_2tier()), Some(t), "tick 5: the first spent ticks are back");
}

/// **An ACTIVE task is not lent the context.** A woken task that is not passive keeps running on its own terms (unthrottled), and the notification's context stays free. Planted
/// fault: the passive check is dropped.
#[test]
fn an_active_task_is_never_lent_the_notifications_context() {
    let mut w = world();
    let t = w.k.spawn();
    w.bind_task(t);
    let sid = w.ctx(2, 5);
    w.signal();
    assert_eq!((w.k.sched_context_holder(sid), w.k.sched_context_of_task(t)), (None, None));
    assert_eq!(who_runs(w.k.schedule_2tier()), Some(t));
}

/// **A task that already runs on a context is not lent a second one** (its own, or one a call donated). Planted fault: the "runs on none" check is dropped (the task's own context is
/// replaced).
#[test]
fn a_task_that_already_has_a_context_keeps_it() {
    let mut w = world();
    let t = w.passive();
    w.bind_task(t);
    let own = w.k.create_sched_context(&w.auth, 3, 10).expect("its own");
    w.k.bind_sched_context(&own, &w.k.sealed_task_cap(t, Rights::WRITE)).expect("bound");
    let ntfn_ctx = w.ctx(2, 5);
    w.signal();
    assert_eq!(w.k.sched_context_holder(ntfn_ctx), None);
    assert_eq!(w.k.sched_context_of_task(t), Some(own.object()), "still its own");
}

/// **One context is lent to one task.** Two passive waiters, two signals: the first wakes (and is lent the context), the second wakes the other but the context is held, so that one
/// gets none and is never dispatched, even after the first gives it back (no retroactive donation: it needs a signal of its own). Planted fault: the "free" check is dropped (the
/// second signal takes the context from the first).
#[test]
fn the_context_is_lent_to_one_task_at_a_time() {
    let mut w = world();
    let (t1, t2) = (w.passive(), w.passive());
    let sid = w.ctx(4, 10);
    assert_eq!(w.k.wait(t1, &w.wait), SysResult::WouldBlock);
    assert_eq!(w.k.wait(t2, &w.wait), SysResult::WouldBlock);
    w.signal();
    assert_eq!(w.k.sched_context_holder(sid), Some(t1));
    w.signal();
    assert_eq!(w.k.sched_context_holder(sid), Some(t1), "the held context is not taken");
    assert_eq!(w.k.sched_context_of_task(t2), None);
    for _ in 0..2 {
        assert_eq!(who_runs(w.k.schedule_2tier()), Some(t1), "only the holder runs");
    }
    assert_eq!(w.k.wait(t1, &w.wait), SysResult::Ok(1));
    assert_eq!(w.k.wait(t1, &w.wait), SysResult::WouldBlock);
    assert_eq!(w.k.sched_context_holder(sid), None);
    assert_eq!(w.k.sched_context_of_task(t2), None, "no retroactive donation");
    assert_eq!(who_runs(w.k.schedule_2tier()), None);
}

/// **A task that exits while it holds the context gives it back.** The context stays bound to its notification, free for the next woken task. Planted fault: the settle at exit does
/// not release it (the dead task keeps holding it and nobody can be lent it).
#[test]
fn a_task_that_exits_while_holding_the_context_returns_it() {
    let mut w = world();
    let (t1, t2) = (w.passive(), w.passive());
    let sid = w.ctx(2, 5);
    assert_eq!(w.k.wait(t1, &w.wait), SysResult::WouldBlock);
    w.signal();
    assert_eq!(w.k.sched_context_holder(sid), Some(t1));
    exit_task(&mut w.k, t1);
    assert!(w.k.sched_context_exists(sid), "the context outlives the task");
    assert_eq!((w.k.sched_context_holder(sid), w.k.sched_context_notification(sid)), (None, Some(w.n)));
    assert_eq!(w.k.wait(t2, &w.wait), SysResult::Ok(1), "the word t1 never collected");
    assert_eq!(w.k.wait(t2, &w.wait), SysResult::WouldBlock);
    w.signal();
    assert_eq!(w.k.sched_context_holder(sid), Some(t2), "free for the next woken task");
}

/// **The binding is checked.** Without the schedule authority: Denied. A context that is unknown, bound to a task (owner), or already bound to a notification, a notification that is
/// unknown, or one that already has a context: Invalid, and nothing changes. Planted faults: the authority check; the owner/holder check; the "already has a notification" check; the
/// notification-has-a-context check; the notification-exists check.
#[test]
fn binding_a_context_to_a_notification_is_checked() {
    let mut w = world();
    let not_auth = w.k.sealed_task_cap(w.signaller, Rights::WRITE);
    let sc = w.k.create_sched_context(&w.auth, 2, 5).expect("ctx");
    let sid = sc.object();
    assert_eq!(w.k.bind_sched_context_notification(&not_auth, sid, w.n), SysResult::Denied, "no schedule authority");
    assert_eq!(w.k.sched_context_notification(sid), None);
    assert_eq!(w.k.bind_sched_context_notification(&w.auth, sid, w.n + 1000), SysResult::Invalid, "no such notification");
    assert_eq!(w.k.bind_sched_context_notification(&w.auth, sid | 0xdead_0000, w.n), SysResult::Invalid, "no such context");
    // a context bound to a task is its owner's, not a notification's
    let t = w.k.spawn();
    w.k.bind_sched_context(&sc, &w.k.sealed_task_cap(t, Rights::WRITE)).expect("bound to a task");
    assert_eq!(w.k.bind_sched_context_notification(&w.auth, sid, w.n), SysResult::Invalid, "owned by a task");
    // a free context binds once, to one notification
    let free = w.k.create_sched_context(&w.auth, 2, 5).expect("ctx").object();
    let n2 = w.k.create_notification();
    assert_eq!(w.k.bind_sched_context_notification(&w.auth, free, w.n), SysResult::Ok(0));
    assert_eq!(w.k.bind_sched_context_notification(&w.auth, free, n2), SysResult::Invalid, "already bound to a notification");
    assert_eq!(w.k.sched_context_notification(free), Some(w.n), "unchanged");
    // a notification takes one context
    let other = w.k.create_sched_context(&w.auth, 2, 5).expect("ctx").object();
    assert_eq!(w.k.bind_sched_context_notification(&w.auth, other, w.n), SysResult::Invalid, "the notification already has a context");
    assert_eq!(w.k.bind_sched_context_notification(&w.auth, other, n2), SysResult::Ok(0), "another notification is fine");
}

/// **An interrupt line bound to the notification lends the context too** (the hardware path: `irq_fired` raises the notification). Planted fault: as for the lend at the signal.
#[test]
fn an_interrupt_bound_to_the_notification_lends_the_context_to_the_passive_driver() {
    let mut w = world();
    let t = w.passive();
    w.bind_task(t);
    let sid = w.ctx(2, 5);
    let line_cap = w.k.sealed_irq_cap(11, Rights::WRITE);
    assert_eq!(w.k.bind_irq(&line_cap, &w.signal), SysResult::Ok(0));
    assert_eq!(who_runs(w.k.schedule_2tier()), None);
    assert!(w.k.irq_fired(11));
    assert_eq!(w.k.sched_context_holder(sid), Some(t));
    assert_eq!(who_runs(w.k.schedule_2tier()), Some(t));
}

/// **Destroying the notification releases its context** from whoever runs on it, and unbinds it. Planted fault: the destroy does not release it.
#[test]
fn destroying_the_notification_releases_the_context() {
    let mut k = kernel();
    let t = k.spawn();
    let ut = k.create_root_untyped(16).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    let slot = (1u64 << 3, 7u8);
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 0), Ok(()));
    let n = k.cs_lookup(t, slot.0, slot.1).unwrap().unwrap().object;
    let sid = k.create_sched_context(&auth, 2, 5).expect("ctx").object();
    assert_eq!(k.bind_sched_context_notification(&auth, sid, n), SysResult::Ok(0));
    let tp = k.spawn();
    assert_eq!(k.set_task_passive(&auth, tp, true), SysResult::Ok(0));
    let (wait, signal) = (k.sealed_wait_cap(n), k.sealed_signal_cap(n, 1).expect("signal"));
    assert_eq!(k.wait(tp, &wait), SysResult::WouldBlock);
    assert_eq!(k.signal(t, &signal), SysResult::Ok(0));
    assert_eq!(k.sched_context_holder(sid), Some(tp));
    assert_eq!(k.cs_delete(t, slot), Ok(()));
    assert_eq!(k.notification_word(n), None, "the notification is destroyed");
    assert_eq!((k.sched_context_holder(sid), k.sched_context_notification(sid), k.sched_context_of_task(tp)), (None, None, None));
    assert!(k.sched_context_exists(sid));
}

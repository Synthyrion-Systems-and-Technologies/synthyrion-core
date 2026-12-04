// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F10 SchedControl: CPU time is an AUTHORITY** (lane SMP+SCHED, 2026-10-29). In seL4 a scheduling context is retyped empty and given a budget only through the per-core
//! `SchedControl` capability (`SchedControl_Configure`). Here a holder of untyped memory could retype a context with ANY budget and period: whoever had memory could grant
//! itself CPU time. Now, once object creation is sealed, a retype makes an UNCONFIGURED context (budget and period 0: it grants no time), and the one way to give it time is
//! `configure_sched_context` / gate selector 101, which needs the schedule authority with WRITE (this kernel's SchedControl: the same capability that installs a partition
//! schedule). Per-core configuration under SMP (seL4 has one SchedControl per core) is not part of this unit.
//!
//! Strength: HOST-TESTED. Planted faults (`90_support/parity/sel4test/plants_sched_control.py`): the seal does not refuse a configured retype; configure skips the authority
//! check; the gate row skips it; an unconfigured context grants time.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{Kernel, ObjError, RetypeKind};

fn sealed_kernel() -> (Kernel, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.schedcontrol.01synt.microkernel.schedcontrol.01");
    let ut = k.create_root_untyped(24).expect("a region");
    assert_eq!(k.seal_object_creation(&k.sealed_spawn_cap(Rights::WRITE)), Ok(()));
    (k, ut)
}

/// **After the seal a retype cannot grant CPU time**: a configured retype is DENIED and charges nothing; an unconfigured one is made and grants no time to a task bound to it.
/// Planted faults: the seal does not refuse a configured retype / an unconfigured context grants time -> this goes RED.
#[test]
fn after_the_seal_a_retyped_scheduling_context_is_unconfigured_and_grants_no_time() {
    let (mut k, ut) = sealed_kernel();
    let free = k.untyped_free_frames(&ut);
    assert_eq!(k.retype(&ut, RetypeKind::SchedContext { budget: 5, period: 10 }, 1), Err(ObjError::Denied), "a budget without the SchedControl");
    assert_eq!(k.retype(&ut, RetypeKind::SchedContext { budget: 10, period: 10 }, 1), Err(ObjError::Denied), "even a full one");
    assert_eq!(k.untyped_free_frames(&ut), free, "the refusals charged nothing");
    assert_eq!(k.retype(&ut, RetypeKind::SchedContext { budget: 0, period: 5 }, 1), Err(ObjError::Denied), "a half-configured one is a configured one");
    let obj = k.retype(&ut, RetypeKind::SchedContext { budget: 0, period: 0 }, 1).expect("an unconfigured context").remove(0);
    let sc = k.sched_context_cap(&obj).expect("its capability");
    let t = k.retype(&ut, RetypeKind::Task, 1).expect("a task").remove(0);
    let tid = k.retyped_task_id(&t).expect("its id");
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(tid, Rights::WRITE)), Ok(()));
    let sid = k.sched_context_of_task(tid).expect("bound");
    assert!(!k.sched_context_configured(sid));
    assert_eq!(k.sched_context_remaining(tid), Some(0), "an unconfigured context grants no time");
    k.sched_context_advance(1000);
    assert_eq!(k.sched_context_remaining(tid), Some(0), "not even later");
}

/// **Configuring needs the schedule authority with WRITE** (the SchedControl): without it, with READ only, with another kernel's capability, or with a capability of another kind,
/// DENIED and nothing changes; a bad budget or period INVALID; with it, the context grants exactly its budget, and a reconfigure restarts the refills.
/// Planted fault: configure skips the authority check -> this goes RED.
#[test]
fn configuring_a_scheduling_context_needs_the_schedule_authority() {
    let (mut k, ut) = sealed_kernel();
    let obj = k.retype(&ut, RetypeKind::SchedContext { budget: 0, period: 0 }, 1).expect("an unconfigured context").remove(0);
    let sc = k.sched_context_cap(&obj).expect("its capability");
    let t = k.retype(&ut, RetypeKind::Task, 1).expect("a task").remove(0);
    let tid = k.retyped_task_id(&t).expect("its id");
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(tid, Rights::WRITE)), Ok(()));
    let sid = k.sched_context_of_task(tid).expect("bound");
    let other = Kernel::with_secret(*b"synt.microkernel.schedcontrol.02synt.microkernel.schedcontrol.02");
    let refused = [
        ("no authority: the context's own capability", sc),
        ("READ only", k.sealed_schedule_cap(Rights::READ)),
        ("another kernel's schedule authority", other.sealed_schedule_cap(Rights::WRITE)),
        ("a capability of another object", k.sealed_task_cap(tid, Rights::WRITE)),
        ("the spawn authority", k.sealed_spawn_cap(Rights::WRITE)),
    ];
    for (what, ctl) in refused {
        assert_eq!(k.configure_sched_context(&ctl, &sc, 3, 10), Err(ObjError::Denied), "{what}");
        assert!(!k.sched_context_configured(sid), "{what}: nothing changed");
        assert_eq!(k.sched_context_remaining(tid), Some(0), "{what}: no time granted");
    }
    let ctl = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.configure_sched_context(&ctl, &sc, 0, 10), Err(ObjError::Invalid), "budget 0");
    assert_eq!(k.configure_sched_context(&ctl, &sc, 11, 10), Err(ObjError::Invalid), "a budget above the period");
    assert_eq!(k.configure_sched_context(&ctl, &sc, 3, 0), Err(ObjError::Invalid), "period 0");
    assert!(!k.sched_context_configured(sid));
    assert_eq!(k.configure_sched_context(&ctl, &sc, 3, 10), Ok(()));
    assert!(k.sched_context_configured(sid));
    assert_eq!(k.sched_context_remaining(tid), Some(3), "the context grants exactly its budget");
    assert_eq!(k.sched_context_holder(sid), Some(tid), "the binding is kept");
    assert_eq!(k.configure_sched_context(&ctl, &sc, 7, 8), Ok(()), "a reconfigure");
    assert_eq!(k.sched_context_remaining(tid), Some(7), "the refills restart full at the new budget");
    assert_eq!(k.configure_sched_context(&ctl, &k.sealed_task_cap(tid, Rights::WRITE), 1, 2), Err(ObjError::Denied), "the target must be a scheduling context");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F10 consumed time** (lane SMP+SCHED, 2026-10-30; seL4 MCS `SchedContext_Consumed`): a scheduling context counts the dispatches charged to it, and the holder of the context
//! capability (WRITE) reads the count, which then starts again from zero (`sched_context_consumed`, gate selector 104). The count is a guarded scalar of the context record
//! (self-heal word 2), so a flipped bit is caught like the budget.
//!
//! Strength: HOST-TESTED. Planted faults (`90_support/parity/sel4test/plants_sched_consumed.py`): a charge is not counted; the read does not reset; a READ-only capability is
//! accepted.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_caps::Rights;
use microkernel::{Kernel, ObjError};

/// **Every charged dispatch is counted; the read returns the count and resets it; a throttled tick is not consumed; a READ-only or foreign capability is refused.**
/// Planted faults: no count / no reset / READ accepted -> this goes RED.
#[test]
fn a_scheduling_context_counts_what_it_consumed_and_the_read_resets_it() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.sc.consumed.001synt.microkernel.sc.consumed.001");
    let (t, other) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sc = k.create_sched_context(&auth, 3, 10).expect("a context");
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(t, Rights::WRITE)), Ok(()));
    assert_eq!(k.sched_context_consumed(&sc), Ok(0), "nothing consumed yet");
    let mut runs = 0u64;
    for _ in 0..20 {
        if k.schedule() == Some(t) {
            runs += 1;
        }
    }
    assert_eq!(runs, 3, "the budget");
    assert_eq!(k.sched_context_consumed(&sc), Ok(3), "every charged dispatch was counted, and throttled ticks were not");
    assert_eq!(k.sched_context_consumed(&sc), Ok(0), "the read reset the count");
    k.sched_context_advance(10);
    let mut again = 0u64;
    for _ in 0..4 {
        if k.schedule() == Some(t) {
            again += 1;
        }
    }
    assert!(again > 0);
    assert_eq!(k.sched_context_consumed(&sc), Ok(again), "counted from the reset");
    assert_eq!(k.sched_context_consumed(&sc.attenuate(Rights::READ)), Err(ObjError::Denied), "the read resets: it needs WRITE");
    assert_eq!(k.sched_context_consumed(&k.sealed_task_cap(other, Rights::WRITE)), Err(ObjError::Denied), "not a context");
    let foreign = Kernel::with_secret(*b"synt.microkernel.sc.consumed.002synt.microkernel.sc.consumed.002").sealed_task_cap(sc.object(), Rights::WRITE);
    assert_eq!(k.sched_context_consumed(&foreign), Err(ObjError::Denied), "another kernel's capability");
}

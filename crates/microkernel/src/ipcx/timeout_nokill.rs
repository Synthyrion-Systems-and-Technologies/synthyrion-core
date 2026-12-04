// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 WCET-SCHED (WCET-TIMEOUT-NOKILL-1): a timeout report that cannot be recorded must not retire the task. TEST-ONLY file (`#[cfg(test)] mod timeout_nokill;` in the parent): it needs the
//! private reply-id counter (`KernelX::last_reply`) to spend the sequence, which no public call can do in a test run (2^31 faults).
//! Planted fault (`plant_f29_timeout_kills_on_unrecordable`): the old retire on a failed record -> this goes RED.
use super::*;
use synthyrion_caps::Rights;

#[test]
#[allow(deprecated)] // two plain first-party tasks on a kernel that is never booted: the ungated spawn is the setup this test needs (as in the other lib tests); it is not under test
fn a_timeout_whose_report_cannot_be_recorded_throttles_the_task_and_never_kills_it() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.timeout.nokill1synt.microkernel.timeout.nokill1");
    let (t, h) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sc = k.create_sched_context(&auth, 1, 100).expect("a context");
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(t, Rights::WRITE)), Ok(()));
    assert_eq!(k.set_timeout_handler(&k.sealed_task_cap(t, Rights::WRITE), &k.sealed_endpoint_cap(h, Rights::WRITE)), SysResult::Ok(0));
    while k.schedule() != Some(t) {}
    // the exhausting dispatch is done and the next decision owes a report; the reply-id sequence is spent, so the report cannot be recorded
    k.x.last_reply = (1u64 << 31) - 1;
    for _ in 0..6 {
        let _ = k.schedule();
    }
    assert_eq!(k.task_count(), 2, "the task is alive: a timeout never kills");
    assert_eq!(k.faulted(t), None, "and no report was recorded");
    assert!(k.tasks.get(&t).is_some_and(|task| task.ipc_call(&k.spaces.obj_ram).reply.is_none()), "no reply slot was left behind");
}

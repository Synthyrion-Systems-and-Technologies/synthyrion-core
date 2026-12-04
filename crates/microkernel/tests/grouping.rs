// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `microkernel` composing `synthyrion_abi` (syscalls) + `synthyrion_caps` (capability model) into the
//! secure dispatch subsystem. Multiple tasks, capability-gated IPC, and the stride scheduler picking who runs
//! — the microkernel's whole reason for being: authority is a capability and every syscall is checked against
//! it before it runs.
// Predates M-3 and exercises the RETAINED compat spawns on purpose — the deprecated path's only
// coverage. Scoped allow, with the reason, per the deprecation notice's own instruction.
#![allow(deprecated)]

use synthyrion_abi::{Request, Syscall, SysResult};
use synthyrion_caps::Rights;
use microkernel::Kernel;

#[test]
fn capability_gated_ipc_across_scheduled_tasks() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let sender = k.spawn_weighted(2);
    let receiver = k.spawn_weighted(1);

    // An insufficient-rights cap (READ) for the receiver is refused for a Send...
    let ro = Kernel::endpoint_cap(receiver, Rights::READ);
    assert_eq!(
        k.syscall(sender, Request { call: Syscall::Send, cap: ro, args: [7, 0, 0, 0] }),
        SysResult::Denied,
        "Send needs WRITE authority"
    );

    // ...while the correctly-righted cap for the receiver works.
    let wr = Kernel::endpoint_cap(receiver, Rights::WRITE);
    assert_eq!(
        k.syscall(sender, Request { call: Syscall::Send, cap: wr, args: [7, 0, 0, 0] }),
        SysResult::Ok(0)
    );

    // The weighted stride scheduler still picks a runnable task.
    assert!(k.schedule().is_some(), "a task is scheduled to run");
}

// TIER 3 — GROUPING: the whole two-tier hierarchy — `synthyrion_sched_rt` admission + microkernel dispatch +
// best-effort fill. Proves the hard guarantee precisely: best-effort runs ONLY when no admitted real-time
// task is runnable, and an RT wake instantly reclaims the CPU from best-effort.
use synthyrion_sched_rt::{edf_schedulable, RtTask};
use microkernel::Dispatch;

#[test]
fn best_effort_runs_only_when_no_realtime_is_runnable() {
    let set = [RtTask::unbacked(1, 8, 2), RtTask::unbacked(2, 16, 4)];
    assert!(edf_schedulable(&set).is_ok());

    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let be = k.spawn();
    let r1 = k.spawn_rt(8, 6);
    let r2 = k.spawn_rt(16, 12);

    // Phase 1: both RT runnable -> every dispatch is real-time; best-effort is (correctly) starved.
    for _ in 0..6 {
        let d = k.schedule_2tier();
        assert!(matches!(d, Dispatch::RealTime(_)), "an RT task is runnable, so the RT tier always wins");
        if let Dispatch::RealTime(id) = d {
            k.release_next_job(id); // job completes, next period released
        }
    }
    // Phase 2: block both RT tasks -> best-effort finally gets the spare cycles.
    k.set_blocked(r1);
    k.set_blocked(r2);
    assert_eq!(k.schedule_2tier(), Dispatch::BestEffort(be), "no RT runnable -> best-effort fills the gap");
    // Phase 3: wake one RT -> it immediately reclaims the CPU from best-effort.
    k.set_runnable(r1);
    assert_eq!(k.schedule_2tier(), Dispatch::RealTime(r1), "an RT wake preempts best-effort at once");
    let _ = r2;
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `microkernel` wired to `synthyrion_abi` (the syscall ABI). A syscall is an `synthyrion_abi::Request`
//! carrying a capability; the microkernel dispatches it and returns a `SysResult`. Proves the dispatch path
//! honours the ABI — a Send with a WRITE cap succeeds, the same call with a READ-only cap is Denied.
// Predates M-3 and exercises the RETAINED compat spawns on purpose — the deprecated path's only
// coverage. Scoped allow, with the reason, per the deprecation notice's own instruction.
#![allow(deprecated)]

use synthyrion_abi::{Request, Syscall, SysResult};
use synthyrion_caps::Rights;
use microkernel::Kernel;

#[test]
fn the_syscall_dispatch_honours_the_abi_capability() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let a = k.spawn();
    let b = k.spawn();

    // A read-only endpoint cap cannot Send.
    let ro = Kernel::endpoint_cap(b, Rights::READ);
    assert_eq!(k.syscall(a, Request { call: Syscall::Send, cap: ro, args: [42, 0, 0, 0] }), SysResult::Denied);

    // A WRITE cap can.
    let wr = Kernel::endpoint_cap(b, Rights::WRITE);
    assert_eq!(k.syscall(a, Request { call: Syscall::Send, cap: wr, args: [42, 0, 0, 0] }), SysResult::Ok(0));
}

// TIER 2 — CONNECTION: the microkernel's real-time tier wired to `synthyrion_sched_rt` admission. Only a set that
// PROVES schedulable is admitted; the microkernel then dispatches it by the SAME EDF decision the
// schedulability proof assumes — so admission and dispatch cannot disagree.
use synthyrion_sched_rt::{edf_schedulable, RtTask};
use microkernel::Dispatch;

#[test]
fn an_edf_admitted_set_is_dispatched_by_deadline() {
    // Prove the RT set is schedulable BEFORE admitting it (U = 0.30 + 0.25 = 0.55 < 1.0).
    let set = [RtTask::unbacked(1, 10, 3), RtTask::unbacked(2, 20, 5)];
    assert!(edf_schedulable(&set).is_ok(), "admit only a provably-schedulable set");

    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let _bg = k.spawn(); // a best-effort task that must never preempt the admitted RT tier
    let a = k.spawn_rt(10, 8); // earlier deadline
    let b = k.spawn_rt(20, 15); // later deadline

    // EDF: earliest deadline first, and best-effort never in front of an admitted RT task.
    assert_eq!(k.schedule_2tier(), Dispatch::RealTime(a));
    k.set_blocked(a);
    assert_eq!(k.schedule_2tier(), Dispatch::RealTime(b), "next RT by deadline — still ahead of best-effort");
}

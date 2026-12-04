// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER 3 — GROUPING: `synthyrion_abi` as the contract between `synthyrion_caps` (authority) and `microkernel` (dispatch).
//! The SAME Request, checked by the ABI's stateless `authorize` and executed by the kernel's `syscall`, must
//! reach the SAME verdict — proving the ABI is a single source of truth both sides honour.

use synthyrion_appreg::KernelAdmit;
use synthyrion_abi::{authorize, Request, Syscall, SysResult};
use synthyrion_caps::Rights;
use microkernel::Kernel;

#[test]
fn the_abi_verdict_matches_the_kernel_dispatch() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let _a = k.spawn_admitted(&first_party(), 1);
    let target = k.spawn_admitted(&first_party(), 1);

    // Insufficient (READ) cap: both the stateless ABI check and the kernel dispatch deny it.
    let ro = Kernel::endpoint_cap(target, Rights::READ);
    let deny_req = Request { call: Syscall::Send, cap: ro, args: [1, 0, 0, 0] };
    assert_eq!(authorize(&deny_req), SysResult::Denied, "ABI denies");
    assert_eq!(k.syscall(_a, deny_req), SysResult::Denied, "kernel denies the same request");

    // Sufficient (WRITE) cap: the ABI authorizes and the kernel executes.
    let wr = Kernel::endpoint_cap(target, Rights::WRITE);
    let ok_req = Request { call: Syscall::Send, cap: wr, args: [1, 0, 0, 0] };
    assert!(matches!(authorize(&ok_req), SysResult::Ok(_)), "ABI authorizes");
    assert!(matches!(k.syscall(_a, ok_req), SysResult::Ok(_)), "kernel executes the same request");
}

// ══ M-3: THE ADMISSION GATE, ON THE PATH THIS FIXTURE ACTUALLY TAKES ══════════════════════════════
//
// These tasks previously came from the ungated `Kernel::spawn`. Its deprecation retains that form
// for "first-party boot tasks (idle, per-CPU workers) that have no artifact to admit" — and a task
// this fixture creates to drive a syscall, an interrupt tick or a forked child is none of those. It
// was a caller reaching for the ungated primitive because the ungated primitive was easier to reach.
//
// `spawn_admitted(&Admitted, weight)` is the sanctioned entry point. Weight `1` is exactly what the
// ungated `spawn` used (it delegates to `spawn_weighted(1)`), so scheduling behaviour is unchanged
// and every claim this file makes still means what it meant. The disposition is FIRST-PARTY and
// UNCONFINED, which is the honest description of a test's own synthetic task.
//
// No new dependency was needed: `microkernel` re-exports the token beside the function demanding it.
fn first_party() -> synthyrion_appreg::Admitted {
    synthyrion_appreg::Admitted::from_grant(synthyrion_admit::fixture::first_party())
}

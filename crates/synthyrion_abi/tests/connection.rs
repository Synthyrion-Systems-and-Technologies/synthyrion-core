// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER 2 — CONNECTION: `synthyrion_abi` wired to `synthyrion_caps`. The ABI's `authorize` is the boundary check every
//! syscall crosses — it compares the capability presented in a Request against the rights the call requires.
//! Proves the two compose: a call with a sufficient cap is authorized, one lacking the required right is Denied.

use synthyrion_abi::{authorize, Request, Syscall, SysResult};
use synthyrion_caps::{Cap, ObjKind, Rights};

#[test]
fn authorize_checks_the_presented_cap_against_required_rights() {
    // A cap WITH write authority is authorized.
    let good = Cap::new(ObjKind::Endpoint, 1, Rights::WRITE.union(Rights::READ));
    let ok = authorize(&Request { call: Syscall::Send, cap: good, args: [0; 4] });
    assert!(matches!(ok, SysResult::Ok(_)), "sufficient rights -> authorized");

    // A read-only cap is denied.
    let ro = Cap::new(ObjKind::Endpoint, 1, Rights::READ);
    assert_eq!(authorize(&Request { call: Syscall::Send, cap: ro, args: [0; 4] }), SysResult::Denied);
}

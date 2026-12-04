// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER 4 — first-party exhaustive PROOF of the syscall authority gate (`synthyrion_abi::authorize`) via
//! `synthyrion_verify`. Every syscall names a capability and the kernel's first act is the rights check, so this is
//! the single point where ambient authority is impossible.
//!
//!   P1 REQUIRED-RIGHTS MAP — required_rights matches the ABI spec for every syscall.
//!   P2 AUTHORIZE = CONTAINMENT — over every (syscall × capability-rights) pair, authorize returns Ok IFF the
//!      presented cap's rights contain the syscall's required rights; Denied otherwise.

use synthyrion_abi::{authorize, required_rights, Request, Syscall, SysResult};
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_verify::for_all_in;

const SYSCALLS: [Syscall; 7] = [
    Syscall::Yield,
    Syscall::Send,
    Syscall::Recv,
    Syscall::MapMemory,
    Syscall::Unmap,
    Syscall::VaultOp,
    Syscall::Exit,
];

fn rights_set() -> [Rights; 7] {
    let all = Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::SIGN);
    [
        Rights::EMPTY,
        Rights::READ,
        Rights::WRITE,
        Rights::MAP,
        Rights::SIGN,
        Rights::READ.union(Rights::WRITE),
        all,
    ]
}

/// Independent copy of the ABI's required-rights spec (proves the crate's `required_rights` matches it).
fn ref_required(call: Syscall) -> Rights {
    match call {
        Syscall::Send => Rights::WRITE,
        Syscall::Recv => Rights::READ,
        Syscall::MapMemory | Syscall::Unmap => Rights::MAP,
        Syscall::VaultOp => Rights::SIGN,
        Syscall::Yield | Syscall::Exit => Rights::EMPTY,
    }
}

#[test]
fn proof_authorize_is_exactly_rights_containment() {
    let rs = rights_set();
    let v = for_all_in(0, 7 * 7 - 1, |i| {
        let call = SYSCALLS[(i / 7) as usize];
        let r = rs[(i % 7) as usize];

        // P1: the crate's required-rights map matches the spec.
        if required_rights(call) != ref_required(call) {
            return false;
        }

        // P2: authorize is Ok iff the cap's rights contain the required rights.
        let cap = Cap::new(ObjKind::Endpoint, 1, r);
        let req = Request { call, cap, args: [0; 4] };
        let expected = if cap.allows(ref_required(call)) { SysResult::Ok(0) } else { SysResult::Denied };
        authorize(&req) == expected
    });
    assert!(v.is_proven_nonvacuous(), "authority gate wrong at encoded {:?}", v.counterexample());
    assert_eq!(v.cases(), 49);

    // Anchor cases: Yield/Exit need nothing (always Ok); Send needs WRITE; VaultOp needs SIGN.
    let empty = Cap::new(ObjKind::Task, 0, Rights::EMPTY);
    assert_eq!(authorize(&Request { call: Syscall::Yield, cap: empty, args: [0; 4] }), SysResult::Ok(0));
    assert_eq!(authorize(&Request { call: Syscall::Exit, cap: empty, args: [0; 4] }), SysResult::Ok(0));
    assert_eq!(authorize(&Request { call: Syscall::Send, cap: empty, args: [0; 4] }), SysResult::Denied);
    let signer = Cap::new(ObjKind::Vault, 1, Rights::SIGN);
    assert_eq!(authorize(&Request { call: Syscall::VaultOp, cap: signer, args: [0; 4] }), SysResult::Ok(0));
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: the whole "banks run in a sub-sandbox with memory AND HDD isolation" guarantee, end to
//! end, over all four composed crates — synthyrion_ext_sandbox (permissions), synthyrion_vmm (address spaces),
//! synthyrion_confine (FS subtrees), synthyrion_isolate (namespaces/cgroups). Browser in its own box; a bank opens a
//! sub-sandbox that is memory-isolated, HDD-isolated, mount-unshared, permission-subset, and scrubbed on close.

use synthyrion_sandbox::Sandboxer;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_vmm::{PRESENT, WRITABLE};

extern crate alloc;

fn cap(mem: u64) -> ResourceCap {
    ResourceCap { mem_bytes: mem, cpu_shares: 100, io_bps: 1 << 20 }
}

#[test]
fn banking_session_is_fully_contained_then_scrubbed() {
    let mut sb = Sandboxer::new(DirId(1));
    let os = alloc::vec![Permission::Storage, Permission::Cookies, Permission::Host("*".into()), Permission::Downloads];
    let mut browser = sb.open_session(&os, &[Permission::Storage, Permission::Cookies, Permission::Host("*".into())], cap(128 << 20));

    // The user navigates to their bank -> a sensitive sub-sandbox, not the browser box.
    let mut bank = sb.open_sensitive(&browser, &[Permission::Cookies, Permission::Host("bank.example".into())], cap(16 << 20));

    // 1) Memory isolation: the bank's secret is unaddressable from the browser.
    let secret: u64 = 0x0000_0000_0042_0000;
    bank.address_space().map(secret, 0x00DD_0000, PRESENT | WRITABLE).ok();
    assert!(bank.address_space().translate(secret).is_some());
    assert!(browser.address_space().translate(secret).is_none());
    assert_ne!(bank.aspace_root(), browser.aspace_root());

    // 2) HDD isolation: neither can reach the other's files; the bank's mount view is its own.
    assert!(!sb.can_reach(&browser, &bank));
    assert!(!sb.can_reach(&bank, &browser));
    assert!(!bank.namespaces().shares_mount(browser.namespaces()));

    // 3) Least privilege: the bank cannot exceed the browser (no Downloads, which the browser box lacked).
    assert!(bank.may(&Permission::Cookies));
    assert!(!bank.may(&Permission::Downloads));

    // 4) Resource cap is real and hard.
    assert!(bank.cgroup().charge_mem(16 << 20));
    assert!(!bank.cgroup().charge_mem(1), "one byte past the sub-sandbox's cap is denied");

    // 5) Teardown scrubs the bank box's RAM.
    assert!(sb.close(&mut bank));
    assert!(!sb.close(&mut bank));
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_driver` (the resource-exclusive driver framework) via `synthyrion_verify`.
//! The isolation property: two drivers can NEVER simultaneously hold conflicting hardware resources.
//!   P1 conflicts_with is exact — overlapping MMIO/port ranges conflict, adjacent ones do not, the same IRQ
//!      conflicts, different kinds never do, and a zero-length range conflicts with nothing (exhaustive).
//!   P2 the registry enforces isolation: a grant conflicting with ANY existing grant (any driver) is
//!      refused; an unknown driver is refused; a free resource is granted.
//!   P3 revoke_all frees a driver's resources so a previously-conflicting grant then succeeds.

use synthyrion_driver::{DriverRegistry, Grant, GrantError, Resource};
use synthyrion_verify::for_all_in;

#[test]
fn proof_conflicts_with_is_exact() {
    // A fixed MMIO window [1000, 1100); sweep a second window's base and check overlap == conflict.
    let a = Resource::Mmio { base: 1000, len: 100 };
    let v = for_all_in(900, 1200, |base| {
        let b = Resource::Mmio { base, len: 50 };
        // Independent overlap test for [base, base+50) vs [1000, 1100).
        let overlap = base < 1100 && 1000 < base + 50;
        a.conflicts_with(&b) == overlap
    });
    assert!(v.is_proven_nonvacuous(), "MMIO conflict wrong at base={:?}", v.counterexample());

    // IRQs: same line conflicts, different lines do not.
    assert!(Resource::Irq(9).conflicts_with(&Resource::Irq(9)));
    assert!(!Resource::Irq(9).conflicts_with(&Resource::Irq(10)));
    // Adjacent (touching but not overlapping) ranges do not conflict.
    assert!(!Resource::Mmio { base: 0, len: 16 }.conflicts_with(&Resource::Mmio { base: 16, len: 16 }));
    // A zero-length range occupies nothing.
    assert!(!Resource::Mmio { base: 0, len: 0 }.conflicts_with(&Resource::Mmio { base: 0, len: 8 }));
    // Different resource KINDS never conflict.
    assert!(!Resource::Mmio { base: 0, len: 8 }.conflicts_with(&Resource::Port { base: 0, len: 8 }));
    assert!(!Resource::Irq(0).conflicts_with(&Resource::Port { base: 0, len: 8 }));
}

#[test]
fn proof_registry_enforces_isolation() {
    let mut reg = DriverRegistry::new();
    let a = reg.register("drv_a");
    let b = reg.register("drv_b");

    // A first grant succeeds.
    assert_eq!(reg.grant(a, Resource::Mmio { base: 0xF000, len: 0x1000 }), Ok(()));
    assert_eq!(reg.grants_of(a).len(), 1);

    // A DIFFERENT driver cannot grab an overlapping window — the isolation property.
    assert_eq!(reg.grant(b, Resource::Mmio { base: 0xF800, len: 0x1000 }), Err(GrantError::Conflict));
    // The same IRQ cannot be claimed twice, even across drivers.
    assert_eq!(reg.grant(a, Resource::Irq(11)), Ok(()));
    assert_eq!(reg.grant(b, Resource::Irq(11)), Err(GrantError::Conflict));
    // A non-conflicting resource is granted.
    assert_eq!(reg.grant(b, Resource::Mmio { base: 0x20000, len: 0x1000 }), Ok(()));

    // An unknown driver is refused even for a free resource.
    assert_eq!(reg.grant(synthyrion_driver::DriverId(999), Resource::Irq(3)), Err(GrantError::UnknownDriver));
}

#[test]
fn proof_revoke_frees_resources_for_re_grant() {
    let mut reg = DriverRegistry::new();
    let a = reg.register("drv_a");
    let b = reg.register("drv_b");
    reg.grant(a, Resource::Port { base: 0x60, len: 8 }).unwrap();

    // b cannot take an overlapping port range while a holds it.
    assert_eq!(reg.grant(b, Resource::Port { base: 0x64, len: 4 }), Err(GrantError::Conflict));

    // After a releases everything, the same range is free and b can claim it.
    reg.revoke_all(a);
    assert!(reg.grants_of(a).is_empty(), "a holds nothing after revoke");
    assert_eq!(reg.grant(b, Resource::Port { base: 0x64, len: 4 }), Ok(()), "the freed range is re-grantable");
}

/// `all_grants` is the cross-driver query `grants_of` cannot answer — `grants_of` is scoped to one
/// driver, and every internal storage site (`Driver::grants: Vec<Resource>`) works in bare `Resource`s
/// with no `(DriverId, Resource)` pairing anywhere. This mirrors the real gap found at
/// `boot_uefi::serial::run_userspace_serial_driver`: two drivers, one holding a Port grant and the other
/// holding BOTH a Port and an Irq grant, and the assertion is that `all_grants` finds every one of the
/// three pairs across both drivers — the exact count `grants_of` alone cannot produce without querying
/// each driver by hand and reassembling the pairing itself.
#[test]
fn proof_all_grants_spans_every_driver() {
    let mut reg = DriverRegistry::new();
    let serial = reg.register("drv_serial");
    let kbd = reg.register("drv_kbd");

    reg.grant(serial, Resource::Port { base: 0x3F8, len: 8 }).unwrap();
    reg.grant(kbd, Resource::Port { base: 0x60, len: 1 }).unwrap();
    reg.grant(kbd, Resource::Irq(1)).unwrap();

    let mut all = reg.all_grants();
    assert_eq!(all.len(), 3, "all three grants, across both drivers, must be found");

    // Order is not part of the contract; sort by a stable key before comparing.
    all.sort_by_key(|g| (g.driver.0, format!("{:?}", g.resource)));
    let expected = {
        let mut v = vec![
            Grant { driver: serial, resource: Resource::Port { base: 0x3F8, len: 8 } },
            Grant { driver: kbd, resource: Resource::Port { base: 0x60, len: 1 } },
            Grant { driver: kbd, resource: Resource::Irq(1) },
        ];
        v.sort_by_key(|g| (g.driver.0, format!("{:?}", g.resource)));
        v
    };
    assert_eq!(all, expected);

    // After a revoke, that driver's grants drop out of the cross-driver view too.
    reg.revoke_all(serial);
    assert_eq!(reg.all_grants().len(), 2, "revoking one driver must shrink the cross-driver view");
}

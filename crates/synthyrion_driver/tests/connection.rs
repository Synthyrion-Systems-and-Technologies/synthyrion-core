// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_driver` wired to `synthyrion_pci`. The driver framework grants a PCI device's BAR to
//! one driver and enforces non-overlap — a second driver cannot be granted a conflicting MMIO window over the
//! same device. Proves resource arbitration operates over real enumerated device BARs.

use synthyrion_driver::{DriverRegistry, GrantError, Resource};
use synthyrion_pci::{Bdf, PciBus, PciDevice};

#[test]
fn resource_grants_over_pci_bars_are_exclusive() {
    let mut bus = PciBus::new();
    bus.add(PciDevice {
        bdf: Bdf::new(0, 4, 0).unwrap(), vendor_id: 0x1AF4, device_id: 0x1000,
        class: 0x02, subclass: 0, prog_if: 0, header_type: 0, bars: [0xFC00_0000, 0, 0, 0, 0, 0],
    });
    let dev = *bus.find_by_class(0x02).first().unwrap();
    let base = (dev.bars[0] & !0xF) as u64;

    let mut reg = DriverRegistry::new();
    let a = reg.register("driver-a");
    let b = reg.register("driver-b");

    // Driver a claims the BAR.
    assert!(reg.grant(a, Resource::Mmio { base, len: 0x2000 }).is_ok());
    // Driver b cannot claim an overlapping window over the same device memory.
    assert!(reg.grant(b, Resource::Mmio { base: base + 0x1000, len: 0x2000 }).is_err(),
        "overlapping MMIO grant is refused");
    // A disjoint window is fine.
    assert!(reg.grant(b, Resource::Mmio { base: base + 0x10000, len: 0x1000 }).is_ok());
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// THE NEGATIVE HALF — a refused grant must not move the window it refused to hand over.
//
// The positive half reads three return values (`is_ok`, `is_err`, `is_ok`) and nothing else. The
// crate does have refusal evidence elsewhere, and it is thorough about ONE noun and silent about
// another:
//
//   OWNED, so not re-claimed here — the runtime-verification ledger.
//     `tests/wired_site_proofs.rs:144-145` and `:150-155` assert that a `Conflict` against a live
//     driver AND against a REMOVED one both leave `lifecycle_violations` at `Some(0)` and the state
//     at `live`/`removed`; `:159-160` that an `UnknownDriver` invents no monitor at all. That is
//     the case `src/lib.rs:163-172` argues in prose, and it is genuinely tested.
//
//   NOT OWNED — the grants themselves. Every assertion the crate makes about a grant list after a
//     refusal reads a LENGTH: `tests/proofs.rs:44` (`grants_of(a).len() == 1`, and that is BEFORE
//     the conflict on the next line), `:70` (`is_empty()`), `tests/grouping.rs:23`/`:34`. Nothing
//     anywhere reads a granted resource's BASE or LEN back after a refusal.
//
// THE NOUN ASSERTED HERE: **the resources every driver holds, by CONTENT** — the `base`/`len` pairs
// that decide which physical window a driver may touch. That is the isolation property the crate
// exists for (`src/lib.rs:5`: "the registry guarantees the ISOLATION PROPERTY: no two drivers
// ever hold overlapping resources"), and a count cannot express it: a refusal that RELOCATES the
// holder's window to the requester's coordinates keeps every count identical.
//
// SCOPE CONJUNCTS: channel (the registry), authority (WHICH DRIVER asks — the `UnknownDriver` arm
// asks with a handle that names nobody), right (grant vs. revoke), object (WHICH RESOURCE). Each
// arm violates exactly one. No crypto negative: this crate has no crypto.
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// The resource set the holder is granted, drawn from the real enumerated device where it can be.
fn held_set(bar_base: u64) -> [Resource; 3] {
    [
        Resource::Mmio { base: bar_base, len: 0x2000 },
        Resource::Port { base: 0x60, len: 8 },
        Resource::Irq(11),
    ]
}

/// A disjoint resource set the OTHER driver legitimately holds — it collides with nothing above.
fn disjoint_set(bar_base: u64) -> [Resource; 3] {
    [
        Resource::Mmio { base: bar_base + 0x10_0000, len: 0x1000 },
        Resource::Port { base: 0x2F8, len: 8 },
        Resource::Irq(12),
    ]
}

/// Every colliding request against the held set: for each held resource, the shapes that overlap it.
/// `Irq` has exactly one colliding shape (the same line); the two ranged kinds have five each.
fn colliding_requests(bar_base: u64) -> Vec<(&'static str, Resource)> {
    let mut v: Vec<(&'static str, Resource)> = Vec::new();
    for (name, base, len) in [
        ("mmio/exact", bar_base, 0x2000u64),
        ("mmio/head", bar_base - 0x1000, 0x2000),
        ("mmio/tail", bar_base + 0x1000, 0x2000),
        ("mmio/subset", bar_base + 0x800, 0x800),
        ("mmio/superset", bar_base - 0x4000, 0x10000),
    ] {
        v.push((name, Resource::Mmio { base, len }));
    }
    for (name, base, len) in [
        ("port/exact", 0x60u16, 8u16),
        ("port/head", 0x5C, 8),
        ("port/tail", 0x64, 8),
        ("port/subset", 0x62, 2),
        ("port/superset", 0x50, 0x40),
    ] {
        v.push((name, Resource::Port { base, len }));
    }
    v.push(("irq/same", Resource::Irq(11)));
    v
}

/// The holder's resource set, read back as owned values in order.
fn owned(reg: &DriverRegistry, id: synthyrion_driver::DriverId) -> Vec<Resource> {
    reg.grants_of(id).into_iter().copied().collect()
}

#[test]
fn a_refused_grant_never_relocates_the_window_it_refused_to_hand_over() {
    // The same enumerated device the positive half uses — the BAR is real, not a fixture constant.
    let mut bus = PciBus::new();
    bus.add(PciDevice {
        bdf: Bdf::new(0, 4, 0).unwrap(), vendor_id: 0x1AF4, device_id: 0x1000,
        class: 0x02, subclass: 0, prog_if: 0, header_type: 0, bars: [0xFC00_0000, 0, 0, 0, 0, 0],
    });
    let dev = *bus.find_by_class(0x02).first().unwrap();
    let bar_base = (dev.bars[0] & !0xF) as u64;

    // ── PREMISE: the holder really holds all three, and a collision really is refused. ────────────
    let mut base_reg = DriverRegistry::new();
    let holder = base_reg.register("holder");
    for r in held_set(bar_base) {
        base_reg.grant(holder, r).expect("PREMISE: the fixture's own grants must succeed");
    }
    assert_eq!(owned(&base_reg, holder), held_set(bar_base).to_vec(), "PREMISE: three resources held");
    let intruder = base_reg.register("intruder");
    assert_eq!(
        base_reg.grant(intruder, Resource::Mmio { base: bar_base + 0x1000, len: 0x2000 }),
        Err(GrantError::Conflict),
        "PREMISE: an overlapping window is refused"
    );

    // ── THE CANDIDATE SET, enumerated and disclosed: 11 colliding shapes x 2 requesters (a SECOND
    //    driver, violating OBJECT; and the holder ITSELF re-asking, which is refused for the same
    //    reason against its own grant), plus 11 more asked by a handle that names NOBODY, which
    //    violates AUTHORITY and is refused before the resource is even looked at. ─────────────────
    let shapes = colliding_requests(bar_base);
    assert_eq!(shapes.len(), 11, "DISCLOSED: 5 MMIO overlaps + 5 port overlaps + 1 IRQ line");
    let mut candidates: Vec<(&'static str, Resource, &'static str)> = Vec::new();
    for who in ["intruder", "self", "ghost"] {
        for (name, r) in &shapes {
            candidates.push((name, *r, who));
        }
    }
    assert_eq!(candidates.len(), 33, "DISCLOSED DENOMINATOR: 11 shapes x 3 requesters");

    let mut violations: Vec<String> = Vec::new();
    for (name, req, who) in &candidates {
        // A fresh registry per candidate, so each refusal is tested alone.
        let mut reg = DriverRegistry::new();
        let h = reg.register("holder");
        for r in held_set(bar_base) {
            if reg.grant(h, r).is_err() {
                violations.push(format!("{name}/{who}: the fixture's own grant failed"));
            }
        }
        let other = reg.register("intruder");
        // The intruder is a legitimate driver holding its OWN disjoint resources — without that,
        // "the requester's grants are unchanged" is vacuous, because it has none.
        for r in disjoint_set(bar_base) {
            if reg.grant(other, r).is_err() {
                violations.push(format!("{name}/{who}: the intruder's own disjoint grant failed"));
            }
        }
        let before_h = owned(&reg, h);
        let before_o = owned(&reg, other);
        let asker = match *who {
            "intruder" => other,
            "self" => h,
            _ => synthyrion_driver::DriverId(9999), // names nobody
        };
        let want = if *who == "ghost" { GrantError::UnknownDriver } else { GrantError::Conflict };

        match reg.grant(asker, *req) {
            Ok(()) => {
                violations.push(format!("{name}/{who}: the request was ACCEPTED"));
                continue;
            }
            Err(got) if got != want => {
                violations.push(format!("{name}/{who}: refused as {got:?}, expected {want:?}"));
                continue;
            }
            Err(_) => {}
        }

        // CLAIM 2 — THE CONTENT. Every resource the holder owns is the same resource, in the same
        // order, with the same base and length. A count would be satisfied by a swap.
        let after_h = owned(&reg, h);
        if after_h != before_h {
            violations.push(format!("{name}/{who}: a refused grant relocated the holder's resources {before_h:?} -> {after_h:?}"));
        }
        let after_o = owned(&reg, other);
        if after_o != before_o {
            violations.push(format!("{name}/{who}: a refused grant gave the other driver {after_o:?}"));
        }
        // CLAIM 3 — the registry's population and the isolation property itself.
        if reg.driver_count() != 2 {
            violations.push(format!("{name}/{who}: a refused grant changed the driver count to {}", reg.driver_count()));
        }
        for (i, x) in after_h.iter().enumerate() {
            for y in after_o.iter() {
                if x.conflicts_with(y) {
                    violations.push(format!("{name}/{who}: after the refusal, held resource {i} {x:?} overlaps {y:?}"));
                }
            }
        }
    }
    assert!(
        violations.is_empty(),
        "a REFUSED grant moved a resource it never handed over: {violations:?}"
    );

    // ── CONTROL: a registry that refuses everything would satisfy the sweep. A DISJOINT window of
    //    each kind is still granted, and the holder keeps exactly what it had. ────────────────────
    let mut reg = DriverRegistry::new();
    let h = reg.register("holder");
    for r in held_set(bar_base) {
        reg.grant(h, r).unwrap();
    }
    let other = reg.register("intruder");
    for r in disjoint_set(bar_base) {
        assert_eq!(reg.grant(other, r), Ok(()), "CONTROL: a disjoint claim is granted");
    }
    assert_eq!(owned(&reg, h), held_set(bar_base).to_vec(), "CONTROL: the holder is untouched");
    assert_eq!(owned(&reg, other).len(), 3, "CONTROL: the disjoint claims all landed");
}

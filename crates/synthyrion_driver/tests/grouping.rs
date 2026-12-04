// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_driver` composing `synthyrion_pci` (device) + `synthyrion_irq` (interrupts). A driver claims
//! a device's full resource set (MMIO + IRQ), hooks its ISR and a softirq bottom-half, and on revoke the
//! grants are released. The complete claim/serve/release lifecycle of a device driver, composed.

use synthyrion_driver::{DriverRegistry, Resource};
use synthyrion_irq::{IsrTable, SoftirqQueue};
use synthyrion_pci::{Bdf, PciBus, PciDevice};

#[test]
fn driver_lifecycle_claims_resources_serves_interrupts_then_revokes() {
    let mut bus = PciBus::new();
    bus.add(PciDevice {
        bdf: Bdf::new(0, 5, 0).unwrap(), vendor_id: 0x10EC, device_id: 0x8168,
        class: 0x02, subclass: 0, prog_if: 0, header_type: 0, bars: [0xFEA0_0000, 0, 0, 0, 0, 0],
    });
    let dev = *bus.find_by_class(0x02).first().unwrap();

    let mut reg = DriverRegistry::new();
    let drv = reg.register("nic");
    let line = 10u8;
    reg.grant(drv, Resource::Mmio { base: (dev.bars[0] & !0xF) as u64, len: 0x1000 }).unwrap();
    reg.grant(drv, Resource::Irq(line)).unwrap();
    assert_eq!(reg.grants_of(drv).len(), 2);

    // ISR fires -> schedule a softirq bottom-half to do the heavy RX work off the interrupt.
    let mut isrs = IsrTable::new();
    let mut soft = SoftirqQueue::new();
    isrs.register(32 + line, 0x1234);
    assert!(soft.schedule(0x1234), "bottom-half queued");
    assert_eq!(soft.take(), Some(0x1234));

    // Revoke on teardown.
    reg.revoke_all(drv);
    assert_eq!(reg.grants_of(drv).len(), 0, "all resources released on revoke");
}

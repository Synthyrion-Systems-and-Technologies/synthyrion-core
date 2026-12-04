// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_pci` in the device-bring-up subsystem — `synthyrion_driver` (grants) + `synthyrion_irq` (ISR
//! routing). A full claim: enumerate the device, grant its MMIO BAR and its interrupt line to the driver,
//! and register an ISR for that vector. This is exactly what bringing a NIC online requires, composed.

use synthyrion_driver::{DriverRegistry, Resource};
use synthyrion_irq::IsrTable;
use synthyrion_pci::{Bdf, PciBus, PciDevice};

#[test]
fn bringing_a_device_online_grants_mmio_and_irq_then_hooks_the_isr() {
    let mut bus = PciBus::new();
    bus.add(PciDevice {
        bdf: Bdf::new(0, 3, 0).unwrap(), vendor_id: 0x10EC, device_id: 0x8168,
        class: 0x02, subclass: 0, prog_if: 0, header_type: 0, bars: [0xFEB0_0000, 0, 0, 0, 0, 0],
    });
    let dev = *bus.find_by_class(0x02).first().expect("nic");

    let mut reg = DriverRegistry::new();
    let drv = reg.register("rtl8168");
    let irq_line = 11u8; // the device's interrupt line

    reg.grant(drv, Resource::Mmio { base: (dev.bars[0] & !0xF) as u64, len: 0x1000 }).unwrap();
    reg.grant(drv, Resource::Irq(irq_line)).unwrap();
    assert_eq!(reg.grants_of(drv).len(), 2, "MMIO + IRQ both granted");

    // The IRQ vector (32 + line) gets an ISR.
    let vector = 32 + irq_line;
    let mut isrs = IsrTable::new();
    isrs.register(vector, 0xDEAD_BEEF);
    assert!(isrs.is_registered(vector));
    assert_eq!(isrs.handler(vector), Some(0xDEAD_BEEF), "the device's interrupt is routed to its handler");
}

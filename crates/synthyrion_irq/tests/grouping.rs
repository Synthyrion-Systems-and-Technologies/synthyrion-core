// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_irq` in the full interrupt-delivery subsystem — `synthyrion_pci` (device) + `synthyrion_driver`
//! (grant). A PCI device's interrupt line is granted to its driver, its ISR is registered, and when the
//! interrupt "fires" the top-half schedules a softirq bottom-half that runs later — the split interrupt
//! handling model composed over a real device claim.

use synthyrion_driver::{DriverRegistry, Resource};
use synthyrion_irq::{IsrTable, SoftirqQueue};
use synthyrion_pci::{Bdf, PciBus, PciDevice};

#[test]
fn device_interrupt_drives_top_half_and_bottom_half() {
    // Enumerate a device and grant its IRQ line.
    let mut bus = PciBus::new();
    bus.add(PciDevice {
        bdf: Bdf::new(0, 6, 0).unwrap(), vendor_id: 0x10EC, device_id: 0x8168,
        class: 0x02, subclass: 0, prog_if: 0, header_type: 0, bars: [0xFEB0_0000, 0, 0, 0, 0, 0],
    });
    let _dev = bus.find_by_class(0x02);
    let line = 9u8;
    let mut reg = DriverRegistry::new();
    let drv = reg.register("nic");
    reg.grant(drv, Resource::Irq(line)).unwrap();

    // Register the ISR for the granted vector.
    let vector = 32 + line;
    let mut isrs = IsrTable::new();
    let handler_id = 0x00C0_FFEE;
    isrs.register(vector, handler_id);

    // The interrupt fires: the top-half (ISR) is found and it schedules the bottom-half.
    let mut soft = SoftirqQueue::new();
    let isr = isrs.handler(vector).expect("ISR for the device's vector");
    assert_eq!(isr, handler_id);
    assert!(soft.schedule(isr), "top-half defers heavy work to a softirq");
    assert_eq!(soft.pending(), 1);

    // Later, the softirq runs.
    assert_eq!(soft.take(), Some(handler_id));
    assert!(soft.is_empty(), "bottom-half drained");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_pci` (enumeration) wired to `synthyrion_driver` (resource grants). Enumeration finds
//! a device and its BARs; the driver framework then grants that device's MMIO window to a registered driver.
//! Proves discovery feeds the capability-gated resource model — the driver only ever touches what it's granted.

use synthyrion_driver::{DriverRegistry, Resource};
use synthyrion_pci::{Bdf, PciBus, PciDevice};

fn nic(bdf: Bdf, bar0: u32) -> PciDevice {
    PciDevice {
        bdf, vendor_id: 0x10EC, device_id: 0x8168, class: 0x02, subclass: 0x00,
        prog_if: 0x00, header_type: 0x00, bars: [bar0, 0, 0, 0, 0, 0],
    }
}

#[test]
fn an_enumerated_devices_bar_is_granted_to_a_driver() {
    let mut bus = PciBus::new();
    bus.add(nic(Bdf::new(0, 3, 0).unwrap(), 0xFEB0_0000));

    // Discovery: find the network-class device.
    let found = bus.find_by_class(0x02);
    assert_eq!(found.len(), 1, "one network controller enumerated");
    let bar0 = (found[0].bars[0] & !0xF) as u64;

    // Grant its MMIO window to a driver.
    let mut reg = DriverRegistry::new();
    let drv = reg.register("rtl8168");
    assert!(reg.grant(drv, Resource::Mmio { base: bar0, len: 0x1000 }).is_ok());
    assert_eq!(reg.grants_of(drv).len(), 1, "the driver holds exactly its granted BAR");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_pci` (PCI/PCIe enumeration) via `synthyrion_verify`.
//!   P1 Bdf::new admits a BDF iff device < 32 and function < 8 (the hardware's address space).
//!   P2 config_address packs bus/device/function/offset so each field extracts back unchanged, enable bit set.
//!   P3 the bus index finds a device by BDF and lists every device of a class.

use synthyrion_pci::{Bdf, PciBus, PciDevice};
use synthyrion_verify::for_all_in;

// A PciDevice with the class we care about; the other fields are inert for these proofs.
fn dev(bdf: Bdf, class: u8) -> PciDevice {
    PciDevice {
        bdf,
        vendor_id: 0x10EC,
        device_id: 0x8168,
        class,
        subclass: 0,
        prog_if: 0,
        header_type: 0,
        bars: [0; 6],
    }
}

#[test]
fn proof_bdf_admits_exactly_the_valid_address_space() {
    // Sweep device 0..39 x function 0..9 — past both edges — and check the gate is exact.
    let v = for_all_in(0, 40 * 10 - 1, |i| {
        let device = (i / 10) as u8;
        let function = (i % 10) as u8;
        Bdf::new(7, device, function).is_some() == (device < 32 && function < 8)
    });
    assert!(v.is_proven_nonvacuous(), "BDF validation wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 400);
}

#[test]
fn proof_config_address_fields_extract_back_unchanged() {
    // For every valid (device, function) and a representative offset, the packed CONFIG_ADDRESS
    // must round-trip: each field extracts back to what went in, and the enable bit is set.
    let bus = 0xABu8;
    let offset = 0x3Cu8; // interrupt line register — its low 2 bits must be cleared (dword-aligned)
    let v = for_all_in(0, 32 * 8 - 1, |i| {
        let device = (i / 8) as u8; // 0..31
        let function = (i % 8) as u8; // 0..7
        let addr = Bdf::new(bus, device, function).unwrap().config_address(offset);
        (addr & 0x8000_0000) != 0
            && (addr >> 16) & 0xFF == bus as u32
            && (addr >> 11) & 0x1F == device as u32
            && (addr >> 8) & 0x07 == function as u32
            && (addr & 0xFC) == (offset & 0xFC) as u32
    });
    assert!(v.is_proven_nonvacuous(), "config_address packing wrong at {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);
}

#[test]
fn proof_bus_index_finds_by_bdf_and_lists_by_class() {
    const NET: u8 = 0x02;
    const STORAGE: u8 = 0x01;
    let mut bus = PciBus::new();
    assert!(bus.is_empty());
    let nic0 = dev(Bdf::new(0, 1, 0).unwrap(), NET);
    let disk = dev(Bdf::new(0, 2, 0).unwrap(), STORAGE);
    let nic1 = dev(Bdf::new(0, 3, 0).unwrap(), NET);
    bus.add(nic0);
    bus.add(disk);
    bus.add(nic1);

    assert_eq!(bus.count(), 3);
    assert_eq!(bus.find_by_bdf(Bdf::new(0, 2, 0).unwrap()), Some(&disk), "found the disk by its BDF");
    assert!(bus.find_by_bdf(Bdf::new(0, 9, 0).unwrap()).is_none(), "an absent BDF is not found");
    assert_eq!(bus.find_by_class(NET).len(), 2, "both NICs listed by class");
    assert_eq!(bus.find_by_class(STORAGE).len(), 1);
    assert_eq!(bus.find_by_class(0xFF).len(), 0, "no device of an unused class");
}

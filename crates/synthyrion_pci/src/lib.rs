// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — PCI/PCIe enumeration (`synthyrion_pci`).
//!
//! The DATA + address math for discovering PCI devices. The actual config-space I/O — the legacy 0xCF8/0xCFC
//! port pair or ECAM MMIO — is `unsafe` and lives in `synthyrion_hal`/a driver, NOT here. This crate computes the
//! CONFIG_ADDRESS value, models a device (ids, class, BARs), and holds the enumerated bus, all in safe Rust.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

mod ids;
pub use ids::{device_name, vendor_name};

// THE BUS WALK. `PciBus` had no producer in this tree until 2026-09-08 — every instance of it was
// built by a test calling `add()` by hand, and each boot root wrote its own partial walk. See
// `scan.rs` for the measurement.
mod scan;
pub use scan::{probe, scan_bus, scan_bus0, scan_buses, ConfigSpace};

// THE TWO PLACES A DEVICE SUPPLIES A NUMBER THAT BECOMES AN ADDRESS — the capability list and the
// BAR extent. Both used to be decided inside `synthyrion_hal`, beside the `unsafe` that dereferenced the
// result, and one of them was decided by a comment. See `caps.rs`'s header for the measurement.
pub mod caps;

/// F28d: the MSI-X capability (decoded and bounded like `caps`), the table entry and the Message Control bits.
pub mod msix;

/// DESKTOP-NIC-REGRESSION-1: the decision that wakes a PCIe port whose link is down (clear Link Disable, retrain, back to D0).
pub mod link;

/// DESKTOP-NIC-REGRESSION-1: reading the per-boot-step NIC snapshot table (where was the Realtek device lost?).
pub mod snap;

/// DESKTOP-NIC-REGRESSION-1: CMOS is read-only to SYNTHYRION; the board-state dump format and the CMOS checksum.
pub mod board_state;
pub use caps::{
    bar_len_from_probe, cap_field_offset, cap_window_in_bar, memory_bar_extent, virtio_caps,
    BarExtent, ConfigWrite, VirtioCap, WindowRefusal,
};

/// A PCI address: Bus / Device / Function. `device` is 5 bits (0..31), `function` 3 bits (0..7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bdf {
    pub bus: u8,
    pub device: u8,
    pub function: u8,
}

impl Bdf {
    /// Construct a valid BDF, or `None` if device >= 32 or function >= 8.
    pub fn new(bus: u8, device: u8, function: u8) -> Option<Bdf> {
        if device < 32 && function < 8 {
            Some(Bdf { bus, device, function })
        } else {
            None
        }
    }

    /// The legacy 0xCF8 CONFIG_ADDRESS value for `offset`: bit31 enable=1, bits23:16 bus, bits15:11 device,
    /// bits10:8 function, bits7:2 offset (dword-aligned — the low 2 bits are cleared).
    pub fn config_address(&self, offset: u8) -> u32 {
        0x8000_0000
            | ((self.bus as u32) << 16)
            | ((self.device as u32) << 11)
            | ((self.function as u32) << 8)
            | ((offset as u32) & 0xFC)
    }
}

/// A discovered PCI device (the fields a config-space read fills in).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PciDevice {
    pub bdf: Bdf,
    pub vendor_id: u16,
    pub device_id: u16,
    pub class: u8,
    pub subclass: u8,
    pub prog_if: u8,
    pub header_type: u8,
    pub bars: [u32; 6],
}

impl PciDevice {
    /// Human-readable identity: `"<vendor> <device>"` when this crate has a real driver for the
    /// exact (vendor, device) pair, `"<vendor> <class> device"` when only the vendor is known, or
    /// the raw hex pair when neither is — the raw fallback is deliberate: a diagnostic must never
    /// invent a name for silicon it cannot actually identify.
    pub fn identify(&self) -> alloc::string::String {
        use alloc::format;
        match (vendor_name(self.vendor_id), device_name(self.vendor_id, self.device_id)) {
            (Some(v), Some(d)) => format!("{v} {d}"),
            (Some(v), None) => format!("{v} {} device", class_name(self.class)),
            (None, _) => format!("{:04x}:{:04x} (unrecognised)", self.vendor_id, self.device_id),
        }
    }

    /// Does this tree have a real first-party driver for this exact device? Distinct from
    /// `identify()` returning a name — a device can be a KNOWN vendor's part with no driver here.
    pub fn is_driven(&self) -> bool {
        device_name(self.vendor_id, self.device_id).is_some()
    }
}

/// Standard PCI base-class name (a useful subset).
pub fn class_name(class: u8) -> &'static str {
    match class {
        0x00 => "Unclassified",
        0x01 => "Mass Storage",
        0x02 => "Network",
        0x03 => "Display",
        0x04 => "Multimedia",
        0x06 => "Bridge",
        0x0C => "Serial Bus",
        _ => "Unknown",
    }
}

/// The enumerated PCI bus — the set of devices discovered by a scan.
#[derive(Default)]
pub struct PciBus {
    devices: Vec<PciDevice>,
}

impl PciBus {
    pub fn new() -> Self {
        PciBus { devices: Vec::new() }
    }
    pub fn add(&mut self, dev: PciDevice) {
        self.devices.push(dev);
    }
    pub fn count(&self) -> usize {
        self.devices.len()
    }
    pub fn is_empty(&self) -> bool {
        self.devices.is_empty()
    }
    pub fn find_by_bdf(&self, bdf: Bdf) -> Option<&PciDevice> {
        self.devices.iter().find(|d| d.bdf == bdf)
    }
    pub fn find_by_class(&self, class: u8) -> Vec<&PciDevice> {
        self.devices.iter().filter(|d| d.class == class).collect()
    }
    pub fn iter(&self) -> impl Iterator<Item = &PciDevice> {
        self.devices.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dev(bus: u8, d: u8, f: u8, vendor: u16, class: u8) -> PciDevice {
        PciDevice {
            bdf: Bdf::new(bus, d, f).unwrap(),
            vendor_id: vendor,
            device_id: 0x1234,
            class,
            subclass: 0,
            prog_if: 0,
            header_type: 0,
            bars: [0; 6],
        }
    }

    #[test]
    fn config_address_matches_known_formula() {
        // bus=0, dev=2, func=0, offset=0x10 -> enable | (2<<11) | 0x10 = 0x8000_1010
        let bdf = Bdf::new(0, 2, 0).unwrap();
        assert_eq!(bdf.config_address(0x10), 0x8000_1010);
        // bus=1, dev=31, func=7, offset=0x00 -> enable | (1<<16) | (31<<11) | (7<<8)
        let bdf2 = Bdf::new(1, 31, 7).unwrap();
        assert_eq!(bdf2.config_address(0x00), 0x8000_0000 | (1 << 16) | (31 << 11) | (7 << 8));
    }

    #[test]
    fn offset_low_two_bits_are_cleared() {
        let bdf = Bdf::new(0, 0, 0).unwrap();
        // offset 0x13 is dword-aligned down to 0x10
        assert_eq!(bdf.config_address(0x13) & 0x3, 0);
        assert_eq!(bdf.config_address(0x13), bdf.config_address(0x10));
    }

    #[test]
    fn invalid_device_or_function_rejected() {
        assert!(Bdf::new(0, 32, 0).is_none()); // device out of 5-bit range
        assert!(Bdf::new(0, 0, 8).is_none()); // function out of 3-bit range
        assert!(Bdf::new(255, 31, 7).is_some()); // max valid
    }

    #[test]
    fn registry_add_find_by_bdf_and_class() {
        let mut bus = PciBus::new();
        bus.add(dev(0, 1, 0, 0x8086, 0x02)); // network
        bus.add(dev(0, 2, 0, 0x10DE, 0x03)); // display
        bus.add(dev(0, 3, 0, 0x1B36, 0x01)); // storage
        assert_eq!(bus.count(), 3);
        let target = Bdf::new(0, 2, 0).unwrap();
        assert_eq!(bus.find_by_bdf(target).unwrap().vendor_id, 0x10DE);
        assert!(bus.find_by_bdf(Bdf::new(5, 5, 0).unwrap()).is_none());
        assert_eq!(bus.find_by_class(0x02).len(), 1);
        assert_eq!(bus.find_by_class(0x02)[0].bdf, Bdf::new(0, 1, 0).unwrap());
    }

    #[test]
    fn class_names_decode() {
        assert_eq!(class_name(0x01), "Mass Storage");
        assert_eq!(class_name(0x02), "Network");
        assert_eq!(class_name(0x03), "Display");
        assert_eq!(class_name(0x06), "Bridge");
        assert_eq!(class_name(0x0C), "Serial Bus");
        assert_eq!(class_name(0xAB), "Unknown");
    }

    #[test]
    fn identify_names_a_driven_device_by_vendor_and_model() {
        let d = dev(0, 3, 0, 0x10ec, 0x02);
        let d = PciDevice { device_id: 0x8168, ..d };
        assert_eq!(
            d.identify(),
            "Realtek Semiconductor Co., Ltd. RTL8111/8168/8211/8411 PCI Express Gigabit Ethernet Controller"
        );
        assert!(d.is_driven());
    }

    #[test]
    fn identify_names_the_vendor_only_when_the_device_is_unrecognised() {
        // 0x10de (NVIDIA) is a known vendor; 0x0001 is not a device this tree drives.
        let d = dev(0, 4, 0, 0x10de, 0x03);
        assert_eq!(d.identify(), "NVIDIA Corporation Display device");
        assert!(!d.is_driven());
    }

    #[test]
    fn identify_falls_back_to_raw_hex_for_a_wholly_unknown_vendor() {
        let d = dev(0, 5, 0, 0xBEEF, 0x02);
        assert_eq!(d.identify(), "beef:1234 (unrecognised)");
        assert!(!d.is_driven());
    }
}

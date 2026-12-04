// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! THE BUS WALK — the safe half of PCI enumeration, which this crate did not have.
//!
//! # The gap this closes, measured rather than asserted
//!
//! This crate's header has always said it holds "the DATA + address math for discovering PCI
//! devices" while "the actual config-space I/O … is `unsafe` and lives in `synthyrion_hal`/a driver".
//! Both halves were true and **the walk between them belonged to neither**, so every boot root
//! wrote its own:
//!
//! | root | what it had | what it did not have |
//! |---|---|---|
//! | `boot_legacy/kernel_legacy` | `pci_cfg()` — one dword read (`src/main.rs`) | any loop over bus/device/function |
//! | `boot_uefi` | one hand-built `Bdf::new(0, dev, 0)` (`src/main.rs`) | function 1..7, header-type, BARs |
//! | `crates/kernel` | nothing — no `synthyrion_pci` edge at all | everything |
//!
//! The consequence is not stylistic. [`PciBus`](crate::PciBus) — the type whose whole purpose is to
//! "hold the enumerated bus" — **had no producer anywhere in the tree**: every `PciBus` that has
//! ever existed was built by a test calling `add()` by hand. A bus scan is exactly the shape of
//! logic that must be written once and proven once (the multi-function rule and the header-type
//! rule are each one bit, and getting either backwards is silent), and it was written zero times
//! and proven zero times.
//!
//! # The division of labour, unchanged
//!
//! [`ConfigSpace`] is one method wide: hand me the dword at a `CONFIG_ADDRESS`. The port I/O behind
//! it stays `unsafe` and stays in the layer permitted `unsafe` — `synthyrion_hal::PciConfigIo::read32`
//! already has exactly this signature, so a caller's adapter is a newtype and one line. Nothing in
//! this file is `unsafe`, and the crate keeps `#![forbid(unsafe_code)]`.
//!
//! # Provenance — facts, not expression
//!
//! Every offset and bit below is from the published PCI Local Bus configuration-header layout (the
//! bus constants themselves), per the owner's ruling: *"device IDs, register maps and datasheets —
//! facts, not expression."* No driver source of any licence was read to write it.

use crate::{Bdf, PciBus, PciDevice};

/// Config-header dword offsets. Bus facts.
mod off {
    /// `device_id:vendor_id` — vendor in bits 15:0. `0xFFFF` means "no function here".
    pub const ID: u8 = 0x00;
    /// `class:subclass:prog_if:revision` — class in bits 31:24.
    pub const CLASS: u8 = 0x08;
    /// `BIST:header_type:latency:cache_line` — header type in bits 23:16.
    pub const HEADER: u8 = 0x0C;
    /// BAR0. BARs are consecutive dwords from here.
    pub const BAR0: u8 = 0x10;
}

/// A function that is absent answers all-ones on every dword — the bus has no one to drive it low.
const ABSENT: u16 = 0xFFFF;

/// Bit 7 of the header-type byte: this device implements more than function 0.
const MULTIFUNCTION_BIT: u8 = 0x80;

/// The low 7 bits of the header-type byte, once [`MULTIFUNCTION_BIT`] is masked off.
const HEADER_LAYOUT_MASK: u8 = 0x7F;

/// Header layout 0x00 — a standard endpoint. Six BARs at 0x10..0x28.
const HEADER_ENDPOINT: u8 = 0x00;

/// Header layout 0x01 — a PCI-to-PCI bridge. **Two** BARs; 0x18 onward is the bus-number /
/// secondary-status / window registers, which are not BARs and must not be reported as such.
const HEADER_BRIDGE: u8 = 0x01;

/// How many BARs each header layout actually has. A layout this crate does not model reports zero
/// rather than guessing six — an invented BAR is an invented physical address.
fn bar_count(header_layout: u8) -> usize {
    match header_layout {
        HEADER_ENDPOINT => 6,
        HEADER_BRIDGE => 2,
        _ => 0,
    }
}

/// A source of PCI configuration dwords.
///
/// One method, because one method is the entire unsafe surface. `config_address` is what
/// [`Bdf::config_address`] produced — the math is already this crate's and stays here.
///
/// `synthyrion_hal::PciConfigIo::read32(&self, config_address: u32) -> u32` matches this exactly; the
/// adapter a bare-metal caller writes is:
///
/// ```ignore
/// struct HalCfg(synthyrion_hal::PciConfigIo);
/// impl synthyrion_pci::ConfigSpace for HalCfg {
///     fn read32(&self, config_address: u32) -> u32 { self.0.read32(config_address) }
/// }
/// ```
pub trait ConfigSpace {
    /// Read the dword selected by `config_address` (bit 31 set, register dword-aligned).
    fn read32(&self, config_address: u32) -> u32;
}

/// Read one function's header, or `None` if nothing answers there.
///
/// Public because "is anything at this address, and what is it" is a question a probe tool and a
/// hot-plug rescan both ask about ONE address, without walking anything.
pub fn probe(cfg: &impl ConfigSpace, bdf: Bdf) -> Option<PciDevice> {
    let id = cfg.read32(bdf.config_address(off::ID));
    let vendor_id = (id & 0xFFFF) as u16;
    if vendor_id == ABSENT {
        return None;
    }
    let device_id = (id >> 16) as u16;

    let class_dword = cfg.read32(bdf.config_address(off::CLASS));
    let class = (class_dword >> 24) as u8;
    let subclass = (class_dword >> 16) as u8;
    let prog_if = (class_dword >> 8) as u8;

    let header_type = (cfg.read32(bdf.config_address(off::HEADER)) >> 16) as u8;

    // BARs, and ONLY the BARs this header layout has. Reading six from a bridge would report the
    // bridge's bus-number and I/O-window registers as base addresses — numbers that look exactly
    // like BARs and are not.
    let mut bars = [0u32; 6];
    let n = bar_count(header_type & HEADER_LAYOUT_MASK);
    for (i, bar) in bars.iter_mut().enumerate().take(n) {
        *bar = cfg.read32(bdf.config_address(off::BAR0 + (i as u8) * 4));
    }

    Some(PciDevice { bdf, vendor_id, device_id, class, subclass, prog_if, header_type, bars })
}

/// Walk one bus, appending every function that answers.
///
/// The multi-function rule, which is the bit that is silent when it is backwards: function 0 is
/// probed first, and functions 1..7 are probed **only** when function 0's header-type byte has
/// [`MULTIFUNCTION_BIT`] set. Probing 1..7 unconditionally is not merely wasteful — on a
/// single-function device those addresses alias function 0 on some bridges, so the scan reports the
/// same silicon eight times.
///
/// The gap rule, which is the other one: a multi-function device may populate functions 0 and 3 and
/// leave 1 and 2 empty. The walk therefore does not stop at the first absent function.
pub fn scan_bus(cfg: &impl ConfigSpace, bus: u8, into: &mut PciBus) {
    for device in 0..32u8 {
        let Some(f0) = Bdf::new(bus, device, 0) else { continue };
        let Some(first) = probe(cfg, f0) else { continue };
        let multifunction = first.header_type & MULTIFUNCTION_BIT != 0;
        into.add(first);
        if !multifunction {
            continue;
        }
        for function in 1..8u8 {
            let Some(bdf) = Bdf::new(bus, device, function) else { continue };
            if let Some(dev) = probe(cfg, bdf) {
                into.add(dev);
            }
        }
    }
}

/// Walk `buses` and return everything found.
///
/// The caller names the range on purpose. A brute-force `0..=255` is correct and costs 65,536 port
/// round-trips; a machine whose host bridge is not multi-bus wants `0..=0`, and a loader that has
/// read the ACPI MCFG knows its real range. Defaulting to the expensive answer inside the library
/// would make that choice invisible.
pub fn scan_buses(cfg: &impl ConfigSpace, buses: core::ops::RangeInclusive<u8>) -> PciBus {
    let mut bus = PciBus::new();
    for b in buses {
        scan_bus(cfg, b, &mut bus);
    }
    bus
}

/// Walk bus 0 only — the single bus every PC-compatible host bridge is required to provide.
///
/// This is the honest bring-up default and it is NAMED so that it cannot be mistaken for a
/// complete enumeration: a device behind a PCI-to-PCI bridge is NOT here. [`scan_buses`] takes the
/// wider range when the caller knows one.
pub fn scan_bus0(cfg: &impl ConfigSpace) -> PciBus {
    scan_buses(cfg, 0..=0)
}

#[cfg(test)]
mod tests {
    use super::*;
    extern crate std;
    use std::collections::BTreeMap;
    use std::vec::Vec;

    /// A synthetic config space: a map from CONFIG_ADDRESS to the dword at it. Everything not in
    /// the map answers all-ones, which is what a real bus does for an address nobody drives.
    #[derive(Default)]
    struct Fake {
        dwords: BTreeMap<u32, u32>,
        /// Every address actually read, so a test can convict a walk that read what it must not.
        reads: core::cell::RefCell<Vec<u32>>,
    }

    /// One PCI function's configuration header, named field by field.
    ///
    /// Was seven positional parameters on `Fake::function` until 2026-09-09. Four of them are
    /// consecutive `u8`s — `class`, `subclass`, `prog_if`, `header_type` — which is exactly the
    /// shape in which a fixture silently transposes two of them and the walk is then proven against
    /// a machine nobody meant to describe. (It also cleared the crate's only `clippy` warning.)
    #[derive(Clone, Copy)]
    struct Header {
        vendor: u16,
        device: u16,
        class: u8,
        subclass: u8,
        prog_if: u8,
        /// Carries the multifunction bit as given.
        header_type: u8,
        bars: [u32; 6],
    }

    impl Fake {
        fn put(&mut self, bdf: Bdf, offset: u8, value: u32) {
            self.dwords.insert(bdf.config_address(offset), value);
        }
        /// Populate a whole function.
        fn function(&mut self, bdf: Bdf, h: Header) {
            self.put(bdf, off::ID, ((h.device as u32) << 16) | h.vendor as u32);
            self.put(
                bdf,
                off::CLASS,
                ((h.class as u32) << 24) | ((h.subclass as u32) << 16) | ((h.prog_if as u32) << 8),
            );
            self.put(bdf, off::HEADER, (h.header_type as u32) << 16);
            for (i, b) in h.bars.iter().enumerate() {
                self.put(bdf, off::BAR0 + (i as u8) * 4, *b);
            }
        }
        fn was_read(&self, bdf: Bdf, offset: u8) -> bool {
            self.reads.borrow().contains(&bdf.config_address(offset))
        }
    }

    impl ConfigSpace for Fake {
        fn read32(&self, config_address: u32) -> u32 {
            self.reads.borrow_mut().push(config_address);
            *self.dwords.get(&config_address).unwrap_or(&0xFFFF_FFFF)
        }
    }

    fn bdf(d: u8, f: u8) -> Bdf {
        Bdf::new(0, d, f).unwrap()
    }

    /// THE NON-DEGENERATE FIXTURE. Four devices, each chosen so that one specific way of getting
    /// the walk wrong produces a DIFFERENT answer here:
    ///
    /// * `00:02.0` single-function, and function 1 IS populated with a decoy. A walk that probes
    ///   1..7 unconditionally reports the decoy.
    /// * `00:1f.0` multi-function with functions 0 and 3 populated and 1, 2 ABSENT. A walk that
    ///   stops at the first gap misses function 3.
    /// * `00:1c.0` a PCI-to-PCI BRIDGE whose 0x18..0x24 dwords hold bus-number/window values. A
    ///   walk that reads six BARs from every header reports those as base addresses.
    /// * `00:05.0` absent entirely — the all-ones answer.
    fn machine() -> Fake {
        let mut f = Fake::default();
        // Realtek RTL8168 NIC, single function, one I/O BAR.
        f.function(
            bdf(2, 0),
            Header {
                vendor: 0x10EC,
                device: 0x8168,
                class: 0x02,
                subclass: 0x00,
                prog_if: 0x00,
                header_type: 0x00,
                bars: [0xC001, 0, 0, 0, 0, 0],
            },
        );
        // DECOY at 02.1 — must never be reported, because 02.0 is not multifunction.
        f.function(
            bdf(2, 1),
            Header {
                vendor: 0xDEAD,
                device: 0xBEEF,
                class: 0x02,
                subclass: 0x00,
                prog_if: 0x00,
                header_type: 0x00,
                bars: [0; 6],
            },
        );
        // Multi-function LPC-ish device: functions 0 and 3 present, 1 and 2 absent.
        f.function(
            bdf(0x1f, 0),
            Header {
                vendor: 0x8086,
                device: 0x1C02,
                class: 0x01,
                subclass: 0x06,
                prog_if: 0x01,
                header_type: MULTIFUNCTION_BIT,
                bars: [0, 0, 0, 0, 0, 0xF000],
            },
        );
        f.function(
            bdf(0x1f, 3),
            Header {
                vendor: 0x8086,
                device: 0x1C22,
                class: 0x0C,
                subclass: 0x05,
                prog_if: 0x00,
                header_type: 0x00,
                bars: [0x1000, 0, 0, 0, 0, 0],
            },
        );
        // A PCI-to-PCI bridge. 0x18/0x1C/0x20/0x24 are NOT BARs on this layout.
        f.function(
            bdf(0x1c, 0),
            Header {
                vendor: 0x8086,
                device: 0x1C10,
                class: 0x06,
                subclass: 0x04,
                prog_if: 0x00,
                header_type: HEADER_BRIDGE,
                bars: [0; 6],
            },
        );
        f.put(bdf(0x1c, 0), 0x10, 0xAAAA_0000);
        f.put(bdf(0x1c, 0), 0x14, 0xBBBB_0000);
        f.put(bdf(0x1c, 0), 0x18, 0x0002_0100); // secondary/subordinate bus numbers
        f.put(bdf(0x1c, 0), 0x1C, 0x2020_F0F0); // I/O base/limit
        f.put(bdf(0x1c, 0), 0x20, 0xFFF0_D000); // memory base/limit
        f.put(bdf(0x1c, 0), 0x24, 0xFFF1_D001); // prefetchable base/limit
        f
    }

    #[test]
    fn a_single_function_device_does_not_leak_its_neighbours() {
        let f = machine();
        let bus = scan_bus0(&f);
        let leaked: Vec<_> = bus.iter().filter(|d| d.vendor_id == 0xDEAD).collect();
        assert!(
            leaked.is_empty(),
            "02.0 has header_type 0x00 (bit 7 clear) so 02.1 must never be probed; \
             the walk reported {} decoy function(s)",
            leaked.len()
        );
        assert!(
            !f.was_read(bdf(2, 1), off::ID),
            "the walk read 02.1's vendor id — a single-function device's functions 1..7 must not be touched"
        );
    }

    #[test]
    fn a_multifunction_device_is_walked_past_an_empty_function() {
        let f = machine();
        let bus = scan_bus0(&f);
        let f3 = bus
            .find_by_bdf(bdf(0x1f, 3))
            .expect("1f.3 is populated and 1f.0 is multifunction — a walk that stops at the absent 1f.1 misses it");
        assert_eq!(f3.device_id, 0x1C22);
        assert!(bus.find_by_bdf(bdf(0x1f, 1)).is_none(), "1f.1 answers all-ones and is not a device");
        assert!(bus.find_by_bdf(bdf(0x1f, 2)).is_none(), "1f.2 answers all-ones and is not a device");
    }

    #[test]
    fn a_bridge_reports_two_bars_and_never_its_window_registers() {
        let f = machine();
        let bus = scan_bus0(&f);
        let br = bus.find_by_bdf(bdf(0x1c, 0)).expect("the bridge is present");
        assert_eq!(br.header_type & HEADER_LAYOUT_MASK, HEADER_BRIDGE);
        assert_eq!(br.bars[0], 0xAAAA_0000);
        assert_eq!(br.bars[1], 0xBBBB_0000);
        assert_eq!(
            &br.bars[2..],
            &[0, 0, 0, 0],
            "0x18..0x24 on a bridge are bus numbers and I/O/memory windows, not BARs — \
             reporting them as base addresses invents four physical addresses"
        );
        assert!(
            !f.was_read(bdf(0x1c, 0), 0x18),
            "the walk read 0x18 on a bridge header; that dword is the secondary-bus register"
        );
    }

    #[test]
    fn an_absent_function_is_not_a_device() {
        let f = machine();
        let bus = scan_bus0(&f);
        assert!(bus.find_by_bdf(bdf(5, 0)).is_none());
        // 4 devices: 02.0, 1c.0, 1f.0, 1f.3.
        assert_eq!(bus.count(), 4, "found {:?}", bus.iter().map(|d| d.bdf).collect::<Vec<_>>());
    }

    #[test]
    fn fields_are_decoded_from_the_right_bit_positions() {
        let f = machine();
        let bus = scan_bus0(&f);
        let nic = bus.find_by_bdf(bdf(2, 0)).unwrap();
        assert_eq!((nic.vendor_id, nic.device_id), (0x10EC, 0x8168));
        assert_eq!((nic.class, nic.subclass, nic.prog_if), (0x02, 0x00, 0x00));
        assert_eq!(nic.bars[0], 0xC001);
        // The multifunction device's class triple is deliberately all-distinct so a swapped
        // class/subclass/prog_if shift cannot pass.
        let lpc = bus.find_by_bdf(bdf(0x1f, 0)).unwrap();
        assert_eq!((lpc.class, lpc.subclass, lpc.prog_if), (0x01, 0x06, 0x01));
        assert_eq!(lpc.bars[5], 0xF000, "BAR5 is at 0x24, not 0x20");
    }

    #[test]
    fn an_empty_bus_yields_an_empty_bus_and_not_an_error() {
        let f = Fake::default();
        let bus = scan_bus0(&f);
        assert!(bus.is_empty());
    }

    #[test]
    fn scan_buses_covers_every_bus_in_the_range_and_no_others() {
        let mut f = Fake::default();
        for b in 0..=3u8 {
            let d = Bdf::new(b, 1, 0).unwrap();
            f.function(
                d,
                Header {
                    vendor: 0x1AF4,
                    device: 0x1000 + b as u16,
                    class: 0x02,
                    subclass: 0x00,
                    prog_if: 0x00,
                    header_type: 0x00,
                    bars: [0; 6],
                },
            );
        }
        let bus = scan_buses(&f, 1..=2);
        assert_eq!(bus.count(), 2);
        assert!(bus.find_by_bdf(Bdf::new(0, 1, 0).unwrap()).is_none(), "bus 0 is outside 1..=2");
        assert!(bus.find_by_bdf(Bdf::new(3, 1, 0).unwrap()).is_none(), "bus 3 is outside 1..=2");
    }

    #[test]
    fn bar_count_is_per_layout_and_an_unmodelled_layout_claims_none() {
        assert_eq!(bar_count(HEADER_ENDPOINT), 6);
        assert_eq!(bar_count(HEADER_BRIDGE), 2);
        assert_eq!(bar_count(0x02), 0, "CardBus (0x02) is not modelled — zero BARs, never six");
    }
}

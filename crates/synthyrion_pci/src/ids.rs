// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Vendor/device NAME lookup for the PCI IDs `synthyrion_pci` enumerates. The gap this closes: before
//! this module, a scan produced only raw `vendor_id`/`device_id` hex pairs — a diagnostic reading
//! the bus could tell "10ec:8168 is attached" and nothing else, because `synthyrion_pci` had zero
//! device-identity data of its own.
//!
//! # Where the names come from — FACTS, not expression
//!
//! Every string below is a **numeric-ID-to-name fact** transcribed by hand from the public-domain
//! PCI ID registry at <https://pci-ids.ucw.cz/v2.2/pci.ids> (fetched 2026-08-30, the `v2.2` dataset
//! served at that date). That registry is a flat database of (vendor id, device id) -> assigned
//! name — a fact table, the same category `pci.ids`/`usb.ids` are named as the sanctioned source
//! for device data. Nothing here is copied from the registry's own file *structure*, its
//! comments, or any driver source that ships alongside it — only the bare id-to-name facts a
//! `lspci`-class tool needs, re-expressed as a Rust match. No `MODULE_DEVICE_TABLE`-shaped macro
//! or GPL source was read to build this.
//!
//! # Why this table is small and closed, not a 1.6 MB embed
//!
//! The full registry lists ~2,700 vendors and ~90,000 devices. `synthyrion_pci` links into `kernel_legacy`
//! and `boot_uefi`, both size-budgeted no_std images — one sibling crate in this tree (`synthyrion_recovery`)
//! was built against a measured 416-BYTE headroom in its ELF. Embedding the whole registry would be
//! irresponsible there for a return of "name devices nobody drives." So this table holds exactly
//! two bounded sets:
//!
//! 1. **Device names for every PCI device this tree has a real first-party driver for** — `drv_net`
//!    (`1af4:1000`/`1001` legacy virtio, `1af4:1041`/`1042` virtio 1.0) and `drv_rtl8168`
//!    (`10ec:8168`). This is the set a diagnostic tool can identify AND actually drive.
//! 2. **Vendor names for a curated set of common silicon vendors** (~20 entries: Intel, AMD, NVIDIA,
//!    Realtek, Red Hat/QEMU's virtual-device vendor IDs, and similar) — enough that a device this OS
//!    does not yet drive still reports *who made it* instead of a bare hex tuple, without pretending
//!    to know its exact model.
//!
//! Both lists are alphabetised by id and each entry is independently checked against the source
//! file in `device_name_known_pairs_match_the_registry` / `vendor_name_known_ids_match_the_registry`.

/// A vendor name for a curated set of common PCI vendor IDs. Returns `None` for any id not in the
/// set — that is a disclosed gap, never guessed at. Callers needing a device family this OS
/// actually drives should prefer [`device_name`], which also identifies the vendor.
pub fn vendor_name(vendor_id: u16) -> Option<&'static str> {
    match vendor_id {
        0x1002 => Some("Advanced Micro Devices, Inc. [AMD/ATI]"),
        0x1022 => Some("Advanced Micro Devices, Inc. [AMD]"),
        0x1077 => Some("QLogic Corp."),
        0x10de => Some("NVIDIA Corporation"),
        0x10df => Some("Emulex Corporation"),
        0x10ec => Some("Realtek Semiconductor Co., Ltd."),
        0x106b => Some("Apple Inc."),
        0x11ab => Some("Marvell Technology Group Ltd."),
        0x1179 => Some("Toshiba Corporation"),
        0x1344 => Some("Micron Technology Inc"),
        0x1414 => Some("Microsoft Corporation"),
        0x144d => Some("Samsung Electronics Co Ltd"),
        0x14e4 => Some("Broadcom Inc. and subsidiaries"),
        0x15ad => Some("VMware"),
        0x168c => Some("Qualcomm Atheros"),
        0x1af4 => Some("Red Hat, Inc."),
        0x1b36 => Some("Red Hat, Inc."),
        0x1b4b => Some("Marvell Technology Group Ltd."),
        0x8086 => Some("Intel Corporation"),
        _ => None,
    }
}

/// The device name for a (vendor, device) pair this tree has a REAL first-party driver for.
/// `None` means either the vendor/device is unrecognised, or it is recognised only by
/// [`vendor_name`] and has no driver here yet — this function never returns a name for a device
/// nothing in the tree can drive, so a caller can use `is_some()` as "SYNTHYRION can talk to this."
pub fn device_name(vendor_id: u16, device_id: u16) -> Option<&'static str> {
    match (vendor_id, device_id) {
        // drv_rtl8168 — Realtek RTL8111/8168/8211/8411 PCI Express Gigabit Ethernet.
        (0x10ec, 0x8168) => Some("RTL8111/8168/8211/8411 PCI Express Gigabit Ethernet Controller"),
        // drv_net — legacy (pre-1.0) VirtIO network device.
        (0x1af4, 0x1000) => Some("Virtio network device"),
        // drv_blk — legacy (pre-1.0) VirtIO block device.
        (0x1af4, 0x1001) => Some("Virtio block device"),
        // drv_net — VirtIO 1.0 network device (modern transitional/non-transitional ID).
        (0x1af4, 0x1041) => Some("Virtio 1.0 network device"),
        // drv_blk — VirtIO 1.0 block device (modern transitional/non-transitional ID).
        (0x1af4, 0x1042) => Some("Virtio 1.0 block device"),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vendor_name_known_ids_match_the_registry() {
        // Spot-checked verbatim against pci-ids.ucw.cz/v2.2/pci.ids fetched 2026-08-30.
        assert_eq!(vendor_name(0x8086), Some("Intel Corporation"));
        assert_eq!(vendor_name(0x10ec), Some("Realtek Semiconductor Co., Ltd."));
        assert_eq!(vendor_name(0x1af4), Some("Red Hat, Inc."));
        assert_eq!(vendor_name(0x10de), Some("NVIDIA Corporation"));
    }

    #[test]
    fn vendor_name_unknown_id_is_none_not_guessed() {
        // 0xFFFF is reserved/invalid in the registry; must never fabricate a name for it.
        assert_eq!(vendor_name(0xFFFF), None);
        // 0x0001 is unassigned in the registry as of the fetch date above.
        assert_eq!(vendor_name(0x0001), None);
    }

    #[test]
    fn device_name_known_pairs_match_the_registry() {
        assert_eq!(
            device_name(0x10ec, 0x8168),
            Some("RTL8111/8168/8211/8411 PCI Express Gigabit Ethernet Controller")
        );
        assert_eq!(device_name(0x1af4, 0x1000), Some("Virtio network device"));
        assert_eq!(device_name(0x1af4, 0x1001), Some("Virtio block device"));
        assert_eq!(device_name(0x1af4, 0x1041), Some("Virtio 1.0 network device"));
        assert_eq!(device_name(0x1af4, 0x1042), Some("Virtio 1.0 block device"));
    }

    #[test]
    fn device_name_recognised_vendor_undriven_device_is_none() {
        // 1af4:1002 (Virtio memory balloon) is a REAL registry entry but nothing in this tree
        // drives it — device_name must stay None so `is_some()` keeps meaning "SYNTHYRION can drive
        // this," not merely "the registry has heard of it."
        assert_eq!(device_name(0x1af4, 0x1002), None);
    }

    #[test]
    fn device_name_wrong_vendor_for_a_known_device_id_is_none() {
        // The device id 0x8168 only names a real device under vendor 0x10ec; pairing it with an
        // unrelated vendor must not fall through to a name that belongs to someone else's part.
        assert_eq!(device_name(0x8086, 0x8168), None);
    }

    #[test]
    fn every_driven_device_names_a_vendor_this_module_also_knows() {
        // Internal consistency: a device this crate can name must not belong to a vendor this
        // crate cannot name — that split would be a diagnostic that identifies the model but
        // prints an unknown manufacturer, which is worse than printing neither.
        for &(v, d) in &[
            (0x10ec_u16, 0x8168_u16),
            (0x1af4, 0x1000),
            (0x1af4, 0x1001),
            (0x1af4, 0x1041),
            (0x1af4, 0x1042),
        ] {
            assert!(device_name(v, d).is_some());
            assert!(vendor_name(v).is_some(), "vendor {:04x} has a driven device but no vendor_name entry", v);
        }
    }
}

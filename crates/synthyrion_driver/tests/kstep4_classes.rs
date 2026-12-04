// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root: the inner `forbid` in src/lib.rs reaches none of it.
#![forbid(unsafe_code)]

//! KERN-STEP-4 (2026-10-13) — the policy half of the three ring-3 dependency classes that were still
//! open: word/long port I/O, PCI configuration space, and MMIO windows.
//!
//! The ring-0 mechanisms are proved by `boot_uefi` under QEMU. Everything DECIDABLE without hardware is
//! decided here, both directions, so a mutation of the policy has somewhere to be caught on the host:
//!   K1 a port grant covers a 16/32-bit access only when the WHOLE width lies inside the window
//!   K2 `PciFn` is one function: equality, never a range; two drivers cannot hold the same function
//!   K3 `pci_cfg_check` permits exactly the reads and the two writes it documents — swept over the
//!      entire 4096-byte space at every width, against an independently written oracle
//!   K4 an MMIO grant covers a mapped window exactly: the last byte in, the next byte out

use synthyrion_driver::{pci_cfg_check, AccessDenied, CfgDenied, DriverRegistry, GrantError, Resource, CMD_DRIVER_MASK};

#[test]
fn k1_a_wide_port_access_is_covered_only_if_every_byte_of_it_is() {
    let mut reg = DriverRegistry::new();
    let d = reg.register("virtio");
    assert_eq!(reg.grant(d, Resource::Port { base: 0xC040, len: 0x20 }), Ok(()));
    // 32-bit access at the last dword of the window: ports 0xC05C..=0xC05F, all inside.
    assert_eq!(reg.authorize(d, Resource::Port { base: 0xC05C, len: 4 }), Ok(()));
    // 32-bit access starting inside but reaching one port past the end: refused. This is the case a
    // gate that checks the BASE and not the WIDTH admits.
    assert_eq!(reg.authorize(d, Resource::Port { base: 0xC05D, len: 4 }), Err(AccessDenied::NotGranted));
    // 16-bit access at the last word: inside. One byte later: straddles the end.
    assert_eq!(reg.authorize(d, Resource::Port { base: 0xC05E, len: 2 }), Ok(()));
    assert_eq!(reg.authorize(d, Resource::Port { base: 0xC05F, len: 2 }), Err(AccessDenied::NotGranted));
    // …and the same at the START: a 32-bit access beginning below the window.
    assert_eq!(reg.authorize(d, Resource::Port { base: 0xC03E, len: 4 }), Err(AccessDenied::NotGranted));
}

#[test]
fn k1b_a_wide_access_that_wraps_the_port_space_is_refused() {
    let mut reg = DriverRegistry::new();
    let d = reg.register("top");
    assert_eq!(reg.grant(d, Resource::Port { base: 0xFFF0, len: 0x10 }), Ok(()));
    // 0xFFFE + 4 = 0x10002: the access wraps to ports 0x0000/0x0001 on real hardware. u16 arithmetic
    // would fold it back inside the window; the gate must not.
    assert_eq!(reg.authorize(d, Resource::Port { base: 0xFFFE, len: 4 }), Err(AccessDenied::NotGranted));
    assert_eq!(reg.authorize(d, Resource::Port { base: 0xFFFC, len: 4 }), Ok(()));
}

#[test]
fn k2_pcifn_is_one_function_and_only_one_driver_may_hold_it() {
    let f = |b, d, n| Resource::PciFn { bus: b, dev: d, func: n };
    assert!(f(0, 3, 0).contains(&f(0, 3, 0)));
    for other in [f(0, 3, 1), f(0, 4, 0), f(1, 3, 0)] {
        assert!(!f(0, 3, 0).contains(&other), "{other:?} must not be covered by 0:3.0");
        assert!(!f(0, 3, 0).conflicts_with(&other), "distinct functions must coexist: {other:?}");
    }
    // Different kinds never authorise one another: a port or MMIO grant is not config access.
    assert!(!Resource::Port { base: 0xCF8, len: 8 }.contains(&f(0, 0, 0)));
    assert!(!Resource::Mmio { base: 0xB000_0000, len: 0x1000_0000 }.contains(&f(0, 0, 0)));
    assert!(!f(0, 0, 0).contains(&Resource::Port { base: 0xCF8, len: 8 }));

    let mut reg = DriverRegistry::new();
    let a = reg.register("a");
    let b = reg.register("b");
    assert_eq!(reg.grant(a, f(0, 3, 0)), Ok(()));
    assert_eq!(reg.grant(b, f(0, 3, 0)), Err(GrantError::Conflict), "one function, one holder");
    assert_eq!(reg.grant(b, f(0, 4, 0)), Ok(()));
    assert_eq!(reg.authorize(a, f(0, 3, 0)), Ok(()));
    assert_eq!(reg.authorize(a, f(0, 4, 0)), Err(AccessDenied::WrongDriver), "b's device is an incident, not a typo");
    assert_eq!(reg.authorize(a, f(0, 9, 0)), Err(AccessDenied::NotGranted));
}

/// The oracle: written from the policy's SENTENCE, not by copying the function body. Returns whether the
/// access should be permitted.
fn oracle(offset: u32, width: u32, write: bool, value: u32) -> bool {
    if ![1, 2, 4].contains(&width) || !offset.is_multiple_of(width) || offset + width > 4096 {
        return false;
    }
    if !write {
        return true;
    }
    let touches = |a: u32, b: u32| offset < b && offset + width > a; // overlaps [a, b)
    if touches(0x10, 0x28) || touches(0x30, 0x34) {
        return false;
    }
    (offset == 0x04 && width == 2 && value & !0x0407 == 0) || (offset == 0x3C && width == 1)
}

#[test]
fn k3_the_config_policy_matches_an_independent_oracle_over_the_whole_space() {
    assert_eq!(CMD_DRIVER_MASK, 0x0407);
    let mut permitted_reads = 0u32;
    let mut permitted_writes = 0u32;
    let mut refused = 0u32;
    // width 0 and 3 and 8 are bad widths; sweep past 4096 so OutOfRange is exercised too.
    for width in [0u8, 1, 2, 3, 4, 8] {
        for offset in 0u16..4100 {
            for write in [false, true] {
                // Values chosen to straddle the command mask: inside it, one bit outside, all ones.
                for value in [0u32, 0x0007, 0x0407, 0x0008, 0x0400 | 0x0100, 0xFFFF_FFFF] {
                    let got = pci_cfg_check(offset, width, write, value).is_ok();
                    let want = oracle(offset as u32, width as u32, write, value);
                    assert_eq!(got, want, "offset={offset:#x} width={width} write={write} value={value:#x}");
                    match (got, write) {
                        (true, false) => permitted_reads += 1,
                        (true, true) => permitted_writes += 1,
                        _ => refused += 1,
                    }
                }
            }
        }
    }
    // A denominator, so the sweep cannot pass by refusing (or permitting) everything.
    assert!(permitted_reads > 20_000, "reads permitted: {permitted_reads}");
    assert!(permitted_writes > 0 && permitted_writes < 20, "writes permitted: {permitted_writes}");
    assert!(refused > 20_000, "refused: {refused}");
}

#[test]
fn k3b_the_refusals_are_named_and_a_bar_write_is_never_a_command_write() {
    assert_eq!(pci_cfg_check(0x10, 4, true, 0xFFFF_FFFF), Err(CfgDenied::BarWrite), "BAR sizing probe");
    assert_eq!(pci_cfg_check(0x24, 4, true, 0), Err(CfgDenied::BarWrite), "BAR5");
    assert_eq!(pci_cfg_check(0x12, 2, true, 0), Err(CfgDenied::BarWrite), "a half-BAR write");
    assert_eq!(pci_cfg_check(0x30, 4, true, 0), Err(CfgDenied::RomWrite));
    assert_eq!(pci_cfg_check(0x04, 2, true, 0x0007), Ok(()), "enable IO+MEM+bus master on your own device");
    assert_eq!(pci_cfg_check(0x04, 2, true, 0x0100), Err(CfgDenied::CommandBits), "SERR# enable is the platform's");
    assert_eq!(pci_cfg_check(0x04, 4, true, 0x0007), Err(CfgDenied::WriteOutsideCommand), "a dword write also clears the status register");
    assert_eq!(pci_cfg_check(0x06, 2, true, 0xFFFF), Err(CfgDenied::WriteOutsideCommand), "status register is write-1-to-clear");
    assert_eq!(pci_cfg_check(0x50, 4, true, 0), Err(CfgDenied::WriteOutsideCommand), "capability list (MSI/MSI-X enable)");
    assert_eq!(pci_cfg_check(0x3C, 1, true, 5), Ok(()));
    assert_eq!(pci_cfg_check(0x3C, 2, true, 5), Err(CfgDenied::WriteOutsideCommand), "0x3D is the interrupt PIN, read-only");
    assert_eq!(pci_cfg_check(0x03, 2, false, 0), Err(CfgDenied::Unaligned));
    assert_eq!(pci_cfg_check(0x0FFE, 4, false, 0), Err(CfgDenied::Unaligned));
    assert_eq!(pci_cfg_check(0x1000, 1, false, 0), Err(CfgDenied::OutOfRange));
    assert_eq!(pci_cfg_check(0, 3, false, 0), Err(CfgDenied::BadWidth));
}

#[test]
fn k4_an_mmio_grant_covers_the_window_exactly() {
    let mut reg = DriverRegistry::new();
    let d = reg.register("gpu");
    // A 64-bit BAR window above 4 GiB, one page.
    let base = 0x8_0000_0000u64;
    assert_eq!(reg.grant(d, Resource::Mmio { base, len: 0x1000 }), Ok(()));
    assert_eq!(reg.authorize(d, Resource::Mmio { base, len: 0x1000 }), Ok(()));
    assert_eq!(reg.authorize(d, Resource::Mmio { base: base + 0xFFF, len: 1 }), Ok(()), "last byte in");
    assert_eq!(reg.authorize(d, Resource::Mmio { base: base + 0x1000, len: 1 }), Err(AccessDenied::NotGranted), "next byte out");
    assert_eq!(reg.authorize(d, Resource::Mmio { base: base - 1, len: 2 }), Err(AccessDenied::NotGranted), "straddles the start");
    // Kernel RAM is nobody's MMIO window.
    assert_eq!(reg.authorize(d, Resource::Mmio { base: 0x0010_0000, len: 0x1000 }), Err(AccessDenied::NotGranted));
    // And a DMA arena grant never authorises an MMIO map of the same bytes (DMA is RAM, MMIO is registers).
    let e = reg.register("net");
    assert_eq!(reg.grant(e, Resource::Dma { base: 0x4000, len: 0x2000 }), Ok(()));
    assert_eq!(reg.authorize(e, Resource::Mmio { base: 0x4000, len: 0x1000 }), Err(AccessDenied::NotGranted));
}

#[test]
fn k5_every_kind_reports_its_enforcement_and_none_still_says_unreachable() {
    for r in [
        Resource::Mmio { base: 0, len: 1 },
        Resource::Port { base: 0, len: 1 },
        Resource::Irq(1),
        Resource::Dma { base: 0, len: 1 },
        Resource::PciFn { bus: 0, dev: 0, func: 0 },
    ] {
        let s = r.hardware_enforced();
        assert!(!s.contains("no ring-3 path"), "{} still claims it is unreachable: {s}", r.kind());
        assert!(!r.kind().is_empty());
    }
    assert_eq!(Resource::PciFn { bus: 0, dev: 0, func: 0 }.kind(), "pci-cfg");
}

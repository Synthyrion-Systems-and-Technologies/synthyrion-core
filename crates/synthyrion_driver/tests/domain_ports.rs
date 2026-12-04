// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DOM-RTL8168 (MICROKERNEL-REAL-1): I/O port grants for a ring-3 driver domain. A domain has no `in`/`out` (ring 3, IOPL 0); the kernel performs the access
//! on its behalf ONLY when `DomainHost::check_port` says yes. Every refusal is named; the planted permissive host shows the grant is what stops the access.
#![forbid(unsafe_code)]
use synthyrion_driver::domain::*;
use synthyrion_driver::Resource;

fn nic_host() -> (DomainHost, usize, usize) {
    let mut h = DomainHost::new();
    let nic = h.create("rtl8168", 2).unwrap();
    let other = h.create("other", 2).unwrap();
    h.grant(nic, Resource::Port { base: 0xD000, len: 0x100 }).unwrap();
    h.grant(other, Resource::Port { base: 0xC000, len: 0x20 }).unwrap();
    (h, nic, other)
}

#[test]
fn a_port_is_reachable_only_inside_the_domains_own_grant() {
    let (mut h, nic, _o) = nic_host();
    assert_eq!(h.check_port(nic, 0xD000, 1, false), Ok(()));
    assert_eq!(h.check_port(nic, 0xD037, 1, true), Ok(()), "CR.RST of the card");
    assert_eq!(h.check_port(nic, 0xD0FC, 4, false), Ok(()), "the last dword of the window");
    assert_eq!(h.check_port(nic, 0xD0FD, 4, false), Err(Refusal::PortNotGranted), "straddling the end by one byte");
    assert_eq!(h.check_port(nic, 0xD100, 1, false), Err(Refusal::PortNotGranted), "one port past the window");
    assert_eq!(h.check_port(nic, 0xCFFF, 1, true), Err(Refusal::PortNotGranted), "one port before the window");
    assert_eq!(h.check_port(nic, 0xC000, 1, false), Err(Refusal::PortOwnedByAnother), "the neighbour domain's device");
    assert_eq!(h.check_port(nic, 0x5000, 2, true), Err(Refusal::PortNotGranted), "a port nobody holds");
    assert_eq!(h.info(nic).unwrap().refusals, 5);
    assert_eq!(Refusal::PortNotGranted.label(), "port-not-granted");
    assert_eq!(Refusal::PortOwnedByAnother.label(), "port-owned-by-another-domain");
}

#[test]
fn a_bad_width_or_a_wrapping_port_is_refused_before_the_grant_is_asked() {
    let (mut h, nic, _) = nic_host();
    for w in [0u8, 3, 5, 8] {
        assert_eq!(h.check_port(nic, 0xD000, w, false), Err(Refusal::PortBadAccess), "width {w}");
    }
    assert_eq!(h.check_port(nic, 0xFFFF, 2, false), Err(Refusal::PortBadAccess), "runs past 0xFFFF");
    assert_eq!(h.check_port(nic, 0x1_0000, 1, false), Err(Refusal::PortBadAccess));
    assert_eq!(h.check_port(nic, u64::MAX, 4, true), Err(Refusal::PortBadAccess), "wrap of the 64-bit argument");
    assert_eq!(Refusal::PortBadAccess.label(), "port-bad-access");
}

#[test]
fn the_pci_config_mechanism_and_the_platform_ports_are_never_a_domains_even_when_granted() {
    let mut h = DomainHost::new();
    let d = h.create("greedy", 1).unwrap();
    // a host bug: a grant that covers the config mechanism (0xCF8/0xCFC would let it read EVERY function; 0xCF9 resets the machine)
    h.grant(d, Resource::Port { base: 0xCF0, len: 0x20 }).unwrap();
    h.grant(d, Resource::Port { base: 0x20, len: 0x60 }).unwrap();
    h.grant(d, Resource::Port { base: 0x3F8, len: 8 }).unwrap();
    for p in [0xCF8u64, 0xCF9, 0xCFB, 0xCFC, 0xCFF, 0x20, 0x21, 0x40, 0x43, 0x60, 0x61, 0x3F8, 0x3FF] {
        assert_eq!(h.check_port(d, p, 1, true), Err(Refusal::PortReserved), "port {p:#x}");
    }
    assert_eq!(h.check_port(d, 0xCF6, 4, false), Err(Refusal::PortReserved), "a dword whose last port is 0xCF9");
    assert_eq!(h.check_port(d, 0xCF0, 4, false), Ok(()), "a granted port that is not reserved is the domain's");
    assert_eq!(h.check_port(d, 0x22, 1, false), Ok(()));
    assert_eq!(Refusal::PortReserved.label(), "port-reserved");
    assert!(port_is_reserved(0xCF9) && !port_is_reserved(0xD000));
}

#[test]
fn the_planted_permissive_host_opens_an_ungranted_port_but_never_a_reserved_one() {
    // FAIL-FIRST EVIDENCE: the grant is what stops the first; the reserved list is what stops the second, and the plant must not defeat it.
    let (mut h, nic, _) = nic_host();
    h.plant_permit_all();
    assert_eq!(h.check_port(nic, 0x5000, 2, true), Ok(()));
    assert_eq!(h.check_port(nic, 0xC000, 1, false), Ok(()));
    assert_eq!(h.check_port(nic, 0xCF9, 1, true), Err(Refusal::PortReserved));
    assert_eq!(h.check_port(nic, 0xD000, 3, false), Err(Refusal::PortBadAccess), "a bad width is refused even by the plant");
}

#[test]
fn a_retired_domain_has_no_ports() {
    let (mut h, nic, _) = nic_host();
    assert_eq!(h.check_port(nic, 0xD000, 1, false), Ok(()));
    h.retire(nic);
    assert_eq!(h.check_port(nic, 0xD000, 1, false), Err(Refusal::PortNotGranted));
    assert_eq!(h.check_port(99, 0xD000, 1, false), Err(Refusal::UnknownDomain));
}

#[test]
fn two_domains_cannot_hold_overlapping_port_windows() {
    let (mut h, nic, other) = nic_host();
    assert!(h.grant(other, Resource::Port { base: 0xD0F0, len: 0x20 }).is_err());
    assert!(h.grant(nic, Resource::Port { base: 0xC010, len: 4 }).is_err());
}

#[test]
fn a_domain_holding_the_nic_grants_for_exactly_its_function_ports_irq_and_rings() {
    // The grant set the RTL8168 domain is started with: nothing wider than its own function, its I/O BAR, its IRQ line and its ring memory.
    let mut h = DomainHost::new();
    let nic = h.create("rtl8168", 8).unwrap();
    let usb = h.create("usb", 8).unwrap();
    h.grant(usb, Resource::Dma { base: 0x1CB_0000, len: 0x1_0000 }).unwrap();
    h.grant(nic, Resource::PciFn { bus: 7, dev: 0, func: 0 }).unwrap();
    h.grant(nic, Resource::Port { base: 0xE000, len: 0x100 }).unwrap();
    h.grant(nic, Resource::Irq(11)).unwrap();
    h.grant(nic, Resource::Dma { base: 0x8_5000, len: 0x5000 }).unwrap();
    assert_eq!(h.check_pci(nic, 7, 0, 0, 0x10, 4, false, 0), Ok(()));
    assert_eq!(h.check_pci(nic, 7, 1, 0, 0x00, 4, false, 0), Err(Refusal::PciFnNotGranted), "the neighbouring slot");
    assert_eq!(h.check_pci(nic, 7, 0, 0, 0x10, 4, true, 0xFFFF_FFFF), Err(Refusal::PciRegister(synthyrion_driver::CfgDenied::BarWrite)));
    assert_eq!(h.check_dma(nic, 0x8_5000, 0x5000), Ok(()));
    assert_eq!(h.check_dma(nic, 0x8_A000, 4), Err(Refusal::DmaOutsideWindow), "the word after the last ring");
    assert_eq!(h.check_dma(nic, 0x1CB_0000, 4), Err(Refusal::DmaOwnedByAnother), "the USB domain's window");
    assert_eq!(h.check_dma(nic, 0x1F0_0000, 4), Err(Refusal::DmaOutsideWindow), "the frame channel is shared memory, not a DMA window");
    assert_eq!(h.check_port(nic, 0xE037, 1, true), Ok(()));
    assert_eq!(h.check_port(nic, 0xE100, 1, false), Err(Refusal::PortNotGranted));
    assert!(h.grant(usb, Resource::Irq(11)).is_err(), "one IRQ line, one domain");
}

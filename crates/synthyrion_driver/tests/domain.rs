// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! MICROKERNEL-REAL-1: the driver-domain policy, driven both ways (every refusal named; the planted permissive host lets the same accesses through,
//! which is what shows the refusals are doing the stopping).
#![forbid(unsafe_code)]
use synthyrion_driver::domain::*;
use synthyrion_driver::{CfgDenied, Resource};

fn usb_host() -> (DomainHost, usize, usize) {
    let mut h = DomainHost::new();
    let usb = h.create("usb", 2).unwrap();
    let net = h.create("net", 2).unwrap();
    h.grant(usb, Resource::PciFn { bus: 0, dev: 4, func: 0 }).unwrap();
    h.grant(usb, Resource::Mmio { base: 0xFEB0_0000, len: 0x1000 }).unwrap();
    h.grant(usb, Resource::Dma { base: 0x1CB_0000, len: 0x1_0000 }).unwrap();
    h.grant(net, Resource::PciFn { bus: 0, dev: 5, func: 0 }).unwrap();
    h.grant(net, Resource::Dma { base: 0x1CC_0000, len: 0x1000 }).unwrap();
    h.grant_endpoints(usb, 0b1, 0).unwrap();
    (h, usb, net)
}

#[test]
fn config_space_only_of_the_granted_function() {
    let (mut h, usb, _net) = usb_host();
    assert_eq!(h.check_pci(usb, 0, 4, 0, 0x00, 4, false, 0), Ok(()));
    assert_eq!(h.check_pci(usb, 0, 9, 0, 0x00, 4, false, 0), Err(Refusal::PciFnNotGranted));
    assert_eq!(h.check_pci(usb, 0, 5, 0, 0x00, 4, false, 0), Err(Refusal::PciFnOwnedByAnother));
    assert_eq!(Refusal::PciFnNotGranted.label(), "pci-fn-not-granted");
    assert_eq!(Refusal::PciFnOwnedByAnother.label(), "pci-fn-owned-by-another-domain");
    assert_eq!(h.info(usb).unwrap().refusals, 2);
}

#[test]
fn register_policy_inside_a_granted_function() {
    let (mut h, usb, _) = usb_host();
    assert_eq!(h.check_pci(usb, 0, 4, 0, 0x10, 4, true, 0xFFFF_FFFF), Err(Refusal::PciRegister(CfgDenied::BarWrite)));
    assert_eq!(h.check_pci(usb, 0, 4, 0, 0x04, 2, true, 0x0006), Ok(()));
    assert_eq!(h.check_pci(usb, 0, 4, 0, 0x04, 2, true, 0x0100), Err(Refusal::PciRegister(CfgDenied::CommandBits)));
    // a 32-bit write at the command register is not the permitted shape (the status half is write-one-to-clear)
    assert_eq!(h.check_pci(usb, 0, 4, 0, 0x04, 4, true, 0x0006), Err(Refusal::PciRegister(CfgDenied::WriteOutsideCommand)));
    assert_eq!(Refusal::PciRegister(CfgDenied::BarWrite).label(), "bar-write");
}

#[test]
fn command_merge_keeps_the_platforms_bits() {
    assert_eq!(DomainHost::merge_command(0x0140, 0x0006), 0x0146);
    assert_eq!(DomainHost::merge_command(0x0147, 0x0000), 0x0140);
    assert_eq!(DomainHost::merge_command(0x0000, 0xFFFF), 0x0407);
}

#[test]
fn dma_window_is_the_grant_and_nothing_next_to_it() {
    let (mut h, usb, net) = usb_host();
    assert_eq!(h.check_dma(usb, 0x1CB_0000, 0x1_0000), Ok(()));
    assert_eq!(h.check_dma(usb, 0x1CB_F000, 0x2000), Err(Refusal::DmaOutsideWindow), "one page past the end");
    assert_eq!(h.check_dma(usb, 0x1CB_0000 - 4, 8), Err(Refusal::DmaOutsideWindow), "straddling the start");
    assert_eq!(h.check_dma(usb, 0x1CC_0000, 0x10), Err(Refusal::DmaOwnedByAnother), "the neighbour domain's window");
    assert_eq!(h.check_dma(usb, 0x1400000, 0x10), Err(Refusal::DmaOutsideWindow), "kernel image");
    assert_eq!(h.check_dma(net, 0x1CC_0000, 0x1000), Ok(()));
    assert_eq!(Refusal::DmaOutsideWindow.label(), "dma-outside-window");
}

#[test]
fn two_domains_cannot_hold_the_same_window() {
    let (mut h, _usb, net) = usb_host();
    assert!(h.grant(net, Resource::Dma { base: 0x1CB_8000, len: 0x1000 }).is_err());
    assert!(h.grant(net, Resource::PciFn { bus: 0, dev: 4, func: 0 }).is_err());
}

#[test]
fn endpoints_and_pointers() {
    let (mut h, usb, _) = usb_host();
    assert_eq!(h.check_endpoint(usb, 0, true), Ok(()));
    assert_eq!(h.check_endpoint(usb, 0, false), Err(Refusal::EndpointNotGranted));
    assert_eq!(h.check_endpoint(usb, 1, true), Err(Refusal::EndpointNotGranted));
    assert_eq!(h.check_endpoint(usb, 40, true), Err(Refusal::EndpointNotGranted));
    assert_eq!(h.check_user_range(usb, 0x2010_0000, 16, 0x2010_0000, 0x1000), Ok(()));
    assert_eq!(h.check_user_range(usb, 0x2010_0FF8, 16, 0x2010_0000, 0x1000), Err(Refusal::PointerOutsideDomain));
    assert_eq!(h.check_user_range(usb, 0x1400000, 16, 0x2010_0000, 0x1000), Err(Refusal::PointerOutsideDomain), "a kernel pointer");
    assert_eq!(h.check_user_range(usb, u64::MAX - 4, 16, 0x2010_0000, 0x1000), Err(Refusal::PointerOutsideDomain), "wrap");
}

#[test]
fn the_planted_permissive_host_lets_the_same_accesses_through() {
    // FAIL-FIRST EVIDENCE: the refusals above are what stops these. With the plant they all succeed.
    let (mut h, usb, _) = usb_host();
    h.plant_permit_all();
    assert_eq!(h.check_pci(usb, 0, 9, 0, 0x00, 4, false, 0), Ok(()));
    assert_eq!(h.check_pci(usb, 0, 4, 0, 0x10, 4, true, 0xFFFF_FFFF), Ok(()));
    assert_eq!(h.check_dma(usb, 0x1400000, 0x10), Ok(()));
    assert_eq!(h.check_endpoint(usb, 7, true), Ok(()));
    assert_eq!(h.check_user_range(usb, 0x1400000, 16, 0x2010_0000, 0x1000), Ok(()));
}

#[test]
fn lifecycle_fault_kill_restart_budget() {
    let (mut h, usb, _) = usb_host();
    assert_eq!(h.info(usb).unwrap().state, DomState::Ready);
    h.mark_started(usb).unwrap();
    assert_eq!(h.info(usb).unwrap().state, DomState::Running);
    assert_eq!(h.mark_stopped(usb, StopKind::Fault { vector: 14, cr2: 0x1400000, rip: 0x2010_0000 }), Ok(DomState::Faulted));
    assert!(h.may_restart(usb));
    h.mark_started(usb).unwrap();
    assert_eq!(h.mark_stopped(usb, StopKind::Kill), Ok(DomState::Killed));
    assert!(h.may_restart(usb));
    h.mark_started(usb).unwrap();
    assert_eq!(h.mark_stopped(usb, StopKind::Kill), Ok(DomState::Killed));
    assert!(!h.may_restart(usb), "the budget of 2 is spent");
    assert_eq!(h.info(usb).unwrap().state, DomState::Dead);
    assert_eq!(h.info(usb).unwrap().starts, 3);
    assert_eq!(h.info(usb).unwrap().faults, 1);
    assert_eq!(h.info(usb).unwrap().kills, 2);
    // a domain that exited by itself is not restarted
    let other = h.create("x", 5).unwrap();
    h.mark_started(other).unwrap();
    h.mark_stopped(other, StopKind::Exit(0)).unwrap();
    assert!(!h.may_restart(other));
    // retire takes every grant away
    h.retire(usb);
    assert_eq!(h.check_pci(usb, 0, 4, 0, 0, 4, false, 0), Err(Refusal::PciFnNotGranted));
}

#[test]
fn the_ring_drops_and_counts() {
    let mut r = MsgRing::<4>::new();
    for i in 0..4u8 {
        r.send(&[i; MSG_LEN]).unwrap();
    }
    assert_eq!(r.send(&[9; MSG_LEN]), Err(Refusal::IpcFull));
    assert_eq!((r.sent, r.dropped, r.len()), (4, 1, 4));
    assert_eq!(r.recv().unwrap()[0], 0);
    r.send(&[7; MSG_LEN]).unwrap();
    let got: Vec<u8> = core::iter::from_fn(|| r.recv()).map(|m| m[0]).collect();
    assert_eq!(got, vec![1, 2, 3, 7], "FIFO across the wrap");
    r.send(&[1; MSG_LEN]).unwrap();
    r.clear();
    assert!(r.is_empty());
}

#[test]
fn syscall_numbers_are_stable() {
    for (n, s) in [
        (1, DSys::Yield),
        (2, DSys::Exit),
        (3, DSys::Log),
        (4, DSys::PciRead),
        (5, DSys::PciWrite),
        (6, DSys::IpcSend),
        (7, DSys::IpcRecv),
        (8, DSys::DmaCheck),
        (9, DSys::IrqPoll),
        (11, DSys::PortIn),
        (10, DSys::GrantQuery),
        (12, DSys::PortOut),
        (39, DSys::NotifWait),
    ] {
        assert_eq!(DSys::from_u64(n), Some(s));
        assert_eq!(s as u64, n);
    }
    assert_eq!(DSys::from_u64(0), None);
    assert_eq!(DSys::from_u64(13), None);
}

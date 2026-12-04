// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DESKTOP-NIC-REGRESSION-1: a model of a chipset PCIe port (the desktop's 00:15.3, the port above the RTL8168) driven by `synthyrion_pci::link::plan`.
//! The model trains its link only when a device is electrically present AND Link Disable is clear AND the port is in D0 AND a retrain was requested.
//! A plan that leaves any of those wrong fails the matching test; a port with nothing behind it stays down however good the plan is (that last test
//! is the point: software cannot make an absent device appear).
#![forbid(unsafe_code)]
use synthyrion_pci::link::*;

#[derive(Clone, Copy)]
struct Port {
    present: bool,
    ctl: u16,
    pm: u8,
    up: bool,
}

impl Port {
    fn new(present: bool, ctl: u16, pm: u8, up: bool) -> Port {
        Port { present, ctl, pm, up }
    }
    fn facts(&self) -> PortFacts {
        PortFacts { port_type: PORT_ROOT, link_ctl: self.ctl, link_sta: if self.up { LSTA_DLLLA | 0x0011 } else { 0x1100 }, pm_state: Some(self.pm), device_behind: self.up }
    }
    /// The software-visible effect of the register writes in `p`, then what the link does.
    fn apply(&mut self, p: WakePlan) {
        if p.to_d0 {
            self.pm = 0;
        }
        if let Some(c) = p.new_link_ctl {
            self.ctl = c & !LCTL_RETRAIN; // the retrain bit is a pulse, it reads back 0
            if c & LCTL_RETRAIN != 0 && self.present && self.ctl & LCTL_LINK_DISABLE == 0 && self.pm == 0 {
                self.up = true;
            }
        }
    }
}

fn wake(mut p: Port) -> Port {
    let plan = plan(&p.facts());
    p.apply(plan);
    p
}

#[test]
fn a_port_left_with_link_disable_set_is_brought_back() {
    // the thing a previous run (or firmware) could have left behind: Link Disable (bit 4) set, device fine
    let after = wake(Port::new(true, LCTL_LINK_DISABLE, 0, false));
    assert!(after.up, "link must train once Link Disable is cleared and a retrain requested");
    assert_eq!(after.ctl & LCTL_LINK_DISABLE, 0);
}

#[test]
fn a_port_in_d3_is_brought_back_to_d0() {
    let after = wake(Port::new(true, 0, 3, false));
    assert_eq!(after.pm, 0);
    assert!(after.up);
}

#[test]
fn a_port_that_simply_has_not_trained_is_retrained() {
    let after = wake(Port::new(true, 0, 0, false));
    assert!(after.up);
}

#[test]
fn the_plan_changes_only_the_two_link_control_bits_and_keeps_aspm_and_the_rest() {
    let ctl = 0b0000_0011_1100_0111 | LCTL_LINK_DISABLE; // ASPM bits 1:0, RCB, common clock, extended sync ... as read
    let p = plan(&PortFacts { port_type: PORT_DOWNSTREAM, link_ctl: ctl, link_sta: 0x1100, pm_state: Some(0), device_behind: false });
    let new = p.new_link_ctl.unwrap();
    assert_eq!(new & !(LCTL_LINK_DISABLE | LCTL_RETRAIN), ctl & !(LCTL_LINK_DISABLE | LCTL_RETRAIN));
    assert_eq!(new & LCTL_LINK_DISABLE, 0);
    assert_ne!(new & LCTL_RETRAIN, 0);
    assert!(!p.to_d0, "already D0: no PM write");
}

#[test]
fn a_port_whose_link_is_already_up_is_left_exactly_alone() {
    let p = Port::new(true, 0x0040, 0, true);
    assert!(plan(&p.facts()).is_noop());
    let after = wake(p);
    assert_eq!((after.ctl, after.pm, after.up), (0x0040, 0, true));
}

#[test]
fn only_root_and_downstream_ports_are_touched() {
    for t in [0u8, 1, 5, 7, 8, 9, 0xF] {
        let f = PortFacts { port_type: t, link_ctl: LCTL_LINK_DISABLE, link_sta: 0x1100, pm_state: Some(3), device_behind: false };
        assert!(plan(&f).is_noop(), "port type {t}");
    }
}

#[test]
fn a_port_with_nothing_behind_it_stays_down_whatever_software_does() {
    // THE HONEST CASE: this is what the desktop's 00:15.1 and 00:15.3 look like if the card's link is electrically absent.
    for (ctl, pm) in [(0u16, 0u8), (LCTL_LINK_DISABLE, 0), (0, 3), (LCTL_LINK_DISABLE, 3)] {
        let after = wake(Port::new(false, ctl, pm, false));
        assert!(!after.up, "ctl={ctl:#x} pm={pm}: no device, no link");
    }
}

#[test]
fn no_pm_capability_means_no_pm_write() {
    let p = plan(&PortFacts { port_type: PORT_ROOT, link_ctl: 0, link_sta: 0x1100, pm_state: None, device_behind: false });
    assert!(!p.to_d0);
    assert!(p.new_link_ctl.is_some());
}

#[test]
fn a_port_that_cannot_report_link_active_but_has_a_device_answering_behind_it_is_not_retrained() {
    // a working link on a port without DLLLA reporting (QEMU's root ports, some chipset ports): DLLLA reads 0, the device answers. Retraining it would drop it.
    let f = PortFacts { port_type: PORT_ROOT, link_ctl: 0, link_sta: 0x0204, pm_state: Some(0), device_behind: true };
    assert!(plan(&f).is_noop());
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The EHCI ownership handoff the kernel performs for a ring-3 USB domain (`synthyrion_driver::legsup`): proved against a model of the controller's config space,
//! both for a firmware that answers and for one that never does, with the PLANTED handoff that gives up instead of taking the controller (fail-first).
#![forbid(unsafe_code)]
use synthyrion_driver::legsup::{ehci_take, CfgAccess, Handoff, FW_OWNED, OS_OWNED, SMI_OFF_CLEAR};

/// A config space with a capability chain: a non-legacy capability at 0x40 pointing to the legacy-support capability at 0x50 (USBLEGSUP) and USBLEGCTLSTS at 0x54.
struct Model {
    words: [u32; 64],
    /// The firmware drops its semaphore after this many waits once the OS bit is set (None: never).
    fw_answers_after: Option<u32>,
    waited: u32,
    ctl_writes: Vec<u32>,
}

impl Model {
    fn new(fw_answers_after: Option<u32>) -> Self {
        let mut words = [0u32; 64];
        words[0x40 / 4] = 0x0000_5002; // id 2, next 0x50 (some other capability)
        words[0x50 / 4] = 0x0001_0001; // id 1 (legacy support), firmware-owned set, OS-owned clear
        words[0x54 / 4] = 0x0010_6007; // SMI enables on (the value measured on the test server)
        Model { words, fw_answers_after, waited: 0, ctl_writes: vec![] }
    }
}

impl CfgAccess for Model {
    fn read(&mut self, off: u8) -> u32 {
        self.words[off as usize / 4]
    }
    fn write(&mut self, off: u8, value: u32) {
        if off == 0x54 {
            self.ctl_writes.push(value);
            self.words[0x54 / 4] = value & 0xFFFF; // the enables follow the write; every status bit (31:16) is write-1-to-clear
            return;
        }
        self.words[off as usize / 4] = value;
    }
    fn wait_ms(&mut self, _ms: u32) {
        self.waited += 1;
        if let (Some(n), true) = (self.fw_answers_after, self.words[0x50 / 4] & OS_OWNED != 0) {
            if self.waited >= n {
                self.words[0x50 / 4] &= !FW_OWNED;
            }
        }
    }
}

#[test]
fn a_fw_that_answers_releases_the_controller() {
    let mut m = Model::new(Some(3));
    assert_eq!(ehci_take(&mut m, 0x40, 100), Handoff::Released);
    assert_eq!(m.words[0x50 / 4] & FW_OWNED, 0);
    assert_ne!(m.words[0x50 / 4] & OS_OWNED, 0);
}

#[test]
fn a_fw_that_never_answers_is_overridden_after_the_wait() {
    let mut m = Model::new(None);
    assert_eq!(ehci_take(&mut m, 0x40, 20), Handoff::Taken);
    assert_eq!(m.words[0x50 / 4] & FW_OWNED, 0, "the firmware-owned semaphore is cleared by the kernel");
    assert_ne!(m.words[0x50 / 4] & OS_OWNED, 0);
    assert_eq!(m.waited, 20, "it waited the whole allowance first");
}

#[test]
fn every_smi_enable_is_switched_off_and_status_cleared() {
    for answers in [Some(1), None] {
        let mut m = Model::new(answers);
        ehci_take(&mut m, 0x40, 10);
        assert_eq!(m.ctl_writes, vec![SMI_OFF_CLEAR]);
        assert_eq!(m.words[0x54 / 4] & 0xFFFF, 0, "no SMI enable survives");
    }
}

#[test]
fn no_legacy_capability_means_nothing_to_take() {
    let mut m = Model::new(None);
    m.words[0x40 / 4] = 0x0000_0002; // the only capability is not legacy support and ends the chain
    assert_eq!(ehci_take(&mut m, 0x40, 10), Handoff::NoCapability);
    assert!(m.ctl_writes.is_empty());
    assert_eq!(ehci_take(&mut m, 0, 10), Handoff::NoCapability, "EECP 0 = no extended capabilities");
}

#[test]
fn a_looping_capability_chain_terminates() {
    let mut m = Model::new(None);
    m.words[0x40 / 4] = 0x0000_4002; // points at itself
    assert_eq!(ehci_take(&mut m, 0x40, 10), Handoff::NoCapability);
}

/// FAIL-FIRST: the planted handoff -- the one the domain had to attempt through the refused write, which waits and gives up -- leaves the firmware owning the
/// controller on a firmware that never answers. Against the real function this test's assertion is the one `a_fw_that_never_answers_is_overridden_after_the_wait`
/// makes, so the plant proves that assertion CAN fail.
fn planted_give_up<C: CfgAccess>(cfg: &mut C, eecp: u8, max_wait_ms: u32) -> Handoff {
    let dw = cfg.read(eecp);
    let _ = dw;
    let cur = cfg.read(0x50);
    cfg.write(0x50, cur | OS_OWNED);
    for _ in 0..max_wait_ms {
        if cfg.read(0x50) & FW_OWNED == 0 {
            return Handoff::Released;
        }
        cfg.wait_ms(1);
    }
    Handoff::Taken // claims it took it; did not clear the semaphore
}

#[test]
fn the_planted_give_up_is_convicted() {
    let mut m = Model::new(None);
    planted_give_up(&mut m, 0x40, 20);
    assert_ne!(m.words[0x50 / 4] & FW_OWNED, 0, "the plant leaves the firmware owning the controller: the real function's assertion would fail on it");
}

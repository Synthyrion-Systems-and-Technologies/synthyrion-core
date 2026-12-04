// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Waking a PCIe port whose link is down** (lane DOM-RTL8168 / DESKTOP-NIC-REGRESSION-1, 2026-10-19).
//!
//! When an expected device is missing from the bus, the only software-visible causes at the port above it are: the port's Link Disable bit is set, the
//! port is in a low-power PM state, or the link simply has not (re)trained. [`plan`] decides, from what a root/downstream port reports, the register
//! values that undo each of those -- clear Link Disable (Link Control bit 4), request a retrain (bit 5), return the port to D0 -- and nothing else. It never
//! touches a port whose link is already up (DLLLA, Link Status bit 13), a port that is not a root/downstream port, or any bit but those two. Pure and safe,
//! so a model of the port's registers drives it both ways.
//!
//! **What this does NOT claim:** it cannot make an absent device appear. If nothing is electrically behind the port, the link stays down after a perfect
//! plan; that is the evidence that the cause is not software (see `docs`: DESKTOP-NIC-REGRESSION-1).

/// PCIe capability register: Device/Port Type field (bits 7:4 of the capabilities word).
pub const PORT_ROOT: u8 = 4;
pub const PORT_DOWNSTREAM: u8 = 6;
/// Link Control bit 4: Link Disable. Bit 5: Retrain Link.
pub const LCTL_LINK_DISABLE: u16 = 1 << 4;
pub const LCTL_RETRAIN: u16 = 1 << 5;
/// Link Status bit 13: Data Link Layer Link Active.
pub const LSTA_DLLLA: u16 = 1 << 13;

/// What a port reports (all read-only reads).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortFacts {
    /// PCIe capability "Device/Port Type" (4 = root port, 6 = downstream port of a switch).
    pub port_type: u8,
    pub link_ctl: u16,
    pub link_sta: u16,
    /// The port's own PM state (PMCSR bits 1:0), `None` when it has no PM capability.
    pub pm_state: Option<u8>,
    /// A device answers a configuration read on the port's secondary bus (device 0, function 0). A port that does not implement Data Link Layer Link
    /// Active reporting shows DLLLA = 0 even with a working link; a device answering behind it is the proof the link is fine, and such a port is never retrained.
    pub device_behind: bool,
}

/// The writes to make. `None` = leave that register alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct WakePlan {
    /// The new Link Control value (Link Disable cleared, Retrain set; every other bit as read).
    pub new_link_ctl: Option<u16>,
    /// Put the port back in D0 (write PMCSR with state bits 0).
    pub to_d0: bool,
}

impl WakePlan {
    pub fn is_noop(&self) -> bool {
        self.new_link_ctl.is_none() && !self.to_d0
    }
}

/// Decide what to write to a port. A no-op for a link that is already active and for anything that is not a root or downstream port.
pub fn plan(f: &PortFacts) -> WakePlan {
    if !matches!(f.port_type, PORT_ROOT | PORT_DOWNSTREAM) || f.link_sta & LSTA_DLLLA != 0 || f.device_behind {
        return WakePlan::default();
    }
    WakePlan { new_link_ctl: Some((f.link_ctl & !LCTL_LINK_DISABLE) | LCTL_RETRAIN), to_d0: matches!(f.pm_state, Some(s) if s != 0) }
}

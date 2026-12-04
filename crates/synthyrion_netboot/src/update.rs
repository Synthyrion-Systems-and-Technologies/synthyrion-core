// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **AUTO-UPDATE-1, the decision core** (SALVAGE-KERN, 2026-10-01; owner AUTO-UPDATE-1, amended 11:15).
//!
//! Owner's words: *updates are NEVER pushed. A new signed image is ANNOUNCED; each device REQUESTS it; the server serves ONE
//! download at a time (a single-slot queue). The first device to update is the canary; the other devices' requests are
//! honoured, one at a time, only after the canary's health passes; any machine failing health rolls back by itself.*
//!
//! This module is the pure half: no sockets, no disk, no clock of its own (every method takes `now` in the caller's
//! units), so every rule is driven by a host test, including the negative controls. Two state machines:
//!
//! * [`Server`] -- what the update server decides: which request gets the single download slot, who is the canary, when the
//!   others are let in, when a version is quarantined.
//! * [`SlotState`] -- what a DEVICE decides at boot: run the new image once or twice on trial, and fall back to the
//!   previous one unless the new image marked itself healthy first. A watchdog reset counts as a failed trial, which is
//!   why a reset-capable watchdog is a precondition of unattended rollback.
//!
//! Authenticity is NOT decided here: a [`Manifest`] is accepted only through [`Manifest::verify`], under the same ML-DSA-87
//! anchors the kernel already trusts for netboot, with its own context string so a kernel signature cannot be replayed as a
//! manifest signature (or the reverse).

use alloc::collections::BTreeSet;
use alloc::vec::Vec;

/// A device's identity: the first 8 bytes of SHA3-512 of its raw public key (we identify by raw key, never X.509).
pub type DeviceId = [u8; 8];

/// ML-DSA context for manifests. Distinct from `CTX` (kernel images) and the remote-command context.
pub const MANIFEST_CTX: &[u8] = b"SYNT-UPDATE-MANIFEST-v1";

/// Serialized manifest length: version(4) + len(4) + wire digest(32) + health window secs(2).
pub const MANIFEST_LEN: usize = 4 + 4 + 32 + 2;

/// The announcement of one signed image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Manifest {
    /// Monotonic image version; a device updates only to a strictly greater one.
    pub version: u32,
    /// Image length in bytes.
    pub len: u32,
    /// The 32-byte netboot wire digest of the image (`crate::wire_digest`).
    pub digest: [u8; 32],
    /// How long a freshly updated device has to report healthy before it is treated as failed.
    pub health_secs: u16,
}

impl Manifest {
    /// Big-endian serialization.
    pub fn to_bytes(&self) -> [u8; MANIFEST_LEN] {
        let mut b = [0u8; MANIFEST_LEN];
        b[0..4].copy_from_slice(&self.version.to_be_bytes());
        b[4..8].copy_from_slice(&self.len.to_be_bytes());
        b[8..40].copy_from_slice(&self.digest);
        b[40..42].copy_from_slice(&self.health_secs.to_be_bytes());
        b
    }

    /// Parse; `None` unless exactly [`MANIFEST_LEN`] bytes.
    pub fn from_bytes(b: &[u8]) -> Option<Manifest> {
        if b.len() != MANIFEST_LEN {
            return None;
        }
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&b[8..40]);
        Some(Manifest {
            version: u32::from_be_bytes([b[0], b[1], b[2], b[3]]),
            len: u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
            digest,
            health_secs: u16::from_be_bytes([b[40], b[41]]),
        })
    }

    /// The ONLY way to obtain a manifest from bytes that came off a wire or a disk: it must carry a valid detached ML-DSA-87
    /// signature (over the serialized bytes, context [`MANIFEST_CTX`]) under one of `anchors`.
    pub fn verify(bytes: &[u8], sig: &[u8], anchors: &[[u8; crate::PK_LEN]]) -> Option<Manifest> {
        let m = Manifest::from_bytes(bytes)?;
        if m.len == 0 {
            return None;
        }
        for pk in anchors {
            if pk.iter().all(|b| *b == 0) {
                continue; // an unprovisioned slot never verifies anything
            }
            if synthyrion_mldsa::verify(pk, bytes, MANIFEST_CTX, sig) {
                return Some(m);
            }
        }
        None
    }
}

/// The server's answer to one request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply {
    /// You hold the single download slot for this version: fetch it now.
    Grant(u32),
    /// Another device is downloading; ask again later.
    Wait,
    /// The canary has not yet reported this version healthy; ask again later.
    NotYet,
    /// You already have this version or a newer one.
    UpToDate,
    /// This version failed on the canary and will not be offered.
    Quarantined,
}

/// The update server's decision state.
#[derive(Debug, Default)]
pub struct Server {
    current: Option<Manifest>,
    canary: Option<DeviceId>,
    canary_since: u64,
    canary_healthy: bool,
    quarantined: bool,
    slot: Option<(DeviceId, u64)>, // (holder, lease expiry)
    healthy: BTreeSet<DeviceId>,
    /// How long a granted download slot is held before it is presumed lost.
    lease: u64,
}

impl Server {
    /// A server whose download slots expire after `lease` time units.
    pub fn new(lease: u64) -> Self {
        Server { lease, ..Server::default() }
    }

    /// Announce a manifest. Only a strictly newer version replaces the current one, and doing so resets canary state.
    pub fn publish(&mut self, m: Manifest) -> bool {
        if self.current.is_some_and(|c| m.version <= c.version) {
            return false;
        }
        self.current = Some(m);
        self.canary = None;
        self.canary_since = 0;
        self.canary_healthy = false;
        self.quarantined = false;
        self.slot = None;
        self.healthy.clear();
        true
    }

    /// The manifest currently announced.
    pub fn current(&self) -> Option<&Manifest> {
        self.current.as_ref()
    }

    /// Device `dev`, running `have`, asks for the update at time `now`.
    pub fn request(&mut self, dev: DeviceId, have: u32, now: u64) -> Reply {
        let Some(cur) = self.current else { return Reply::UpToDate };
        if have >= cur.version || self.healthy.contains(&dev) {
            return Reply::UpToDate;
        }
        if self.quarantined {
            return Reply::Quarantined;
        }
        // an expired lease means the holder vanished mid-download: free the slot
        if let Some((_, until)) = self.slot {
            if now >= until {
                self.slot = None;
            }
        }
        if let Some((holder, _)) = self.slot {
            if holder != dev {
                return Reply::Wait;
            }
        }
        // A canary that was granted the image and never reported (powered off, unreachable) must not hold the whole fleet
        // hostage: after its download lease plus the manifest's health window, the role passes to the next device that asks.
        if let Some(c) = self.canary {
            let patience = self.lease.saturating_add(u64::from(cur.health_secs));
            if c != dev && !self.canary_healthy && now >= self.canary_since.saturating_add(patience) {
                self.canary = None;
            }
        }
        match self.canary {
            None => {
                self.canary = Some(dev); // the first device to ask is the canary
                self.canary_since = now;
            }
            Some(c) if c == dev => {}
            Some(_) => {
                if !self.canary_healthy {
                    return Reply::NotYet;
                }
            }
        }
        self.slot = Some((dev, now.saturating_add(self.lease)));
        Reply::Grant(cur.version)
    }

    /// The device finished (or abandoned) its download: free the slot if it held it.
    pub fn done(&mut self, dev: DeviceId) {
        if self.slot.is_some_and(|(h, _)| h == dev) {
            self.slot = None;
        }
    }

    /// A device reports the result of running version `version` after its update. A canary failure quarantines the version;
    /// a canary success opens the gate for everyone else.
    pub fn health(&mut self, dev: DeviceId, version: u32, ok: bool) {
        if self.current.map(|c| c.version) != Some(version) {
            return; // a stale report about some other version
        }
        self.done(dev);
        if self.canary == Some(dev) {
            if ok {
                self.canary_healthy = true;
            } else {
                self.quarantined = true;
            }
        }
        if ok {
            self.healthy.insert(dev);
        }
    }

    /// Devices that have reported the current version healthy.
    pub fn healthy_count(&self) -> usize {
        self.healthy.len()
    }

    /// Is the current version quarantined?
    pub fn is_quarantined(&self) -> bool {
        self.quarantined
    }
}

/// One of the two image slots on a device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    /// Slot A.
    A,
    /// Slot B.
    B,
}

impl Slot {
    /// The other slot.
    pub const fn other(self) -> Slot {
        match self {
            Slot::A => Slot::B,
            Slot::B => Slot::A,
        }
    }
}

/// The device's boot-slot record (persisted by the loader; this is its pure logic).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotState {
    /// The slot known good.
    pub active: Slot,
    /// A freshly written slot on trial, with the boots it has left.
    pub trying: Option<(Slot, u8)>,
}

/// Boots a new image gets before the device gives up on it (the first boot plus one retry for a transient fault).
pub const TRIAL_BOOTS: u8 = 2;

impl SlotState {
    /// A device whose known-good image is in `active`.
    pub const fn new(active: Slot) -> Self {
        SlotState { active, trying: None }
    }

    /// A new image has been written (and verified) to the inactive slot: put it on trial.
    pub fn begin_trial(&mut self) {
        self.trying = Some((self.active.other(), TRIAL_BOOTS));
    }

    /// The loader's decision at power-on: which slot to boot. A trial slot with boots left is booted and one boot is spent
    /// BEFORE it runs, so a hang or a watchdog reset that never reaches [`mark_healthy`](Self::mark_healthy) still consumes
    /// the trial. When the trial is spent the device rolls back by itself.
    pub fn on_boot(&mut self) -> Slot {
        match self.trying {
            Some((slot, left)) if left > 0 => {
                self.trying = Some((slot, left - 1));
                slot
            }
            Some(_) => {
                self.trying = None; // trial spent without a healthy mark: ROLL BACK
                self.active
            }
            None => self.active,
        }
    }

    /// The running image passed its health checks: the trial slot becomes the known-good one.
    pub fn mark_healthy(&mut self, running: Slot) {
        if let Some((slot, _)) = self.trying {
            if slot == running {
                self.active = slot;
                self.trying = None;
            }
        }
    }

    /// Did the last decision roll back? (Diagnostic: true when no trial is pending and the booted slot is the old one.)
    pub fn has_trial(&self) -> bool {
        self.trying.is_some()
    }
}

/// Used by tests and by callers that need a stable sorted list of healthy devices.
pub fn sorted(ids: impl IntoIterator<Item = DeviceId>) -> Vec<DeviceId> {
    let mut v: Vec<DeviceId> = ids.into_iter().collect();
    v.sort();
    v
}

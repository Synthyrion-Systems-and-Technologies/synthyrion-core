// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B24 / F22 -- a guest's assigned device lives in the guest's OWN VT-d domain.**
//!
//! HYPERVISOR-PLACE-1: the kernel keeps only the privileged part. A device handed to a guest does DMA with *guest-physical* addresses; the unit must
//! translate them through a second-level table that holds exactly what the guest's EPT holds, and nothing else. This module is that policy, pure and
//! `forbid(unsafe_code)`, over the per-window `Tables::map` / `unmap` that already exist in [`crate::vtd`]:
//!
//! * one **domain per guest** (`create_guest`); IOVA = guest-physical address;
//! * a device is **assigned to exactly one guest** (`assign_device`); a second assignment is refused, a guest that is destroyed releases its devices
//!   (their context entry is cleared, so the unit faults every DMA of them);
//! * `map` refuses a host frame in a **protected range** (kernel, the table pool itself, anything the caller lists), a frame that **another guest**
//!   already holds, an **overlapping / conflicting** guest-physical page, and a write permission the caller did not ask for;
//! * `unmap` returns a [`Pending`] token: the IOTLB may still serve the page until [`Pending::commit`] ran the domain-selective invalidation;
//! * `mirror_check` states the **same-memory property**: every page the device can reach is a page the guest's EPT maps to the SAME host frame, and
//!   the device can write it only where the EPT lets the guest write it.
//!
//! The QEMU proof (VM, not bare metal) drives the same tables through `intel-iommu`; this module is what it checks.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::vtd::{self, BuildError, Fault, ProgramError, Regs, Tables};

const PAGE: u64 = 0x1000;

/// Why a guest-domain operation was refused. Every refusal changes nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuestDomError {
    /// A domain id of 0, or an id that already names a guest.
    BadId,
    /// No such guest.
    NoGuest,
    /// The device is already assigned to a guest (this one or another): detach it first.
    AlreadyAssigned,
    /// The device is not assigned to this guest.
    NotAssigned,
    /// The host frame lies in a protected range (kernel, table pool, caller-listed).
    Protected,
    /// The host frame is already mapped into ANOTHER guest's domain.
    FrameOfAnotherGuest,
    /// The guest-physical page is already mapped (to a different frame, or with different rights).
    Overlap,
    /// The guest-physical page is not mapped.
    NotMapped,
    /// An address that is not page aligned.
    Unaligned,
    /// The table builder refused (pool exhausted, address beyond the unit's width, ...).
    Build(BuildError),
}

impl From<BuildError> for GuestDomError {
    fn from(e: BuildError) -> Self {
        match e {
            BuildError::Conflict => GuestDomError::Overlap,
            BuildError::NotMapped => GuestDomError::NotMapped,
            other => GuestDomError::Build(other),
        }
    }
}

/// One guest's side of the books: its second-level root and what is mapped (`gpa -> (hpa, write)`).
struct Guest {
    slpt: u64,
    maps: BTreeMap<u64, (u64, bool)>,
}

/// A table change that is NOT yet visible to the unit's caches: until [`Pending::commit`] a DMA to an unmapped page (or from a detached device) can still
/// succeed from the IOTLB / context cache.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use = "an unmap or detach is only effective after the invalidation (Pending::commit)"]
pub struct Pending {
    /// The domain whose IOTLB entries must be dropped.
    pub did: u16,
    /// Table memory written, `[addr, addr + len)`.
    pub addr: u64,
    pub len: usize,
    /// True when a context entry changed (needs the global context/IOTLB invalidation), false for a leaf change (domain-selective).
    pub context: bool,
}

impl Pending {
    /// Flush the written table bytes and invalidate: domain-selective for a leaf change, global for a context change.
    pub fn commit<R: Regs + ?Sized>(self, r: &R) -> Result<(), ProgramError> {
        if self.context {
            vtd::commit_changes(r, self.addr, self.len)
        } else {
            vtd::commit_unmap(r, self.addr, self.len, self.did)
        }
    }
}

/// All guest domains of ONE remapping unit.
pub struct GuestDomains<'a> {
    tables: Tables<'a>,
    protected: Vec<(u64, u64)>,
    guests: BTreeMap<u16, Guest>,
    devices: BTreeMap<(u8, u8), u16>,
}

impl<'a> GuestDomains<'a> {
    /// `protected` are half-open host-physical ranges a guest can never be given; the table pool itself is added automatically.
    pub fn new(tables: Tables<'a>, protected: &[(u64, u64)]) -> Self {
        let mut p: Vec<(u64, u64)> = protected.to_vec();
        p.push(tables.pool_range());
        GuestDomains { tables, protected: p, guests: BTreeMap::new(), devices: BTreeMap::new() }
    }

    pub fn tables(&self) -> &Tables<'a> {
        &self.tables
    }

    /// A new guest domain `did` (non-zero, unused) with an empty I/O address space.
    pub fn create_guest(&mut self, did: u16) -> Result<(), GuestDomError> {
        if did == 0 || self.guests.contains_key(&did) {
            return Err(GuestDomError::BadId);
        }
        let slpt = self.tables.new_domain_root()?;
        self.guests.insert(did, Guest { slpt, maps: BTreeMap::new() });
        Ok(())
    }

    /// Bind the device at `bus`/`devfn` to guest `did`'s domain. A device that is already bound anywhere is refused: a device is in exactly ONE domain.
    pub fn assign_device(&mut self, bus: u8, devfn: u8, did: u16) -> Result<(), GuestDomError> {
        let slpt = self.guests.get(&did).ok_or(GuestDomError::NoGuest)?.slpt;
        if self.devices.contains_key(&(bus, devfn)) {
            return Err(GuestDomError::AlreadyAssigned);
        }
        self.tables.attach(bus, devfn, did, slpt)?;
        self.devices.insert((bus, devfn), did);
        Ok(())
    }

    /// Take the device back from guest `did`. The result MUST be committed before the device is considered contained.
    pub fn detach_device(&mut self, bus: u8, devfn: u8, did: u16) -> Result<Pending, GuestDomError> {
        if self.devices.get(&(bus, devfn)) != Some(&did) {
            return Err(GuestDomError::NotAssigned);
        }
        self.tables.detach(bus, devfn)?;
        self.devices.remove(&(bus, devfn));
        let (addr, len) = self.tables.used_range();
        Ok(Pending { did, addr, len, context: true })
    }

    fn is_protected(&self, hpa: u64) -> bool {
        // a frame whose end does not fit a physical address cannot be proven clear of the protected ranges: it is PROTECTED (refused), never wrapped
        let Some(end) = hpa.checked_add(PAGE) else { return true };
        self.protected.iter().any(|&(s, e)| hpa < e && s < end)
    }

    /// Give guest `did` the 4 KiB host frame `hpa` at guest-physical `gpa` (`write` = the device may write it).
    pub fn map(&mut self, did: u16, gpa: u64, hpa: u64, write: bool) -> Result<(), GuestDomError> {
        if !gpa.is_multiple_of(PAGE) || !hpa.is_multiple_of(PAGE) {
            return Err(GuestDomError::Unaligned);
        }
        if !self.guests.contains_key(&did) {
            return Err(GuestDomError::NoGuest);
        }
        if self.is_protected(hpa) {
            return Err(GuestDomError::Protected);
        }
        if self.guests.iter().any(|(&d, g)| d != did && g.maps.values().any(|&(h, _)| h == hpa)) {
            return Err(GuestDomError::FrameOfAnotherGuest);
        }
        let slpt = self.guests.get(&did).map(|g| g.slpt).ok_or(GuestDomError::NoGuest)?;
        if let Some(g) = self.guests.get(&did) {
            if g.maps.contains_key(&gpa) {
                return Err(GuestDomError::Overlap);
            }
        }
        self.tables.map(slpt, gpa, hpa, write)?;
        if let Some(g) = self.guests.get_mut(&did) {
            g.maps.insert(gpa, (hpa, write));
        }
        Ok(())
    }

    /// Remove the page at `gpa` from guest `did`. Returns the invalidation that must follow.
    pub fn unmap(&mut self, did: u16, gpa: u64) -> Result<Pending, GuestDomError> {
        if !gpa.is_multiple_of(PAGE) {
            return Err(GuestDomError::Unaligned);
        }
        let slpt = self.guests.get(&did).ok_or(GuestDomError::NoGuest)?.slpt;
        self.tables.unmap(slpt, gpa)?;
        if let Some(g) = self.guests.get_mut(&did) {
            g.maps.remove(&gpa);
        }
        let (addr, len) = self.tables.used_range();
        Ok(Pending { did, addr, len, context: false })
    }

    /// Destroy guest `did`: detach every device, unmap every page. The returned invalidations must all be committed. The domain id stays burnt (the
    /// builder keeps its table pages), so a stale IOTLB entry can never be served to a different guest that reuses the id.
    pub fn destroy_guest(&mut self, did: u16) -> Result<Vec<Pending>, GuestDomError> {
        if !self.guests.contains_key(&did) {
            return Err(GuestDomError::NoGuest);
        }
        let mut out = Vec::new();
        let devs: Vec<(u8, u8)> = self.devices.iter().filter(|(_, &d)| d == did).map(|(&k, _)| k).collect();
        for (b, f) in devs {
            out.push(self.detach_device(b, f, did)?);
        }
        let pages: Vec<u64> = self.guests.get(&did).map(|g| g.maps.keys().copied().collect()).unwrap_or_default();
        for gpa in pages {
            out.push(self.unmap(did, gpa)?);
        }
        Ok(out)
    }

    /// What the unit does with a DMA of device `bus`/`devfn` to `gpa` (the table walk as a model).
    pub fn device_translate(&self, bus: u8, devfn: u8, gpa: u64, write: bool) -> Result<u64, Fault> {
        let (base, _) = self.tables.pool_range();
        vtd::model_translate(self.tables.bytes(), base, self.tables.root(), bus, devfn, gpa, write)
    }

    /// The same-memory property against the guest's EPT, given as `(gpa, hpa, guest_may_write)` for every mapped page: every page of the domain must
    /// be in the EPT at the same frame, and the device may write only where the EPT lets the guest write. `Err(gpa)` names the first offender.
    pub fn mirror_check(&self, did: u16, ept: &[(u64, u64, bool)]) -> Result<(), u64> {
        let g = self.guests.get(&did).ok_or(0u64)?;
        for (&gpa, &(hpa, w)) in &g.maps {
            let ok = ept.iter().any(|&(eg, eh, ew)| eg == gpa && eh == hpa && (!w || ew));
            if !ok {
                return Err(gpa);
            }
        }
        Ok(())
    }

    /// Pages mapped for guest `did`, as `(gpa, hpa, write)`.
    pub fn mappings(&self, did: u16) -> Vec<(u64, u64, bool)> {
        self.guests.get(&did).map(|g| g.maps.iter().map(|(&a, &(h, w))| (a, h, w)).collect()).unwrap_or_default()
    }
}

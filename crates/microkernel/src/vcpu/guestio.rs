// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B24 -- A GUEST'S ASSIGNED DEVICE LIVES IN THE GUEST'S OWN IO SPACE, AND THAT SPACE CAN HOLD NOTHING THE GUEST'S EPT DOES NOT** (KERNEL-VIRT lane, 2026-10-25; HYPERVISOR-PLACE-1, F20 IOSpace).
//!
//! A device handed to a guest does DMA with *guest-physical* addresses. The kernel part of "device assignment" is therefore small and exact, and is built from two objects that already exist: the
//! guest's EPT / NPT space ([`Kernel::ept_map`], F22b) and an IO space ([`Kernel::iospace_create`] / `retype_iospace`, F20). `ept_bind_iospace` ties one to the other:
//!
//! * **One space per guest, one guest per space.** An EPT has at most one bound IO space and an IO space is bound to at most one EPT. The device is assigned the ordinary way
//!   (`iospace_attach_device`, which needs the IOMMU authority); a device not attached to the bound space has no path to the guest's memory at all.
//! * **The IO space is a MIRROR, nothing else.** From the bind on, `ept_map` maps the same frame at `iova = gpa` in the IO space (writable only where the guest's mapping is writable) and
//!   `ept_unmap` removes it. A DIRECT `iospace_map` / `iospace_unmap` on a bound space is refused (`Denied`): the device can reach exactly what the guest's EPT reaches, never more. At bind the
//!   space must be EMPTY (a pre-bound page could be anything); the EPT's existing pages are mirrored in at bind, all or none.
//! * **Order keeps device reach inside guest reach at EVERY instant.** Map: the EPT first, then the IO space (and the EPT page is taken back if the IO map is refused). Unmap: the IO space first
//!   (the port's `unmap` returns only when no cached translation of the page remains), then the EPT. A frame's death sweeps the IO space before the EPT (`destroy_object_state`). Destroying the
//!   EPT unmaps every mirrored page first and unbinds the space; destroying the IO space unbinds it and leaves the EPT as it was.
//! * **[`Kernel::guest_dma_check`]** answers what one DMA from a device at a guest-physical address would reach: the host address, or WHICH rule refuses it. It also cross-checks the IO space against
//!   the EPT model (the same frame, write only where the EPT lets the guest write): a disagreement is `Diverged`, which no sequence of calls can produce -- the observable that proves the mirror.
//!   [`Kernel::guest_io_invariant`] states it for every page.
//!
//! LIMITS, stated at the granularity of the mechanism: this is the KERNEL's bookkeeping and the order of its calls to the IOMMU port. The port is implemented outside the kernel (`synthyrion_kiommu`),
//! so what the VT-d / AMD-Vi hardware does with the table is that crate's evidence, not this file's; the QEMU `intel-iommu` proof of a device DMA-ing through a guest domain is NOT done here. A
//! backend that refuses an unmap leaves the page recorded in BOTH tables and the call refuses (`Invalid`); the destroy paths are best effort and leave what the backend would not remove recorded.
use super::*;

use crate::iospace::IoError;

/// Why binding an IO space to a guest's EPT (or the call that follows it) was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GuestIoError {
    /// A capability is forged, foreign, of the wrong kind, lacks MAP | WRITE, or names an object that does not exist.
    Denied,
    /// The EPT already has an IO space, or the IO space is already some guest's.
    AlreadyBound,
    /// The IO space maps pages already: only an EMPTY space can become a guest's mirror.
    NotEmpty,
    /// The IOMMU refused (no backend, a full table, a mapping rule such as write-xor-execute): nothing was bound.
    Io(IoError),
}

/// What a DMA from a guest's assigned device would meet, when it is refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DmaFault {
    /// The EPT capability is not genuine or lacks READ.
    Denied,
    /// The EPT has no IO space, or the device is not attached to it (no path to this guest's memory).
    NotThisGuest,
    /// The guest-physical page is not mapped in the guest's EPT, so it is not in the device's space either.
    NotMapped,
    /// A write to a page the guest maps read-only.
    ReadOnly,
    /// The IO space and the EPT disagree about the page (frame or write right). The kernel's own invariant: no sequence of calls can produce it.
    Diverged,
}

fn hv_of_io(e: IoError) -> HvError {
    match e {
        IoError::Exhausted => HvError::Exhausted,
        IoError::MissingLevel => HvError::MissingLevel,
        IoError::WriteXorExecute => HvError::WriteExecute,
        IoError::Conflict => HvError::AlreadyMapped,
        _ => HvError::Invalid,
    }
}

impl Kernel {
    /// **Bind an EMPTY IO space to a guest's EPT as its device mirror.** Needs MAP | WRITE on the EPT capability and MAP | WRITE on the IO-space capability. Refused, changing nothing: a forged or
    /// lesser capability (`Denied`), an EPT that already has a space or a space that is already a guest's (`AlreadyBound`), a space that maps any page (`NotEmpty`), an IOMMU refusal while the EPT's
    /// existing pages are mirrored in (`Io`; whatever was mirrored is taken out again).
    pub fn ept_bind_iospace(&mut self, ept: &SealedCap, space: &SealedCap) -> Result<(), GuestIoError> {
        self.note_check();
        let id = self.ept_of(ept, Rights::MAP.union(Rights::WRITE)).map_err(|_| GuestIoError::Denied)?;
        let sp = self.guest_io_space_of(space, Rights::MAP.union(Rights::WRITE)).map_err(|e| if e == IoError::Denied { GuestIoError::Denied } else { GuestIoError::Io(e) })?;
        if !self.h.epts.contains_key(&id) || self.io_space_of_guest(id).is_some() || self.hv_io_bound(sp) {
            return Err(GuestIoError::AlreadyBound);
        }
        // PLANT (`plant_b24_bind_nonempty`): a space that already maps pages becomes a guest's mirror -- the device keeps a window the guest never gave.
        #[cfg(not(feature = "plant_b24_bind_nonempty"))]
        if self.guest_io_count(sp) != Some(0) {
            return Err(GuestIoError::NotEmpty);
        }
        // the EPT's existing pages, mirrored in: (gpa, frame object, guest write right)
        let pages: Vec<(u64, u64, bool)> = if self.h.epts.contains_key(&id) {
            let mut v = Vec::new();
            let mut from = 0u64;
            while let Some((g, host, l, p)) = self.ept_leaf_from(id, from) {
                // the frame object a leaf maps is found by its host address (there is no index from leaf to frame)
                if let Some(f) = self.frame_obj_by_phys(host) {
                    v.push((g, f, p.write));
                }
                from = g.saturating_add(l);
            }
            v
        } else {
            return Err(GuestIoError::Denied);
        };
        for (i, (gpa, fid, write)) in pages.iter().enumerate() {
            if let Err(er) = self.guest_io_map(sp, *gpa, *fid, *write) {
                for (g, _, _) in pages.iter().take(i) {
                    let _ = self.guest_io_unmap(sp, *g);
                }
                return Err(GuestIoError::Io(er));
            }
        }
        // the binding is a word of the IO space's own record (EPT-STATE-1); a memory that refuses it undoes the mirror
        if !self.io_bind_guest(sp, id) {
            for (g, _, _) in pages.iter() {
                let _ = self.guest_io_unmap(sp, *g);
            }
            return Err(GuestIoError::Denied);
        }
        Ok(())
    }

    /// The IO space an EPT is bound to, as its object id (needs READ on the EPT).
    pub fn ept_iospace(&self, ept: &SealedCap) -> Option<Option<u64>> {
        let id = self.ept_of(ept, Rights::READ).ok()?;
        if !self.h.epts.contains_key(&id) {
            return None;
        }
        Some(self.io_space_of_guest(id))
    }

    /// Whether `space` (an IO-space object id) is some guest's mirror.
    pub(crate) fn hv_io_bound(&self, space: u64) -> bool {
        self.io_guest_of(space).is_some()
    }

    /// **What a DMA from `devid` at guest-physical `gpa` would reach** in the guest whose EPT is `ept` (needs READ): the HOST address, or the rule that refuses it.
    pub fn guest_dma_check(&self, ept: &SealedCap, devid: u16, gpa: u64, write: bool) -> Result<u64, DmaFault> {
        let id = self.ept_of(ept, Rights::READ).map_err(|_| DmaFault::Denied)?;
        if !self.h.epts.contains_key(&id) {
            return Err(DmaFault::Denied);
        }
        let Some(sp) = self.io_space_of_guest(id) else { return Err(DmaFault::NotThisGuest) };
        if self.iospace_of_device(devid) != Some(sp) {
            return Err(DmaFault::NotThisGuest);
        }
        let page = gpa & !0xFFF;
        let Some((pa, io_write)) = self.guest_io_lookup(sp, page) else { return Err(DmaFault::NotMapped) };
        if write && !io_write {
            return Err(DmaFault::ReadOnly);
        }
        // the cross-check: the guest's EPT must map the SAME frame, and let the guest write wherever the device may
        let access = if write { Access::Write } else { Access::Read };
        match self.ept_walk_access(id, page, access) {
            Ok(host) if self.spaces.real_phys(host & !0xFFF) == pa => Ok(pa | (gpa & 0xFFF)),
            Ok(_) => Err(DmaFault::Diverged),
            Err(_) if self.ept_translate_id(id, page).is_none() => Err(DmaFault::NotMapped),
            Err(_) => Err(DmaFault::Diverged),
        }
    }

    /// **The mirror invariant, for every page the device can reach** (needs READ): each page of the bound IO space is mapped by the guest's EPT to the SAME frame, and writable in the IO space only where
    /// the EPT lets the guest write. `Err(iova)` names the first page that is not. An EPT with no IO space has nothing to check (`Ok`).
    pub fn guest_io_invariant(&self, ept: &SealedCap) -> Result<(), u64> {
        let Ok(id) = self.ept_of(ept, Rights::READ) else { return Err(0) };
        if !self.h.epts.contains_key(&id) {
            return Err(0);
        }
        let Some(sp) = self.io_space_of_guest(id) else { return Ok(()) };
        for (iova, pa, w) in self.guest_io_pages(sp) {
            match self.ept_walk_access(id, iova, Access::Read) {
                Ok(host) if self.spaces.real_phys(host & !0xFFF) == pa => {}
                _ => return Err(iova),
            }
            if w && self.ept_walk_access(id, iova, Access::Write).is_err() {
                return Err(iova);
            }
        }
        Ok(())
    }

    /// `ept_map`'s mirror step: map the page just mapped in the EPT into the bound IO space; on refusal take the EPT page back (the caller returns the mapped error).
    pub(crate) fn hv_mirror_map(&mut self, ept_id: u64, gpa: u64, fid: u64, write: bool) -> Result<(), HvError> {
        let Some(sp) = self.io_space_of_guest(ept_id) else { return Ok(()) };
        if let Err(er) = self.guest_io_map(sp, gpa, fid, write) {
            self.ept_unmap_id(ept_id, gpa);
            return Err(hv_of_io(er));
        }
        Ok(())
    }

    /// `ept_unmap`'s mirror step, done BEFORE the EPT page goes: the device loses the page first. A page the IO space does not hold is not an error; a backend refusal is (nothing is removed).
    pub(crate) fn hv_mirror_unmap(&mut self, ept_id: u64, gpa: u64) -> Result<(), HvError> {
        // PLANT (`plant_b24_unmap_leaves_io`): the IO page is left in place -- after the guest unmaps a page its device can still DMA into it.
        #[cfg(feature = "plant_b24_unmap_leaves_io")]
        {
            let _ = (ept_id, gpa);
            Ok(())
        }
        #[cfg(not(feature = "plant_b24_unmap_leaves_io"))]
        {
            let Some(sp) = self.io_space_of_guest(ept_id) else { return Ok(()) };
            match self.guest_io_unmap(sp, gpa) {
                Ok(()) | Err(IoError::NotMapped) => Ok(()),
                Err(_) => Err(HvError::Invalid),
            }
        }
    }

    /// `hv_destroy_ept`'s step: take every mirrored page out of the IO space (best effort: a page the backend will not remove stays recorded) and unbind it.
    pub(crate) fn hv_mirror_release(&mut self, ept_id: u64) {
        // PLANT (`plant_b24_destroy_keeps_io`): destroying the guest's EPT leaves its IO space mapped -- the device keeps a window onto memory the guest no longer owns.
        if cfg!(feature = "plant_b24_destroy_keeps_io") {
            return;
        }
        let Some(sp) = self.io_space_of_guest(ept_id) else { return };
        let Some(tree) = self.ept_tree(ept_id) else { return };
        // R14 (MIRROR-WALK-1): ONE pass of the table nest (`tree_mirror_walk`), every leaf from guest address 0 to the end of the space
        self.tree_mirror_walk(tree, sp, 0, u64::MAX);
    }
}

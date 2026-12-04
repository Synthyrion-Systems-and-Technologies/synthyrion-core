// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE OBJECT-MEMORY WINDOW OVER THE MEMORY THE KERNEL WAS GIVEN** (the x86-64 image's half of the F6/F7-g contract; lane main_fix_arm_cnode_frames, 2026-11-05). A kernel built over
//! REAL regions (`Kernel::init_in_with_memory_or_model`) keeps the state of its objects (the capability records of every CNode, notifications, scheduling contexts, the badged and signal
//! tables) in the frames of those regions, through a [`PhysMem`] window the ARCH LAYER attaches with `Kernel::attach_object_memory`; with none attached every nonzero write is REFUSED and
//! counted, `boot_root_task` refuses the boot (`BootError::NoObjectMemory`), and before that refusal existed the root CNode simply read back EMPTY (HEAP-1 2a/2b moved the capability
//! records into those frames: the AArch64 image went RED by `bootroot-the-root-cnode-holds-exactly-what-the-information-declares`; this image built the same windowless kernel at four
//! places and had attached nothing either).
//!
//! UEFI maps physical memory 1:1 for the whole boot, so the window is the identity over EXACTLY the regions the kernel was handed: an access outside every region, or one that straddles a
//! region's end, is REFUSED (never reaches the machine), so a kernel bug cannot read or write the loader, this image or the firmware's own memory through it. One type, four users: the live
//! kernel (`live_kernel`), the root-address-space scene, the vspace scene and the AMD IOMMU capability scene.
use alloc::vec::Vec;
use microkernel::PhysMem;

/// The identity window over the kernel's regions `(physical start, frames)`.
pub(crate) struct RegionWindow {
    regions: Vec<(u64, u64)>,
}

impl RegionWindow {
    pub(crate) fn new(regions: &[(u64, u64)]) -> Self {
        RegionWindow { regions: regions.to_vec() }
    }

    /// Whether `[pa, pa + len)` lies inside ONE region (checked arithmetic: a range whose end does not fit is outside everything).
    fn covers(&self, pa: u64, len: u64) -> bool {
        let Some(end) = pa.checked_add(len) else { return false };
        self.regions.iter().any(|&(start, frames)| frames.checked_mul(4096).and_then(|b| start.checked_add(b)).is_some_and(|rend| pa >= start && end <= rend))
    }
}

impl PhysMem for RegionWindow {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        if pa & 7 != 0 || !self.covers(pa, 8) {
            return None;
        }
        // SAFETY: CLASS 3 (identity window): UEFI maps physical memory 1:1 for the whole boot; `pa` was checked 8-aligned and inside a region the kernel owns (conventional memory the
        // firmware map reported free, never the loader or this image: those are reserved from every region).
        #[allow(unsafe_code)]
        Some(unsafe { core::ptr::read_volatile(pa as *const u64) })
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        if !self.covers(pa, out.len() as u64) {
            return false;
        }
        for (i, b) in out.iter_mut().enumerate() {
            #[allow(unsafe_code)]
            {
                // SAFETY: CLASS 3 (identity window): `pa + i` lies inside the region the whole range was checked against.
                *b = unsafe { core::ptr::read_volatile((pa as usize + i) as *const u8) };
            }
        }
        true
    }
    /// EPOCHS-WIRE-1: a STATELESS VIEW of physical memory, so a second view reaches the same words: the capability authority's epoch table is read and written through it (no new `unsafe`: it is a copy of this struct).
    fn sub_window(&self, _lo: u64, _len: u64) -> Option<alloc::boxed::Box<dyn PhysMem>> {
        Some(alloc::boxed::Box::new(RegionWindow { regions: self.regions.clone() }))
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if !self.covers(pa, data.len() as u64) {
            return false;
        }
        if pa & 7 == 0 {
            if let Ok(w) = <[u8; 8]>::try_from(data) {
                // SAFETY: CLASS 3 (identity window): one aligned word inside a region the kernel owns (the object memory's own access).
                #[allow(unsafe_code)]
                unsafe {
                    core::ptr::write_volatile(pa as *mut u64, u64::from_le_bytes(w));
                }
                return true;
            }
        }
        for (i, b) in data.iter().enumerate() {
            // SAFETY: CLASS 3 (identity window): `pa + i` lies inside the region the whole range was checked against.
            #[allow(unsafe_code)]
            unsafe {
                core::ptr::write_volatile((pa as usize + i) as *mut u8, *b);
            }
        }
        true
    }
}

/// Attach the window over exactly `regions` to a kernel just built over them (`true` when it owns them); `false` when the kernel was built on the model arena (nothing to attach: it has its
/// own emulation) or the attach was refused (the kernel already holds objects). Called right after `Kernel::init_in_with_memory_or_model`, before anything is created.
pub(crate) fn attach_over(k: &mut microkernel::Kernel, from_map: bool, regions: &[(u64, u64)]) -> bool {
    // the table window (step 3b-3b-3): a real-memory kernel REQUIRES one (set inside), and the charged path is active when it attaches
    let _table_window = crate::tablewin::attach_over(k, from_map, regions);
    from_map && k.attach_object_memory(alloc::boxed::Box::new(RegionWindow::new(regions))).is_ok()
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **IOSPACE: DMA address spaces as capability objects** (F20, lane B0-FS, 2026-10-21; owner ruling Q-F: Intel AND AMD).
//!
//! seL4 gives a driver's device an I/O address space it can map frames into only by holding capabilities. This is SYNTHYRION's version, kept apart from any
//! one vendor: the kernel defines the port [`IoMmu`] (create a space, bind a device to it, map a page, unmap a page, flush the space) and the
//! capability-gated invocations on top of it; a lower-OS crate implements the port for VT-d and for AMD-Vi (`synthyrion_kiommu`). The kernel therefore holds no VT-d
//! or AMD-Vi table code (KERNEL-CORE-1), only the rules that make the capability meaningful:
//!
//! * **Authority.** Creating a space and binding a device to it needs the IOMMU authority ([`Kernel::sealed_iommu_cap`], minted by the kernel for the trusted
//!   bootstrap, the way the spawn authority is). A space is named by a `Device`-kind capability the kernel minted for it; mapping and unmapping need MAP on that
//!   capability, binding needs WRITE on it.
//! * **What may be mapped.** A page of a RETYPED FRAME, named by a genuine frame capability with MAP (WRITE too for a writable mapping). The kernel resolves the
//!   physical address from the frame object; a caller never supplies one. A frame that has been frozen (made executable-eligible) is refused a writable device
//!   mapping, and a frame a device can write is refused an executable CPU mapping: DMA cannot write code that the CPU then runs.
//! * **Lifetime.** A frame's death unmaps it from every space BEFORE its memory can be reused, so no device keeps a window onto memory that has been handed on.
//!   Destroying a space unmaps everything and releases its devices.
//! * **No stale window.** [`Kernel::iospace_unmap`] returns only after the backend reports the page removed AND no cached translation of it remains (the port's
//!   `unmap` includes the invalidation and the wait); a backend that fails leaves the kernel's record in place, because a page the hardware may still reach is
//!   still a page the kernel must account for.
//! * **One space per device.** A device is bound to at most one space.
//!
//! Every refusal names its cause ([`IoError`]) and changes nothing.
//!
//! **State in the charged frames (F6/F7 HEAP-1, BIG-THREE-1, `iospace/record.rs`, `vcpu/io_tree.rs`).** A space is charged [`IOSPACE_FRAMES`] frames: its root table and its device words. A mapping is a
//! real leaf entry in a separately retyped table the holder installs; the kernel keeps one index entry per space and the counters. The caps below are the counters' (4,096 mappings and 256 devices
//! kernel-wide); no table of ours is allocated any more.
//!
//! **Bounds (F20 a1, lane KERNEL-IOMMU).** Every table is FIXED: at most [`MAX_IOSPACES`] spaces, [`MAX_IO_MAPS`] live mappings across all of them and [`MAX_IO_DEVICES`]
//! bound devices. They are allocated ONCE, when the backend is attached (a cold, authority-gated act), as one `IoTables` block, and nothing allocates afterwards: create,
//! attach, map, unmap, invalidate, destroy, the frame-death sweep and every `cs_` form are slot scans over those tables (a scan of at most [`MAX_IO_MAPS`] records is the
//! worst case of a map or an unmap; a test with a counting allocator proves the allocation count of the map/unmap path is zero). A table that is full refuses with
//! `Exhausted` (spaces: `Invalid`, as before) and changes nothing. Before this unit the spaces, the per-space maps and the device table were `BTreeMap`s that allocated on
//! every insert.
//!
//! **By pointer.** The `cs_iospace_*` forms resolve every capability in the CALLER'S OWN CSpace (the `cs_*` pattern of IRQControl and IOPortControl): the IOMMU authority
//! is the `Device` capability for [`IOMMU_OBJECT`] (WRITE) in a slot of the caller; `cs_iospace_create` installs the new space capability in an empty slot as a CHILD of
//! the authority's slot; the frame of `cs_iospace_map` is a `Memory` capability in the caller's CSpace. Every rule of the sealed forms applies unchanged.
//!
//! **Revocation.** A space's object id is never reused, so destroying a space ([`Kernel::iospace_destroy`], the authority's act) makes every capability for it, in every
//! CSpace, dead at once (`Denied`). LIMIT, as for the interrupt handlers and I/O ports: deleting every capability to a space does NOT destroy it (a space is not charged to an
//! untyped region); the authority's destroy is the revoke.

use alloc::boxed::Box;

use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};

use crate::cspace::CsError;
use crate::space::FRAME_SIZE;
use crate::Kernel;

mod record;
use record::{IoIndex, PaStep, IO_DROP_SWEEP_MAX};
pub use record::IOSPACE_FRAMES;
#[cfg(feature = "fault_injection")]
pub use record::io_scan_steps;

/// IO-space object ids live in `[IOSPACE_BASE, 2 * IOSPACE_BASE)`; frame ids (`1 << 61`), scheduling contexts (`1 << 60`) and task ids never reach this range.
pub const IOSPACE_BASE: u64 = 1 << 59;
/// The IOMMU authority's object id (next to the spawn, sandbox and map-exec authorities at the top of the id space).
pub const IOMMU_OBJECT: u64 = u64::MAX - 3;
/// Most IO spaces the kernel holds.
pub const MAX_IOSPACES: usize = 16;
/// Most live IO mappings across all spaces.
pub const MAX_IO_MAPS: usize = 4096;
/// Most devices bound to a space across all spaces (a PCI bus/device/function is 16 bits; no machine of ours has anywhere near this many DMA devices behind a driver domain).
pub const MAX_IO_DEVICES: usize = 256;
/// The IOVA ceiling this port promises every backend: 48 bits (the width both VT-d's 4-level and AMD-Vi's 4-level tables cover).
pub const IOVA_LIMIT: u64 = 1 << 48;

/// A backend's name for one of its address spaces (a VT-d domain, an AMD-Vi domain).
pub type SpaceHandle = u32;

/// Why an IO-space invocation was refused. A refusal changes nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IoError {
    /// No IOMMU backend is attached: there is nowhere to send the request (never reported as success).
    NoIommu,
    /// The capability is forged, foreign, of the wrong kind, lacks the right, or names a space or frame that no longer exists.
    Denied,
    /// A malformed request: an unaligned or out-of-range IOVA, a frame of a size this port does not map, or a space limit reached.
    Invalid,
    /// The IOVA is already mapped in this space (to a different page), or a frame mapped read-write is wanted read-write elsewhere in a way the rules refuse.
    Conflict,
    /// The IOVA is not mapped in this space.
    NotMapped,
    /// The device is already bound to a space.
    Busy,
    /// A write mapping of a frozen frame, or an executable CPU mapping of a frame a device can write.
    WriteXorExecute,
    /// A bounded table is full (the mappings, or the bound devices), or the backend ran out of table memory.
    Exhausted,
    /// A retyped space has no table installed at this level (3, 2 or 1) for the IOVA: the holder installs one (`iospace_install_table`); the kernel never allocates it (HEAP-1).
    MissingLevel,
    /// The hardware (or its driver) refused or timed out. The kernel's record is kept.
    Hardware,
    /// A by-pointer form: a capability pointer that does not resolve or names an empty slot, or a destination slot that is occupied.
    Cs(CsError),
}

/// **THE PORT.** A hardware IOMMU as the kernel needs it, implemented outside the kernel (`synthyrion_kiommu`: VT-d, AMD-Vi). Every method that changes what a device
/// can reach is synchronous: when it returns `Ok` the change is in force in the unit.
pub trait IoMmu: core::any::Any {
    /// A new, empty address space: a domain that maps nothing.
    fn create_space(&mut self) -> Result<SpaceHandle, IoError>;
    /// Remove the space. The kernel has already unmapped its pages and detached its devices.
    fn destroy_space(&mut self, s: SpaceHandle) -> Result<(), IoError>;
    /// Bind the device `devid` (bus << 8 | devfn) to the space: its DMA is translated through that space and nothing else.
    fn attach_device(&mut self, s: SpaceHandle, devid: u16) -> Result<(), IoError>;
    /// Return the device to the DENY state (never to a pass-through one).
    fn detach_device(&mut self, s: SpaceHandle, devid: u16) -> Result<(), IoError>;
    /// Map the 4 KiB page at physical `pa` at `iova` in the space; `write` allows device writes.
    fn map(&mut self, s: SpaceHandle, iova: u64, pa: u64, write: bool) -> Result<(), IoError>;
    /// Remove the page at `iova` AND invalidate it in the unit, waiting for the invalidation. When this returns `Ok` no translation of the page is cached.
    fn unmap(&mut self, s: SpaceHandle, iova: u64) -> Result<(), IoError>;
    /// Drop every cached translation of the space (and wait).
    fn invalidate(&mut self, s: SpaceHandle) -> Result<(), IoError>;
    /// Downcast hook for the lower-OS code that attached the backend.
    fn as_any(&self) -> &dyn core::any::Any;
    /// Mutable form of [`as_any`](Self::as_any).
    fn as_any_mut(&mut self) -> &mut dyn core::any::Any;
}

/// Kernel-wide IO-space state. Small by design: the tables are behind one box, made at attach (see the boot-stack note on `ports`).
pub(crate) struct KernelI {
    backend: Option<Box<dyn IoMmu>>,
    t: Option<Box<IoIndex>>,
    next: u64,
    total_maps: usize,
    /// Mappings whose table died while the backend still refused to unmap them (they cannot be kept in a table that is gone): counted, never forgotten.
    stuck_lost: usize,
    /// F19: the I/O port ranges (`ioport.rs`). Lives in this struct, not as a field of `Kernel`: a new non-empty field of `Kernel` itself made `Kernel::build` keep a 9 KB temporary and put the boot path over the stack budget (measured, see `SYNTHYRION_F19_IOPORT_2026-10-24.md`).
    pub(crate) ports: crate::ioport::KernelP,
}

impl Default for KernelI {
    /// Hand-written and NOT inlined: a derived `Default` was inlined into `Kernel::build` and its port table became a temporary in that frame (measured with the boot-stack
    /// depth gate: `build` 5,064 -> 5,688 bytes). Out of line, the table is built in this function's own frame, which is not on the deepest chain.
    #[inline(never)]
    fn default() -> Self {
        KernelI { backend: None, t: None, next: 0, total_maps: 0, stuck_lost: 0, ports: crate::ioport::KernelP::EMPTY }
    }
}

impl Kernel {
    /// **Attach the IOMMU backend.** Needs the IOMMU authority (IOMMU-TITAN-1): the code that programs an IOMMU can let any device reach any memory, so it is trusted
    /// like the kernel, and only the holder of that authority may hand the kernel a backend. The root task holds it: a boot device named [`IOMMU_OBJECT`] with WRITE is
    /// installed in the root CNode like any other boot device, and `boot_root_task` returns it in `RootTask::devices`. Refused with `Denied` for any other capability
    /// (forged, foreign, read-only, or a different object) and with `Busy` when a backend is already attached (replacing it would orphan every record the kernel
    /// holds about the old one). Until attached every IO-space invocation is `NoIommu`. This is where the fixed tables are allocated (once; see the module note).
    pub fn attach_iommu(&mut self, auth: &SealedCap, backend: Box<dyn IoMmu>) -> Result<(), IoError> {
        if !self.iommu_authority(auth) {
            return Err(IoError::Denied);
        }
        if self.io.backend.is_some() {
            return Err(IoError::Busy);
        }
        self.io.t = Some(Box::new(IoIndex::new()));
        self.io.backend = Some(backend);
        Ok(())
    }

    /// **Attach the IOMMU backend, the authority named by a pointer.** The same act as [`Kernel::attach_iommu`], with the IOMMU authority taken from the caller's own CSpace (the `Device` capability for
    /// [`IOMMU_OBJECT`] with WRITE that the boot installed in the root CNode, or that a holder of the schedule authority installed with `cnode_install_initial`) instead of a sealed value. `backend`
    /// is a Rust value only kernel-side code (the Titan layer, a test fixture) can build; no register image can name one. `Denied`/`Cs` for a pointer that is not the authority, `Busy` when a
    /// backend is already attached.
    pub fn cs_attach_iommu(&mut self, caller: u64, auth: (u64, u8), backend: &mut Option<Box<dyn IoMmu>>) -> Result<(), IoError> {
        self.cs_iommu_authority(caller, auth)?;
        if self.io.backend.is_some() || self.io.t.is_some() {
            return Err(IoError::Busy);
        }
        if backend.is_none() {
            return Err(IoError::NoIommu); // nothing to attach
        }
        // The backend travels by SWAP, never by an owned `Box` parameter: the function holds no value with a destructor on any path (the kernel-math census classifies it PROVEN;
        // a by-value `Box<dyn IoMmu>` has a drop on every refusal path, which the census cannot prove panic-free). The slot is left empty.
        if cfg!(feature = "plant_cs_attach_iommu_noop") {
            return Ok(()); // PLANT: report success without attaching -- every IO-space row then answers NoIommu
        }
        core::mem::swap(&mut self.io.backend, backend);
        let mut tables = Some(Box::new(IoIndex::new()));
        core::mem::swap(&mut self.io.t, &mut tables);
        core::mem::forget(tables); // `tables` now holds the old (empty) table slot: nothing to release
        Ok(())
    }

    /// Whether a backend is attached.
    pub fn iommu_attached(&self) -> bool {
        self.io.backend.is_some()
    }

    /// The attached backend, for the Titan-layer code that built it (test and bootstrap surface). Needs the IOMMU authority: `None` for any other capability, so a
    /// component that does not hold it cannot reach the programming surface of the unit.
    pub fn iommu_backend_mut(&mut self, auth: &SealedCap) -> Option<&mut (dyn IoMmu + 'static)> {
        if !self.iommu_authority(auth) {
            return None;
        }
        self.io.backend.as_mut().map(|b| &mut **b)
    }

    /// The IOMMU authority: needed to attach the backend, to create a space and to bind a device. **Not a public mint** (IOMMU-TITAN-1, F10): it is `pub(crate)`, so
    /// the only code that can produce it is `boot_root_task` (the boot description names [`IOMMU_OBJECT`] as a boot device and the root task receives the capability
    /// in its CNode and in `RootTask::devices`). `sealed_irq_cap` is the other public Device-capability mint, and it would have produced the same capability for
    /// `line == IOMMU_OBJECT`; it now strips every right from a reserved authority object, so that route yields an inert capability the kernel refuses.
    pub(crate) fn sealed_iommu_cap(&self, rights: Rights) -> SealedCap {
        self.cap_authority.mint(ObjKind::Device, IOMMU_OBJECT, rights)
    }

    fn iommu_authority(&self, cap: &SealedCap) -> bool {
        self.cap_verify(cap) && cap.kind() == ObjKind::Device && cap.object() == IOMMU_OBJECT && cap.allows(Rights::WRITE)
    }

    /// The tables, or `NoIommu` when no backend is attached (they are made together).
    fn io_tables(&self) -> Result<&IoIndex, IoError> {
        if self.io.backend.is_none() {
            return Err(IoError::NoIommu);
        }
        match self.io.t.as_deref() {
            Some(t) => Ok(t),
            None => Err(IoError::NoIommu),
        }
    }

    #[allow(dead_code)]
    fn io_tables_mut(&mut self) -> Result<&mut IoIndex, IoError> {
        if self.io.backend.is_none() {
            return Err(IoError::NoIommu);
        }
        match self.io.t.as_deref_mut() {
            Some(t) => Ok(t),
            None => Err(IoError::NoIommu),
        }
    }

    /// The live space an object id names, as `(slot, backend handle)`: `Denied` for an id that is not a space of this kernel (never issued, or destroyed).
    pub(crate) fn io_space_slot(&self, id: u64) -> Result<(usize, SpaceHandle), IoError> {
        if id & IOSPACE_BASE == 0 || id == IOMMU_OBJECT {
            return Err(IoError::Denied);
        }
        let t = self.io_tables()?;
        let Some(slot) = t.slot_of(id) else { return Err(IoError::Denied) };
        let Some(sp) = t.home(slot) else { return Err(IoError::Denied) };
        Ok((slot, sp.handle))
    }

    /// The id of the live space an object id names, for a caller that needs only the id; a missing backend stays `NoIommu`, everything else is `Denied`.
    fn io_live_space(&self, id: u64) -> Result<u64, IoError> {
        match self.io_space_slot(id) {
            Ok(_) => Ok(id),
            Err(IoError::NoIommu) => Err(IoError::NoIommu),
            Err(_) => Err(IoError::Denied),
        }
    }

    fn io_space_id(&self, cap: &SealedCap, need: Rights) -> Result<u64, IoError> {
        if !self.cap_verify(cap) || cap.kind() != ObjKind::Device || !cap.allows(need) {
            return Err(IoError::Denied);
        }
        self.io_live_space(cap.object())
    }

    /// The space object id a pointer names in `caller`'s own CSpace, holding `need`.
    fn cs_io_space_id(&self, caller: u64, ptr: (u64, u8), need: Rights) -> Result<u64, IoError> {
        match self.cs_cap(caller, ptr.0, ptr.1) {
            Ok((ObjKind::Device, object, rights, _)) if rights.contains(need) => self.io_live_space(object),
            Ok(_) => Err(IoError::Denied),
            Err(e) => Err(IoError::Cs(e)),
        }
    }

    /// Whether the capability a pointer names in `caller`'s own CSpace is the IOMMU authority (the `Device` capability for [`IOMMU_OBJECT`] with WRITE).
    fn cs_iommu_authority(&self, caller: u64, ptr: (u64, u8)) -> Result<(), IoError> {
        match self.cs_cap(caller, ptr.0, ptr.1) {
            Ok((ObjKind::Device, IOMMU_OBJECT, rights, _)) if rights.contains(Rights::WRITE) => Ok(()),
            Ok(_) => Err(IoError::Denied),
            Err(e) => Err(IoError::Cs(e)),
        }
    }

    /// **Create an IO space.** Needs the IOMMU authority. Returns the capability for it (READ, WRITE, MAP).
    pub fn iospace_create(&mut self, auth: &SealedCap) -> Result<SealedCap, IoError> {
        self.io_tables()?;
        if !self.iommu_authority(auth) {
            return Err(IoError::Denied);
        }
        // F6/F7-f: after `seal_object_creation` an IO space can only be made by `retype_iospace`, which charges an untyped region.
        // PLANT (`plant_f7_iospace_unsealed`): the heap creator stays open after the seal.
        if self.creation_sealed() && !cfg!(feature = "plant_f7_iospace_unsealed") {
            return Err(IoError::Denied);
        }
        let id = self.io_create_core_at(None)?;
        Ok(self.cap_authority.mint(ObjKind::Device, id, Rights::READ.union(Rights::WRITE).union(Rights::MAP)))
    }

    /// How many IO spaces exist.
    pub(crate) fn iospace_count(&self) -> usize {
        self.io_tables().map(|t| t.space_count()).unwrap_or(0)
    }

    /// **F6/F7-f: retype an IO SPACE out of region `ut`** (needs WRITE on it AND the IOMMU authority `auth`). The space takes a slot of the ONE fixed table (`MAX_IOSPACES`) and is charged ONE
    /// frame; it dies with the region (its mappings unmapped, its devices back to deny, every capability to it dead). `Denied` without either authority, `Invalid` when there is no IOMMU,
    /// `Exhausted` when the region or the table is full.
    pub fn retype_iospace(&mut self, ut: &SealedCap, auth: &SealedCap) -> Result<SealedCap, crate::ObjError> {
        let id = self.obj_cap(ut, Rights::WRITE, true)?;
        if !self.iommu_authority(auth) {
            return Err(crate::ObjError::Denied);
        }
        if self.io_tables().is_err() {
            return Err(crate::ObjError::Invalid);
        }
        let made = self.retype_in(id, crate::RetypeKind::IoSpace, 1)?;
        let m = made.first().ok_or(crate::ObjError::Invalid)?;
        // RETYPE-RIGHTS-CEILING-1: never more than the untyped capability's rights (plant `plant_retype_no_ceiling`).
        let ceiling = if cfg!(feature = "plant_retype_no_ceiling") { Rights::ALL } else { ut.rights() };
        Ok(self.cap_authority.mint(ObjKind::Device, m.object, Rights::READ.union(Rights::WRITE).union(Rights::MAP).intersection(ceiling)))
    }

    /// **Create an IO space by pointer.** `auth` names the IOMMU authority in `caller`'s CSpace; the new space capability (READ, WRITE, MAP) is installed in the empty slot
    /// `dest` as a CHILD of the authority's slot. Atomic: a destination that is occupied or does not resolve is refused BEFORE the backend is asked for a space, and a
    /// space made for an install that then fails is destroyed again.
    pub fn cs_iospace_create(&mut self, caller: u64, auth: (u64, u8), dest: (u64, u8)) -> Result<(), IoError> {
        self.io_tables()?;
        self.cs_iommu_authority(caller, auth)?;
        // F6/F7-f: sealed like `iospace_create`.
        if self.creation_sealed() && !cfg!(feature = "plant_f7_iospace_unsealed") {
            return Err(IoError::Denied);
        }
        match self.cs_cap(caller, dest.0, dest.1) {
            Err(CsError::Empty) => {}
            Ok(_) => return Err(IoError::Cs(CsError::Occupied)),
            Err(e) => return Err(IoError::Cs(e)),
        }
        let id = self.io_create_core_at(None)?;
        let rights = Rights::READ.union(Rights::WRITE).union(Rights::MAP);
        if let Err(e) = self.cs_install_child(caller, auth, dest, ObjKind::Device, id, rights) {
            // not reachable after the checks above; if it ever is, the space just made must not be left behind
            let _ = self.io_destroy_core(id);
            return Err(IoError::Cs(e));
        }
        Ok(())
    }

    fn io_attach_core(&mut self, id: u64, devid: u16) -> Result<(), IoError> {
        let (slot, handle) = self.io_space_slot(id)?;
        if self.io_find_dev(devid).is_some() {
            return Err(IoError::Busy);
        }
        // the kernel-wide bound-device cap, and this space's own device words
        if self.io_total_devs() >= MAX_IO_DEVICES {
            return Err(IoError::Exhausted);
        }
        let Some(dword) = self.io_free_dev(slot) else { return Err(IoError::Exhausted) };
        let Some(b) = self.io.backend.as_mut() else { return Err(IoError::NoIommu) };
        b.attach_device(handle, devid)?;
        if !self.io_add_dev(slot, dword, devid) {
            // the memory refused the record: the binding must not exist at the backend without one (review F5)
            if let Some(b) = self.io.backend.as_mut() {
                let _ = b.detach_device(handle, devid);
            }
            return Err(IoError::Exhausted);
        }
        Ok(())
    }

    /// **Bind a device to a space.** Needs WRITE on the space capability AND the IOMMU authority (which devices a driver may be given is the bootstrap's decision, not
    /// the driver's). A device is in at most one space; from now on its DMA reaches only what the space maps.
    pub fn iospace_attach_device(&mut self, space: &SealedCap, auth: &SealedCap, devid: u16) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.io_space_id(space, Rights::WRITE)?;
        if !self.iommu_authority(auth) {
            return Err(IoError::Denied);
        }
        self.io_attach_core(id, devid)
    }

    /// **Bind a device by pointer**: `space` (WRITE) and `auth` (the IOMMU authority) are capabilities in `caller`'s own CSpace.
    pub fn cs_iospace_attach_device(&mut self, caller: u64, space: (u64, u8), auth: (u64, u8), devid: u16) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.cs_io_space_id(caller, space, Rights::WRITE)?;
        self.cs_iommu_authority(caller, auth)?;
        self.io_attach_core(id, devid)
    }

    /// The map body shared by the sealed and the by-pointer forms. `frame` is the resolved frame (`Err` when the capability named no frame), `frame_can_write` whether the
    /// frame capability holds WRITE. The refusals are in the order of the table: IOVA, frame, size, write right, frozen, full, conflict.
    fn io_map_core(&mut self, id: u64, iova: u64, frame: Result<(u64, u64, synthyrion_vmm::bigpage::PageSize), IoError>, frame_can_write: bool, write: bool) -> Result<(), IoError> {
        let (slot, handle) = self.io_space_slot(id)?;
        if iova % FRAME_SIZE != 0 || iova >= IOVA_LIMIT {
            return Err(IoError::Invalid);
        }
        let (fid, model_pa, size) = frame?;
        // The frame object's address is a MODEL address (`FRAME_ARENA_BASE + n * 4 KiB`); a kernel that owns real memory (`with_secret_and_memory`) keeps the real
        // address elsewhere (`Spaces::real_phys`). The IOMMU must be programmed with the REAL one: a device pointed at the model address would reach whatever RAM sits there.
        let pa = self.spaces.real_phys(model_pa);
        if size != synthyrion_vmm::bigpage::PageSize::K4 {
            return Err(IoError::Invalid);
        }
        if write && !frame_can_write {
            return Err(IoError::Denied);
        }
        // a frame donated as a CPU page-table page is never a DMA target (review F3): the donor keeps its frame capability, and a device that could write the live page tables reaches all of memory. The CPU
        // side refuses the same frame as data (`map_frame_inner`), and the donation refuses a frame a device can already write (`table_candidate`); this is the third side of that rule.
        if self.table_owner(model_pa).is_some() {
            return Err(IoError::Denied);
        }
        if write && self.frame_id_frozen(fid) {
            return Err(IoError::WriteXorExecute);
        }
        if self.io.total_maps >= MAX_IO_MAPS {
            return Err(IoError::Exhausted);
        }
        if self.io_find_map(slot, iova).is_some() {
            return Err(IoError::Conflict);
        }
        // the tables down to the leaf are there (a legacy space provisions them), BEFORE the backend is asked: a refusal changes nothing
        self.io_prepare_map(slot, iova, pa)?;
        let Some(b) = self.io.backend.as_mut() else { return Err(IoError::NoIommu) };
        b.map(handle, iova, pa, write)?;
        if self.io_add_map(slot, iova, pa, write).is_err() {
            // not reachable after the checks above; if it ever is, the page the backend just mapped must not stay mapped
            if let Some(b) = self.io.backend.as_mut() {
                let _ = b.unmap(handle, iova);
            }
            return Err(IoError::Invalid);
        }
        let _ = fid; // the frame object is named by the capability; the leaf records the physical page (a dying frame is found by it)
        self.spaces.frame_tab.io_mark(model_pa); // R13: the frame is IO-mapped from now until its teardown has swept the IO spaces
        self.io.total_maps = self.io.total_maps.saturating_add(1);
        Ok(())
    }

    /// **Map a page of a retyped frame into a space** at `iova`. Needs MAP on the space capability and MAP on the frame capability (WRITE on the frame capability for
    /// a writable mapping). The physical address is the frame object's, never the caller's.
    pub fn iospace_map(&mut self, space: &SealedCap, frame: &SealedCap, iova: u64, write: bool) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.io_space_id(space, Rights::MAP)?;
        // B24: a guest's IO space is a MIRROR of its EPT, changed only through `ept_map` / `ept_unmap`
        // PLANT (`plant_b24_direct_map_ok`): a direct map into a guest's IO space is accepted -- the device can reach a page the guest's EPT does not map.
        #[cfg(not(feature = "plant_b24_direct_map_ok"))]
        if self.hv_io_bound(id) {
            return Err(IoError::Denied);
        }
        let fr = match self.frame_obj(frame, Rights::MAP) {
            Ok(f) => Ok(f),
            Err(_) => Err(IoError::Denied),
        };
        self.io_map_core(id, iova, fr, frame.allows(Rights::WRITE), write)
    }

    /// **Map by pointer**: `space` (MAP) and `frame` (a `Memory` capability with MAP, WRITE for a writable mapping) are capabilities in `caller`'s own CSpace.
    pub fn cs_iospace_map(&mut self, caller: u64, space: (u64, u8), frame: (u64, u8), iova: u64, write: bool) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.cs_io_space_id(caller, space, Rights::MAP)?;
        #[cfg(not(feature = "plant_b24_direct_map_ok"))]
        if self.hv_io_bound(id) {
            return Err(IoError::Denied);
        }
        let (kind, object, rights) = match self.cs_cap(caller, frame.0, frame.1) {
            Ok((kind, object, rights, _)) => (kind, object, rights),
            Err(e) => return Err(IoError::Cs(e)),
        };
        let fr = if kind != ObjKind::Memory || !rights.contains(Rights::MAP) {
            Err(IoError::Denied)
        } else {
            match self.frame_obj_by_id(object) {
                Ok(f) => Ok(f),
                Err(_) => Err(IoError::Denied),
            }
        };
        self.io_map_core(id, iova, fr, rights.contains(Rights::WRITE), write)
    }

    /// **Unmap the page at `iova`.** Needs MAP on the space capability. Returns only when the page is gone from the unit's tables AND its cached translations.
    pub fn iospace_unmap(&mut self, space: &SealedCap, iova: u64) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.io_space_id(space, Rights::MAP)?;
        #[cfg(not(feature = "plant_b24_direct_map_ok"))]
        if self.hv_io_bound(id) {
            return Err(IoError::Denied);
        }
        self.io_unmap_one(id, iova)
    }

    /// **Unmap by pointer** (MAP on the space capability in `caller`'s CSpace).
    pub fn cs_iospace_unmap(&mut self, caller: u64, space: (u64, u8), iova: u64) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.cs_io_space_id(caller, space, Rights::MAP)?;
        #[cfg(not(feature = "plant_b24_direct_map_ok"))]
        if self.hv_io_bound(id) {
            return Err(IoError::Denied);
        }
        self.io_unmap_one(id, iova)
    }

    fn io_unmap_one(&mut self, id: u64, iova: u64) -> Result<(), IoError> {
        let (slot, handle) = self.io_space_slot(id)?;
        if self.io_find_map(slot, iova).is_none() {
            return Err(IoError::NotMapped);
        }
        let Some(b) = self.io.backend.as_mut() else { return Err(IoError::NoIommu) };
        b.unmap(handle, iova)?; // on failure the record stays: the hardware may still reach the page
        self.io_del_map(slot, iova);
        self.io.total_maps = self.io.total_maps.saturating_sub(1);
        Ok(())
    }

    fn io_invalidate_core(&mut self, id: u64) -> Result<(), IoError> {
        let (_, handle) = self.io_space_slot(id)?;
        let Some(b) = self.io.backend.as_mut() else { return Err(IoError::NoIommu) };
        b.invalidate(handle)
    }

    /// **Flush a space**: drop every cached translation of it. Needs MAP on the space capability.
    pub fn iospace_invalidate(&mut self, space: &SealedCap) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.io_space_id(space, Rights::MAP)?;
        self.io_invalidate_core(id)
    }

    /// **Flush a space by pointer** (MAP).
    pub fn cs_iospace_invalidate(&mut self, caller: u64, space: (u64, u8)) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.cs_io_space_id(caller, space, Rights::MAP)?;
        self.io_invalidate_core(id)
    }

    pub(crate) fn io_destroy_core(&mut self, id: u64) -> Result<(), IoError> {
        let (slot, handle) = self.io_space_slot(id)?;
        // every mapping of the space, first to last; a backend that refuses stops here (`?`) with the rest still recorded
        let mut from = 0u64;
        // DESTROY-HEAP-1 kind B (R5): counted by MAX_IO_MAPS (a space holds at most that many mappings; `from` only moves forward) and by MAX_IO_DEVICES (each pass detaches one device)
        for _ in 0..MAX_IO_MAPS {
            let Some(m) = self.io_map_of_space_from(slot, from) else { break };
            self.io_unmap_one(id, m.iova)?;
            from = m.iova.saturating_add(4096);
        }
        for _ in 0..MAX_IO_DEVICES {
            let Some((i, devid)) = self.io_first_dev_of_space(slot) else { break };
            let Some(b) = self.io.backend.as_mut() else { return Err(IoError::NoIommu) };
            b.detach_device(handle, devid)?;
            self.io_del_dev(slot, i);
        }
        let Some(b) = self.io.backend.as_mut() else { return Err(IoError::NoIommu) };
        b.destroy_space(handle)?;
        self.io_drop_home(slot);
        // B24: a guest whose mirror space died keeps its EPT and loses the binding: the binding is a word of the space's own frame, scrubbed with it by `io_drop_home` (EPT-STATE-1)
        Ok(())
    }

    /// **Destroy a space**: unmap every page, return its devices to the deny state, remove it. Needs WRITE on the space capability and the IOMMU authority. If the
    /// backend refuses a step the space is kept (with what is left), and the error says so. This is the REVOKE of a space: every capability for it is dead afterwards.
    pub fn iospace_destroy(&mut self, space: &SealedCap, auth: &SealedCap) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.io_space_id(space, Rights::WRITE)?;
        if !self.iommu_authority(auth) {
            return Err(IoError::Denied);
        }
        self.io_destroy_core(id)
    }

    /// **Destroy by pointer**: `space` (WRITE) and `auth` (the IOMMU authority) in `caller`'s own CSpace.
    pub fn cs_iospace_destroy(&mut self, caller: u64, space: (u64, u8), auth: (u64, u8)) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.cs_io_space_id(caller, space, Rights::WRITE)?;
        self.cs_iommu_authority(caller, auth)?;
        self.io_destroy_core(id)
    }

    /// How many pages the space maps (needs READ), or `None` for a capability that does not name a live space.
    pub fn iospace_mapped(&self, space: &SealedCap) -> Option<usize> {
        let Ok(id) = self.io_space_id(space, Rights::READ) else { return None };
        let Ok((slot, _)) = self.io_space_slot(id) else { return None };
        Some(self.io_map_count(slot))
    }

    /// The frame and write flag behind the page mapped at `iova` (needs READ): the observable that shows WHAT a device was given.
    pub fn iospace_lookup(&self, space: &SealedCap, iova: u64) -> Option<(u64, bool)> {
        let Ok(id) = self.io_space_id(space, Rights::READ) else { return None };
        let Ok((slot, _)) = self.io_space_slot(id) else { return None };
        let m = self.io_find_map(slot, iova)?;
        Some((m.pa, m.write))
    }

    /// Live IO mappings across all spaces.
    pub fn iospace_total_mappings(&self) -> usize {
        self.io.total_maps
    }

    /// The device `devid`'s space, if any (by object id; a capability for it is not implied).
    pub fn iospace_of_device(&self, devid: u16) -> Option<u64> {
        let (slot, _) = self.io_find_dev(devid)?;
        let sp = self.io_tables().ok()?.home(slot)?;
        Some(sp.id)
    }

    /// **A frame is dying: take it out of every space** (called by the object destroyer BEFORE the memory can be reused). Each page is unmapped and invalidated through
    /// the backend; a page the backend cannot remove is KEPT in the record (and counted by [`Kernel::iospace_stuck_mappings`]) rather than forgotten.
    pub(crate) fn iospace_drop_frame(&mut self, frame: u64) {
        if self.io.backend.is_none() || self.io.total_maps == 0 {
            return;
        }
        // a leaf records the physical page, so a dying frame is found by its address: a counted walk of the tables of every space
        let Some(pa) = self.frame_real_pa(frame) else { return };
        let (mut slot, mut at) = (0usize, 0u64);
        // R10: ONE counted loop over the whole sweep (IO_DROP_SWEEP steps): each step moves the cursor past a space or a leaf, or unmaps one leaf of the frame; the cursor only moves forward, so the steps are at most the spaces
        // plus the leaves plus the unmaps. (It was a loop of MAX_IO_MAPS passes each calling a scan of up to IO_PA_SCAN_MAX steps: the product saturated the WCET arithmetic.)
        for _ in 0..IO_DROP_SWEEP_MAX {
            match self.io_pa_step(slot, at, pa) {
                PaStep::Done => return,
                PaStep::Move(s, a) => {
                    slot = s;
                    at = a;
                }
                PaStep::Found(s, l) => {
                    let Some(sid) = self.io.t.as_deref().and_then(|t| t.home(s)).map(|h| h.id) else { return };
                    if self.io_unmap_one(sid, l.iova).is_err() {
                        self.io_mark_stuck(s, l.iova); // the hardware may still reach the page: the record stays, flagged and counted
                    }
                    slot = s;
                    at = l.iova.saturating_add(4096);
                }
            }
        }
        // past the bound (unreachable: the cursor moves forward over at most the spaces and leaves): COUNTED as a fault, never silent
        self.obj_fault();
    }

    /// Mappings still recorded for frames that no longer exist (a backend failed to remove them). 0 unless the hardware misbehaved.
    pub fn iospace_stuck_mappings(&self) -> usize {
        self.io_stuck_flagged().saturating_add(self.io.stuck_lost)
    }

    /// Whether a device can write the frame object `frame` (some space maps its page writable).
    pub(crate) fn iospace_frame_device_writable(&self, frame: u64) -> bool {
        match self.frame_real_pa(frame) {
            Some(pa) => self.io_pa_device_writable(pa),
            None => false,
        }
    }

    /// Test hook (fault_injection): whether a device can write the frame the capability names (what the kernel asks on a delete, a freeze and a retype).
    #[cfg(feature = "fault_injection")]
    pub fn device_writable_probe(&self, frame: &SealedCap) -> Option<bool> {
        let id = self.obj_cap(frame, Rights::READ, false).ok()?;
        Some(self.iospace_frame_device_writable(id))
    }

    // ── B24 (vcpu/guestio.rs): the accessors a guest's EPT mirror uses. They name a space by OBJECT ID and take no capability: the caller (`ept_bind_iospace`, `ept_map`, `ept_unmap`) has already
    // shown its authority over BOTH the EPT and the space. They bypass the "bound space" refusal of the public forms, because they ARE the mirror.

    /// The live space a capability names, holding `need` (the capability check of the sealed forms).
    pub(crate) fn guest_io_space_of(&self, cap: &SealedCap, need: Rights) -> Result<u64, IoError> {
        self.io_tables()?;
        self.io_space_id(cap, need)
    }

    /// How many pages the space maps, or `None` for a space that is not live.
    pub(crate) fn guest_io_count(&self, id: u64) -> Option<usize> {
        let (slot, _) = self.io_space_slot(id).ok()?;
        Some(self.io_map_count(slot))
    }

    /// Map the frame object `fid` at `iova` (device-writable iff `write`).
    pub(crate) fn guest_io_map(&mut self, id: u64, iova: u64, fid: u64, write: bool) -> Result<(), IoError> {
        let fr = match self.frame_obj_by_id(fid) {
            Ok(f) => Ok(f),
            Err(_) => Err(IoError::Denied),
        };
        self.io_map_core(id, iova, fr, write, write)
    }

    /// Unmap the page at `iova` (the port returns only when no cached translation remains).
    pub(crate) fn guest_io_unmap(&mut self, id: u64, iova: u64) -> Result<(), IoError> {
        self.io_unmap_one(id, iova)
    }

    /// `(real physical address, device-writable)` of the page mapped at `iova`.
    pub(crate) fn guest_io_lookup(&self, id: u64, iova: u64) -> Option<(u64, bool)> {
        let (slot, _) = self.io_space_slot(id).ok()?;
        let m = self.io_find_map(slot, iova)?;
        Some((m.pa, m.write))
    }

    /// Every page of the space: `(iova, real physical address, device-writable)`.
    pub(crate) fn guest_io_pages(&self, id: u64) -> alloc::vec::Vec<(u64, u64, bool)> {
        let mut out = alloc::vec::Vec::new();
        let Ok((slot, _)) = self.io_space_slot(id) else { return out };
        self.io_for_each_map(slot, &mut |m| out.push((m.iova, m.pa, m.write)));
        out
    }
}

#[cfg(test)]
mod sweep_tests {
    use super::*;
    use crate::{BootDevice, IoError, IoMmu, RetypeKind, SpaceHandle, IOMMU_OBJECT};

    /// An IOMMU port that accepts everything (the sweep reads the kernel's own records, not the hardware).
    struct Null(SpaceHandle);
    impl IoMmu for Null {
        fn create_space(&mut self) -> Result<SpaceHandle, IoError> {
            self.0 += 1;
            Ok(self.0)
        }
        fn destroy_space(&mut self, _s: SpaceHandle) -> Result<(), IoError> {
            Ok(())
        }
        fn attach_device(&mut self, _s: SpaceHandle, _devid: u16) -> Result<(), IoError> {
            Ok(())
        }
        fn detach_device(&mut self, _s: SpaceHandle, _devid: u16) -> Result<(), IoError> {
            Ok(())
        }
        fn map(&mut self, _s: SpaceHandle, _iova: u64, _pa: u64, _write: bool) -> Result<(), IoError> {
            Ok(())
        }
        fn unmap(&mut self, _s: SpaceHandle, _iova: u64) -> Result<(), IoError> {
            Ok(())
        }
        fn invalidate(&mut self, _s: SpaceHandle) -> Result<(), IoError> {
            Ok(())
        }
        fn as_any(&self) -> &dyn core::any::Any {
            self
        }
        fn as_any_mut(&mut self) -> &mut dyn core::any::Any {
            self
        }
    }

    /// A kernel with `nspaces` IO spaces and `nframes` frames; `maps` = (space index, frame index, iova). Returns the kernel and the physical address of every frame.
    fn world(nspaces: usize, nframes: usize, maps: &[(usize, usize, u64)]) -> (Kernel, alloc::vec::Vec<u64>) {
        let mut k = Kernel::with_secret(*b"synt.microkernel.iosweep.test.01synt.microkernel.iosweep.test.01");
        let rt = k.boot_root_task(&[12], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], 6).expect("boot");
        let (auth, root) = (rt.devices[0], rt.untyped[0]);
        k.attach_iommu(&auth, alloc::boxed::Box::new(Null(0))).expect("the backend attaches");
        let mut spaces = alloc::vec::Vec::new();
        for i in 0..nspaces {
            let sp = k.iospace_create(&auth).expect("a space");
            k.iospace_attach_device(&sp, &auth, 0x20 + i as u16).expect("a device");
            spaces.push(sp);
        }
        let mut frames = alloc::vec::Vec::new();
        let mut pas = alloc::vec::Vec::new();
        for _ in 0..nframes {
            let f = k.retype(&root, RetypeKind::Frame, 1).expect("a frame").remove(0);
            pas.push(k.retyped_frame_phys(&f).expect("its address"));
            frames.push(f);
        }
        for &(s, f, iova) in maps {
            k.iospace_map(&spaces[s], &frames[f], iova, true).expect("a mapping");
        }
        (k, pas)
    }

    /// **R10: the one forward sweep finds exactly the mappings the pre-R10 two-level sweep found**, in the same order, on mixed maps (all 16 spaces, several physical pages, gaps, empty spaces between) and on the FULL
    /// table (`MAX_IO_MAPS` mappings of one frame spread over every space). Plant `plant_io_sweep_one_short`: the last space is never reached: RED.
    #[test]
    fn the_forward_sweep_finds_exactly_what_the_two_level_sweep_found() {
        // mixed: 16 spaces, frame 0 (the target) in spaces 0 (twice, with a gap), 3, 4 (twice) and 15; frames 1..3 interleaved elsewhere; spaces 1, 2 and 6..14 hold nothing
        let maps: alloc::vec::Vec<(usize, usize, u64)> = alloc::vec![
            (0, 0, 0x1000), (0, 1, 0x2000), (0, 0, 0x9000), (3, 2, 0x1000), (3, 0, 0x5000), (4, 0, 0x1000), (4, 3, 0x2000), (4, 0, 0x40_0000),
            (5, 1, 0x1000), (5, 2, 0x8000), (15, 0, 0x7000), (15, 3, 0x1000),
        ];
        let (k, pas) = world(16, 4, &maps);
        let want = k.io_sweep_oracle(pas[0]);
        assert_eq!(want.len(), 6, "frame 0 is mapped six times");
        assert_eq!(k.io_sweep_forward(pas[0]), want, "the same leaves, in the same order");
        for f in 1..4 {
            assert_eq!(k.io_sweep_forward(pas[f]), k.io_sweep_oracle(pas[f]), "frame {f}");
        }
        // full: MAX_IO_MAPS mappings of ONE frame, 256 in each of the 16 spaces, at every other page
        let mut full = alloc::vec::Vec::new();
        for s in 0..MAX_IOSPACES {
            for i in 0..(MAX_IO_MAPS / MAX_IOSPACES) {
                full.push((s, 0usize, 0x10_0000 + (i as u64) * 0x2000));
            }
        }
        let (k, pas) = world(MAX_IOSPACES, 1, &full);
        let want = k.io_sweep_oracle(pas[0]);
        assert_eq!(want.len(), MAX_IO_MAPS, "the whole table is the frame's");
        assert_eq!(k.io_sweep_forward(pas[0]), want, "the full table, leaf for leaf");
    }
}

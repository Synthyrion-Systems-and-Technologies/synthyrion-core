// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The table-driven test of the kernel gate** (DISPATCH-1, F28a). It is driven from the ABI definition's own row table (`synthyrion_abi::def::CALLS`): every row marked [`Status::Wired`] on the kernel gate gets
//!
//! 1. a **success script** (a short ordered list of calls, each with the exact status and value it must answer) from [`success_script`];
//! 2. the **refusals the row's own capability text implies**, derived by [`refusals`] from the LAST call of the success script with only the presented capability changed: an empty slot (`LOOKUP`), depth 0
//!    (`INVALID`), a capability of the wrong kind (`DENIED`), a capability of the right kind without the needed right (`DENIED`), a Task capability that is not the schedule authority where a row needs it
//!    (`DENIED`), and another task's capability where a row needs the caller's OWN (`DENIED`). Each with the EXACT status; each in a FRESH world, after the script's own setup calls.
//!
//! **No per-row edits for the refusals.** A row the table later marks Wired is covered by the derived refusals at once; its success script is the one thing a lane must add, and a Wired row WITHOUT one
//! FAILS the run, naming the row (never skipped): [`Outcome::NoScript`]. A selector missing from the dispatcher fails its row by name too (`NOT_WIRED` where the script expects an answer). The rows that
//! cannot take the generic refusals (no capability is presented, or the presented slot is the DESTINATION of the call) are listed in [`REFUSAL_EXEMPT`] with the reason; an exemption is a visible row of code.
//!
//! The same cases drive two executors: the host test (`tests/table.rs`, straight into `Kernel::kernel_gate`) and the ring-3 scene of the booted image, where a CPL-3 program issues each call with the
//! `syscall` instruction and the kernel side judges the answer. Arguments are [`A`] values so a case does not depend on where the executor's buffer lives.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use synthyrion_abi::def::{CallDef, Gate, Status, CALLS};
use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{After, GateCall, GateReturn, IoError, IoMmu, Kernel, PortAccess, RetypeKind, SpaceHandle, UserMem, IOMMU_OBJECT, IOPORT_CONTROL_OBJECT, IRQ_CONTROL_OBJECT, MAX_IRQ_LINES, SCHEDULE_OBJECT};

/// The depth of the root task's CNode (32 slots).
pub const DEPTH: u64 = 6;
/// The depth of the bystander's CNode (8 slots).
pub const DEPTH_B: u64 = 3;

// Slots of the root task's CNode. Slots 1..=9 are the BOOT's own (`boot_root_task`: the root task, the root CNode, the schedule authority, the spawn authority, the four untyped regions, then the IOMMU authority), so no constant below sits there.
pub const S_SELF_EP: u64 = 50; // the root's own endpoint, READ | WRITE
pub const S_EP_BY: u64 = 51; // the bystander's endpoint, READ | WRITE
pub const S_EP_BY_RO: u64 = 52; // the bystander's endpoint, READ only
pub const S_NOTIF: u64 = 53; // a notification, WRITE, badge 5
pub const S_NOTIF_RO: u64 = 18; // the same notification, READ only
pub const S_MEM: u64 = 54; // a Memory capability that is not an untyped (the root CNode), READ | WRITE
pub const S_MAPMEM: u64 = 55; // a Memory capability WITH MAP
pub const S_EMPTY: u64 = 56;
pub const S_UT: u64 = 57; // an untyped region, READ | WRITE
pub const S_ROOTCN: u64 = 59; // the root CNode as a Memory capability with WRITE (the destination of a retype)
pub const S_TASK_ME: u64 = 10; // the root's own Task capability, READ | WRITE | GRANT
pub const S_SCHED: u64 = 11; // the schedule authority, WRITE
pub const S_T_TARGET: u64 = 12; // a Task capability for `target`, READ | WRITE
pub const S_T_BY: u64 = 13; // a Task capability for `bystander`, READ | WRITE
pub const S_T_TARGET_RO: u64 = 14; // `target`, READ only
pub const S_EP_HANDLER: u64 = 15; // an Endpoint capability for `handler`, WRITE
pub const S_EP_HANDLER_RO: u64 = 16; // READ only
pub const S_UT2: u64 = 17; // a second untyped region, READ | WRITE, nothing made from it (it can be destroyed)
pub const S_UT_RO: u64 = 19; // the first untyped region, READ only
pub const S_IOSPACE: u64 = 58; // RELEASE-SEAL-FINDING-1: an IO space made by `retype_iospace` (charged to a region) and installed by the world: the sealed kernel has no gate row that makes one (row 93 answers DENIED), so rows 94-98 act on this one
pub const S_FREE: u64 = 20; // the first free slot for created objects (20..=22 are free for scripts: S_IRQCTL takes 23, S_VCPU..S_FRAME 24..=27, S_IOMMU and S_PORTCTL 28 and 29; the CNode has 32 slots)
pub const S_VAULT: u64 = 30; // a Vault capability, SIGN | READ (the root holds a grant over the key)
pub const S_VAULT_RO: u64 = 31; // a Vault capability, READ only
pub const S_VCPU: u64 = 24; // a VCPU capability (kind Task, READ | WRITE), made unbound by `retype`
pub const S_EPT: u64 = 25; // an EPT space, READ | WRITE | MAP
pub const S_HV: u64 = 26; // the hypervisor authority (a Device capability for HV_OBJECT), WRITE
pub const S_FRAME: u64 = 27; // a host frame, READ | WRITE | MAP
pub const S_IOMMU: u64 = 28; // the IOMMU authority (Device, WRITE): a boot-installed capability; a backend is attached through it (F20)
pub const S_VCPU_ARM: u64 = 36; // F22 (ARM; 34 -> 36 on 2026-11-04: F28a U5 had taken 34 for S_DEV_RO, slot 35 is left for the F24 exec-map authority): an ARM VCPU capability (kind Task, READ | WRITE), made unbound by `retype` with family 2
pub const S_VS_TASK: u64 = 33; // F21 (was 23, which S_IRQCTL took: the retype found the slot occupied): a Task capability for a task placed in an address space of its own (the host frame is mapped in it), READ | WRITE
pub const S_PORTCTL: u64 = 29; // the IOPortControl (Device, WRITE) (F19)
pub const S_IRQCTL: u64 = 23; // the IRQControl (Device, WRITE) (F18): the root task holds it, as the booted image gives it
pub const S_SPAWN: u64 = 32; // the spawn authority (Task on SPAWN_OBJECT, WRITE) (F24 b); slot 32 needs the 64-slot root CNode (DEPTH 6)
pub const S_DEV_RO: u64 = 34; // F28a U5: a Device capability on the IOMMU authority, READ only (the driver report rows: 150 needs WRITE, 151 READ)
pub const S_EXEC: u64 = 35; // the map-exec authority (Task on EXEC_MAP_OBJECT, MAP | EXECUTE) (F24 exec map; was 34 until F28a U5 took 34 for S_DEV_RO)
pub const S_RVCPU: u64 = 37; // F25d: a RISC-V VCPU capability (kind Task, READ | WRITE), made unbound by `retype` (RETYPE_KIND_VCPU_FLAG | 3); 34 is S_DEV_RO, 35 the F24 exec-map authority, 36 the ARM VCPU

/// The ids of the tasks of the world.
#[derive(Clone, Copy, Debug)]
pub struct Facts {
    pub root: u64,
    pub bystander: u64,
    pub target: u64,
    pub handler: u64,
}

/// An IOMMU backend that models nothing and answers success: the table judges the GATE (addresses, rights, statuses), not a unit. Handles count up from 1.
#[derive(Default)]
pub struct NullIommu(SpaceHandle);

impl IoMmu for NullIommu {
    fn create_space(&mut self) -> Result<SpaceHandle, IoError> {
        self.0 += 1;
        Ok(self.0)
    }
    fn destroy_space(&mut self, _s: SpaceHandle) -> Result<(), IoError> {
        Ok(())
    }
    fn attach_device(&mut self, _s: SpaceHandle, _d: u16) -> Result<(), IoError> {
        Ok(())
    }
    fn detach_device(&mut self, _s: SpaceHandle, _d: u16) -> Result<(), IoError> {
        Ok(())
    }
    fn map(&mut self, _s: SpaceHandle, _i: u64, _pa: u64, _w: bool) -> Result<(), IoError> {
        Ok(())
    }
    fn unmap(&mut self, _s: SpaceHandle, _i: u64) -> Result<(), IoError> {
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

/// Why a world could not be built: the step that the kernel refused. The builder never panics; its callers turn this into a FAIL line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorldError(pub &'static str);

impl core::fmt::Display for WorldError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the gate-table world could not be built: {}", self.0)
    }
}

/// `Option` and `Result` alike: a refused step becomes a named `WorldError`.
trait Need<T> {
    fn need(self, why: &'static str) -> Result<T, WorldError>;
}

impl<T> Need<T> for Option<T> {
    fn need(self, why: &'static str) -> Result<T, WorldError> {
        self.ok_or(WorldError(why))
    }
}

impl<T, E> Need<T> for Result<T, E> {
    fn need(self, why: &'static str) -> Result<T, WorldError> {
        self.map_err(|_| WorldError(why))
    }
}

/// Build a fresh world INTO `slot` (the kernel is large: never a local) and return it with the task ids; a refused step is an `Err`, never a panic.
#[cfg(feature = "host_world")]
#[inline(never)]
pub fn world<'a>(slot: &'a mut Option<Kernel>, secret: &[u8; 64]) -> Result<(&'a mut Kernel, Facts), WorldError> {
    world_for(slot, 0, secret)
}

/// The world for the rows of selector `row`. A BOOTED kernel is armed (SCHED-DOMAIN-1): while tasks of two partitions exist it refuses to drop its partition schedule, so row 33 (reset_partition_schedule)
/// can only be answered OK in a world with ONE partition. Its world has no second address space; every other row's world is the full one. The full world's answer for row 33 is DENIED, and
/// `tests/table.rs` pins it.
#[cfg(feature = "host_world")]
#[inline(never)]
pub fn world_for<'a>(slot: &'a mut Option<Kernel>, row: u32, secret: &[u8; 64]) -> Result<(&'a mut Kernel, Facts), WorldError> {
    let k = Kernel::init_in(slot, *secret);
    let facts = build_world(k, row != 33)?;
    Ok((k, facts))
}

// There is NO compiled-in world secret (CRYPTO-CONSTKEY-ZERO-1): the host tests pass a literal of their own, and the release image's gate scene passes a per-boot authority drawn from the hardware CSPRNG.

/// F6-LEAN U4d: build the world of the rows of selector `row` on a kernel the CALLER built (the release image builds it over real, charged-frame memory with `WORLD_SECRET`; `world_for` is the
/// host/model twin). The kernel must be fresh: this boots its root task, sets the world up and seals creation. A refused step is an `Err`, never a panic.
#[inline(never)]
pub fn world_on(k: &mut Kernel, row: u32) -> Result<Facts, WorldError> {
    build_world(k, row != 33)
}

/// A user memory that answers false to every access: the world builder's calls take no pointer. It is at MODULE level (WCET-USERMEM-1) so the WCET analyser's dyn-dispatch scan and its MIR path
/// `synthyrion_gatecases::<NoMem as UserMem>::read` see it (a struct local to a function has no such path). It is linked into the boot images, so it is costed, not excluded.
struct NoMem;
impl UserMem for NoMem {
    fn read(&self, _: u64, _: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}

#[inline(never)]
fn build_world(k: &mut Kernel, second_space: bool) -> Result<Facts, WorldError> {
    // RELEASE-SEAL-FINDING-1: the world is a BOOTED kernel, as the release image's own kernels are. The three tasks that are not the root are parked first (the pre-hand-off spawn; after
    // `boot_root_task` the plain spawn is refused), then `boot_root_task` hands the root task its CNode, its authorities and the four untyped regions; the rest of the setup runs on that kernel and
    // creation is SEALED at the end of it, before any program asks for anything. A row therefore meets the SEALED semantics (the charged path where one exists, DENIED otherwise).
    #[allow(deprecated)]
    let (bystander, target, handler) = (k.spawn(), k.spawn(), k.spawn());
    let phys = |f: usize| microkernel::region_frames_for(f, f); // HEADER-FRAMES-TOP-1: a region carries its header frames, so the physical size is the cost function of the usable one
    let rt = k.boot_root_task(&[phys(48), phys(4), phys(16), phys(4)], &[microkernel::BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], DEPTH as u8).need("boot the root task")?;
    let root = rt.info.root_task;
    let cn = rt.cnode;
    // the regions arrive in ascending physical order; they are told apart by their size (the two of 4 frames are interchangeable)
    let by_size = |frames: usize| -> Result<microkernel::SealedCap, WorldError> {
        let pos = rt.untyped.iter().zip(&rt.info.untyped).position(|(_, d)| d.frames == phys(frames).saturating_sub(1)).need("a boot region")?; // free frames at birth: the root's own header frame is carved at once
        Ok(rt.untyped[pos])
    };
    let ut = by_size(48)?; // the retype region
    let ut_v = by_size(16)?; // the virt region
    let (ut2, ut3) = {
        let mut fours = rt.untyped.iter().zip(&rt.info.untyped).filter(|(_, d)| d.frames == phys(4).saturating_sub(1)).map(|(c, _)| *c);
        (fours.next().need("the destroyable region")?, fours.next().need("the bystander region")?)
    };
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let n = k.create_notification();
    let rw = Rights::READ.union(Rights::WRITE);
    let ins = |k: &mut Kernel, idx: u64, kind: ObjKind, object: u64, rights: Rights, badge: u64| -> Result<(), WorldError> {
        k.cnode_install_initial(&auth, &cn, idx as usize, kind, object, rights, badge).need("install")?;
        Ok(())
    };
    ins(k, S_SELF_EP, ObjKind::Endpoint, root, rw, 0)?;
    ins(k, S_EP_BY, ObjKind::Endpoint, bystander, rw, 0)?;
    ins(k, S_EP_BY_RO, ObjKind::Endpoint, bystander, Rights::READ, 0)?;
    ins(k, S_NOTIF, ObjKind::Notification, n, Rights::WRITE, 5)?;
    ins(k, S_NOTIF_RO, ObjKind::Notification, n, Rights::READ, 0)?;
    ins(k, S_MEM, ObjKind::Memory, cn.object(), rw, 0)?;
    ins(k, S_MAPMEM, ObjKind::Memory, cn.object(), rw.union(Rights::MAP), 0)?;
    // MAP on the untyped: a frame retyped from it carries at most the untyped capability's rights (RETYPE-RIGHTS-CEILING-1), and the rows that map a retyped frame (95, 96, 132, 138, 143, 147) need MAP on it
    ins(k, S_UT, ObjKind::Memory, ut.object(), rw.union(Rights::MAP), 0)?;
    ins(k, S_UT_RO, ObjKind::Memory, ut.object(), Rights::READ, 0)?;
    ins(k, S_UT2, ObjKind::Memory, ut2.object(), rw, 0)?;
    ins(k, S_ROOTCN, ObjKind::Memory, cn.object(), rw, 0)?;
    ins(k, S_TASK_ME, ObjKind::Task, root, rw.union(Rights::GRANT), 0)?;
    ins(k, S_SCHED, ObjKind::Task, SCHEDULE_OBJECT, Rights::WRITE, 0)?;
    ins(k, S_T_TARGET, ObjKind::Task, target, rw, 0)?;
    ins(k, S_T_BY, ObjKind::Task, bystander, rw, 0)?;
    ins(k, S_T_TARGET_RO, ObjKind::Task, target, Rights::READ, 0)?;
    ins(k, S_EP_HANDLER, ObjKind::Endpoint, handler, Rights::WRITE, 0)?;
    ins(k, S_EP_HANDLER_RO, ObjKind::Endpoint, handler, Rights::READ, 0)?;
    ins(k, S_VAULT, ObjKind::Vault, 1, Rights::READ.union(Rights::SIGN), 0)?;
    ins(k, S_VAULT_RO, ObjKind::Vault, 1, Rights::READ, 0)?;
    // the virtualisation objects: an unbound VCPU, an EPT space, the hypervisor authority and a frame
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).need("an EPT")?;
    let vo = k.retype(&ut_v, RetypeKind::Vcpu { backend: microkernel::Backend::Vmx }, 1).need("vcpu")?.into_iter().next().need("vcpu")?;
    let vcpu = k.vcpu_cap(&vo).need("vcpu cap")?;
    let frame = k.retype(&ut_v, RetypeKind::Frame, 1).need("frame")?.into_iter().next().need("frame")?;
    ins(k, S_VCPU, ObjKind::Task, vcpu.object(), rw, 0)?;
    let vao = k.retype(&ut_v, RetypeKind::Vcpu { backend: microkernel::Backend::Arm }, 1).need("arm vcpu")?.into_iter().next().need("arm vcpu")?;
    let vcpu_arm = k.vcpu_cap(&vao).need("arm vcpu cap")?;
    ins(k, S_VCPU_ARM, ObjKind::Task, vcpu_arm.object(), rw, 0)?;
    // F25d: a RISC-V VCPU next to it (the same Task kind: the generic rows serve it by the object's own family)
    let rvo = k.retype(&ut_v, RetypeKind::RvVcpu, 1).need("rvcpu")?.into_iter().next().need("rvcpu")?;
    let rvcpu = k.vcpu_cap(&rvo).need("rvcpu cap")?;
    ins(k, S_RVCPU, ObjKind::Task, rvcpu.object(), rw, 0)?;
    ins(k, S_EPT, ObjKind::Memory, ept.object(), rw.union(Rights::MAP), 0)?;
    ins(k, S_HV, ObjKind::Device, microkernel::HV_OBJECT, Rights::WRITE, 0)?;
    ins(k, S_FRAME, ObjKind::Memory, frame.object(), rw.union(Rights::MAP), 0)?;
    // the vault: the double is attached and the root (only) holds a grant over its key
    #[cfg(feature = "vault_world")]
    {
        k.attach_vault_service(alloc::boxed::Box::new(VaultDouble { granted: alloc::collections::BTreeSet::new() }));
        if !k.grant_vault(root, Rights::SIGN) {
            return Err(WorldError("grant the vault"));
        }
    }
    ins(k, S_IOMMU, ObjKind::Device, IOMMU_OBJECT, Rights::WRITE, 0)?;
    ins(k, S_PORTCTL, ObjKind::Device, IOPORT_CONTROL_OBJECT, Rights::WRITE, 0)?;
    ins(k, S_IRQCTL, ObjKind::Device, IRQ_CONTROL_OBJECT, Rights::WRITE, 0)?;
    ins(k, S_DEV_RO, ObjKind::Device, IOMMU_OBJECT, Rights::READ, 0)?;
    ins(k, S_SPAWN, ObjKind::Task, Kernel::SPAWN_OBJECT, Rights::WRITE, 0)?;
    ins(k, S_EXEC, ObjKind::Task, microkernel::EXEC_MAP_OBJECT, Rights::MAP.union(Rights::EXECUTE), 0)?;
    if k.set_task_cspace(&auth, root, &cn) != Ok(()) {
        return Err(WorldError("the root CSpace"));
    }
    // F21 (the ASID and VSpace rows 89-92, 106): a task of its own (born parked, made by the gate's own retype into slot `S_VS_TASK`) is placed in an address space with an anchor page (so the space
    // exists) and the host frame mapped in it at `VS_VA`: `asid_assign` has a space to bind and `frame_unmap` a mapping to remove. One placed space needs no partition schedule.
    if second_space {
        let made = k.kernel_gate(root, microkernel::GateCall { selector: 48, cptr: S_UT, depth: DEPTH, args: [synthyrion_abi::def::RETYPE_KIND_TASK_FLAG, 1, S_ROOTCN, S_VS_TASK] }, &mut NoMem);
        if made.status != st::OK {
            return Err(WorldError("retype the vspace task"));
        }
        let vt = k.cs_lookup(root, S_VS_TASK, DEPTH as u8).ok().flatten().need("the vspace task capability")?.object;
        // the booted kernel is ARMED (SCHED-DOMAIN-1): a second partition needs a partition schedule that names it, installed with the schedule authority first (the order row 142's text states)
        if !matches!(k.set_partition_schedule_sealed(&auth, vec![microkernel::Window { partition: microkernel::KERNEL_ASPACE_ROOT, ticks: 5 }, microkernel::Window { partition: VS_SPACE, ticks: 5 }]), synthyrion_abi::SysResult::Ok(_)) {
            return Err(WorldError("install the partition schedule"));
        }
        let sb = k.sealed_sandbox_cap(Rights::WRITE);
        match k.place_authorized(&sb, vt, VS_SPACE) {
            Ok(true) => {}
            Ok(false) => return Err(WorldError("place the vspace task: it was not awaiting placement")),
            Err(_) => return Err(WorldError("place the vspace task: refused (authority or partition split)")),
        }
        let anchor = k.retype(&ut_v, RetypeKind::Frame, 1).need("anchor frame")?.into_iter().next().need("anchor frame")?;
        k.map_frame(vt, &anchor, VS_ANCHOR, true, false, None).map_err(|_| WorldError("map the anchor page"))?;
        k.map_frame(vt, &frame, VS_VA, true, false, None).map_err(|_| WorldError("map the host frame in the vspace task"))?;
    }
    // the IOMMU backend is attached through the authority the root's CSpace holds (F20); the rows 93-98 then have a unit to ask
    let mut backend: Option<Box<dyn IoMmu>> = Some(Box::new(NullIommu::default()));
    if k.cs_attach_iommu(root, (S_IOMMU, DEPTH as u8), &mut backend) != Ok(()) {
        return Err(WorldError("attach the IOMMU"));
    }
    // the root task may confer priorities up to 255 (the boot protocol gives the root task the maximum controlled priority)
    if !matches!(k.set_task_mcp_sealed(&auth, root, 255), synthyrion_abi::SysResult::Ok(_)) {
        return Err(WorldError("the root MCP"));
    }
    // the bystander has a CSpace of its own: slot 1 its own endpoint, slot 2 the root's endpoint (it can call the root)
    let cn2 = k.retype(&ut3, RetypeKind::CNode { bits: DEPTH_B as u8 }, 1).need("bystander cnode")?.into_iter().next().need("bystander cnode")?;
    k.cnode_install_initial(&auth, &cn2, 1, ObjKind::Endpoint, bystander, rw, 0).need("bystander's own endpoint")?;
    k.cnode_install_initial(&auth, &cn2, 2, ObjKind::Endpoint, root, rw, 0).need("the root's endpoint, held by the bystander")?;
    if k.set_task_cspace(&auth, bystander, &cn2) != Ok(()) {
        return Err(WorldError("the bystander CSpace"));
    }
    // the IO space the rows 94-98 act on: made the CHARGED way (`retype_iospace`: one frame of the virt region, dies with it), because the sealed kernel has no gate row that makes one
    let iommu = rt.devices.first().copied().need("the IOMMU authority the boot minted")?;
    // a page mapped for the root FROM A REGION IT NAMES (`map_anonymous_from`, the charged path), so that row 4 (unmap) has something to remove in a sealed kernel
    k.map_anonymous_from(root, &ut_v, UNMAP_VA, 4096).map_err(|_| WorldError("map the root's page"))?;
    let io = k.retype_iospace(&ut_v, &iommu).need("the IO space")?;
    ins(k, S_IOSPACE, ObjKind::Device, io.object(), Rights::READ.union(Rights::WRITE).union(Rights::MAP), 0)?;
    // a retyped IO space has no tables of its own: the holder installs a retyped table at each level covering the iova rows 95 and 96 map (PDPT, PD, PT, top down), as `iospace_in_frame` does
    for level in [3u8, 2, 1] {
        let t = k.retype(&ut_v, RetypeKind::EptTable, 1).need("an IO table")?.into_iter().next().need("an IO table")?;
        let span = match level {
            3 => 1u64 << 39,
            2 => 1u64 << 30,
            _ => 1u64 << 21,
        };
        k.iospace_install_table(&io, &t, level, IO_MAP_IOVA & !(span - 1)).map_err(|_| WorldError("install an IO table"))?;
    }
    // SEAL object creation: the setup used the legacy creators (an EPT, a notification, a vault double, the root regions); from here on no program, and no row, can reach them.
    // PLANT (feature `plant_world_unsealed`, never shipped): the world is handed over unsealed, as the release image's world was before RELEASE-SEAL-FINDING-1.
    #[cfg(not(feature = "plant_world_unsealed"))]
    k.seal_object_creation(&rt.spawn).map_err(|_| WorldError("seal object creation"))?;
    Ok(Facts { root, bystander, target, handler })
}

/// The key-vault double of the world: the kernel's `VaultService` seam, with the real vault replaced by a deterministic stand-in. It answers `Done` to a task that holds a grant and `NoGrant` to every other, and
/// keeps the grant table the kernel's `grant_vault` fills. It proves the GATE path (the capability check, the four words, the status mapping, the counter); the vault's own cryptography is `keyvault`'s proof, not this.
#[cfg(feature = "vault_world")]
struct VaultDouble {
    granted: alloc::collections::BTreeSet<u64>,
}

#[cfg(feature = "vault_world")]
impl microkernel::VaultService for VaultDouble {
    fn grant(&mut self, id: u64, _rights: Rights) -> bool {
        self.granted.insert(id);
        true
    }
    fn revoke_all(&mut self) -> u32 {
        self.granted.clear();
        1
    }
    fn operate(&mut self, caller: u64, request: &[u8; 40]) -> microkernel::VaultOutcome {
        if !self.granted.contains(&caller) {
            return microkernel::VaultOutcome::NoGrant;
        }
        let mut tag = [0u8; 32];
        for (t, r) in tag.iter_mut().zip(request.iter()) {
            *t = *r;
        }
        microkernel::VaultOutcome::Done(microkernel::VaultEvidence::Mac(tag))
    }
}

/// An argument: an immediate, an offset into the executor's buffer (a pointer the caller owns), or the OBJECT ID of the capability in a root slot (resolved when the call is made).
#[derive(Clone, Copy, Debug)]
pub enum A {
    I(u64),
    B(u64),
    Obj(u64),
}

/// Who issues a call: the root task (the subject; in the ring-3 scene its calls are made by the CPL-3 program) or the bystander (the other side of an IPC; the executor makes these itself).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Who {
    Root,
    Bystander,
}

/// A kernel-side action between calls (what no gate call does): make a fault of `target` happen.
#[derive(Clone, Copy, Debug)]
pub enum Act {
    RaiseFaultOfTarget,
    /// The arch layer enters the (bound, started) VCPU in `S_VCPU` and reports a VM-exit (HLT, reason 12): what no gate call does.
    VcpuExit,
    /// F25d: the arch layer enters the (bound, started) RISC-V VCPU in `S_RVCPU` and reports a guest trap (an SBI ecall, scause 10).
    RvVcpuExit,
}

/// One call and its expected answer.
#[derive(Clone, Debug)]
pub struct Step {
    pub name: String,
    pub who: Who,
    pub sel: u64,
    pub cptr: u64,
    pub depth: u64,
    pub args: [A; 4],
    /// Words written into the buffer before the call: (offset, words).
    pub mem_in: Vec<(u64, Vec<u64>)>,
    pub status: u64,
    pub value: Option<u64>,
    pub after: Option<After>,
    /// Words that must be in the buffer after the call: (offset, words).
    pub words_out: Option<(u64, Vec<u64>)>,
    /// A kernel-side action done BEFORE the call.
    pub act: Option<Act>,
}

impl Step {
    fn root(name: &str, sel: u64, cptr: u64, args: [A; 4]) -> Step {
        Step { name: name.to_string(), who: Who::Root, sel, cptr, depth: DEPTH, args, mem_in: Vec::new(), status: st::OK, value: None, after: None, words_out: None, act: None }
    }
    fn by(name: &str, sel: u64, cptr: u64, args: [A; 4]) -> Step {
        Step { who: Who::Bystander, depth: DEPTH_B, ..Step::root(name, sel, cptr, args) }
    }
    fn status(mut self, s: u64) -> Step {
        self.status = s;
        self
    }
    fn value(mut self, v: u64) -> Step {
        self.value = Some(v);
        self
    }
    fn after(mut self, a: After) -> Step {
        self.after = Some(a);
        self
    }
    fn mem(mut self, off: u64, words: &[u64]) -> Step {
        self.mem_in.push((off, words.to_vec()));
        self
    }
    fn out(mut self, off: u64, words: &[u64]) -> Step {
        self.words_out = Some((off, words.to_vec()));
        self
    }
    fn act(mut self, a: Act) -> Step {
        self.act = Some(a);
        self
    }
}

const Z: A = A::I(0);

fn i(v: u64) -> A {
    A::I(v)
}

/// Offsets into the buffer (every pointer argument of a script is `A::B(offset)`).
pub const BUF_IN: u64 = 0;
pub const BUF_OUT: u64 = 0x800;
pub const BUF_RING: u64 = 0x1000;
/// Bytes of buffer the scripts use.
pub const BUF_BYTES: u64 = 0x4000;

/// A virtual address the map rows use.
const VA: u64 = 0x4000_0000;
/// F21: the target task's address-space base, its anchor page, and where the host frame (`S_FRAME`) is mapped in that space.
const VS_SPACE: u64 = 0xA000_0000;
const VS_ANCHOR: u64 = 0x7FFF_0000;
const VS_VA: u64 = 0x5000_0000;
/// RELEASE-SEAL-FINDING-1: the page the world maps for the root (charged to the virt region, before the seal) so that row 4 has something to unmap in a sealed kernel.
const UNMAP_VA: u64 = 0x4010_0000;
/// The IO virtual address rows 95 and 96 map (the world installs the tables that cover it).
const IO_MAP_IOVA: u64 = 0x10_0000;

/// Why a Wired row has no generic refusal.
pub const REFUSAL_EXEMPT: &[(u32, &str)] = &[
    (0, "yield presents no capability"),
    (6, "exit presents no capability"),
    (35, "reply uses the reply capability in the caller's reply slot, kept by the kernel; there is no presented slot to change"),
    (61, "cnode_copy: rdi is the DESTINATION slot, which must resolve and be empty; its refusals are scripted"),
    (62, "cnode_mint: rdi is the DESTINATION slot; its refusals are scripted"),
    (63, "cnode_move: rdi is the DESTINATION slot; its refusals are scripted"),
    (64, "cnode_mutate: rdi is the DESTINATION slot; its refusals are scripted"),
    (65, "cnode_delete: rdi is the slot to empty; an absent slot is the scripted refusal"),
    (66, "cnode_revoke_step: rdi names the slot; its refusals are scripted"),
    (67, "cnode_lookup: an empty slot answers OK with empty = 1, so 'absent' is not a refusal; its refusals are scripted"),
];

/// The success script of a kernel-gate row, or `None` when nobody has written one (the run then FAILS naming the row).
pub fn success_script(sel: u32) -> Option<Vec<Step>> {
    let w = |name: &str, s: u64, c: u64, a: [A; 4]| Step::root(name, s, c, a);
    let fc = S_FREE; // the first free slot
    let spec = |kind: u64, obj: u64, rights: u64, badge: u64| -> Vec<u64> { vec![kind, obj, rights, badge] };
    // a schedule of two windows in the buffer
    let sched_setup = || w("set_partition_schedule (setup)", 32, S_SCHED, [A::B(BUF_IN), i(2), Z, Z]).mem(BUF_IN, &[1, 5, 2, 5]).value(2);
    let suspend = || w("tcb_suspend (setup)", 82, S_T_TARGET, [Z; 4]);
    // the sealed kernel makes an UNCONFIGURED context (budget 0, period 0); its budget comes from the schedule authority (row 101)
    let make_sc = || w("create_sched_context, unconfigured (setup)", 51, S_UT, [Z, Z, i(S_ROOTCN), i(fc)]).value(1);
    let ept_frame = || w("ept_map_frame (setup)", 132, S_EPT, [i(0x2000), i(S_FRAME), i(3), Z]);
    let bind = || w("vcpu_bind", 128, S_VCPU, [i(S_T_TARGET), i(S_EPT), Z, Z]);
    let call_by = || w("call the bystander (setup)", 34, S_EP_BY, [i(0xBEEF), Z, Z, Z]).after(After::Block);
    let make_ctl = || w("retype the ASID control (setup)", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_ASID_CONTROL_FLAG), i(1), i(S_ROOTCN), i(fc)]).value(1);
    let make_pool = || w("asid_pool_make (setup)", 106, fc, [i(S_UT), i(4), i(S_ROOTCN), i(fc + 1)]).value(4);
    let make_frame = || w("retype a frame (setup)", 48, S_UT, [Z, i(1), i(S_ROOTCN), i(fc + 1)]).value(1);
    let map_frame = || w("iospace_map (setup)", 95, S_IOSPACE, [i(0x10_0000), i(fc + 1), i(1), Z]);
    let make_port = || w("ioport_issue (setup)", 110, S_PORTCTL, [i(0x80), i(0x8F), i(3), i(fc)]);
    // F18: the handler of line 3 is issued into the first free slot; a handler is bound to the notification in S_NOTIF (WRITE, badge 5)
    let get_handler = || w("irq_handler_get (setup)", 114, S_IRQCTL, [i(3), i(fc), Z, Z]);
    let bind_handler = || w("irq_handler_set_notification (setup)", 115, fc, [i(S_NOTIF), Z, Z, Z]);
    // F24: a task retyped, admitted CONFINED and given a space of its own whose root table is a frame retyped from the untyped (slot 40); `placed_tables` also donates three more table pages and the space's first mapping-record frame (U-C: slots 41-44)
    let placed_ready = || {
        vec![
            w("retype a task (setup)", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_TASK_FLAG), i(1), i(S_ROOTCN), i(fc)]).value(1),
            w("task_admit (setup)", 140, S_SPAWN, [i(fc), i(1), Z, Z]),
            w("retype the root table frame (setup)", 48, S_UT, [Z, i(1), i(S_ROOTCN), i(40)]).value(1),
            w("task_set_vspace", 142, S_SCHED, [i(fc), i(40), Z, Z]),
        ]
    };
    let placed_tables = || {
        let mut v = placed_ready();
        v.push(w("retype three table frames and a mapping-record frame (setup)", 48, S_UT, [Z, i(4), i(S_ROOTCN), i(41)]).value(4));
        for slot in 41..45u64 {
            v.push(w("vspace_donate_table (setup)", 148, slot, [i(fc), Z, Z, Z]));
        }
        v
    };
    Some(match sel {
        0 => vec![w("yield", 0, 0, [Z; 4]).after(After::Yield)],
        1 => vec![w("send", 1, S_EP_BY, [i(7), Z, Z, Z])],
        2 => vec![
            w("send to the own endpoint (setup)", 1, S_SELF_EP, [i(0x77), Z, Z, Z]),
            w("recv", 2, S_SELF_EP, [Z; 4]).value(0x77),
            w("recv again: nothing queued", 2, S_SELF_EP, [Z; 4]).status(st::WOULD_BLOCK),
        ],
        // RELEASE-SEAL-FINDING-1 (G6): the world is SEALED, and `map_memory` anonymous mode takes its frames from the allocator with nothing charged, so it is closed after the seal: DENIED. The charged path is
        // `map_anonymous_from` (frames from a region the caller names), which the world used before it sealed to give the root the page at `UNMAP_VA` (row 4 removes it).
        3 => vec![w("map_memory (SEALED: anonymous frames from the allocator are uncharged, so the mode is closed)", 3, S_MAPMEM, [i(VA), i(4096), Z, Z]).status(st::DENIED)],
        4 => vec![w("unmap (a page mapped from a region the root names)", 4, S_MAPMEM, [i(UNMAP_VA), i(4096), Z, Z])],
        // the kernel's four-word VaultOp: Ok(the vault's operation count for the caller), once per call; the counter moves only on a performed operation
        // the vault: with the seam compiled (`vault_world`) the double answers and the counter moves; WITHOUT it (a shipped / lean build) VaultOp is NOT SERVED and says so, `Invalid`, every time
        5 if cfg!(feature = "vault_world") => vec![
            w("vault_op", 5, S_VAULT, [i(1), i(2), i(3), i(4)]).value(1),
            w("vault_op again: the count moved", 5, S_VAULT, [i(5), i(6), i(7), i(8)]).value(2),
        ],
        5 => vec![
            w("vault_op: not served in this build", 5, S_VAULT, [i(1), i(2), i(3), i(4)]).status(st::INVALID),
            w("vault_op again: still not served, no counter", 5, S_VAULT, [i(5), i(6), i(7), i(8)]).status(st::INVALID),
        ],
        6 => vec![w("exit", 6, 0, [i(3), Z, Z, Z]).after(After::Exit(3))],
        32 => vec![w("set_partition_schedule", 32, S_SCHED, [A::B(BUF_IN), i(2), Z, Z]).mem(BUF_IN, &[1, 5, 2, 5]).value(2)],
        33 => vec![sched_setup(), w("reset_partition_schedule", 33, S_SCHED, [Z; 4]).value(2)],
        34 => vec![call_by()],
        35 => vec![
            Step::by("the bystander calls the root (setup)", 34, 2, [i(0xA1), Z, Z, Z]).after(After::Block),
            w("receive the call (setup)", 37, S_SELF_EP, [A::B(BUF_OUT), Z, Z, Z]).value(1 + 1),
            w("reply", 35, 0, [i(0xA2), Z, Z, Z]),
        ],
        36 => vec![
            w("send_caps with nothing carried is a plain send", 36, S_EP_BY, [i(0x36), Z, Z, Z]),
            w("send_caps carrying a capability the endpoint capability has no GRANT for", 36, S_EP_BY, [i(0x37), A::B(BUF_IN), i(1), Z])
                .mem(BUF_IN, &[S_SELF_EP])
                .status(st::DENIED),
        ],
        39 => vec![
            w("signal (setup): the badge 5 word is pending", 38, S_NOTIF, [Z; 4]),
            w("wait takes the pending word", 39, S_NOTIF_RO, [Z; 4]).value(5),
        ],
        40 => vec![w("bind_notification", 40, S_T_TARGET, [i(S_NOTIF_RO), Z, Z, Z])],
        41 => vec![
            w("bind_notification (setup)", 40, S_T_TARGET, [i(S_NOTIF_RO), Z, Z, Z]),
            w("unbind_notification", 41, S_T_TARGET, [Z; 4]),
            w("unbind_notification with nothing bound", 41, S_T_TARGET, [Z; 4]).status(st::INVALID),
        ],
        37 => vec![
            w("send to the own endpoint (setup)", 1, S_SELF_EP, [i(0x55), Z, Z, Z]),
            w("receive", 37, S_SELF_EP, [A::B(BUF_OUT), Z, Z, Z]).value(1).out(BUF_OUT + 16, &[0x55]),
        ],
        38 => vec![w("signal", 38, S_NOTIF, [Z; 4])],
        44 => vec![w("set_fault_handler", 44, S_T_TARGET, [i(S_EP_HANDLER), Z, Z, Z])],
        45 => vec![w("set_fault_handler (setup)", 44, S_T_TARGET, [i(S_EP_HANDLER), Z, Z, Z]), w("clear_fault_handler", 45, S_T_TARGET, [Z; 4])],
        46 => vec![
            w("set_fault_handler (setup)", 44, S_T_TARGET, [i(S_EP_HANDLER), Z, Z, Z]),
            w("restart_task of a task that is fault-suspended", 46, S_T_TARGET, [Z; 4]).act(Act::RaiseFaultOfTarget),
        ],
        47 => vec![sched_setup(), w("move_task_partition", 47, S_SCHED, [A::Obj(S_T_TARGET), i(1), Z, Z])],
        48 => vec![w("retype", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_NOTIFICATION_FLAG), i(2), i(S_ROOTCN), i(fc)]).value(2)],
        50 => vec![w("destroy_root_untyped", 50, S_UT2, [Z; 4])],
        // RELEASE-SEAL-FINDING-1 (G5): once creation is sealed a retype shows no authority over CPU time, so the context a retype makes is UNCONFIGURED (budget 0, period 0) and gets time only from row 101 (the
        // schedule authority). A configured budget at creation is DENIED (the scripted refusals below).
        51 => vec![w("create_sched_context (unconfigured: a sealed kernel grants no CPU time at creation)", 51, S_UT, [Z, Z, i(S_ROOTCN), i(fc)]).value(1)],
        52 => vec![make_sc(), w("bind_sched_context", 52, fc, [i(S_T_TARGET), Z, Z, Z])],
        53 => vec![make_sc(), w("bind_sched_context (setup)", 52, fc, [i(S_T_TARGET), Z, Z, Z]), w("unbind_sched_context", 53, fc, [Z; 4])],
        // F10 YieldTo: the target, bound to a context and in the priority tier at 5 (the root's MCP is 255), is yielded to; the caller yields
        105 => vec![
            make_sc(),
            w("bind_sched_context (setup)", 52, fc, [i(S_T_TARGET), Z, Z, Z]),
            w("set_task_priority (setup)", 56, S_T_TARGET, [i(5), Z, Z, Z]),
            w("sched_context_yield_to", 105, fc, [Z; 4]).after(After::Yield),
        ],
        // F10 consumed time: a fresh context has consumed nothing
        104 => vec![make_sc(), w("sched_context_consumed", 104, fc, [Z; 4]).value(0)],
        // F10 timeout faults: the timeout handler is set (and cleared) on the target task at rdi
        102 => vec![w("set_timeout_handler", 102, S_T_TARGET, [i(S_EP_HANDLER), Z, Z, Z])],
        103 => vec![w("set_timeout_handler (setup)", 102, S_T_TARGET, [i(S_EP_HANDLER), Z, Z, Z]), w("clear_timeout_handler", 103, S_T_TARGET, [Z; 4])],
        // F10 SchedControl: an unconfigured context, then its budget and period from the schedule authority at rdi
        101 => vec![
            w("create_sched_context, unconfigured (setup)", 51, S_UT, [Z, Z, i(S_ROOTCN), i(fc)]).value(1),
            w("configure_sched_context", 101, S_SCHED, [i(fc), i(3), i(10), Z]),
        ],
        54 => vec![
            Step::by("the bystander calls the root (setup)", 34, 2, [i(0xB1), Z, Z, Z]).after(After::Block),
            w("receive the call (setup)", 37, S_SELF_EP, [A::B(BUF_OUT), Z, Z, Z]).value(2),
            w("reply_recv", 54, S_SELF_EP, [i(0xB2), A::B(BUF_OUT), Z, Z]),
        ],
        56 => vec![w("set_task_priority", 56, S_T_TARGET, [i(5), Z, Z, Z])],
        57 => vec![w("set_task_mcp", 57, S_T_TARGET, [i(7), Z, Z, Z])],
        58 => vec![w("set_task_mcp_sealed", 58, S_SCHED, [A::Obj(S_T_TARGET), i(9), Z, Z])],
        59 => vec![w("clear_task_priority_sealed", 59, S_SCHED, [A::Obj(S_T_TARGET), Z, Z, Z])],
        60 => vec![w("cnode_install_initial", 60, S_SCHED, [i(S_ROOTCN), i(fc), A::B(BUF_IN), Z]).mem(BUF_IN, &spec(2, 1, 2, 0))],
        61 => vec![
            w("cnode_copy", 61, fc, [i(S_SELF_EP), i(3), Z, Z]),
            w("cnode_copy into an OCCUPIED slot", 61, fc, [i(S_SELF_EP), i(3), Z, Z]).status(st::ALREADY_MAPPED),
            w("cnode_copy with a stray mask bit", 61, fc + 1, [i(S_SELF_EP), i(1 << 20), Z, Z]).status(st::INVALID),
            w("cnode_copy from an empty slot", 61, fc + 1, [i(S_EMPTY), i(3), Z, Z]).status(st::LOOKUP),
        ],
        62 => vec![
            w("cnode_mint stamps a badge", 62, fc, [i(S_EP_BY), i(2), i(7), Z]),
            w("cnode_mint into an OCCUPIED slot", 62, fc, [i(S_EP_BY), i(2), i(7), Z]).status(st::ALREADY_MAPPED),
        ],
        63 => vec![
            w("cnode_copy (setup)", 61, fc, [i(S_SELF_EP), i(3), Z, Z]),
            w("cnode_move", 63, fc + 1, [i(fc), Z, Z, Z]),
            w("cnode_move from the now empty source", 63, fc + 2, [i(fc), Z, Z, Z]).status(st::LOOKUP),
        ],
        64 => vec![
            w("cnode_copy (setup)", 61, fc, [i(S_SELF_EP), i(3), Z, Z]),
            w("cnode_mutate", 64, fc + 1, [i(fc), i(2), Z, Z]),
        ],
        65 => vec![
            w("cnode_copy (setup)", 61, fc, [i(S_SELF_EP), i(3), Z, Z]),
            w("cnode_delete", 65, fc, [Z; 4]),
            w("cnode_delete of the now empty slot", 65, fc, [Z; 4]).status(st::LOOKUP),
        ],
        66 => vec![w("cnode_revoke_step", 66, S_UT, [i(100), Z, Z, Z])],
        67 => vec![
            w("cnode_lookup", 67, S_SELF_EP, [A::B(BUF_OUT), Z, Z, Z]).out(BUF_OUT, &[0, 2, 0 /* patched: the root's id */, 3, 0]),
            w("cnode_lookup of an empty slot answers OK with empty = 1", 67, S_EMPTY, [A::B(BUF_OUT), Z, Z, Z]).out(BUF_OUT, &[1, 0, 0, 0, 0]),
        ],
        68 => vec![w("slot_send", 68, S_ROOTCN, [i(S_EP_BY), i(5), Z, Z])],
        82 => vec![w("tcb_suspend", 82, S_T_TARGET, [Z; 4])],
        83 => vec![suspend(), w("tcb_resume", 83, S_T_TARGET, [Z; 4])],
        84 => vec![suspend(), w("tcb_write_registers", 84, S_T_TARGET, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &regs_image())],
        85 => vec![
            suspend(),
            w("tcb_write_registers (setup)", 84, S_T_TARGET, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &regs_image()),
            w("tcb_read_registers", 85, S_T_TARGET, [A::B(BUF_OUT), Z, Z, Z]).out(BUF_OUT, &regs_image()),
        ],
        86 => vec![w("tcb_configure", 86, S_T_TARGET, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &[1, 4, 0, 0, 0])],
        99 => vec![w("set_task_passive", 99, S_SCHED, [A::Obj(S_T_TARGET), i(1), Z, Z]).value(0)],
        100 => vec![
            make_sc(),
            w("bind_sched_context_notification", 100, S_SCHED, [A::Obj(fc), A::Obj(S_NOTIF), Z, Z]),
        ],
        // ---- KERNEL-VIRT rows (gate_virt.rs): the world holds an unbound VCPU, an EPT, the hypervisor authority and a frame ----
        69 => vec![w("hv_protect", 69, S_HV, [i(0x8000_0000), i(4096), Z, Z])],
        72 => vec![ept_frame(), w("ept_unmap", 72, S_EPT, [i(0x2000), Z, Z, Z])],
        73 => vec![ept_frame(), w("ept_access: a write to the read-write page", 73, S_EPT, [i(0x2000), i(2), Z, Z])],
        75 => vec![w("vcpu_set_regs", 75, S_VCPU, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &vcpu_regs_image())],
        76 => vec![
            w("vcpu_set_regs (setup)", 75, S_VCPU, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &vcpu_regs_image()),
            w("vcpu_regs", 76, S_VCPU, [A::B(BUF_OUT), Z, Z, Z]).out(BUF_OUT, &vcpu_regs_image()),
        ],
        77 => vec![
            bind(),
            w("vcpu_start (setup)", 78, S_VCPU, [Z; 4]),
            w("vcpu_exit_info after one exit", 77, S_VCPU, [A::B(BUF_OUT), Z, Z, Z]).act(Act::VcpuExit).out(BUF_OUT, &[12, 5, 0, 0x1000, 1]),
        ],
        78 => vec![bind(), w("vcpu_start", 78, S_VCPU, [Z; 4])],
        79 => vec![
            w("vcpu_destroy", 79, S_VCPU, [Z; 4]),
            w("vcpu_state of the destroyed VCPU", 80, S_VCPU, [Z; 4]).status(st::DENIED),
        ],
        80 => vec![w("vcpu_state: Stopped", 80, S_VCPU, [Z; 4]).value(0)],
        81 => vec![
            bind(),
            w("vcpu_start (setup)", 78, S_VCPU, [Z; 4]),
            w("vcpu_exit_count after one exit", 81, S_VCPU, [Z; 4]).act(Act::VcpuExit).value(1),
        ],
        128 => vec![bind()],
        // F25d: the ring-3 rows of the RISC-V VCPU. The success scripts use the RISC-V VCPU in S_RVCPU; the generic rows (78..81, 128) get their RISC-V coverage in microkernel/tests/gate_virt.rs.
        149 => vec![w("rvcpu_set_regs", 149, S_RVCPU, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &rv_regs_image())],
        152 => vec![
            w("rvcpu_set_regs (setup)", 149, S_RVCPU, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &rv_regs_image()),
            w("rvcpu_regs", 152, S_RVCPU, [A::B(BUF_OUT), Z, Z, Z]).out(BUF_OUT, &rv_regs_image()),
        ],
        153 => vec![w("rvcpu_inject: the timer line", 153, S_RVCPU, [i(1), Z, Z, Z])],
        154 => vec![
            w("rvcpu_inject (setup)", 153, S_RVCPU, [i(2), Z, Z, Z]),
            w("rvcpu_clear: the external line", 154, S_RVCPU, [i(2), Z, Z, Z]),
        ],
        155 => vec![
            w("vcpu_bind (RISC-V, setup)", 128, S_RVCPU, [i(S_T_TARGET), i(S_EPT), Z, Z]),
            w("vcpu_start (RISC-V, setup)", 78, S_RVCPU, [Z; 4]),
            w("rvcpu_exit_info after one guest trap", 155, S_RVCPU, [A::B(BUF_OUT), Z, Z, Z]).act(Act::RvVcpuExit).out(BUF_OUT, &[10, 0x77, 0x88, 0x99]),
        ],
        129 => vec![w("vcpu_inject", 129, S_VCPU, [i(0x30), Z, Z, Z])],
        134 => vec![w("vcpu_inject_virq: INTID 42 at priority 0x40 into an ARM VCPU", 134, S_VCPU_ARM, [i(42), i(0x40), Z, Z])],
        130 => vec![w("vcpu_inject_event: a page fault with an error code", 130, S_VCPU, [i(2), i(14), i((1 << 32) | 2), Z])],
        131 => vec![
            w("vcpu_inject_event (setup)", 130, S_VCPU, [i(2), i(14), i((1 << 32) | 2), Z]),
            w("vcpu_pending", 131, S_VCPU, [A::B(BUF_OUT), Z, Z, Z]).out(BUF_OUT, &[0, 1, 2, 14, (1 << 32) | 2, 0]),
        ],
        132 => vec![w("ept_map_frame", 132, S_EPT, [i(0x2000), i(S_FRAME), i(3), Z])],
        // F22a / F22b: a space is destroyed by its own WRITE capability; a space is made, from a ring-3 CSpace, by the hypervisor authority and an untyped (family 0 = Intel EPT)
        133 => vec![w("ept_destroy", 133, S_EPT, [Z; 4])],
        // HEAP-1 E5: a retyped table is linked into the space at a level and an address (S_TABLE is a table object the script holds)
        138 => vec![w("retype a table (setup)", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_EPT_TABLE_FLAG), i(1), i(S_ROOTCN), i(fc)]).value(1), w("ept_install_table", 138, S_EPT, [i(fc), i(3), i(0), Z])],
        136 => vec![w("ept_retype", 136, S_UT, [i(S_HV), i(0), i(S_ROOTCN), i(fc)]).value(1)],
        120 => vec![w("ring_create", 120, S_UT, [i(1 | (1 << 8)), A::B(BUF_RING), i(S_ROOTCN), i(fc)])],
        121 => vec![
            w("ring_create (setup)", 120, S_UT, [i(1 | (1 << 8)), A::B(BUF_RING), i(S_ROOTCN), i(fc)]),
            w("ring_enter with nothing submitted", 121, fc, [Z; 4]),
        ],
        // ---- F21: ASID pools and VSpaces. The ASID control is made by retype (setup), the pool by row 106; the target task's space and the host frame's mapping in it are in the world. ----
        106 => vec![make_ctl(), w("asid_pool_make", 106, fc, [i(S_UT), i(4), i(S_ROOTCN), i(fc + 1)]).value(4)],
        89 => vec![make_ctl(), make_pool(), w("asid_assign", 89, fc + 1, [i(S_VS_TASK), Z, Z, Z])],
        90 => vec![w("frame_flush", 90, S_FRAME, [Z, i(4096), Z, Z]).value(64)],
        91 => vec![w("frame_unify", 91, S_FRAME, [Z, i(4096), Z, Z]).value(64)],
        92 => vec![w("frame_unmap", 92, S_FRAME, [i(S_VS_TASK), i(VS_VA), Z, Z])],
        // F27a U8-2: map_frame - the host frame is mapped (read-write) a second page up in the vspace task, beside its mapping at VS_VA
        87 => vec![w("map_frame", 87, S_FRAME, [i(S_VS_TASK), i(VS_VA + 0x1000), i(1), Z])],
        // ---- F20: IO spaces. The IOMMU authority is a capability address; the space, the frame and the authority travel as addresses. ----
        // RELEASE-SEAL-FINDING-1 (G3): the heap creator is closed after the seal: DENIED. The charged creator is `retype_iospace` (one frame of a region), done by the world; rows 94-98 act on that space (`S_IOSPACE`).
        93 => vec![w("iospace_create (SEALED: the heap creator is closed)", 93, S_IOMMU, [i(fc), Z, Z, Z]).status(st::DENIED)],
        94 => vec![w("iospace_attach_device", 94, S_IOSPACE, [i(0x18), i(S_IOMMU), Z, Z])],
        95 => vec![make_frame(), w("iospace_map", 95, S_IOSPACE, [i(0x10_0000), i(fc + 1), i(1), Z])],
        96 => vec![make_frame(), map_frame(), w("iospace_unmap", 96, S_IOSPACE, [i(0x10_0000), Z, Z, Z])],
        97 => vec![w("iospace_invalidate", 97, S_IOSPACE, [Z; 4])],
        98 => vec![w("iospace_destroy", 98, S_IOSPACE, [i(S_IOMMU), Z, Z, Z])],
        // ---- F18: IRQControl / IRQHandler. The control and the handler are capability addresses in the caller's own CSpace. ----
        114 => vec![w("irq_handler_get", 114, S_IRQCTL, [i(3), i(fc), Z, Z])],
        115 => vec![get_handler(), w("irq_handler_set_notification", 115, fc, [i(S_NOTIF), Z, Z, Z])],
        116 => vec![get_handler(), bind_handler(), w("irq_handler_ack", 116, fc, [Z; 4])],
        117 => vec![get_handler(), bind_handler(), w("irq_handler_clear", 117, fc, [Z; 4])],
        118 => vec![get_handler(), w("irq_control_revoke", 118, S_IRQCTL, [i(3), Z, Z, Z])],
        // ---- F24 b: a root task admits the task it retyped and gives it a CSpace ----
        140 => vec![w("retype a task (setup)", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_TASK_FLAG), i(1), i(S_ROOTCN), i(fc)]).value(1), w("task_admit", 140, S_SPAWN, [i(fc), i(1), Z, Z])],
        141 => vec![w("task_set_cspace", 141, S_SCHED, [i(S_T_TARGET), i(S_ROOTCN), Z, Z])],
        // F24 root path: a retyped task admitted CONFINED is given a space of its own (142); a frame retyped from the untyped is mapped into it (143)
        142 => placed_ready(),
        143 => [placed_tables(), vec![make_frame(), w("vspace_map_frame", 143, fc + 1, [i(fc), i(VA), i(1), Z])]].concat(),
        // F24 exec map: a frame retyped from the untyped is frozen (146), then mapped read + execute into a task with a space of its own under the map-exec authority (147)
        146 => vec![make_frame(), w("frame_freeze", 146, fc + 1, [Z; 4])],
        147 => [placed_tables(), vec![make_frame(), w("frame_freeze (setup)", 146, fc + 1, [Z; 4]), w("vspace_map_exec", 147, fc + 1, [i(fc), i(VA), i(S_EXEC), Z])]].concat(),
        // F24 charged tables: a retyped frame becomes a page-table page of the space (148)
        148 => [placed_ready(), vec![make_frame(), w("vspace_donate_table", 148, fc + 1, [i(fc), Z, Z, Z])]].concat(),
        // ---- F8: the IPC-buffer bind and the VSpace bind. The space task holds a mapped page at VS_VA; a fresh task is made by retype (setup) and bound to the space task's address space. ----
        144 => vec![w("tcb_set_ipc_buffer", 144, S_VS_TASK, [i(VS_VA), Z, Z, Z])],
        145 => vec![w("retype a task (setup)", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_TASK_FLAG), i(1), i(S_ROOTCN), i(fc)]).value(1), w("tcb_bind_vspace", 145, fc, [i(S_VS_TASK), Z, Z, Z])],
        // ---- F19: I/O ports. Port 0x80 (the POST/delay port) is the one the ring-3 image would touch if an executor performed the access; the table only judges the kernel's decision. ----
        110 => vec![w("ioport_issue", 110, S_PORTCTL, [i(0x80), i(0x8F), i(3), i(fc)])],
        111 => vec![make_port(), w("ioport_in", 111, fc, [i(0x80), i(1), Z, Z]).after(After::Port(PortAccess { port: 0x80, width: 1, write: None }))],
        112 => vec![make_port(), w("ioport_out", 112, fc, [i(0x80), i(1), i(0xA5), Z]).after(After::Port(PortAccess { port: 0x80, width: 1, write: Some(0xA5) }))],
        113 => vec![make_port(), w("ioport_revoke", 113, S_PORTCTL, [i(0x83), Z, Z, Z])],
        // ---- F28a U5: the driver report rows ----
        150 => vec![w("driver_report", 150, S_IRQCTL, [i(3), i(0xBEEF), Z, Z])],
        151 => vec![w("driver_report (setup)", 150, S_IRQCTL, [i(3), i(0xBEEF), Z, Z]), w("driver_report_read", 151, S_DEV_RO, [i(3), Z, Z, Z]).value(0xBEEF)],
        _ => return None,
    })
}

/// Row-specific refusals the generic ones cannot derive (a bad argument, a reserved object, a pointer outside the caller's memory): each script is run in a fresh world and its LAST call must answer the
/// status it names. Rows without an entry have only the derived refusals.
pub fn extra_refusals(sel: u32) -> Vec<Vec<Step>> {
    let w = |name: &str, s: u64, c: u64, a: [A; 4]| Step::root(name, s, c, a);
    let fc = S_FREE;
    match sel {
        32 => vec![
            vec![w("set_partition_schedule with zero windows", 32, S_SCHED, [A::B(BUF_IN), Z, Z, Z]).status(st::INVALID)],
            vec![w("set_partition_schedule with an absurd count", 32, S_SCHED, [A::B(BUF_IN), i(1 << 40), Z, Z]).status(st::INVALID)],
            vec![w("set_partition_schedule with windows outside the caller's memory", 32, S_SCHED, [i(8), i(2), Z, Z]).status(st::INVALID)],
        ],
        33 => vec![vec![w("reset_partition_schedule with nothing installed", 33, S_SCHED, [Z; 4]).status(st::INVALID)]],
        44 => vec![vec![w("set_fault_handler with a Task capability as the handler", 44, S_T_TARGET, [i(S_T_TARGET), Z, Z, Z]).status(st::DENIED)],
                   vec![w("set_fault_handler with a READ-only endpoint as the handler", 44, S_T_TARGET, [i(S_EP_HANDLER_RO), Z, Z, Z]).status(st::DENIED)]],
        46 => vec![vec![w("restart_task of a task that never faulted", 46, S_T_TARGET, [Z; 4]).status(st::INVALID)]],
        56 => vec![vec![w("set_task_priority 256 does not fit a priority", 56, S_T_TARGET, [i(256), Z, Z, Z]).status(st::INVALID)]],
        57 => vec![vec![w("set_task_mcp 256 does not fit", 57, S_T_TARGET, [i(256), Z, Z, Z]).status(st::INVALID)]],
        58 => vec![vec![w("set_task_mcp_sealed 256 does not fit", 58, S_SCHED, [A::Obj(S_T_TARGET), i(256), Z, Z]).status(st::INVALID)]],
        60 => vec![
            vec![w("cnode_install_initial of a RESERVED authority object", 60, S_SCHED, [i(S_ROOTCN), i(fc), A::B(BUF_IN), Z]).mem(BUF_IN, &[5, SCHEDULE_OBJECT, 3, 0]).status(st::DENIED)],
            vec![w("cnode_install_initial of a kind no capability has", 60, S_SCHED, [i(S_ROOTCN), i(fc), A::B(BUF_IN), Z]).mem(BUF_IN, &[99, 1, 3, 0]).status(st::INVALID)],
            vec![w("cnode_install_initial with a stray rights bit", 60, S_SCHED, [i(S_ROOTCN), i(fc), A::B(BUF_IN), Z]).mem(BUF_IN, &[2, 1, 1 << 20, 0]).status(st::INVALID)],
            vec![w("cnode_install_initial with a spec outside the caller's memory", 60, S_SCHED, [i(S_ROOTCN), i(fc), i(8), Z]).status(st::INVALID)],
        ],
        84 => vec![vec![
            w("tcb_suspend (setup)", 82, S_T_TARGET, [Z; 4]),
            w("tcb_write_registers with forbidden flags", 84, S_T_TARGET, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &{ let mut r = regs_image(); r[17] = 0x202 | (3 << 12); r }).status(st::INVALID),
        ]],
        85 => vec![vec![w("tcb_read_registers of a task that is not suspended", 85, S_T_TARGET, [A::B(BUF_OUT), Z, Z, Z]).status(st::INVALID)]],
        86 => vec![
            vec![w("tcb_configure with an unknown mask bit", 86, S_T_TARGET, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &[0x10, 0, 0, 0, 0]).status(st::INVALID)],
            vec![w("tcb_configure with a priority that does not fit", 86, S_T_TARGET, [A::B(BUF_IN), Z, Z, Z]).mem(BUF_IN, &[1, 300, 0, 0, 0]).status(st::INVALID)],
        ],
        144 => vec![
            vec![w("tcb_set_ipc_buffer: a buffer one byte off its alignment", 144, S_VS_TASK, [i(VS_VA + 1), Z, Z, Z]).status(st::INVALID)],
            vec![w("tcb_set_ipc_buffer: a buffer on an unmapped page", 144, S_VS_TASK, [i(VS_VA + 0x10_0000), Z, Z, Z]).status(st::INVALID)],
            vec![w("tcb_set_ipc_buffer: a buffer that straddles the end of the mapped page", 144, S_VS_TASK, [i(VS_VA + 4096 - 256), Z, Z, Z]).status(st::INVALID)],
            vec![w("tcb_set_ipc_buffer of a task awaiting placement (no address space)", 144, S_T_BY, [i(VS_VA), Z, Z, Z]).status(st::INVALID)],
        ],
        145 => vec![
            vec![w("retype a task (setup)", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_TASK_FLAG), i(1), i(S_ROOTCN), i(fc)]).value(1), w("tcb_bind_vspace: the donor slot is empty", 145, fc, [i(S_EMPTY), Z, Z, Z]).status(st::LOOKUP)],
            vec![w("retype a task (setup)", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_TASK_FLAG), i(1), i(S_ROOTCN), i(fc)]).value(1), w("tcb_bind_vspace: the donor is a READ-only Task capability", 145, fc, [i(S_T_TARGET_RO), Z, Z, Z]).status(st::DENIED)],
            vec![w("retype a task (setup)", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_TASK_FLAG), i(1), i(S_ROOTCN), i(fc)]).value(1), w("tcb_bind_vspace: the donor is a Notification, not a VSpace", 145, fc, [i(S_NOTIF), Z, Z, Z]).status(st::DENIED)],
            vec![w("retype a task (setup)", 48, S_UT, [i(synthyrion_abi::def::RETYPE_KIND_TASK_FLAG), i(1), i(S_ROOTCN), i(fc)]).value(1), w("tcb_bind_vspace: the donor was never retyped and runs in the kernel space", 145, fc, [i(S_T_TARGET), Z, Z, Z]).status(st::INVALID)],
            vec![w("tcb_bind_vspace: the target is not a fresh task", 145, S_T_TARGET, [i(S_VS_TASK), Z, Z, Z]).status(st::INVALID)],
        ],
        69 => vec![vec![w("hv_protect of an empty range", 69, S_HV, [i(0x8000_0000), Z, Z, Z]).status(st::INVALID)]],
        73 => vec![vec![w("ept_access: access is exactly one of 1, 2, 4", 73, S_EPT, [i(0x2000), i(3), Z, Z]).status(st::INVALID)],
                   vec![w("ept_access of an unmapped page", 73, S_EPT, [i(0x9000), i(1), Z, Z]).status(st::UNMAPPED)]],
        77 => vec![vec![w("vcpu_exit_info before any exit", 77, S_VCPU, [A::B(BUF_OUT), Z, Z, Z]).status(st::INVALID)]],
        128 => vec![vec![
            w("vcpu_bind (setup)", 128, S_VCPU, [i(S_T_TARGET), i(S_EPT), Z, Z]),
            w("vcpu_bind of a VCPU that is already bound", 128, S_VCPU, [i(S_T_TARGET), i(S_EPT), Z, Z]).status(st::INVALID),
        ]],
        129 => vec![vec![w("vcpu_inject: vector 256 is not vector 0", 129, S_VCPU, [i(256), Z, Z, Z]).status(st::INVALID)]],
        134 => vec![
            vec![w("vcpu_inject_virq: INTID 4294967338 (2^32 + 42) is not INTID 42", 134, S_VCPU_ARM, [i(0x1_0000_002A), i(0x40), Z, Z]).status(st::INVALID)],
            vec![w("vcpu_inject_virq: an SGI INTID (3) is refused", 134, S_VCPU_ARM, [i(3), i(0x40), Z, Z]).status(st::INVALID)],
            vec![w("vcpu_inject_virq: priority 256 is not priority 0", 134, S_VCPU_ARM, [i(42), i(256), Z, Z]).status(st::INVALID)],
            vec![w("vcpu_inject_virq into an Intel VCPU", 134, S_VCPU, [i(42), i(0x40), Z, Z]).status(st::INVALID)],
        ],
        153 => vec![vec![w("rvcpu_inject: line 3 names nothing", 153, S_RVCPU, [i(3), Z, Z, Z]).status(st::INVALID)], vec![w("rvcpu_inject: line 4 is not line 0", 153, S_RVCPU, [i(4), Z, Z, Z]).status(st::INVALID)]],
        154 => vec![vec![w("rvcpu_clear: line 5 is not line 1", 154, S_RVCPU, [i(5), Z, Z, Z]).status(st::INVALID)]],
        155 => vec![vec![w("rvcpu_exit_info before any guest trap", 155, S_RVCPU, [A::B(BUF_OUT), Z, Z, Z]).status(st::INVALID)]],
        130 => vec![vec![w("vcpu_inject_event of an unknown kind", 130, S_VCPU, [i(4), i(14), Z, Z]).status(st::INVALID)]],
        // F22b: `ept_retype` family word 2 makes an ARM stage-2 space; what the family keeps is judged from CPL 3 (a present stage-2 entry is readable: no execute-only page; a VCPU made for Intel does not bind to it)
        136 => vec![
            vec![
                w("ept_retype family 2: an ARM stage-2 space (setup)", 136, S_UT, [i(S_HV), i(2), i(S_ROOTCN), i(fc)]).value(1),
                w("ept_map_frame of an execute-only page into an ARM stage-2 space", 132, fc, [i(0x2000), i(S_FRAME), i(4), Z]).status(st::INVALID),
            ],
            vec![
                w("ept_retype family 2: an ARM stage-2 space (setup)", 136, S_UT, [i(S_HV), i(2), i(S_ROOTCN), i(fc)]).value(1),
                w("vcpu_bind of an Intel VCPU to an ARM stage-2 space", 128, S_VCPU, [i(S_T_TARGET), i(fc), Z, Z]).status(st::INVALID),
            ],
            vec![w("ept_retype family 3 names nothing", 136, S_UT, [i(S_HV), i(3), i(S_ROOTCN), i(fc)]).status(st::INVALID)],
        ],
        132 => vec![
            vec![w("ept_map_frame: perms bit 3 names nothing", 132, S_EPT, [i(0x2000), i(S_FRAME), i(8), Z]).status(st::INVALID)],
            vec![w("ept_map_frame of an endpoint capability as the frame", 132, S_EPT, [i(0x2000), i(S_EP_BY), i(1), Z]).status(st::DENIED)],
            vec![w("ept_map_frame: write + execute", 132, S_EPT, [i(0x2000), i(S_FRAME), i(6), Z]).status(st::WRITE_EXECUTE)],
        ],
        99 => vec![vec![w("set_task_passive 2 is neither 0 nor 1", 99, S_SCHED, [A::Obj(S_T_TARGET), i(2), Z, Z]).status(st::INVALID)]],
        87 => vec![
            vec![w("map_frame writable AND executable", 87, S_FRAME, [i(S_VS_TASK), i(VS_VA + 0x1000), i(3), Z]).status(7)],
            vec![w("map_frame with a flag bit that names nothing", 87, S_FRAME, [i(S_VS_TASK), i(VS_VA + 0x1000), i(4), Z]).status(st::INVALID)],
            vec![w("map_frame at an address that already holds a page", 87, S_FRAME, [i(S_VS_TASK), i(VS_VA), Z, Z]).status(st::ALREADY_MAPPED)],
            vec![w("map_frame through the READ-only task capability", 87, S_FRAME, [i(S_T_TARGET_RO), i(VS_VA + 0x1000), Z, Z]).status(st::DENIED)],
        ],
        // sealed: ANY configured budget is DENIED before it is judged (was: budget 0 with period 10 was INVALID; a budget the old unsealed world granted was OK)
        51 => vec![
            vec![w("create_sched_context with a configured budget 3/10 (SEALED: no schedule authority)", 51, S_UT, [i(3), i(10), i(S_ROOTCN), i(fc)]).status(st::DENIED)],
            vec![w("create_sched_context with budget 0 and period 10 (SEALED: a configured period is the schedule authority's)", 51, S_UT, [Z, i(10), i(S_ROOTCN), i(fc)]).status(st::DENIED)],
        ],
        68 => vec![vec![w("slot_send through an empty slot", 68, S_ROOTCN, [i(S_EMPTY), i(5), Z, Z]).status(st::DENIED)]],
        // F20: IO spaces
        // sealed: the closed creator answers DENIED before it looks at the destination (was ALREADY_MAPPED for an occupied slot)
        93 => vec![vec![w("iospace_create into an occupied slot (SEALED: DENIED first)", 93, S_IOMMU, [i(S_UT), Z, Z, Z]).status(st::DENIED)]],
        94 => vec![
            vec![w("iospace_attach_device with a device id that does not fit 16 bits", 94, S_IOSPACE, [i(0x1_0018), i(S_IOMMU), Z, Z]).status(st::INVALID)],
            vec![w("iospace_attach_device with the space as the authority", 94, S_IOSPACE, [i(0x18), i(S_IOSPACE), Z, Z]).status(st::DENIED)],
        ],
        95 => vec![vec![
            w("retype a frame (setup)", 48, S_UT, [Z, i(1), i(S_ROOTCN), i(fc + 1)]).value(1),
            w("iospace_map with write = 2", 95, S_IOSPACE, [i(0x10_0000), i(fc + 1), i(2), Z]).status(st::INVALID),
        ]],
        98 => vec![vec![w("iospace_destroy with the space as the authority", 98, S_IOSPACE, [i(S_IOSPACE), Z, Z, Z]).status(st::DENIED)]],
        // F19: I/O ports
        110 => vec![
            vec![w("ioport_issue over a never-grantable port", 110, S_PORTCTL, [i(0xCF8), i(0xCFF), i(3), i(fc)]).status(st::DENIED)],
            vec![w("ioport_issue with last < first", 110, S_PORTCTL, [i(0x90), i(0x80), i(3), i(fc)]).status(st::INVALID)],
            vec![w("ioport_issue with a port above 0xFFFF", 110, S_PORTCTL, [i(0x1_0080), i(0x1_008F), i(3), i(fc)]).status(st::INVALID)],
        ],
        111 => vec![
            vec![w("ioport_issue (setup)", 110, S_PORTCTL, [i(0x80), i(0x8F), i(3), i(fc)]), w("ioport_in with width 3", 111, fc, [i(0x80), i(3), Z, Z]).status(st::INVALID)],
            vec![w("ioport_issue (setup)", 110, S_PORTCTL, [i(0x80), i(0x8F), i(3), i(fc)]), w("ioport_in outside the range", 111, fc, [i(0x90), i(1), Z, Z]).status(st::DENIED)],
        ],
        112 => vec![vec![w("ioport_issue (setup)", 110, S_PORTCTL, [i(0x80), i(0x8F), i(3), i(fc)]), w("ioport_out with a value wider than the width", 112, fc, [i(0x80), i(1), i(0x100), Z]).status(st::INVALID)]],
        113 => vec![vec![w("ioport_revoke of a port in no live range", 113, S_PORTCTL, [i(0x80), Z, Z, Z]).status(st::INVALID)]],
        150 => vec![vec![w("driver_report with a slot out of range", 150, S_IRQCTL, [i(16), i(1), Z, Z]).status(st::INVALID)]],
        151 => vec![
            vec![w("driver_report_read with a slot out of range", 151, S_DEV_RO, [i(16), Z, Z, Z]).status(st::INVALID)],
            vec![w("driver_report_read through a WRITE-only Device capability is DENIED", 151, S_IRQCTL, [i(3), Z, Z, Z]).status(st::DENIED)],
        ],
        // ---- F18 ----
        114 => vec![
            vec![w("irq_handler_get of a line past the last", 114, S_IRQCTL, [i(MAX_IRQ_LINES), i(fc), Z, Z]).status(st::INVALID)],
            vec![w("irq_handler_get (setup)", 114, S_IRQCTL, [i(3), i(fc), Z, Z]), w("irq_handler_get of the same line again", 114, S_IRQCTL, [i(3), i(fc + 1), Z, Z]).status(st::INVALID)],
            vec![w("irq_handler_get into an occupied slot", 114, S_IRQCTL, [i(3), i(S_NOTIF), Z, Z]).status(st::ALREADY_MAPPED)],
        ],
        115 => vec![vec![w("irq_handler_get (setup)", 114, S_IRQCTL, [i(3), i(fc), Z, Z]), w("irq_handler_set_notification with an empty signal slot", 115, fc, [i(S_EMPTY), Z, Z, Z]).status(st::LOOKUP)]],
        117 => vec![vec![w("irq_handler_get (setup)", 114, S_IRQCTL, [i(3), i(fc), Z, Z]), w("irq_handler_clear with nothing bound", 117, fc, [Z; 4]).status(st::INVALID)]],
        118 => vec![vec![w("irq_control_revoke of a line with no live handler", 118, S_IRQCTL, [i(3), Z, Z, Z]).status(st::INVALID)]],
        _ => Vec::new(),
    }
}

/// A register image a VCPU row accepts: rip, rsp, rflags, then fifteen general registers, every word non-zero.
/// A RISC-V register image: pc and x1..x31 (32 words), recognisable.
fn rv_regs_image() -> Vec<u64> {
    let mut r: Vec<u64> = (0..32u64).map(|n| 0x3333_0000 + n).collect();
    r[0] = 0x5000;
    r
}

fn vcpu_regs_image() -> Vec<u64> {
    let mut r: Vec<u64> = (0..18u64).map(|n| 0x2222_0000 + n).collect();
    r[2] = 0x202;
    r
}

/// A register image the TCB rows accept: 18 words, a valid rflags, a recognisable rip.
fn regs_image() -> Vec<u64> {
    let mut r: Vec<u64> = (0..18u64).map(|n| 0x1111_0000 + n).collect();
    r[16] = 0x40_0000;
    r[17] = 0x202;
    r
}

/// The kind of capability a row's `cap` text names, as the slot kind to present, or `None` when the text names none the generic refusals can use.
fn cap_class(cap: &str) -> Option<(ObjKind, bool /* schedule */)> {
    let w = cap.split(|c: char| c == ' ' || c == ',' || c == '(').next().unwrap_or("");
    match w {
        "endpoint" => Some((ObjKind::Endpoint, false)),
        "memory" | "untyped" | "cnode" | "sched-context" | "ring" | "frame" | "asid-pool" | "asid-control" => Some((ObjKind::Memory, false)),
        "signal" | "notification" => Some((ObjKind::Notification, false)),
        "task" | "vcpu" => Some((ObjKind::Task, false)),
        "ept" => Some((ObjKind::Memory, false)),
        "device" => Some((ObjKind::Device, false)),
        "vault" => Some((ObjKind::Vault, false)),
        "iospace" | "ioport" => Some((ObjKind::Device, false)),
        "schedule" | "spawn" => Some((ObjKind::Task, true)), // the spawn authority (F24 b) is an authority Task capability exactly as the schedule one is
        _ => None,
    }
}

/// The refusals of one row, derived from its capability text and the LAST call of its success script. Empty for an exempt row (see [`REFUSAL_EXEMPT`]); `Err` names a row whose text the generic rules do not understand.
pub fn refusals(row: &CallDef, script: &[Step]) -> Result<Vec<Vec<Step>>, String> {
    if REFUSAL_EXEMPT.iter().any(|(s, _)| *s == row.selector) {
        return Ok(Vec::new());
    }
    let Some((kind, sched)) = cap_class(row.cap) else {
        return Err(format!("row {} '{}': the capability text '{}' names no kind the generic refusals know; add the kind or exempt the row with a reason", row.selector, row.name, row.cap));
    };
    let Some(last) = script.last() else { return Err(format!("row {} '{}': an empty success script", row.selector, row.name)) };
    if last.who != Who::Root {
        return Err(format!("row {} '{}': the last call of the script must be the root's", row.selector, row.name));
    }
    let setup = &script[..script.len() - 1];
    let variant = |label: &str, cptr: u64, depth: u64, status: u64| -> Vec<Step> {
        let mut v: Vec<Step> = setup.to_vec();
        let mut t = last.clone();
        t.name = format!("{} -- {}", last.name, label);
        t.cptr = cptr;
        t.depth = depth;
        t.status = status;
        t.value = None;
        t.after = None;
        t.words_out = None;
        t.act = None;
        v.push(t);
        v
    };
    let wrong_kind = match kind {
        ObjKind::Endpoint | ObjKind::Memory | ObjKind::Task => S_NOTIF,
        _ => S_EP_BY,
    };
    let mut out = vec![
        variant("an empty slot is LOOKUP", S_EMPTY, last.depth, st::LOOKUP),
        variant("depth 0 is INVALID", last.cptr, 0, st::INVALID),
        variant("a capability of the wrong kind is DENIED", wrong_kind, last.depth, st::DENIED),
    ];
    // the right kind without the needed right (only where the text asks for WRITE; the read-only twin of each kind is in the world)
    if row.cap.contains("WRITE") {
        let ro = match (kind, sched) {
            (ObjKind::Endpoint, _) => Some(S_EP_BY_RO),
            (ObjKind::Memory, _) => Some(S_UT_RO),
            (ObjKind::Notification, _) => Some(S_NOTIF_RO),
            (ObjKind::Task, false) => Some(S_T_TARGET_RO),
            (ObjKind::Device, _) if row.selector == 150 => Some(S_DEV_RO), // F28a U5: the read-only twin of the Device capability, for the driver report row only
            _ => None,
        };
        if let Some(ro) = ro {
            out.push(variant("the right kind without WRITE is DENIED", ro, last.depth, st::DENIED));
        }
    }
    // the right kind without SIGN: the read-only vault capability
    if row.cap.contains("SIGN") && kind == ObjKind::Vault {
        out.push(variant("the right kind without SIGN is DENIED", S_VAULT_RO, last.depth, st::DENIED));
    }
    if sched {
        out.push(variant("a Task capability that is not the schedule authority is DENIED", S_T_TARGET, last.depth, st::DENIED));
    }
    if row.cap.contains("OWN") && kind == ObjKind::Task {
        out.push(variant("another task's capability is no authority (DENIED)", S_T_BY, last.depth, st::DENIED));
    }
    Ok(out)
}

/// What happened to one row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Every script of the row answered as expected: (scripts, calls).
    Pass(usize, usize),
    /// The first call that did not answer as expected, with the script it was in.
    Fail(String),
    /// The row is Wired and has no success script.
    NoScript,
}

/// ABI-SUPERSEDE-1: the problems with the Superseded kernel rows of `rows` - a successor that is not a Wired kernel row, or a row whose text does not say it is superseded. Empty when all is well.
pub fn superseded_problems(rows: &[CallDef]) -> Vec<String> {
    let mut out = Vec::new();
    for row in rows.iter().filter(|c| c.gate == Gate::Kernel) {
        let Status::Superseded(by) = row.status else { continue };
        if !rows.iter().any(|s| s.gate == Gate::Kernel && s.selector == by && s.status == Status::Wired) {
            out.push(format!("row {} '{}' is superseded by {by}, which is not a Wired kernel row", row.selector, row.name));
        }
        if !row.ret.contains("SUPERSEDED") {
            out.push(format!("row {} '{}': its text must say it is superseded", row.selector, row.name));
        }
    }
    out
}

/// The kernel-gate rows the table marks Wired, in table order.
pub fn wired_rows() -> Vec<&'static CallDef> {
    CALLS.iter().filter(|c| c.gate == Gate::Kernel && c.status == Status::Wired).collect()
}

/// Every script of a row, each labelled: the success script first, then the refusals.
pub fn scripts_of(row: &CallDef) -> Result<Vec<(String, Vec<Step>)>, Outcome> {
    let Some(ok) = success_script(row.selector) else { return Err(Outcome::NoScript) };
    let refs = match refusals(row, &ok) {
        Ok(r) => r,
        Err(e) => return Err(Outcome::Fail(e)),
    };
    let mut v = vec![(format!("row {} '{}': success", row.selector, row.name), ok)];
    for (n, r) in extra_refusals(row.selector).into_iter().enumerate() {
        let label = r.last().map(|s| s.name.clone()).unwrap_or_default();
        v.push((format!("row {} '{}': scripted refusal {} ({})", row.selector, row.name, n + 1, label), r));
    }
    for (n, r) in refs.into_iter().enumerate() {
        let label = r.last().map(|s| s.name.clone()).unwrap_or_default();
        v.push((format!("row {} '{}': refusal {} ({})", row.selector, row.name, n + 1, label), r));
    }
    Ok(v)
}

/// Check one answer against one step. `Err` carries the full diagnostic, naming the row.
pub fn judge(row: &CallDef, label: &str, s: &Step, got: &GateReturn, mem: &dyn UserMem, buf: u64) -> Result<(), String> {
    let head = format!("row {} '{}' [{}] step '{}': selector {} cptr {} depth {}", row.selector, row.name, label, s.name, s.sel, s.cptr, s.depth);
    if got.status != s.status {
        return Err(format!("{head}: status {} expected {}{}", got.status, s.status, if got.status == st::NOT_WIRED { " (NOT_WIRED: the dispatcher does not serve this selector)" } else { "" }));
    }
    if let Some(v) = s.value {
        if got.value != v {
            return Err(format!("{head}: value {} expected {v}", got.value));
        }
    }
    if let Some(a) = s.after {
        if got.after != a {
            return Err(format!("{head}: after {:?} expected {:?}", got.after, a));
        }
    }
    if let Some((off, words)) = &s.words_out {
        let mut b = vec![0u8; words.len() * 8];
        if !mem.read(buf + off, &mut b) {
            return Err(format!("{head}: the expected output words cannot be read back"));
        }
        for (n, (c, want)) in b.chunks_exact(8).zip(words.iter()).enumerate() {
            let mut a = [0u8; 8];
            a.copy_from_slice(c);
            let g = u64::from_le_bytes(a);
            // a zero in a patched position (the root's own id) is not compared
            if *want != 0 && g != *want {
                return Err(format!("{head}: output word {n} is {g:#x} expected {want:#x}"));
            }
        }
    }
    Ok(())
}

/// Resolve an argument against the buffer base and the world.
pub fn resolve(a: A, buf: u64, k: &Kernel, root: u64) -> u64 {
    match a {
        A::I(v) => v,
        A::B(off) => buf + off,
        A::Obj(slot) => match k.cs_lookup(root, slot, DEPTH as u8) {
            Ok(Some(v)) => v.object,
            _ => 0,
        },
    }
}

/// The register image of a step against the buffer base and the world.
pub fn request(s: &Step, buf: u64, k: &Kernel, root: u64) -> GateCall {
    GateCall { selector: s.sel, cptr: s.cptr, depth: s.depth, args: [resolve(s.args[0], buf, k, root), resolve(s.args[1], buf, k, root), resolve(s.args[2], buf, k, root), resolve(s.args[3], buf, k, root)] }
}

/// Do a step's kernel-side parts: write its input words into the buffer.
pub fn prepare(s: &Step, mem: &mut dyn UserMem, buf: u64) -> bool {
    for (off, words) in &s.mem_in {
        let mut b = Vec::with_capacity(words.len() * 8);
        for w in words {
            b.extend_from_slice(&w.to_le_bytes());
        }
        if !mem.write(buf + off, &b) {
            return false;
        }
    }
    true
}

/// Do a step's kernel-side action.
pub fn act(s: &Step, k: &mut Kernel, f: &Facts) {
    match s.act {
        Some(Act::RaiseFaultOfTarget) => {
            let fault = microkernel::Fault { kind: microkernel::FaultKind::PageWrite, addr: 0xdead_0000, ip: 0x40_0000 };
            let _ = k.raise_fault(f.target, fault);
        }
        Some(Act::VcpuExit) => {
            if let Ok(Some(v)) = k.cs_lookup(f.root, S_VCPU, DEPTH as u8) {
                if let Some(entry) = k.vcpu_enter(v.object) {
                    let exit = microkernel::ExitInfo { reason: 12, qualification: 0x5, gpa: 0, rip: 0x1000, instr_len: 1 };
                    let _ = k.vcpu_exited(v.object, exit, entry.regs);
                }
            }
        }
        Some(Act::RvVcpuExit) => {
            if let Ok(Some(v)) = k.cs_lookup(f.root, S_RVCPU, DEPTH as u8) {
                if let Some(entry) = k.rvcpu_enter(v.object) {
                    let exit = microkernel::RvExit { scause: 10, stval: 0x77, htval: 0x88, htinst: 0x99 };
                    let _ = k.rvcpu_exited(v.object, exit, entry.regs);
                }
            }
        }
        None => {}
    }
}

/// Run one row straight into `Kernel::kernel_gate` (the host executor), in fresh worlds, with `drop_selector` optionally removed from the dispatcher (the mutation that proves the test notices). Returns the outcome.
#[cfg(feature = "host_world")]
pub fn run_row_host(row: &CallDef, drop_selector: Option<u32>, mem: &mut dyn UserMem, buf: u64, secret: &[u8; 64]) -> Outcome {
    let scripts = match scripts_of(row) {
        Ok(s) => s,
        Err(o) => return o,
    };
    let (mut n_scripts, mut n_calls) = (0, 0);
    for (label, steps) in scripts {
        let mut slot: Option<Kernel> = None;
        let (k, f) = match world_for(&mut slot, row.selector, secret) {
            Ok(w) => w,
            Err(e) => return Outcome::Fail(format!("row {} '{}' [{}]: {e}", row.selector, row.name, label)),
        };
        n_scripts += 1;
        for s in &steps {
            if !prepare(s, mem, buf) {
                return Outcome::Fail(format!("row {} '{}' [{}] step '{}': the buffer cannot be written", row.selector, row.name, label, s.name));
            }
            act(s, k, &f);
            let who = if s.who == Who::Root { f.root } else { f.bystander };
            let call = request(s, buf, k, f.root);
            let got = if drop_selector.is_some_and(|d| u64::from(d) == s.sel) {
                GateReturn { status: st::NOT_WIRED, value: 0, after: After::Return }
            } else {
                k.kernel_gate(who, call, mem)
            };
            n_calls += 1;
            if let Err(e) = judge(row, &label, s, &got, mem, buf) {
                return Outcome::Fail(e);
            }
        }
    }
    Outcome::Pass(n_scripts, n_calls)
}

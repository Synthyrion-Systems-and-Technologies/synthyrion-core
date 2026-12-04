// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B16 -- the seL4-style boot protocol** (lane X86-KERNEL, docs/kernel/SYNTHYRION_SEL4_EQUIVALENCE_2026-10-19.md F24): a boot-information structure and a ROOT TASK that
//! holds every initial capability. After [`Kernel::boot_root_task`] the kernel has admitted exactly one task; everything else in the system is made by the
//! root task out of the untyped memory it was given (B1), and every authority any later task has descends from a capability in the root task's CNode.
//! This root task is the anchor of the L1 platform layer (OS-LAYERS-3).
//!
//! WHAT THE ROOT TASK STARTS WITH, stated exactly (the root CNode, `1 << cnode_bits` slots):
//! ```text
//!   slot 0  null (never filled: an empty capability reference is the zero slot)
//!   slot 1  its own Task capability                         (READ | WRITE | GRANT)
//!   slot 2  the root CNode capability                       (READ | WRITE | GRANT | MAP)
//!   slot 3  the schedule authority                          (READ | WRITE)
//!   4       the spawn authority                             (WRITE): the only way to put a task on the run queue once the root task exists
//!   5 ..    one Untyped capability per boot region          (READ | WRITE | MAP | GRANT), in ascending physical order
//!   ..      one Device capability per boot device or IRQ    (the rights the boot description names)
//!   rest    empty (`first_free` is the first empty slot)
//! ```
//! Nothing else exists: no region of physical memory the kernel carved at boot stays with the kernel (the one frame the root CNode itself occupies is carved
//! from a private one-frame untyped that the retype consumes entirely), and no capability is installed that the boot information does not name.
//!
//! The [`BootInfo`] is what the root task is told at its entry (the bootinfo page): it encodes to a fixed little-endian word layout ([`BootInfo::encode`]) and is
//! decoded and VALIDATED on the other side ([`BootInfo::decode`]), because a root task must not trust a structure it received as bytes.
use crate::*;
use alloc::vec::Vec;
use synthyrion_capauth::SealedCap;

/// Layout version of the boot information.
///
/// **Version 2 (F24, lane f24_bootinfo_image, 2026-11-04):** the encoding gains a fixed 10-word TRAILER, the IMAGE DESCRIPTOR of the root task's child image: its address, its length and the SHA-512 of its bytes.
/// An all-zero descriptor says "this boot names no image" (the root refuses to build a child from nothing, by name). Version 1 is no longer spoken.
pub const BOOTINFO_VERSION: u32 = 2;
/// The longest image a boot may name (1 MiB): a bound on what the root is asked to hash and copy.
pub const MAX_BOOT_IMAGE: u64 = 1 << 20;
/// Words in the encoded image descriptor: address, length, then the 64-byte SHA-512 as 8 little-endian words.
pub const IMAGE_DESC_WORDS: usize = 10;
/// Words before the first untyped descriptor in the encoding (magic, version, root task, cnode bits, first free, untyped count, device count).
pub const BOOTINFO_HEADER_WORDS: usize = 7;
/// First word of an encoded boot information (`"SYNTHYRIONBI01"`).
pub const BOOTINFO_MAGIC: u64 = 0x5359_4E54_4249_3031;
/// Most boot regions (untyped capabilities) one boot may hand over.
pub const MAX_BOOT_UNTYPED: usize = 64;
/// Most boot devices (device and IRQ capabilities).
pub const MAX_BOOT_DEVICES: usize = 64;
/// The never-filled slot.
pub const SLOT_NULL: usize = 0;
/// The root task's own Task capability.
pub const SLOT_ROOT_TASK: usize = 1;
/// The root CNode's own capability.
pub const SLOT_ROOT_CNODE: usize = 2;
/// The schedule authority.
pub const SLOT_SCHEDULE: usize = 3;
/// The spawn authority (`Kernel::spawn_authorized`): after the boot, the ungated spawns are refused.
pub const SLOT_SPAWN: usize = 4;
/// The first slot of the untyped capabilities.
pub const SLOT_FIRST_UNTYPED: usize = 5;
const FRAME_BYTES: u64 = 4096;

/// Why a boot or a boot-information decode was refused. A refused boot changes nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BootError {
    /// The kernel already has its root task.
    AlreadyBooted,
    /// No regions, a zero-sized region, or more regions / devices than the limits.
    BadRegions,
    /// `cnode_bits` outside `1..=CNODE_MAX_BITS`, or the CNode has too few slots for what must be installed.
    BadCnode,
    /// The same device object named twice.
    DuplicateDevice,
    /// The kernel was built over REAL memory and no object-memory window is attached (`attach_object_memory`): the capability records and the root CNode's header and slots could not be kept in the
    /// frames (every write is refused), so the boot would hand the root task an EMPTY CNode. Refused, nothing created: the arch layer attaches its window first.
    NoObjectMemory,
    /// The physical frame allocator could not provide the regions.
    Exhausted,
    /// The image descriptor is neither wholly absent nor a bounded, non-wrapping range, or the image was already named.
    BadImage,
    /// `set_boot_image` before the root task was booted.
    NotBooted,
    /// `set_boot_image` without the schedule authority.
    NoAuthority,
    /// SCHED-DOMAIN-1: the kernel already holds tasks of two partitions (or the root task would make it so) and has no partition schedule, so the scheduling-isolation
    /// state would be `Unprotected` from the first instruction. Arming cannot repair that; the boot is refused rather than started unprotected.
    Unprotected,
}

/// Why a [`BootInfo`] is malformed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BootInfoError {
    /// Wrong magic.
    Magic,
    /// A version this kernel does not speak.
    Version,
    /// Truncated, or longer than its own counts say.
    Length,
    /// A count above the limit, or a CNode size outside the allowed range.
    Count,
    /// A slot out of range, in the fixed prefix, repeated, or not contiguous.
    Slot,
    /// A zero-sized region, or two regions that overlap, or regions out of ascending order.
    Region,
    /// The image descriptor is neither wholly absent nor a bounded, non-wrapping range.
    Image,
}

/// **The child image the boot names for the root task** (F24, version 2): where it is, how long, and the SHA-512 of its bytes. The root READS this from the boot information, HASHES the bytes at
/// `addr..addr+len` and copies them only if the digest equals `sha512`. All-zero (`ImageDesc::NONE`) = no image named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ImageDesc {
    /// Address of the image bytes as the root task sees them.
    pub addr: u64,
    /// Length in bytes (`0` = no image).
    pub len: u64,
    /// SHA-512 of the `len` bytes at `addr`, as eight little-endian 64-bit words (the digest bytes `8i..8i+8` are word `i`): the encoding carries them unchanged, so encode and decode index no bytes.
    pub sha512: [u64; 8],
}

impl ImageDesc {
    /// No image named.
    pub const NONE: ImageDesc = ImageDesc { addr: 0, len: 0, sha512: [0; 8] };

    /// Whether an image is named.
    pub const fn is_named(&self) -> bool {
        self.len != 0
    }
}

/// BOUND (why wrapping arithmetic is sound here): `decode` calls this only after `nu <= MAX_BOOT_UNTYPED` and `nd <= MAX_BOOT_DEVICES` (both 64) were checked, so the result is at most 7 + 3*128 = 391; the other callers pass `Vec` lengths already bounded by `validate`. A count that is not so bounded is refused as `Count` BEFORE any index is formed (test `image_index_is_bounded_and_oversized_counts_are_refused_before_any_index`).
/// The word index of the image descriptor inside an encoded boot information with `untyped` regions and `devices` devices (a root task reads it straight out of the page without decoding).
pub const fn image_word_index(untyped: usize, devices: usize) -> usize {
    BOOTINFO_HEADER_WORDS.wrapping_add(3usize.wrapping_mul(untyped.wrapping_add(devices))) // wrapping: no overflow assert; the caller bounds the counts
}

/// One untyped capability the root task starts with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UntypedDesc {
    /// Its slot in the root CNode.
    pub slot: usize,
    /// Size in frames.
    pub frames: usize,
    /// Physical address of its first frame.
    pub phys: u64,
}

/// One device or IRQ capability the root task starts with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DeviceDesc {
    /// Its slot in the root CNode.
    pub slot: usize,
    /// The device object (a device id or an IRQ line).
    pub object: u64,
    /// The rights it carries.
    pub rights: u32,
}

/// A device or IRQ line the boot hands to the root task.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BootDevice {
    /// The device object: a plain device id (below `DEVICE_ID_LIMIT`; the root task gets a `Device` capability in the plain-device id range, which carries NO interrupt-line authority), an
    /// interrupt-line OBJECT id (`irq_line_object(n)`: the root task is given the IRQHandler of line n, issued by the boot, F18) or one of the authority objects (IOMMU, I/O-port control, IRQControl).
    pub object: u64,
    /// The rights conferred.
    pub rights: Rights,
}

/// **The boot information**: what the root task is told about the system it was started in.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BootInfo {
    /// Layout version ([`BOOTINFO_VERSION`]).
    pub version: u32,
    /// The root task's id.
    pub root_task: u64,
    /// The root CNode has `1 << cnode_bits` slots.
    pub cnode_bits: u8,
    /// The untyped capabilities, ascending by physical address, contiguous in slots from [`SLOT_FIRST_UNTYPED`].
    pub untyped: Vec<UntypedDesc>,
    /// The device capabilities, contiguous in slots after the untypeds.
    pub devices: Vec<DeviceDesc>,
    /// The first empty slot.
    pub first_free: usize,
    /// The child image the boot names for the root task ([`ImageDesc::NONE`] when it names none).
    pub image: ImageDesc,
}

impl BootInfo {
    /// Check the structure: counts within limits, the fixed slots untouched, slots contiguous and unique, regions non-empty, ascending and disjoint, and
    /// `first_free` exactly past the last filled slot. The ONE validity predicate: the kernel checks what it built with it, the root task what it received.
    pub fn validate(&self) -> Result<(), BootInfoError> {
        if self.version != BOOTINFO_VERSION {
            return Err(BootInfoError::Version);
        }
        if self.cnode_bits == 0 || self.cnode_bits > CNODE_MAX_BITS || self.untyped.len() > MAX_BOOT_UNTYPED || self.devices.len() > MAX_BOOT_DEVICES {
            return Err(BootInfoError::Count);
        }
        let slots = 1usize << self.cnode_bits;
        let mut next = SLOT_FIRST_UNTYPED;
        for u in &self.untyped {
            if u.slot != next || u.slot >= slots {
                return Err(BootInfoError::Slot);
            }
            next += 1;
        }
        for d in &self.devices {
            if d.slot != next || d.slot >= slots {
                return Err(BootInfoError::Slot);
            }
            next += 1;
        }
        if self.first_free != next || self.first_free > slots {
            return Err(BootInfoError::Slot);
        }
        // the image descriptor: either wholly absent (all zero) or a bounded range with no wrap-around
        #[cfg(not(feature = "plant_boot_image_unvalidated"))]
        {
            let absent = self.image.len == 0 && self.image.addr == 0 && self.image.sha512 == [0u64; 8];
            if !absent && (self.image.len == 0 || self.image.len > MAX_BOOT_IMAGE || self.image.addr.checked_add(self.image.len).is_none()) {
                return Err(BootInfoError::Image);
            }
        }
        let mut end = 0u64;
        for (i, u) in self.untyped.iter().enumerate() {
            let len = (u.frames as u64).checked_mul(FRAME_BYTES).ok_or(BootInfoError::Region)?;
            #[cfg(feature = "plant_boot_overlap")]
            let overlaps = false;
            #[cfg(not(feature = "plant_boot_overlap"))]
            let overlaps = i > 0 && u.phys < end;
            if u.frames == 0 || overlaps || u.phys.checked_add(len).is_none() {
                return Err(BootInfoError::Region);
            }
            end = u.phys + len;
        }
        Ok(())
    }

    /// The fixed little-endian word layout: magic, version, root task, cnode bits, first free, untyped count, device count, then `(slot, frames, phys)` per
    /// untyped and `(slot, object, rights)` per device, then the 10-word image descriptor (address, length, SHA-512).
    pub fn encode(&self) -> Vec<u8> {
        let mut w: Vec<u64> = Vec::with_capacity(BOOTINFO_HEADER_WORDS + 3 * (self.untyped.len() + self.devices.len()) + IMAGE_DESC_WORDS);
        w.extend_from_slice(&[
            BOOTINFO_MAGIC,
            u64::from(self.version),
            self.root_task,
            u64::from(self.cnode_bits),
            self.first_free as u64,
            self.untyped.len() as u64,
            self.devices.len() as u64,
        ]);
        for u in &self.untyped {
            w.extend_from_slice(&[u.slot as u64, u.frames as u64, u.phys]);
        }
        for d in &self.devices {
            w.extend_from_slice(&[d.slot as u64, d.object, u64::from(d.rights)]);
        }
        w.extend_from_slice(&[self.image.addr, self.image.len]);
        w.extend_from_slice(&self.image.sha512);
        w.iter().flat_map(|x| x.to_le_bytes()).collect()
    }

    /// Decode and VALIDATE a received boot information. Nothing is allocated from an unchecked count: the counts are bounded first, and the byte length must
    /// be exactly what the counts say.
    pub fn decode(bytes: &[u8]) -> Result<BootInfo, BootInfoError> {
        if !bytes.len().is_multiple_of(8) || bytes.len() < 7 * 8 {
            return Err(BootInfoError::Length);
        }
        let word = |i: usize| u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap_or([0; 8]));
        if word(0) != BOOTINFO_MAGIC {
            return Err(BootInfoError::Magic);
        }
        if word(1) != u64::from(BOOTINFO_VERSION) {
            return Err(BootInfoError::Version);
        }
        let (nu, nd) = (word(5), word(6));
        if nu > MAX_BOOT_UNTYPED as u64 || nd > MAX_BOOT_DEVICES as u64 {
            return Err(BootInfoError::Count);
        }
        let (nu, nd) = (nu as usize, nd as usize);
        if bytes.len() != (image_word_index(nu, nd) + IMAGE_DESC_WORDS) * 8 {
            return Err(BootInfoError::Length);
        }
        let to_u32 = |x: u64| u32::try_from(x).map_err(|_| BootInfoError::Count);
        let to_u8 = |x: u64| u8::try_from(x).map_err(|_| BootInfoError::Count);
        let to_us = |x: u64| usize::try_from(x).map_err(|_| BootInfoError::Slot);
        let at = image_word_index(nu, nd);
        let info = BootInfo {
            version: to_u32(word(1))?,
            root_task: word(2),
            cnode_bits: to_u8(word(3))?,
            first_free: to_us(word(4))?,
            untyped: (0..nu)
                .map(|i| Ok(UntypedDesc { slot: to_us(word(7 + 3 * i))?, frames: to_us(word(8 + 3 * i))?, phys: word(9 + 3 * i) }))
                .collect::<Result<_, BootInfoError>>()?,
            devices: (0..nd)
                .map(|i| {
                    let b = 7 + 3 * (nu + i);
                    Ok(DeviceDesc { slot: to_us(word(b))?, object: word(b + 1), rights: to_u32(word(b + 2))? })
                })
                .collect::<Result<_, BootInfoError>>()?,
            // the image descriptor, read where every other word is read (inside the struct literal's closures, so `decode` itself calls nothing that can panic); LAST, so no earlier closure is renumbered
            image: (0..1usize)
                .map(|_| ImageDesc { addr: word(at), len: word(at.wrapping_add(1)) /* at <= 391, +9 cannot wrap */, sha512: [word(at.wrapping_add(2)), word(at.wrapping_add(3)), word(at.wrapping_add(4)), word(at.wrapping_add(5)), word(at.wrapping_add(6)), word(at.wrapping_add(7)), word(at.wrapping_add(8)), word(at.wrapping_add(9))] })
                .next()
                .unwrap_or(ImageDesc::NONE),
        };
        #[cfg(feature = "plant_boot_image_dropped")]
        let info = BootInfo { image: ImageDesc::NONE, ..info }; // the plant: the descriptor is read and thrown away
        #[cfg(not(feature = "plant_boot_decode_trust"))]
        info.validate()?;
        Ok(info)
    }
}

/// What the boot hands the arch layer to start the root task with: the boot information and the sealed capabilities that sit in the root CNode.
#[derive(Clone, Debug)]
pub struct RootTask {
    /// What the root task is told.
    pub info: BootInfo,
    /// Its own Task capability (slot 1).
    pub task: SealedCap,
    /// The root CNode (slot 2).
    pub cnode: SealedCap,
    /// The schedule authority (slot 3).
    pub schedule: SealedCap,
    /// The spawn authority (slot 4).
    pub spawn: SealedCap,
    /// The untyped capabilities (slots from 4), in `info.untyped` order.
    pub untyped: Vec<SealedCap>,
    /// The device capabilities, in `info.devices` order.
    pub devices: Vec<SealedCap>,
}

/// Boot state of a kernel.
#[derive(Default)]
pub(crate) struct KernelB {
    /// Boxed: a by-value `Option<BootInfo>` sits in `Kernel::build`'s frame (STACK-BUILD-IN-PLACE ratchet), and the driver report latch below must not make that frame grow.
    info: Option<alloc::boxed::Box<BootInfo>>,
    /// F28a U5: the driver report latch (`gate_driver.rs`), allocated on the first report.
    pub(crate) reports: Option<alloc::boxed::Box<crate::gate_driver::DriverReports>>,
    /// TASK-HEAP-ROW-BOUND-1: how many task rows were made by the ungated / authorised spawn paths (heap rows), counted for the life of the kernel. Retyped tasks are not counted.
    pub(crate) heap_rows: u32,
}

impl KernelB {
    /// The boot state with the driver report latch ALLOCATED (F29 R15: the gate row `driver_report` 150 must not allocate; the latch is made here, once, out of line so the build frame does not grow).
    #[inline(never)]
    pub(crate) fn with_reports() -> Self {
        let mut b = KernelB::default();
        // the default latch is None (no allocation behind it), moved out and forgotten: an assignment would run its destructor, a census BLOCKED row (R1), as in `KernelO::sized`
        core::mem::forget(core::mem::replace(&mut b.reports, Some(alloc::boxed::Box::default())));
        b
    }
}

impl Kernel {
    /// **Boot the root task.** `regions` are the sizes, in frames, of the physical regions to hand over as untyped memory; `devices` the device and IRQ
    /// capabilities; the root CNode has `1 << cnode_bits` slots. Admits exactly one task, mints and installs every initial capability, and returns what the
    /// arch layer starts the task with. ONCE per kernel; a refused boot changes nothing (every region already carved is given back).
    pub fn boot_root_task(&mut self, regions: &[usize], devices: &[BootDevice], cnode_bits: u8) -> Result<RootTask, BootError> {
        #[cfg(not(feature = "plant_boot_twice"))]
        if self.b.info.is_some() {
            return Err(BootError::AlreadyBooted);
        }
        if regions.is_empty() || regions.len() > MAX_BOOT_UNTYPED || devices.len() > MAX_BOOT_DEVICES || regions.contains(&0) {
            return Err(BootError::BadRegions);
        }
        // PLANT (feature `plant_boot_no_window_check`): the boot goes ahead without object memory and hands the root task an empty CNode
        #[cfg(not(feature = "plant_boot_no_window_check"))]
        if !self.spaces.obj_ram.usable() {
            return Err(BootError::NoObjectMemory);
        }
        if cnode_bits == 0 || cnode_bits > CNODE_MAX_BITS || SLOT_FIRST_UNTYPED + regions.len() + devices.len() > 1usize << cnode_bits {
            return Err(BootError::BadCnode);
        }
        // F18: a device named by its interrupt-line OBJECT id must name a line the IRQControl can issue (below `MAX_IRQ_LINES`); a plain device id must fit the plain-device id range
        // (`DEVICE_ID_LIMIT`); both are checked before anything is carved
        for d in devices {
            let authority = d.object == IOMMU_OBJECT || d.object == crate::IOPORT_CONTROL_OBJECT || d.object == crate::IRQ_CONTROL_OBJECT;
            match crate::irq_object_line(d.object) {
                Some(line) if line >= crate::MAX_IRQ_LINES => return Err(BootError::BadRegions),
                Some(_) => {}
                None if !authority && crate::device_object(d.object).is_none() => return Err(BootError::BadRegions),
                None => {}
            }
        }
        #[cfg(not(feature = "plant_boot_dupdevice"))]
        for (i, d) in devices.iter().enumerate() {
            if devices[..i].iter().any(|e| e.object == d.object) {
                return Err(BootError::DuplicateDevice);
            }
        }
        // SCHED-DOMAIN-1: a root task that would be the second partition of an unscheduled kernel starts the system `Unprotected`; refuse before anything is carved.
        #[cfg(not(feature = "plant_boot_unprotected_ok"))]
        if self.partition_schedule.is_empty() {
            if self.live_partitions_differ(Some(KERNEL_ASPACE_ROOT)) {
                return Err(BootError::Unprotected);
            }
        }
        // carve everything first, undoing it on a refusal
        let mut carved: Vec<SealedCap> = Vec::new();
        let mut ok = true;
        for &f in regions {
            match self.create_root_untyped(f) {
                Some(c) => carved.push(c),
                None => {
                    ok = false;
                    break;
                }
            }
        }
        // a match, not a closure: a new closure would renumber this function's closures and move their census premise notes
        let boot_ut = match (ok, crate::cspace::cnode_frames(cnode_bits)) {
            (true, Some(f)) => self.create_root_untyped(crate::objects::region_frames_for(f, 1)), // the boot CNode region also holds its own header frame (cost function)
            _ => None,
        };
        let cnode = boot_ut.as_ref().and_then(|u| self.retype(u, RetypeKind::CNode { bits: cnode_bits }, 1).ok()).and_then(|mut v| v.pop());
        let Some(cnode) = cnode else {
            for c in carved.iter().chain(boot_ut.iter()) {
                let _ = self.destroy_root_untyped(c);
            }
            return Err(BootError::Exhausted);
        };
        // SCHED-DOMAIN-1: the last step that can fail. Arm domain isolation with the schedule authority this boot is about to hand over: from here on the kernel
        // cannot hold tasks of two partitions without a partition schedule, so "non-interference" does not rest on the root task remembering to arm it. The
        // pre-check above makes a refusal here unreachable; if it happens anyway the regions are given back and the boot is refused (the cnode frame stays
        // charged to its private one-frame untyped, which this refusal path cannot reach, and which holds no capability).
        #[cfg(not(feature = "plant_boot_unarmed"))]
        if self.arm_domain_isolation(&self.sealed_schedule_cap(Rights::READ.union(Rights::WRITE))).is_err() {
            for c in &carved {
                let _ = self.destroy_root_untyped(c);
            }
            return Err(BootError::Unprotected);
        }
        // the regions in ascending physical order: that is the order of the slots
        carved.sort_by_key(|c| self.untyped_phys(c).unwrap_or(0));
        #[allow(deprecated)] // the kernel's own boot spawn: the root task has no artifact to admit (as the idle and per-CPU tasks)
        let root = self.spawn();
        let sched = self.sealed_schedule_cap(Rights::READ.union(Rights::WRITE));
        let _ = self.set_task_mcp_sealed(&self.sealed_schedule_cap(Rights::WRITE), root, 255);
        let task = self.sealed_task_cap(root, Rights::READ.union(Rights::WRITE).union(Rights::GRANT));
        // every install is CHECKED: a record the object memory refuses fails the boot (review of sched_2b2d, finding 2a), never a root CNode that lacks a capability the boot information declares
        let mut all_installed = true;
        let install = |k: &mut Kernel, idx: usize, kind: ObjKind, object: u64, rights: Rights| -> bool {
            k.cnode_install_initial(&k.sealed_schedule_cap(Rights::WRITE), &cnode, idx, kind, object, rights, 0).is_ok()
        };
        all_installed &= install(self, SLOT_ROOT_TASK, ObjKind::Task, root, task.rights());
        all_installed &= install(self, SLOT_ROOT_CNODE, ObjKind::Memory, cnode.object(), cnode.rights());
        all_installed &= install(self, SLOT_SCHEDULE, ObjKind::Task, SCHEDULE_OBJECT, sched.rights());
        let spawn_cap = self.sealed_spawn_cap(Rights::WRITE);
        all_installed &= install(self, SLOT_SPAWN, ObjKind::Task, Kernel::SPAWN_OBJECT, spawn_cap.rights());
        let mut untyped = Vec::new();
        let mut descs = Vec::new();
        let n_install = if cfg!(feature = "plant_boot_holdback") { carved.len().saturating_sub(1) } else { carved.len() };
        for (i, c) in carved.iter().enumerate() {
            let slot = SLOT_FIRST_UNTYPED + i;
            if i < n_install {
                all_installed &= install(self, slot, ObjKind::Memory, c.object(), c.rights());
            }
            descs.push(UntypedDesc { slot, frames: self.untyped_frames_total(c), phys: self.untyped_phys(c).unwrap_or(0) });
            untyped.push(*c);
        }
        let mut dev_caps = Vec::new();
        let mut ddescs = Vec::new();
        for (i, d) in devices.iter().enumerate() {
            let slot = SLOT_FIRST_UNTYPED + carved.len() + i;
            // F18: a device named by its interrupt-LINE OBJECT id (`irq_line_object`) is given to the root task as the IRQHandler of that line, issued here through the IRQControl the
            // boot mints, NOT as a generic line capability (which would predate, and escape, the seal of the generic mint). The pre-check above guarantees the line is in range and
            // named once, so the issue cannot fail.
            let handler = match crate::irq_object_line(d.object) {
                Some(line) => {
                    let control = self.sealed_irq_control_cap(Rights::WRITE);
                    self.irq_handler_get(&control, line).ok()
                }
                None => None,
            };
            if let Some(h) = handler {
                all_installed &= install(self, slot, ObjKind::Device, h.object(), h.rights());
                ddescs.push(DeviceDesc { slot, object: d.object, rights: h.rights().bits() });
                dev_caps.push(h);
                continue;
            }
            // the slot names the same object the minted capability does: a plain device in its OWN id range (`device_object`: never a line, so a device capability carries no interrupt-line
            // authority), the authority objects as themselves (`DeviceDesc::object` stays the number the boot description named)
            let is_authority = d.object == IOMMU_OBJECT || d.object == crate::IOPORT_CONTROL_OBJECT || d.object == crate::IRQ_CONTROL_OBJECT;
            all_installed &= install(self, slot, ObjKind::Device, if is_authority { d.object } else { crate::device_object(d.object).unwrap_or(d.object) }, d.rights);
            ddescs.push(DeviceDesc { slot, object: d.object, rights: d.rights.bits() });
            // the boot is the one place the IOMMU authority is minted (IOMMU-TITAN-1); every other boot device is a device id
            dev_caps.push(if d.object == IOMMU_OBJECT {
                self.sealed_iommu_cap(d.rights)
            } else if d.object == crate::IOPORT_CONTROL_OBJECT {
                self.sealed_ioport_control_cap(d.rights)
            } else if d.object == crate::IRQ_CONTROL_OBJECT {
                self.x.irqctl.note_control_given();
                self.sealed_irq_control_cap(d.rights) // F18: the boot is the one place the IRQControl authority is minted
            } else {
                self.sealed_device_cap(d.object, d.rights)
            });
        }
        #[cfg(feature = "plant_boot_extracap")]
        install(self, SLOT_FIRST_UNTYPED + carved.len() + devices.len(), ObjKind::Task, root, Rights::READ.union(Rights::WRITE));
        // PLANT (feature `plant_boot_install_unchecked`): a refused install is ignored, as before the review
        if !all_installed && !cfg!(feature = "plant_boot_install_unchecked") {
            for c in &carved {
                let _ = self.destroy_root_untyped(c);
            }
            return Err(BootError::NoObjectMemory);
        }
        let info = BootInfo {
            version: BOOTINFO_VERSION,
            root_task: root,
            cnode_bits,
            untyped: descs,
            devices: ddescs,
            first_free: SLOT_FIRST_UNTYPED + carved.len() + devices.len(),
            image: ImageDesc::NONE,
        };
        self.b.info = Some(alloc::boxed::Box::new(info.clone()));
        Ok(RootTask { info, task, cnode, schedule: sched, spawn: spawn_cap, untyped, devices: dev_caps })
    }

    /// **Name the child image the root task is to build its child from** (F24 version 2), AFTER [`Kernel::boot_root_task`] and BEFORE the root runs: the descriptor goes into the kernel's boot
    /// information, which the loader encodes into the root's page (`boot_info().encode()`). The schedule authority (the boot's) is required; a descriptor that is not wholly absent and not a
    /// bounded, non-wrapping range is `BadImage`, and the image can be named ONCE (a second naming is `BadImage`: the root is told one thing). A refusal changes nothing.
    pub fn set_boot_image(&mut self, auth: &SealedCap, image: ImageDesc) -> Result<(), BootError> {
        if !self.schedule_authority(auth) {
            return Err(BootError::NoAuthority);
        }
        #[cfg(not(feature = "plant_boot_image_unvalidated"))]
        {
            let absent = image.len == 0 && image.addr == 0 && image.sha512 == [0u64; 8];
            if !absent && (image.len == 0 || image.len > MAX_BOOT_IMAGE || image.addr.checked_add(image.len).is_none()) {
                return Err(BootError::BadImage);
            }
        }
        match self.b.info.as_mut() {
            None => Err(BootError::NotBooted),
            Some(info) if info.image.is_named() => Err(BootError::BadImage),
            Some(info) => {
                info.image = image;
                Ok(())
            }
        }
    }

    /// **How many heap-row tasks this kernel has made** (the root task included): rows made by `spawn_weighted` / `spawn_authorized`, which are refused after the hand-off, so this
    /// never grows once the kernel is booted (TASK-HEAP-ROW-BOUND-1). The runtime high-water mark the bound `MAX_HEAP_ROW_TASKS` is measured from.
    pub fn heap_row_tasks(&self) -> u32 {
        self.b.heap_rows
    }

    /// How many task rows are heap rows and how many keep their core, scalar and call pieces in a frame (HEAP-1 unit 1b-2): `(heap, frame)`.
    pub fn task_rows_by_home(&self) -> (usize, usize) {
        self.tasks.homes()
    }

    /// The boot information of this kernel, once it has booted its root task.
    pub fn boot_info(&self) -> Option<&BootInfo> {
        self.b.info.as_deref()
    }
    /// **F28a U3: give the root task two capabilities on the endpoint of `target`**, the way the booted image's ring-3 demo needs them: a WRITE one at `write_slot` and a READ-only one at `read_slot`
    /// of the root CNode. Both slots must lie at or past `info.first_free` (never over a declared capability) and differ; either failing is `BadCnode`, as is an occupied or out-of-range slot. Binds the root
    /// task's CSpace to the root CNode (the gate resolves capability pointers there). Both capabilities are installed with the schedule authority the boot returned (the same one-time authority that fills
    /// the rest of the root CNode), so no second route to a capability exists. A gate `send` through the READ-only slot is `DENIED`, through the WRITE slot it is delivered. Planted fault
    /// `plant_boot_ep_readable_writes`: the "read-only" slot is installed with WRITE too.
    pub fn boot_endpoint_pair(&mut self, rt: &RootTask, target: u64, write_slot: usize, read_slot: usize) -> Result<(), BootError> {
        if write_slot < rt.info.first_free || read_slot < rt.info.first_free || write_slot == read_slot {
            return Err(BootError::BadCnode);
        }
        self.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).map_err(|_| BootError::BadCnode)?;
        self.cnode_install_initial(&rt.schedule, &rt.cnode, write_slot, ObjKind::Endpoint, target, Rights::WRITE, 0).map_err(|_| BootError::BadCnode)?;
        #[cfg(not(feature = "plant_boot_ep_readable_writes"))]
        let read_rights = Rights::READ;
        #[cfg(feature = "plant_boot_ep_readable_writes")]
        let read_rights = Rights::READ.union(Rights::WRITE);
        self.cnode_install_initial(&rt.schedule, &rt.cnode, read_slot, ObjKind::Endpoint, target, read_rights, 0).map_err(|_| BootError::BadCnode)?;
        Ok(())
    }

    fn untyped_frames_total(&self, c: &SealedCap) -> usize {
        // a freshly carved root untyped has all of its frames free
        self.untyped_free_frames(c).unwrap_or(0)
    }
}

/// What a boot is READ BACK to have done (F24): three facts read from the kernel after [`Kernel::boot_root_task`], so a boot root states a verdict about the kernel it got and not about the call it made.
/// The reads allocate nothing (no `Vec`, no destructor), so the function is one the kernel census can prove panic-free.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BootReadback {
    /// The kernel holds exactly ONE task (the root task): the boot admitted nothing else.
    pub only_task: bool,
    /// The boot information validates. (That it also survives encode then decode unchanged allocates a buffer, so the boot root checks that part itself: `BootInfo::decode(&info.encode()) == Ok(info)`.)
    pub info_valid: bool,
    /// The root CNode holds exactly what the information declares: every declared slot filled and nothing else, the Task capability in its fixed slot, one capability per untyped region and device.
    pub caps_ok: bool,
}

impl Kernel {
    /// **Read a boot back** (F24). Shared by every boot root (the x86 UEFI image and the AArch64 image) so the verdict is one function, not one copy per architecture. The root CNode is scanned slot by
    /// slot until the CNode ends (`cnode_lookup` answers a range error past its last slot); any other refusal, or an end before the declared slots, is `caps_ok == false`.
    pub fn boot_readback(&self, rt: &RootTask) -> BootReadback {
        let only_task = self.task_count() == 1;
        let info_valid = rt.info.validate().is_ok();
        let mut caps_ok = rt.info.untyped.len() == rt.untyped.len() && rt.info.devices.len() == rt.devices.len();
        let mut idx = 0usize;
        loop {
            match self.cnode_lookup(&rt.cnode, idx) {
                Ok(slot) => {
                    // slot 0 is the null slot and stays empty; the declared slots 1..first_free are filled; nothing else is
                    let want = idx >= 1 && idx < rt.info.first_free;
                    caps_ok &= slot.is_some() == want;
                    if idx == SLOT_ROOT_TASK {
                        caps_ok &= slot.is_some_and(|v| v.object == rt.info.root_task);
                    }
                }
                Err(_) => break,
            }
            let Some(next) = idx.checked_add(1) else { return BootReadback { only_task, info_valid, caps_ok: false } };
            idx = next;
        }
        // the scan must have reached at least the end of the declared slots (a CNode that refuses early is not a CNode that holds them)
        BootReadback { only_task, info_valid, caps_ok: caps_ok && idx >= rt.info.first_free }
    }
}

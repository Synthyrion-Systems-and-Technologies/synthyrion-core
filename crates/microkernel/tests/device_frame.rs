// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DEVICE-FRAME-1: a DEVICE untyped (seL4's model)** (F6/F7 HEAP-1 follow-up to E4b, lane F21, 2026-11-04). A device region is marked at boot with `Kernel::create_device_untyped`; a frame retyped from it
//! carries the Device attribute (stage-2 attribute index 0, EPT memory type UC, NPT PWT|PCD), is never executable, is never zeroed, never a table / CNode / kernel object and is never charged as RAM
//! (its model frames lie above the allocator's arena: a death frees and scrubs nothing).
//!
//! Strength: HOST-TESTED. Planted faults (`90_support/parity/sel4test/plants_device_frame.py`): a device frame mapped NORMAL (write-back) in the stage-2, EPT and NPT leaf; a device region that may be
//! retyped as a table; a device region that overlaps RAM accepted.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use hypervisor::Perms;
use microkernel::{Backend, DeviceRegionError as E, HvError, Kernel, PhysMem, RetypeKind, RevokeStep, FRAME_ARENA_BASE, MAX_DEVICE_REGIONS};
use std::cell::RefCell;
use std::rc::Rc;
#[path = "support/region_ram.rs"]
mod region_ram;

const ARENA_FRAMES: usize = 600 + microkernel::EPOCH_TABLE_FRAMES + microkernel::MODEL_BOOT_RESERVE_FRAMES; // EPOCHS-WIRE-1: the kernel reserves the epoch table's frames too; HEAPROW-INBOX unit 6: plus the 16-task boot reserve every plain constructor now carries
const FRAME: u64 = 4096;
const GICV: u64 = 0x0804_0000;

#[derive(Clone)]
struct Ram(Rc<RefCell<Vec<u64>>>);

impl Ram {
    fn index(pa: u64) -> Option<usize> {
        let off = pa.checked_sub(FRAME_ARENA_BASE)?;
        (off % 8 == 0 && off < ARENA_FRAMES as u64 * FRAME).then_some((off / 8) as usize)
    }
    fn word(&self, pa: u64) -> u64 {
        self.0.borrow()[Self::index(pa).expect("inside the arena")]
    }
}

impl PhysMem for Ram {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        Self::index(pa).map(|i| self.0.borrow()[i])
    }
    fn read(&self, _pa: u64, _out: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if data.len() == 8 && pa % 8 == 0 {
            let Some(i) = Self::index(pa) else { return false };
            self.0.borrow_mut()[i] = u64::from_le_bytes(data.try_into().unwrap_or([0; 8]));
            return true;
        }
        false
    }
}

struct W {
    k: Kernel,
    ram: Ram,
    ut: SealedCap,
    hv: SealedCap,
}

fn world() -> W {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.device.frame.01synt.microkernel.device.frame.01", ARENA_FRAMES);
    let ram = Ram(Rc::new(RefCell::new(vec![0u64; ARENA_FRAMES * (FRAME as usize / 8)])));
    assert!(k.attach_object_memory(Box::new(ram.clone())).is_ok());
    let ut = k.create_root_untyped(500).expect("a region");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    W { k, ram, ut, hv }
}

const GPA: u64 = 0x4000_1000;

/// The leaf word of `gpa` in space `e`, read in the RAM behind the kernel's back.
fn leaf(w: &W, e: &SealedCap, gpa: u64) -> u64 {
    let pa = w.k.ept_leaf_entry_phys(e.object(), gpa).expect("a leaf slot");
    w.ram.word(pa)
}

/// **A device frame maps UNCACHED in every format, a RAM frame maps write-back, and the device frame is never executable.** The leaf word is read in RAM: stage-2 attribute bits 5:2 are 0 for Device
/// and 0b1111 for Normal; the EPT memory type (bits 5:3) is 0 (UC) against 6 (WB); the NPT leaf carries PWT|PCD (bits 4:3) for the device frame and not for the RAM frame. The host address in the
/// leaf is the DEVICE's address.
/// Planted fault: a device frame mapped Normal -> RED.
#[test]
fn a_device_frame_maps_with_the_device_attribute_in_every_format() {
    for backend in [Backend::Arm, Backend::Vmx, Backend::Svm] {
        let mut w = world();
        let dev = w.k.create_device_untyped(GICV, 2).expect("a device region");
        let e = w.k.retype_ept_on(&w.ut, &w.hv, backend).expect("a retyped space");
        assert_eq!(w.k.ept_provision(&e, &w.ut, GPA, false), Ok(()));
        let df = w.k.retype(&dev, RetypeKind::Frame, 2).expect("device frames");
        let ram = w.k.retype(&w.ut, RetypeKind::Frame, 1).expect("a RAM frame").remove(0);
        assert!(w.k.frame_is_device(&df[0]) && w.k.frame_is_device(&df[1]) && !w.k.frame_is_device(&ram));
        assert_eq!(w.k.frame_real_phys(&df[0]), Some(GICV), "the real address of the first device frame is the device's");
        assert_eq!(w.k.frame_real_phys(&df[1]), Some(GICV + FRAME));
        assert_eq!(w.k.ept_map(&e, GPA, &df[0], Perms::rw()), Ok(()), "{backend:?}");
        assert_eq!(w.k.ept_map(&e, GPA + FRAME, &ram, Perms::rw()), Ok(()));
        let (d, r) = (leaf(&w, &e, GPA), leaf(&w, &e, GPA + FRAME));
        match backend {
            Backend::Arm => {
                assert_eq!((d >> 2) & 0xF, 0, "stage-2 attribute index 0 = Device-nGnRnE");
                assert_eq!((r >> 2) & 0xF, 0xF, "a RAM frame is Normal write-back");
            }
            Backend::Vmx => {
                assert_eq!((d >> 3) & 7, 0, "EPT memory type UC");
                assert_eq!((r >> 3) & 7, 6, "a RAM frame is write-back");
            }
            Backend::Svm => {
                assert_eq!(d & 0x18, 0x18, "NPT PWT|PCD");
                assert_eq!(r & 0x18, 0, "a RAM frame is cached");
            }
        }
        assert_eq!(d & 0x0000_FFFF_FFFF_F000 & !0xFFF, GICV & 0x0000_FFFF_FFFF_F000, "{backend:?}: the leaf holds the device's own address");
        // never executable, never a big page
        assert_eq!(w.k.ept_map(&e, GPA + 2 * FRAME, &df[1], Perms::rx()), Err(HvError::Invalid), "{backend:?}: a device frame is never executable");
        // a device frame reads back through the walker as the model frame it is (the readers map the real address home)
        assert_eq!(w.k.ept_mapped_pages(&e), Some(2));
        let leaf = w.k.ept_leaf_from(e.object(), GPA).expect("the first leaf");
        assert_eq!((leaf.0, leaf.1), (GPA, w.k.frame_base(&df[0]).expect("a model base")), "{backend:?}: the leaf reads back as the device frame's model address");
    }
}

/// **A device region yields plain frames and nothing else.** A table, a CNode, a task, a notification, a VCPU, a sub-region and a large frame are all refused and charge nothing.
/// Planted fault: a device region retyped as a table -> RED.
#[test]
fn a_device_region_is_never_retyped_into_a_table_or_a_kernel_object() {
    let mut w = world();
    let dev = w.k.create_device_untyped(GICV, 4).expect("a device region");
    let free = w.k.untyped_free_frames(&dev);
    for kind in [
        RetypeKind::EptTable,
        RetypeKind::CNode { bits: 3 },
        RetypeKind::Task,
        RetypeKind::Notification,
        RetypeKind::Vcpu { backend: Backend::Vmx },
        RetypeKind::Untyped { frames: 2 },
        RetypeKind::Frame2M,
    ] {
        assert!(w.k.retype(&dev, kind, 1).is_err(), "{kind:?} out of a device region must be refused");
        assert_eq!(w.k.untyped_free_frames(&dev), free, "{kind:?}: nothing was charged");
    }
    assert!(w.k.retype(&dev, RetypeKind::Frame, 4).is_ok(), "plain frames are the product");
    assert_eq!(w.k.untyped_free_frames(&dev), Some(0));
}

/// **A device frame is never charged as RAM, and its death frees nothing and scrubs nothing.** The allocator's use count is the same before the region exists, with its frames retyped and after it
/// is revoked; a region over RAM, over another device region, unaligned, empty, or marked after object creation is sealed is refused.
/// Planted fault: a device region that overlaps RAM accepted -> RED.
#[test]
fn a_device_region_is_not_ram_and_its_death_touches_no_allocator_frame() {
    let mut w = world();
    let used = w.k.frames_in_use();
    let dev = w.k.create_device_untyped(GICV, 2).expect("a device region");
    assert_eq!(w.k.frames_in_use(), used, "marking a device region charges the allocator nothing");
    let f = w.k.retype(&dev, RetypeKind::Frame, 2).expect("frames");
    assert_eq!(w.k.frames_in_use(), used, "its frames are not RAM");
    // a device window bigger than the whole RAM arena: were its frames counted as roots the books could not balance
    let _big = w.k.create_device_untyped(0x0B00_0000, 4000).expect("a large device window");
    assert_eq!(w.k.untyped_invariants(), Ok(()), "the allocator's books count the RAM roots only");
    drop(f);
    loop {
        match w.k.revoke_untyped_step(&dev, 8).expect("revoke") {
            RevokeStep::Done { .. } => break,
            RevokeStep::More { .. } => {}
        }
    }
    assert_eq!(w.k.frames_in_use(), used, "a device frame's death frees nothing from the allocator");
    // refusals
    assert_eq!(w.k.create_device_untyped(GICV, 0).err(), Some(E::Size), "empty");
    assert_eq!(w.k.create_device_untyped(GICV, microkernel::MAX_DEVICE_FRAMES + 1).err(), Some(E::Size), "oversized");
    assert_eq!(w.k.create_device_untyped(GICV + 8, 1).err(), Some(E::Unaligned), "unaligned");
    assert_eq!(w.k.create_device_untyped(FRAME_ARENA_BASE + 0x1000, 1).err(), Some(E::OverlapsRam), "over RAM");
    assert_eq!(w.k.create_device_untyped(FRAME_ARENA_BASE - 0x1000, 2).err(), Some(E::OverlapsRam), "straddling RAM");
    let _a = w.k.create_device_untyped(0x0900_0000, 4).expect("another region");
    assert_eq!(w.k.create_device_untyped(0x0900_2000, 4).err(), Some(E::OverlapsDevice), "overlapping another device region");
    w.k.seal_object_creation(&w.k.sealed_spawn_cap(Rights::WRITE)).expect("seal");
    assert_eq!(w.k.create_device_untyped(0x0A00_0000, 1).err(), Some(E::Sealed), "device regions are marked at boot, never after creation is sealed");
}

/// **The region count is bounded, and the refusal at the bound is typed.** `MAX_DEVICE_REGIONS` (seL4's `CONFIG_MAX_NUM_BOOTINFO_UNTYPED_CAPS`, 230) regions are accepted, each its own window, and every one
/// of them maps to its own device address; the next is `TooMany`, and a refused region marks nothing (the count and every earlier region are unchanged).
/// Planted fault: the limit dropped -> RED.
#[test]
fn the_device_region_count_is_bounded_and_the_refusal_is_typed() {
    let mut w = world();
    let base = 0x1_0000_0000u64; // far above the model arena
    let mut caps = Vec::new();
    for i in 0..MAX_DEVICE_REGIONS as u64 {
        caps.push(w.k.create_device_untyped(base + i * 0x10_000, 2).unwrap_or_else(|e| panic!("region {i} refused: {e:?}")));
    }
    assert_eq!(w.k.create_device_untyped(base + MAX_DEVICE_REGIONS as u64 * 0x10_000, 1).err(), Some(E::TooMany));
    // every region is intact: its first frame is the device's own address
    for (i, c) in caps.iter().enumerate() {
        let f = w.k.retype(c, RetypeKind::Frame, 1).expect("a frame").remove(0);
        assert_eq!(w.k.frame_real_phys(&f), Some(base + i as u64 * 0x10_000), "region {i}");
    }
}

/// **The device model range lies above every RAM model frame, whatever memory the machine has** (review F1). A kernel over 2 GiB of real memory (524,288 frames, accepted by `check_memory`) has RAM model
/// frames well past the old device base of 0x70000 (1.75 GiB); the device frame's model base must still be above all of them, and a RAM frame must never read as a device frame.
/// Planted fault: the device range moved back to 0x70000 -> RED.
#[test]
fn the_device_range_is_above_every_ram_frame_of_a_two_gib_kernel() {
    let ram_frames = 524_288u64;
    let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.device.frame.02synt.microkernel.device.frame.02", &[(0x1_0000_0000, ram_frames)], &[]).expect("2 GiB of real memory");
    // headers live in object memory: a sparse window over the real region (the 2 GiB are never allocated)
    region_ram::attach(&mut k, &[(0x1_0000_0000, ram_frames)]);
    // DEVICE-HEADERS-ROOT-1: the headers of what is made from a device region live in a RAM root's top frames, so a RAM root exists first (sized from the cost function)
    let _hdr_root = k.create_root_untyped_for(microkernel::device_hdr_frames_for(1), 1).expect("a RAM root for the device headers");
    let dev = k.create_device_untyped(GICV, 1).expect("a device region");
    let df = k.retype(&dev, RetypeKind::Frame, 1).expect("a device frame").remove(0);
    let ram_end_model = FRAME_ARENA_BASE + (ram_frames + 1) * FRAME;
    assert!(k.frame_base(&df).expect("a model base") >= ram_end_model, "the device frame's model address lies above every RAM model frame");
    assert!(k.frame_is_device(&df));
    let ut = k.create_root_untyped(64).expect("a RAM region");
    let rf = k.retype(&ut, RetypeKind::Frame, 1).expect("a RAM frame").remove(0);
    assert!(!k.frame_is_device(&rf), "a RAM frame is never a device frame");
}

/// **A device frame cannot be frozen or mapped into a CPU address space** (review F2, F3). It has no frame-table entry, so a freeze would report success and freeze nothing; a CPU page-table entry
/// carries no memory-type bits and would hold the MODEL address. Both are refused (`Denied`), for a data, a writable and an executable mapping alike.
/// Planted faults: the freeze check removed; the map check removed -> RED.
#[test]
fn a_device_frame_is_neither_frozen_nor_mapped_into_a_cpu_space() {
    let mut w = world();
    let dev = w.k.create_device_untyped(GICV, 1).expect("a device region");
    let df = w.k.retype(&dev, RetypeKind::Frame, 1).expect("a device frame").remove(0);
    assert_eq!(w.k.freeze_frame(&df), Err(microkernel::MapError::Denied), "a device frame cannot be frozen");
    assert_eq!(w.k.frame_frozen(&df), Some(false));
    let (sp, sb) = (w.k.sealed_spawn_cap(Rights::WRITE), w.k.sealed_sandbox_cap(Rights::WRITE));
    let t = w.k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(w.k.place_authorized(&sb, t, 0x10_0000), Ok(true));
    for (write, exec) in [(false, false), (true, false), (false, true)] {
        assert_eq!(w.k.map_frame(t, &df, 0x4000_0000, write, exec, None), Err(microkernel::MapError::Denied), "write={write} exec={exec}");
    }
    // the control: a RAM frame maps
    let rf = w.k.retype(&w.ut, RetypeKind::Frame, 1).expect("a RAM frame").remove(0);
    assert_eq!(w.k.map_frame(t, &rf, 0x4000_0000, false, false, None), Ok(()));
}

/// **A device region may not overlap a range the boot reserved (the kernel image, the loader) or one the hypervisor protects** (review F9).
/// Planted faults: the reserved check removed; the protected check removed -> RED.
#[test]
fn a_device_region_may_not_overlap_a_reserved_or_a_protected_range() {
    let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.device.frame.03synt.microkernel.device.frame.03", &[(0x1_0000_0000, 4096)], &[(0x20_0000, 0x10_0000)]).expect("memory with a reserved range");
    region_ram::attach(&mut k, &[(0x1_0000_0000, 4096)]);
    // DEVICE-HEADERS-ROOT-1: a RAM root for the device headers exists first (sized from the cost function: one header frame per 15 device frames, five regions here)
    let _hdr_root = k.create_root_untyped_for(microkernel::device_hdr_frames_for(8), 1).expect("a RAM root for the device headers");
    assert_eq!(k.create_device_untyped(0x20_0000, 4).err(), Some(E::Reserved), "over the kernel image");
    assert_eq!(k.create_device_untyped(0x2F_F000, 2).err(), Some(E::Reserved), "straddling its end");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    assert_eq!(k.hv_protect(&hv, 0x0900_0000, 0x1_0000), Ok(()));
    assert_eq!(k.create_device_untyped(0x0900_8000, 1).err(), Some(E::Protected), "inside a protected range");
    assert!(k.create_device_untyped(0x0901_0000, 1).is_ok(), "next to it is fine");
    assert!(k.create_device_untyped(GICV, 1).is_ok());
}


/// **DEVICE-HEADERS-ROOT-1, plant 1: a device retype with the header root's top FULL creates nothing.** The headers of what is made from a device region are charged to the lowest-id RAM root (here
/// `w.ut`). Once that root has no free frame, a device retype that needs a new header frame is `Exhausted`: no object, no charge, no header frame, the tiling audit clean. Planted fault
/// `plant_device_root_full_ignored` (the root is carved past its tiling) -> RED.
#[test]
fn a_device_retype_with_the_header_root_full_creates_nothing() {
    let mut w = world();
    let dev = w.k.create_device_untyped(GICV, 64).expect("a device region");
    // the root's frames all used by RAM frames until it is full
    while w.k.retype(&w.ut, RetypeKind::Frame, 1).is_ok() {}
    assert_eq!(w.k.untyped_free_frames(&w.ut), Some(0), "the header root is full");
    let (headers, dev_free) = (w.k.object_header_frames().len(), w.k.untyped_free_frames(&dev));
    assert_eq!(w.k.retype(&dev, RetypeKind::Frame, 1).err(), Some(microkernel::ObjError::Exhausted), "no room for the device child's header: Exhausted");
    assert_eq!(w.k.object_header_frames().len(), headers, "no header frame was carved");
    assert_eq!(w.k.untyped_free_frames(&dev), dev_free, "and nothing was charged to the device region");
    assert_eq!(w.k.untyped_invariants(), Ok(()), "the tiling audit is clean");
}

/// **DEVICE-HEADERS-ROOT-1, plant 2: a device child's header lives in a RAM frame.** 40 device frames carve several header frames; every header frame of the object table lies inside the RAM arena (the
/// window), none in the device region's model range above it, and every device frame's header reads. Planted fault `plant_device_headers_in_device_region` (the header frame is carved from the device
/// region's own top) -> RED.
#[test]
fn a_device_childs_header_frame_is_ram() {
    let mut w = world();
    let dev = w.k.create_device_untyped(GICV, 64).expect("a device region");
    let mut frames = Vec::new();
    for _ in 0..40 {
        frames.push(w.k.retype(&dev, RetypeKind::Frame, 1).expect("a device frame").remove(0));
    }
    let hdrs = w.k.object_header_frames();
    assert!(hdrs.len() >= 3, "40 device frames and their region carved header frames: {}", hdrs.len());
    for h in &hdrs {
        assert!(Ram::index(*h).is_some(), "header frame {h:#x} lies outside the RAM window: a device register page cannot hold object headers");
    }
    for f in &frames {
        assert!(w.k.frame_is_device(f), "a device frame");
    }
    assert_eq!(w.k.untyped_invariants(), Ok(()));
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **IOSPACE: BOUNDED TABLES AND THE BY-POINTER FORMS** (F20 a1, lane KERNEL-IOMMU, 2026-10-24). `tests/iospace.rs` drives the capability rules of `iospace.rs`; these tests
//! drive what a1 added: the three tables are FIXED (spaces, mappings, bound devices), a full table refuses with a named cause and changes nothing (the backend is not
//! even asked), a destroyed space is dead in every copy while its slot is reusable, and the `cs_iospace_*` forms act on capabilities in the CALLER'S OWN CSpace with every
//! rule of the sealed forms. The backend is a call-counting mock that models nothing else: what is under test is the kernel's bookkeeping and refusals.
//!
//! Strength: HOST-TESTED against a MOCK backend (the real VT-d and AMD-Vi backends are `titan/synthyrion_kiommu`; see its tests and the QEMU scenes for the hardware formats).
//! Each test names the planted faults that turn it RED (`90_support/parity/sel4test/plants_f20_a1.py`; the line carries `SYNTHYRION-PROBE-PLANTED`).
#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::rc::Rc;

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;

#[path = "support/region_ram.rs"]
mod region_ram;
use microkernel::{
    BootDevice, CsError, IoError, IoMmu, Kernel, LookupFault, RetypeKind, SpaceHandle, IOMMU_OBJECT, IOSPACE_BASE, MAX_IOSPACES, MAX_IO_DEVICES, MAX_IO_MAPS, SLOT_FIRST_UNTYPED,
    SLOT_ROOT_CNODE,
};

#[derive(Default)]
struct Calls {
    creates: usize,
    destroys: usize,
    attaches: usize,
    detaches: usize,
    maps: usize,
    unmaps: usize,
    invalidates: usize,
}

struct Mock(Rc<RefCell<Calls>>);

impl IoMmu for Mock {
    fn create_space(&mut self) -> Result<SpaceHandle, IoError> {
        let mut c = self.0.borrow_mut();
        c.creates += 1;
        Ok(c.creates as SpaceHandle)
    }
    fn destroy_space(&mut self, _s: SpaceHandle) -> Result<(), IoError> {
        self.0.borrow_mut().destroys += 1;
        Ok(())
    }
    fn attach_device(&mut self, _s: SpaceHandle, _devid: u16) -> Result<(), IoError> {
        self.0.borrow_mut().attaches += 1;
        Ok(())
    }
    fn detach_device(&mut self, _s: SpaceHandle, _devid: u16) -> Result<(), IoError> {
        self.0.borrow_mut().detaches += 1;
        Ok(())
    }
    fn map(&mut self, _s: SpaceHandle, _iova: u64, _pa: u64, _write: bool) -> Result<(), IoError> {
        self.0.borrow_mut().maps += 1;
        Ok(())
    }
    fn unmap(&mut self, _s: SpaceHandle, _iova: u64) -> Result<(), IoError> {
        self.0.borrow_mut().unmaps += 1;
        Ok(())
    }
    fn invalidate(&mut self, _s: SpaceHandle) -> Result<(), IoError> {
        self.0.borrow_mut().invalidates += 1;
        Ok(())
    }
    fn as_any(&self) -> &dyn core::any::Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn core::any::Any {
        self
    }
}

const CNODE_BITS: u8 = 6;

struct Fix {
    k: Kernel,
    calls: Rc<RefCell<Calls>>,
    auth: SealedCap,
    root_ut: SealedCap,
    task: u64,
    /// The next free slot of the root CNode (pointers are `(slot, CNODE_BITS)`).
    next_slot: usize,
}

/// A kernel booted with the IOMMU authority as a boot device (the only way to hold it), the mock attached, and the root task's own CSpace to act in.
fn fixture(secret: [u8; 64]) -> Fix {
    let mut k = Kernel::with_secret(secret);
    let rt = k.boot_root_task(&[8192], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], CNODE_BITS).expect("boot");
    // the boot installs the capabilities in the root CNode; the root task's CSpace root is bound to it so that pointers resolve
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    let calls = Rc::new(RefCell::new(Calls::default()));
    k.attach_iommu(&rt.devices[0], Box::new(Mock(calls.clone()))).expect("the authority attaches the backend");
    Fix { k, calls, auth: rt.devices[0], root_ut: rt.untyped[0], task: rt.info.root_task, next_slot: rt.info.first_free }
}

/// The slot of the IOMMU authority in the root CNode (the boot installed it right after the untyped regions).
const AUTH_PTR: (u64, u8) = ((SLOT_FIRST_UNTYPED + 1) as u64, CNODE_BITS);
const UT_PTR: (u64, u8) = (SLOT_FIRST_UNTYPED as u64, CNODE_BITS);

impl Fix {
    fn slot(&mut self) -> (u64, u8) {
        let s = self.next_slot;
        self.next_slot += 1;
        (s as u64, CNODE_BITS)
    }

    /// A retyped frame as a sealed capability.
    fn frame(&mut self) -> SealedCap {
        self.k.retype(&self.root_ut, RetypeKind::Frame, 1).expect("a frame").remove(0)
    }

    /// A retyped frame in a fresh slot of the root CNode, by pointer.
    fn frame_ptr(&mut self) -> (u64, u8) {
        let p = self.slot();
        assert_eq!(self.k.cs_retype(self.task, UT_PTR, RetypeKind::Frame, 1, (SLOT_ROOT_CNODE as u64, CNODE_BITS), p.0 as usize), Ok(()));
        p
    }
}

/// **The tables are fixed, and a full table refuses and changes nothing.** Spaces: the 17th is `Invalid` and the backend is not asked; a destroyed space frees its slot for a
/// NEW object (a different id), and the old capability stays dead. Devices: the 257th binding is `Exhausted` and the backend is not asked. Mappings: the 4,097th is
/// `Exhausted` and the backend is not asked; one unmap frees exactly one record and the next map fits; the count never drifts.
/// Planted faults: the space-table limit removed; the device-table limit removed (the device is bound beyond the table); the mapping limit removed.
#[test]
fn the_tables_are_fixed_and_a_full_table_refuses_and_changes_nothing() {
    let mut f = fixture(*b"synt.microkernel.iospace.bnd.001synt.microkernel.iospace.bnd.001");
    let mut spaces = Vec::new();
    for _ in 0..MAX_IOSPACES {
        spaces.push(f.k.iospace_create(&f.auth).expect("a space within the limit"));
    }
    assert_eq!(f.calls.borrow().creates, MAX_IOSPACES);
    assert_eq!(f.k.iospace_create(&f.auth), Err(IoError::Invalid), "the 17th space");
    assert_eq!(f.calls.borrow().creates, MAX_IOSPACES, "the backend was not asked for a space that could not be recorded");
    // a destroyed space frees its slot for a new object; the old capability stays dead
    let old = spaces.remove(3);
    assert_eq!(f.k.iospace_destroy(&old, &f.auth), Ok(()));
    let fresh = f.k.iospace_create(&f.auth).expect("the freed slot is reusable");
    assert_ne!(fresh.object(), old.object(), "a space's object id is never reused");
    assert_eq!(f.k.iospace_attach_device(&old, &f.auth, 0x9999), Err(IoError::Denied), "the old capability is dead although its slot is live again");
    assert_eq!(f.k.iospace_invalidate(&old), Err(IoError::Denied));
    assert_eq!(f.k.iospace_invalidate(&fresh), Ok(()), "the new capability works");
    spaces.push(fresh);
    // devices
    let sp = spaces[0];
    for d in 0..MAX_IO_DEVICES {
        assert_eq!(f.k.iospace_attach_device(&sp, &f.auth, d as u16), Ok(()), "device {d}");
    }
    let attaches = f.calls.borrow().attaches;
    assert_eq!(attaches, MAX_IO_DEVICES);
    assert_eq!(f.k.iospace_attach_device(&sp, &f.auth, 0x4000), Err(IoError::Exhausted), "the 257th bound device");
    assert_eq!(f.calls.borrow().attaches, attaches, "the backend was not asked to bind a device that could not be recorded");
    assert_eq!(f.k.iospace_of_device(0x4000), None, "and it is bound to nothing");
    assert_eq!(f.k.iospace_attach_device(&sp, &f.auth, 7), Err(IoError::Busy), "an already bound device is still Busy, not Exhausted");
    // mappings: one frame mapped at many addresses is allowed (the table counts mappings, not frames)
    let fr = f.frame();
    for i in 0..MAX_IO_MAPS {
        assert_eq!(f.k.iospace_map(&spaces[1], &fr, (i as u64) * 4096, false), Ok(()), "mapping {i}");
    }
    assert_eq!(f.k.iospace_total_mappings(), MAX_IO_MAPS);
    let maps = f.calls.borrow().maps;
    assert_eq!(f.k.iospace_map(&spaces[2], &fr, 0, false), Err(IoError::Exhausted), "the 4,097th mapping");
    assert_eq!(f.calls.borrow().maps, maps, "the backend was not asked to map a page that could not be recorded");
    assert_eq!(f.k.iospace_total_mappings(), MAX_IO_MAPS);
    assert_eq!(f.k.iospace_unmap(&spaces[1], 17 * 4096), Ok(()));
    assert_eq!(f.k.iospace_total_mappings(), MAX_IO_MAPS - 1);
    assert_eq!(f.k.iospace_map(&spaces[2], &fr, 0, false), Ok(()), "one unmap freed exactly one record");
    assert_eq!(f.k.iospace_map(&spaces[2], &fr, 4096, false), Err(IoError::Exhausted), "and only one");
    assert_eq!(f.k.iospace_mapped(&spaces[1]), Some(MAX_IO_MAPS - 1), "the first space lost the page that was unmapped");
    assert_eq!(f.k.iospace_mapped(&spaces[2]), Some(1));
    // destroying a space gives back every record it held
    assert_eq!(f.k.iospace_destroy(&spaces[1], &f.auth), Ok(()));
    assert_eq!(f.k.iospace_total_mappings(), 1, "the destroyed space's records are free again");
}

/// **A destroyed space is dead in EVERY copy, its mappings and devices go with it, and nothing it held leaks into the space that takes its slot.** The sealed capability is a
/// value, so a copy is the same capability: after the authority's destroy, map / unmap / attach / invalidate / lookup on any copy are refused; the devices it held are free to
/// bind again; the pages it mapped are gone from the record and the unit; the next space starts empty.
/// Planted faults: the slot is not cleared on destroy; the device record is not cleared on destroy; the mapping records are not cleared on destroy.
#[test]
fn a_destroyed_space_is_dead_in_every_copy_and_leaks_nothing_into_the_space_that_takes_its_slot() {
    let mut f = fixture(*b"synt.microkernel.iospace.bnd.002synt.microkernel.iospace.bnd.002");
    let sp = f.k.iospace_create(&f.auth).unwrap();
    let copy = sp;
    let fr = f.frame();
    assert_eq!(f.k.iospace_attach_device(&sp, &f.auth, 0x18), Ok(()));
    assert_eq!(f.k.iospace_map(&sp, &fr, 0x1000, true), Ok(()));
    assert_eq!(f.k.iospace_map(&sp, &fr, 0x2000, false), Ok(()));
    assert_eq!(f.k.iospace_destroy(&sp, &f.auth), Ok(()));
    assert_eq!((f.calls.borrow().unmaps, f.calls.borrow().detaches, f.calls.borrow().destroys), (2, 1, 1), "the unit was told to drop both pages and the device");
    for cap in [sp, copy] {
        assert_eq!(f.k.iospace_map(&cap, &fr, 0x3000, false), Err(IoError::Denied), "map on a dead space");
        assert_eq!(f.k.iospace_unmap(&cap, 0x1000), Err(IoError::Denied), "unmap");
        assert_eq!(f.k.iospace_invalidate(&cap), Err(IoError::Denied), "invalidate");
        assert_eq!(f.k.iospace_attach_device(&cap, &f.auth, 0x19), Err(IoError::Denied), "attach");
        assert_eq!(f.k.iospace_destroy(&cap, &f.auth), Err(IoError::Denied), "a second destroy");
        assert_eq!(f.k.iospace_mapped(&cap), None);
        assert_eq!(f.k.iospace_lookup(&cap, 0x1000), None);
    }
    assert_eq!(f.k.iospace_total_mappings(), 0, "the records are free");
    assert_eq!(f.k.iospace_of_device(0x18), None, "the device is bound to nothing");
    let next = f.k.iospace_create(&f.auth).unwrap();
    assert_eq!(f.k.iospace_mapped(&next), Some(0), "the new space starts empty: nothing leaked from the one that held its slot");
    assert_eq!(f.k.iospace_lookup(&next, 0x1000), None);
    assert_eq!(f.k.iospace_attach_device(&next, &f.auth, 0x18), Ok(()), "the device the dead space held can be bound again");
}

/// **The by-pointer forms act on the caller's OWN CSpace, with every rule of the sealed forms.** `cs_iospace_create` installs the space capability in an empty slot as a child of
/// the authority's slot, and is ATOMIC: an occupied or unresolvable destination is refused BEFORE the backend is asked for a space (the backend's create count does not move);
/// a pointer that names a Memory capability, an empty slot, or a READ-only copy of the authority is not the authority. Attach needs WRITE on the space and the authority; map
/// needs MAP on the space, and MAP (WRITE for a writable page) on a `Memory` frame capability; a READ-only copy of the space cannot attach or map; a Device capability is
/// not a frame. Unmap, invalidate and destroy follow; after destroy every pointer to the space is dead.
/// Planted faults: the destination checked after the backend is asked; the kind of the authority not checked; the rights of the space not checked on map; the WRITE of the
/// frame not checked; the authority required for destroy by pointer dropped.
#[test]
fn the_by_pointer_forms_act_on_the_callers_own_cspace_and_a_refused_create_asks_the_backend_for_nothing() {
    let mut f = fixture(*b"synt.microkernel.iospace.bnd.003synt.microkernel.iospace.bnd.003");
    let t = f.task;
    // a read-only copy of the authority (no WRITE) and a pointer that names a Memory capability
    let ro_auth = f.slot();
    assert_eq!(f.k.cs_copy(t, ro_auth, AUTH_PTR, Rights::READ), Ok(()));
    let dest = f.slot();
    assert_eq!(f.k.cs_iospace_create(t, ro_auth, dest), Err(IoError::Denied), "an authority without WRITE");
    assert_eq!(f.k.cs_iospace_create(t, UT_PTR, dest), Err(IoError::Denied), "a Memory capability is not the authority");
    assert_eq!(f.k.cs_iospace_create(t, (SLOT_ROOT_CNODE as u64, CNODE_BITS), dest), Err(IoError::Denied), "the root CNode is not the authority");
    let empty = f.slot();
    assert_eq!(f.k.cs_iospace_create(t, empty, dest), Err(IoError::Cs(CsError::Empty)), "an empty slot names no capability");
    assert_eq!(f.calls.borrow().creates, 0, "every refusal so far asked the backend for nothing");
    // the occupied and unresolvable destinations
    assert_eq!(f.k.cs_iospace_create(t, AUTH_PTR, UT_PTR), Err(IoError::Cs(CsError::Occupied)), "an occupied destination");
    assert_eq!(f.k.cs_iospace_create(t, AUTH_PTR, (0xFFFF_FFFF_FFFF, 8)), Err(IoError::Cs(CsError::Lookup(LookupFault::DepthMismatch))), "a destination that does not resolve");
    assert_eq!(f.calls.borrow().creates, 0, "ATOMIC: a refused create asked the backend for no space (nothing to roll back)");
    // the good create
    assert_eq!(f.k.cs_iospace_create(t, AUTH_PTR, dest), Ok(()));
    assert_eq!(f.calls.borrow().creates, 1);
    let v = f.k.cs_lookup(t, dest.0, dest.1).unwrap().expect("the capability was installed");
    assert_eq!(v.kind, synthyrion_caps::ObjKind::Device);
    assert_eq!(v.rights, Rights::READ.union(Rights::WRITE).union(Rights::MAP));
    assert!(v.object & IOSPACE_BASE != 0 && v.object != IOMMU_OBJECT, "an IO-space object id");
    // a SPACE capability is not the authority (a Device capability, WRITE, but of another object): not to create, not to bind, not to destroy
    let junk = f.slot();
    assert_eq!(f.k.cs_iospace_create(t, dest, junk), Err(IoError::Denied), "a space capability is not the IOMMU authority");
    assert_eq!(f.k.cs_iospace_attach_device(t, dest, dest, 0x18), Err(IoError::Denied), "nor to bind a device");
    assert_eq!(f.k.cs_iospace_destroy(t, dest, dest), Err(IoError::Denied), "nor to destroy");
    assert_eq!((f.calls.borrow().creates, f.calls.borrow().attaches, f.calls.borrow().destroys), (1, 0, 0), "none of them reached the backend");
    // a READ-only copy of the space can neither attach nor map
    let ro_space = f.slot();
    assert_eq!(f.k.cs_copy(t, ro_space, dest, Rights::READ), Ok(()));
    assert_eq!(f.k.cs_iospace_attach_device(t, ro_space, AUTH_PTR, 0x18), Err(IoError::Denied), "no WRITE on the space");
    assert_eq!(f.k.cs_iospace_attach_device(t, dest, ro_auth, 0x18), Err(IoError::Denied), "no WRITE on the authority");
    assert_eq!(f.k.cs_iospace_attach_device(t, dest, AUTH_PTR, 0x18), Ok(()));
    assert_eq!(f.calls.borrow().attaches, 1, "only the allowed attach reached the backend");
    assert_eq!(f.k.cs_iospace_attach_device(t, dest, AUTH_PTR, 0x18), Err(IoError::Busy), "a device is bound once");
    // map: the frame is a Memory capability in the caller's CSpace
    let fr = f.frame_ptr();
    assert_eq!(f.k.cs_iospace_map(t, ro_space, fr, 0x1000, false), Err(IoError::Denied), "no MAP on the space");
    assert_eq!(f.k.cs_iospace_map(t, dest, dest, 0x1000, false), Err(IoError::Denied), "a Device capability is not a frame");
    assert_eq!(f.k.cs_iospace_map(t, dest, UT_PTR, 0x1000, false), Err(IoError::Denied), "an untyped region is not a frame");
    let ro_frame = f.slot();
    assert_eq!(f.k.cs_copy(t, ro_frame, fr, Rights::READ.union(Rights::MAP)), Ok(()));
    assert_eq!(f.k.cs_iospace_map(t, dest, ro_frame, 0x1000, true), Err(IoError::Denied), "a writable page needs WRITE on the frame capability");
    let no_map = f.slot();
    assert_eq!(f.k.cs_copy(t, no_map, fr, Rights::READ), Ok(()));
    assert_eq!(f.k.cs_iospace_map(t, dest, no_map, 0x1000, false), Err(IoError::Denied), "no MAP on the frame capability");
    assert_eq!(f.k.cs_iospace_map(t, dest, fr, 0x1001, false), Err(IoError::Invalid), "unaligned");
    assert_eq!(f.calls.borrow().maps, 0, "no refusal reached the backend");
    assert_eq!(f.k.cs_iospace_map(t, dest, ro_frame, 0x1000, false), Ok(()), "a read-only mapping of a read-only frame capability");
    assert_eq!(f.k.cs_iospace_map(t, dest, fr, 0x1000, true), Err(IoError::Conflict), "the address is taken");
    assert_eq!(f.k.cs_iospace_map(t, dest, fr, 0x2000, true), Ok(()));
    assert_eq!(f.k.iospace_total_mappings(), 2);
    // unmap and invalidate
    assert_eq!(f.k.cs_iospace_unmap(t, ro_space, 0x1000), Err(IoError::Denied), "a READ-only copy has no MAP");
    assert_eq!(f.k.cs_iospace_unmap(t, dest, 0x1000), Ok(()));
    assert_eq!(f.k.cs_iospace_unmap(t, dest, 0x1000), Err(IoError::NotMapped));
    assert_eq!(f.k.cs_iospace_invalidate(t, dest), Ok(()));
    assert_eq!(f.calls.borrow().invalidates, 1);
    // destroy needs WRITE on the space AND the authority
    assert_eq!(f.k.cs_iospace_destroy(t, ro_space, AUTH_PTR), Err(IoError::Denied), "no WRITE on the space");
    assert_eq!(f.k.cs_iospace_destroy(t, dest, ro_auth), Err(IoError::Denied), "no authority");
    assert_eq!(f.calls.borrow().destroys, 0);
    assert_eq!(f.k.cs_iospace_destroy(t, dest, AUTH_PTR), Ok(()));
    assert_eq!((f.calls.borrow().destroys, f.calls.borrow().unmaps, f.calls.borrow().detaches), (1, 2, 1), "the page and the device went with the space");
    for p in [dest, ro_space] {
        assert_eq!(f.k.cs_iospace_map(t, p, fr, 0x3000, false), Err(IoError::Denied), "after destroy every pointer to the space is dead");
        assert_eq!(f.k.cs_iospace_invalidate(t, p), Err(IoError::Denied));
    }
    assert_eq!(f.k.iospace_total_mappings(), 0);
    // no backend at all: never success
    let mut bare = Kernel::with_secret(*b"synt.microkernel.iospace.bnd.004synt.microkernel.iospace.bnd.004");
    let rt = bare.boot_root_task(&[8], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], CNODE_BITS).expect("boot");
    assert_eq!(bare.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    assert_eq!(bare.cs_iospace_create(rt.info.root_task, ((SLOT_FIRST_UNTYPED + 1) as u64, CNODE_BITS), (20, CNODE_BITS)), Err(IoError::NoIommu));
}

/// **A kernel that owns REAL memory programs the IOMMU with the REAL address of a frame, not its model address.** A retyped frame is named by a model address
/// (`FRAME_ARENA_BASE + n * 4 KiB`); with `with_secret_and_memory` the frame's real address is the region's. The mapping the kernel hands the unit must be the real one:
/// the same test on the default (model) arena reports the model address for both, so only a kernel with real regions can tell the two apart. Found by reading the code while
/// planning the QEMU scene: `iospace_map` took the model address, which is right only for the model arena.
/// Planted fault: the real-address translation removed from the map.
#[test]
fn a_kernel_that_owns_real_memory_maps_the_real_address_of_a_frame() {
    const REAL: u64 = 0x4000_0000;
    let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.iospace.bnd.005synt.microkernel.iospace.bnd.005", &[(REAL, 64 + microkernel::MODEL_KERNEL_OWN_FRAMES as u64)], &[]).expect("one real region");
    // a kernel over real memory keeps its capability records in the CNode's frames through the window the arch layer attaches; without one the boot is refused (NoObjectMemory, 2026-11-05)
    region_ram::attach(&mut k, &[(REAL, 64 + microkernel::MODEL_KERNEL_OWN_FRAMES as u64)]);
    let rt = k.boot_root_task(&[16], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], CNODE_BITS).expect("boot");
    let calls = Rc::new(RefCell::new(Calls::default()));
    struct Rec(Rc<RefCell<Calls>>, Rc<RefCell<Vec<u64>>>);
    impl IoMmu for Rec {
        fn create_space(&mut self) -> Result<SpaceHandle, IoError> {
            Ok(1)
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
        fn map(&mut self, _s: SpaceHandle, _i: u64, pa: u64, _w: bool) -> Result<(), IoError> {
            self.0.borrow_mut().maps += 1;
            self.1.borrow_mut().push(pa);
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
    let seen = Rc::new(RefCell::new(Vec::new()));
    k.attach_iommu(&rt.devices[0], Box::new(Rec(calls.clone(), seen.clone()))).expect("attach");
    let ut = rt.untyped[0];
    let region_real = k.untyped_phys(&ut).expect("the untyped region's real address");
    assert!(region_real >= REAL && region_real < REAL + 64 * 4096, "the root untyped is carved from the real region: {region_real:#x}");
    let frames = k.retype(&ut, RetypeKind::Frame, 3).expect("three frames");
    let sp = k.iospace_create(&rt.devices[0]).expect("a space");
    for (i, fr) in frames.iter().enumerate() {
        let model = k.retyped_frame_phys(fr).expect("model address");
        assert_ne!(model, region_real + (i as u64) * 4096, "the model address differs from the real one (else this test cannot tell them apart)");
        assert_eq!(k.iospace_map(&sp, fr, 0x10_0000 + (i as u64) * 4096, true), Ok(()));
        assert_eq!(k.iospace_lookup(&sp, 0x10_0000 + (i as u64) * 4096), Some((region_real + (i as u64) * 4096, true)), "frame {i}: the kernel recorded the REAL address");
    }
    assert_eq!(*seen.borrow(), vec![region_real, region_real + 4096, region_real + 2 * 4096], "and handed the unit the REAL addresses, in order");
}

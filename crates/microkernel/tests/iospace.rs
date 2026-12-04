// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **IOSPACE: DMA address spaces as capability objects** (F20, lane B0-FS, 2026-10-21). The kernel holds no VT-d or AMD-Vi code; it defines the `IoMmu`
//! port and the capability rules on top of it, and these tests drive those rules through a MOCK IOMMU that models what matters to them: which pages a device
//! can reach, and a translation cache that keeps a removed page reachable until the backend's `unmap` has completed its invalidation.
//!
//! Each test names the planted fault that turns it RED (`90_support/parity/sel4test/plants_f20_iospace.py`).

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use synthyrion_caps::Rights;
use microkernel::{BootDevice, IoError, IoMmu, Kernel, MapError, RetypeKind, RevokeStep, SpaceHandle, IOMMU_OBJECT};

/// Boot a kernel's root task with the IOMMU as a boot device: **the only way to obtain the IOMMU authority** (F10: it is not a public mint). Returns the kernel,
/// the authority (rights as the boot description named them) and the root untyped capability.
fn booted(secret: [u8; 64], rights: Rights) -> (Kernel, synthyrion_capauth::SealedCap, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(secret);
    let rt = k.boot_root_task(&[8], &[BootDevice { object: IOMMU_OBJECT, rights }], 6).expect("boot");
    (k, rt.devices[0], rt.untyped[0])
}

#[derive(Default)]
struct MSpace {
    maps: BTreeMap<u64, (u64, bool)>,
    /// The translation cache: page -> (physical page, writable) as they were when it was cached.
    tlb: BTreeMap<u64, (u64, bool)>,
}

#[derive(Default)]
struct World {
    spaces: BTreeMap<SpaceHandle, MSpace>,
    devices: BTreeMap<u16, SpaceHandle>,
    next: SpaceHandle,
    /// When set, `unmap` fails with Hardware and changes nothing.
    fail_unmap: bool,
    unmap_calls: usize,
}

impl World {
    /// One DMA from `dev` to `iova`: the physical address it reaches, or the refusal. A device not bound to a space is DENIED (never passed through).
    fn dma(&mut self, dev: u16, iova: u64, write: bool) -> Result<u64, &'static str> {
        let h = *self.devices.get(&dev).ok_or("device bound to no space: denied")?;
        let s = self.spaces.get_mut(&h).ok_or("no such space")?;
        let page = iova & !0xFFF;
        if let Some((pa, w)) = s.tlb.get(&page).copied() {
            // a cached translation is honoured whether or not the table still holds the page: the STALE window the port's unmap exists to close
            return if !write || w { Ok(pa | (iova & 0xFFF)) } else { Err("read-only page (cached)") };
        }
        match s.maps.get(&page).copied() {
            Some((pa, w)) if !write || w => {
                s.tlb.insert(page, (pa, w));
                Ok(pa | (iova & 0xFFF))
            }
            Some(_) => Err("read-only page"),
            None => Err("not mapped"),
        }
    }
}

struct Mock(Rc<RefCell<World>>);

impl IoMmu for Mock {
    fn create_space(&mut self) -> Result<SpaceHandle, IoError> {
        let mut w = self.0.borrow_mut();
        w.next += 1;
        let h = w.next;
        w.spaces.insert(h, MSpace::default());
        Ok(h)
    }
    fn destroy_space(&mut self, s: SpaceHandle) -> Result<(), IoError> {
        self.0.borrow_mut().spaces.remove(&s).map(|_| ()).ok_or(IoError::Invalid)
    }
    fn attach_device(&mut self, s: SpaceHandle, devid: u16) -> Result<(), IoError> {
        self.0.borrow_mut().devices.insert(devid, s);
        Ok(())
    }
    fn detach_device(&mut self, s: SpaceHandle, devid: u16) -> Result<(), IoError> {
        let mut w = self.0.borrow_mut();
        if w.devices.get(&devid) == Some(&s) {
            w.devices.remove(&devid);
        }
        Ok(())
    }
    fn map(&mut self, s: SpaceHandle, iova: u64, pa: u64, write: bool) -> Result<(), IoError> {
        self.0.borrow_mut().spaces.get_mut(&s).ok_or(IoError::Invalid)?.maps.insert(iova, (pa, write));
        Ok(())
    }
    fn unmap(&mut self, s: SpaceHandle, iova: u64) -> Result<(), IoError> {
        let mut w = self.0.borrow_mut();
        w.unmap_calls += 1;
        if w.fail_unmap {
            return Err(IoError::Hardware);
        }
        let sp = w.spaces.get_mut(&s).ok_or(IoError::Invalid)?;
        sp.maps.remove(&iova).ok_or(IoError::NotMapped)?;
        sp.tlb.remove(&iova); // the port's contract: unmap includes the invalidation
        Ok(())
    }
    fn invalidate(&mut self, s: SpaceHandle) -> Result<(), IoError> {
        self.0.borrow_mut().spaces.get_mut(&s).ok_or(IoError::Invalid)?.tlb.clear();
        Ok(())
    }
    fn as_any(&self) -> &dyn core::any::Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn core::any::Any {
        self
    }
}

const DEV: u16 = 0x18;

struct Fix {
    k: Kernel,
    w: Rc<RefCell<World>>,
    auth: synthyrion_capauth::SealedCap,
    root: synthyrion_capauth::SealedCap,
}

fn fixture() -> Fix {
    fixture_with(*b"synt.microkernel.iospace.test.01synt.microkernel.iospace.test.01")
}

fn fixture_with(secret: [u8; 64]) -> Fix {
    let (mut k, auth, root) = booted(secret, Rights::WRITE);
    let w = Rc::new(RefCell::new(World::default()));
    k.attach_iommu(&auth, Box::new(Mock(w.clone()))).expect("the authority attaches the backend");
    Fix { k, w, auth, root }
}

fn frame(f: &mut Fix) -> synthyrion_capauth::SealedCap {
    f.k.retype(&f.root, RetypeKind::Frame, 1).expect("a frame").remove(0)
}

/// **Creating a space and binding a device need the IOMMU authority, and the capability is what names the space.** No backend -> `NoIommu` (never success);
/// a forged, foreign, read-only or wrong-object authority -> `Denied`; a capability for the space is not an authority to create or bind; a device is in ONE
/// space. Planted faults: the authority check dropped (any capability creates a space); the one-space-per-device check dropped.
#[test]
fn creating_and_binding_need_the_iommu_authority_and_a_device_is_in_one_space() {
    let (mut bare, a, _) = booted(*b"synt.microkernel.iospace.test.02synt.microkernel.iospace.test.02", Rights::WRITE);
    assert_eq!(bare.iospace_create(&a), Err(IoError::NoIommu), "nowhere to send it");
    assert!(!bare.iommu_attached());

    let mut f = fixture();
    let (_other, other_auth, _) = booted(*b"synt.microkernel.iospace.test.03synt.microkernel.iospace.test.03", Rights::WRITE);
    let read_only = f.auth.attenuate(Rights::READ);
    assert_eq!(f.k.iospace_create(&other_auth), Err(IoError::Denied), "another kernel's authority");
    assert_eq!(f.k.iospace_create(&read_only), Err(IoError::Denied), "READ is not the authority");
    assert_eq!(f.k.iospace_create(&f.k.sealed_spawn_cap(Rights::WRITE)), Err(IoError::Denied), "the spawn authority is not the IOMMU authority");
    assert!(f.w.borrow().spaces.is_empty(), "every refusal created nothing");

    let s1 = f.k.iospace_create(&f.auth).expect("a space");
    let s2 = f.k.iospace_create(&f.auth).expect("a second space");
    assert_eq!(f.k.iospace_attach_device(&s1, &read_only, DEV), Err(IoError::Denied), "no authority");
    assert_eq!(f.k.iospace_attach_device(&s1, &s1, DEV), Err(IoError::Denied), "a space capability is not the IOMMU authority");
    assert_eq!(f.k.iospace_attach_device(&s1, &f.auth, DEV), Ok(()));
    assert_eq!(f.k.iospace_attach_device(&s2, &f.auth, DEV), Err(IoError::Busy), "a device is bound to at most one space");
    assert_eq!(f.k.iospace_of_device(DEV).is_some(), true);
    assert_eq!(f.w.borrow().devices.get(&DEV), Some(&1), "bound in the backend to the FIRST space only");
}

/// **A device reaches exactly the pages it was given, as read or read-write as it was given them.** The physical address comes from the frame object, never the
/// caller; an unbound device is denied; a read-only mapping refuses a device write.
/// Planted faults: the kernel maps the caller's IOVA as the physical address; the write flag is forced on.
#[test]
fn a_device_reaches_exactly_what_was_mapped_with_the_rights_it_was_given() {
    let mut f = fixture();
    let sp = f.k.iospace_create(&f.auth).unwrap();
    f.k.iospace_attach_device(&sp, &f.auth, DEV).unwrap();
    let (fa, fb) = (frame(&mut f), frame(&mut f));
    let (pa_a, pa_b) = (f.k.retyped_frame_phys(&fa).unwrap(), f.k.retyped_frame_phys(&fb).unwrap());
    assert_eq!(f.k.iospace_map(&sp, &fa, 0x10_0000, true), Ok(()));
    assert_eq!(f.k.iospace_map(&sp, &fb, 0x20_0000, false), Ok(()));
    assert_eq!(f.k.iospace_mapped(&sp), Some(2));
    assert_eq!(f.k.iospace_lookup(&sp, 0x10_0000), Some((pa_a, true)));
    assert_eq!(f.w.borrow_mut().dma(DEV, 0x10_0040, true), Ok(pa_a + 0x40), "in grant, writable");
    assert_eq!(f.w.borrow_mut().dma(DEV, 0x20_0040, false), Ok(pa_b + 0x40), "in grant, read");
    assert!(f.w.borrow_mut().dma(DEV, 0x20_0040, true).is_err(), "a read-only mapping refuses a device write");
    assert!(f.w.borrow_mut().dma(DEV, 0x30_0000, false).is_err(), "an unmapped IOVA");
    assert!(f.w.borrow_mut().dma(0x99, 0x10_0000, false).is_err(), "a device bound to no space is DENIED, not passed through");
}

/// **Every refusal names its cause and changes nothing.** Unaligned or out-of-range IOVA; an IOVA already mapped; a frame capability that is not a frame
/// (an untyped, a space, another kernel's); no MAP right; a write mapping without WRITE on the frame capability.
/// Planted faults: the alignment check dropped; the duplicate check dropped; the WRITE-on-frame check dropped.
#[test]
fn map_refusals_are_named_and_change_nothing() {
    let mut f = fixture();
    let sp = f.k.iospace_create(&f.auth).unwrap();
    let fr = frame(&mut f);
    let before = (f.k.iospace_mapped(&sp), f.w.borrow().spaces.values().map(|s| s.maps.len()).sum::<usize>());
    assert_eq!(f.k.iospace_map(&sp, &fr, 0x10_0001, false), Err(IoError::Invalid), "unaligned");
    assert_eq!(f.k.iospace_map(&sp, &fr, 1 << 48, false), Err(IoError::Invalid), "beyond the 48-bit limit");
    assert_eq!(f.k.iospace_map(&sp, &f.root, 0x10_0000, false), Err(IoError::Denied), "an untyped region is not a frame");
    assert_eq!(f.k.iospace_map(&sp, &sp, 0x10_0000, false), Err(IoError::Denied), "a space is not a frame");
    let (_other, other_cap, _) = booted(*b"synt.microkernel.iospace.test.04synt.microkernel.iospace.test.04", Rights::WRITE.union(Rights::MAP));
    assert_eq!(f.k.iospace_map(&sp, &other_cap, 0x10_0000, false), Err(IoError::Denied), "another kernel's capability");
    let mut foreign = fixture_with(*b"synt.microkernel.iospace.test.09synt.microkernel.iospace.test.09");
    let foreign_space = foreign.k.iospace_create(&foreign.auth).unwrap();
    assert_eq!(f.k.iospace_map(&foreign_space, &fr, 0x10_0000, false), Err(IoError::Denied), "a space of another kernel");
    assert_eq!(f.k.iospace_mapped(&sp), before.0, "nothing changed");
    assert_eq!(f.w.borrow().spaces.values().map(|s| s.maps.len()).sum::<usize>(), before.1, "and nothing reached the backend");
    // attenuated capabilities: the rights are checked, not assumed
    let frame_ro = fr.attenuate(Rights::READ.union(Rights::MAP));
    let frame_nomap = fr.attenuate(Rights::READ.union(Rights::WRITE));
    let space_nomap = sp.attenuate(Rights::READ.union(Rights::WRITE));
    assert_eq!(f.k.iospace_map(&sp, &frame_ro, 0x30_0000, true), Err(IoError::Denied), "a writable device mapping needs WRITE on the frame capability");
    assert_eq!(f.k.iospace_map(&sp, &frame_nomap, 0x30_0000, false), Err(IoError::Denied), "a frame capability without MAP maps nothing");
    assert_eq!(f.k.iospace_map(&space_nomap, &fr, 0x30_0000, false), Err(IoError::Denied), "a space capability without MAP maps nothing");
    assert_eq!(f.k.iospace_invalidate(&space_nomap), Err(IoError::Denied));
    assert_eq!(f.k.iospace_unmap(&space_nomap, 0x30_0000), Err(IoError::Denied));
    assert_eq!(f.k.iospace_map(&sp, &frame_ro, 0x30_0000, false), Ok(()), "a read-only frame capability still gives a READ mapping");
    assert_eq!(f.k.iospace_unmap(&sp, 0x30_0000), Ok(()));
    assert_eq!(f.k.iospace_map(&sp, &fr, 0x10_0000, true), Ok(()));
    assert_eq!(f.k.iospace_map(&sp, &fr, 0x10_0000, false), Err(IoError::Conflict), "the IOVA is taken");
    assert_eq!(f.k.iospace_mapped(&sp), Some(1));
}

/// **Unmap leaves no stale window.** After `iospace_unmap` returns, the device cannot reach the page even though it had it cached; its neighbour is untouched; a
/// second unmap is `NotMapped`; and when the backend FAILS the record is KEPT (the hardware may still reach the page) and the error is `Hardware`.
/// Planted faults: the kernel forgets to call the backend (the hardware still maps it); the record is dropped on a backend failure.
#[test]
fn unmap_leaves_no_stale_window_and_a_failing_backend_keeps_the_record() {
    let mut f = fixture();
    let sp = f.k.iospace_create(&f.auth).unwrap();
    f.k.iospace_attach_device(&sp, &f.auth, DEV).unwrap();
    let (fa, fb) = (frame(&mut f), frame(&mut f));
    f.k.iospace_map(&sp, &fa, 0x10_0000, true).unwrap();
    f.k.iospace_map(&sp, &fb, 0x20_0000, true).unwrap();
    assert!(f.w.borrow_mut().dma(DEV, 0x10_0000, true).is_ok(), "the device has it cached");
    assert_eq!(f.k.iospace_unmap(&sp, 0x10_0000), Ok(()));
    assert!(f.w.borrow_mut().dma(DEV, 0x10_0000, true).is_err(), "gone, cached translation included");
    assert!(f.w.borrow_mut().dma(DEV, 0x20_0000, true).is_ok(), "the neighbour is untouched");
    assert_eq!(f.k.iospace_unmap(&sp, 0x10_0000), Err(IoError::NotMapped));
    assert_eq!(f.k.iospace_mapped(&sp), Some(1));
    f.w.borrow_mut().fail_unmap = true;
    assert_eq!(f.k.iospace_unmap(&sp, 0x20_0000), Err(IoError::Hardware));
    assert_eq!(f.k.iospace_mapped(&sp), Some(1), "the kernel still accounts for a page the hardware may reach");
    assert!(f.w.borrow_mut().dma(DEV, 0x20_0000, true).is_ok(), "and it IS still reachable: the record was right to stay");
    assert_eq!(f.k.iospace_total_mappings(), 1);
}

/// **A frame's death takes it out of every space before its memory can be reused.** Revoking the untyped destroys the frame; the device can no longer reach it, the
/// kernel's record is gone, and the page handed out next at the same address is not reachable through the old mapping.
/// Planted fault: the destroyer does not call `iospace_drop_frame` -> the device still reaches freed memory and this goes RED.
#[test]
fn a_dying_frame_leaves_every_space_before_its_memory_is_reused() {
    let mut f = fixture();
    let sp = f.k.iospace_create(&f.auth).unwrap();
    f.k.iospace_attach_device(&sp, &f.auth, DEV).unwrap();
    let fr = frame(&mut f);
    let pa = f.k.retyped_frame_phys(&fr).unwrap();
    f.k.iospace_map(&sp, &fr, 0x10_0000, true).unwrap();
    assert_eq!(f.w.borrow_mut().dma(DEV, 0x10_0000, true), Ok(pa));
    assert_eq!(f.k.revoke_untyped_step(&f.root, 8), Ok(RevokeStep::Done { deleted: 1, work: 2 })); // DESCENT-CHARGE-1: the old work plus the one descent step onto the frame (d579bd123)
    assert!(f.w.borrow_mut().dma(DEV, 0x10_0000, true).is_err(), "the device has no window onto freed memory");
    assert_eq!(f.k.iospace_mapped(&sp), Some(0));
    assert_eq!(f.k.iospace_total_mappings(), 0);
    assert_eq!(f.k.iospace_stuck_mappings(), 0);
    let again = frame(&mut f);
    assert_eq!(f.k.retyped_frame_phys(&again), Some(pa), "the same memory is handed out again");
    assert!(f.w.borrow_mut().dma(DEV, 0x10_0000, true).is_err(), "and the old mapping does not reach it");
}

/// **DMA cannot author code the CPU runs.** A frame a device can write cannot be frozen (made executable-eligible), and a frozen frame cannot be mapped writable
/// into a space. Planted faults: the freeze check dropped; the frozen-frame check dropped.
#[test]
fn a_frame_a_device_can_write_is_never_executable_and_a_frozen_frame_is_never_device_writable() {
    let mut f = fixture();
    let sp = f.k.iospace_create(&f.auth).unwrap();
    let (code, data) = (frame(&mut f), frame(&mut f));
    f.k.iospace_map(&sp, &data, 0x10_0000, true).unwrap();
    assert_eq!(f.k.freeze_frame(&data), Err(MapError::WriteXorExecute), "a device can write it: it cannot become code");
    f.k.iospace_unmap(&sp, 0x10_0000).unwrap();
    assert_eq!(f.k.freeze_frame(&data), Ok(()), "once the device window is gone it can");
    assert_eq!(f.k.freeze_frame(&code), Ok(()));
    assert_eq!(f.k.iospace_map(&sp, &code, 0x20_0000, true), Err(IoError::WriteXorExecute), "code is never device-writable");
    assert_eq!(f.k.iospace_map(&sp, &code, 0x20_0000, false), Ok(()), "but a device may READ it");
}

/// **Destroying a space leaves nothing behind.** Every page is unmapped, every device returns to the DENY state (not pass-through), the space and its capability
/// are dead, and the kernel's mapping count returns to zero. Needs the authority.
/// Planted fault: devices are not detached -> a device keeps a binding to a dead space and this goes RED.
#[test]
fn destroying_a_space_unmaps_everything_and_returns_its_devices_to_deny() {
    let mut f = fixture();
    let sp = f.k.iospace_create(&f.auth).unwrap();
    f.k.iospace_attach_device(&sp, &f.auth, DEV).unwrap();
    let fr = frame(&mut f);
    f.k.iospace_map(&sp, &fr, 0x10_0000, true).unwrap();
    assert_eq!(f.k.iospace_destroy(&sp, &f.auth.attenuate(Rights::READ)), Err(IoError::Denied), "no authority");
    assert_eq!(f.k.iospace_destroy(&sp, &f.auth), Ok(()));
    assert_eq!(f.k.iospace_mapped(&sp), None, "the capability is dead");
    assert_eq!(f.k.iospace_total_mappings(), 0);
    assert_eq!(f.k.iospace_of_device(DEV), None);
    // The BACKEND's own binding is what keeps a device out of the deny state, so it is inspected directly: the kernel's record alone proves nothing about the unit.
    assert_eq!(f.w.borrow().devices.get(&DEV), None, "the backend no longer binds the device to the dead space");
    assert!(f.w.borrow().devices.is_empty(), "and holds no device at all");
    assert!(f.w.borrow_mut().dma(DEV, 0x10_0000, true).is_err(), "the device is denied again");
    assert_eq!(f.k.iospace_map(&sp, &fr, 0x10_0000, true), Err(IoError::Denied), "a destroyed space maps nothing");
    let again = f.k.iospace_create(&f.auth).unwrap();
    assert_eq!(f.k.iospace_attach_device(&again, &f.auth, DEV), Ok(()), "the device can be bound again");
}

/// **The IOMMU backend is the root task's to attach (IOMMU-TITAN-1).** The code that programs an IOMMU can let any device reach any memory, so only the holder of the
/// IOMMU authority may hand the kernel a backend or reach the one attached: the spawn authority, a read-only IOMMU capability, another kernel's authority and an
/// interrupt line's capability are all refused, and the backend stays unattached. The root task holds the authority: the boot names [`IOMMU_OBJECT`] as a boot device,
/// it sits in the root CNode like any other, and `boot_root_task` returns it. A second backend is refused (`Busy`: it would orphan the first one's records).
/// Planted faults: the authority check on attaching dropped; the one-backend check dropped; the authority check on reaching the backend dropped.
#[test]
fn only_the_holder_of_the_iommu_authority_can_attach_or_reach_the_backend_and_the_root_task_holds_it() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.iospace.test.10synt.microkernel.iospace.test.10");
    let w = Rc::new(RefCell::new(World::default()));
    let (_other, foreign, _) = booted(*b"synt.microkernel.iospace.test.11synt.microkernel.iospace.test.11", Rights::WRITE);
    let spawn = k.sealed_spawn_cap(Rights::WRITE);
    let irq = k.sealed_irq_cap(0x10, Rights::WRITE);
    let inert = k.sealed_irq_cap(IOMMU_OBJECT, Rights::READ.union(Rights::WRITE).union(Rights::GRANT)); // the other public Device mint, asked for the IOMMU object
    let mut not_authority = vec![("the spawn authority", spawn), ("another kernel's authority", foreign), ("an interrupt line's capability", irq), ("the public interrupt-line mint asked for the IOMMU object", inert)];
    for (what, cap) in &not_authority {
        assert_eq!(k.attach_iommu(cap, Box::new(Mock(w.clone()))), Err(IoError::Denied), "{what} does not attach a backend");
    }
    assert!(!k.iommu_attached(), "every refusal attached nothing");

    // the root task: the boot names the IOMMU as a device, and the capability is in RootTask::devices and in the boot information
    let boot_devs = [BootDevice { object: 0x10, rights: Rights::READ.union(Rights::WRITE) }, BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }];
    let rt = k.boot_root_task(&[8], &boot_devs, 6).expect("boot");
    assert!(k.boot_info().is_some_and(|i| i.devices.iter().any(|d| d.object == IOMMU_OBJECT)), "the boot information names the IOMMU");
    let auth = rt.devices[1];
    not_authority.push(("a read-only attenuation of the authority", auth.attenuate(Rights::READ)));
    for (what, cap) in &not_authority {
        assert_eq!(k.attach_iommu(cap, Box::new(Mock(w.clone()))), Err(IoError::Denied), "after the boot, {what} still does not attach a backend");
    }
    assert!(!k.iommu_attached());
    assert_eq!(k.attach_iommu(&rt.devices[0], Box::new(Mock(w.clone()))), Err(IoError::Denied), "the root task's OTHER device is not the authority");
    assert!(k.iommu_backend_mut(&auth).is_none(), "nothing is attached yet");
    assert_eq!(k.attach_iommu(&auth, Box::new(Mock(w.clone()))), Ok(()), "the root task's capability attaches it");
    assert_eq!(k.attach_iommu(&auth, Box::new(Mock(w.clone()))), Err(IoError::Busy), "a second backend would orphan the first one's records");
    assert!(k.iommu_backend_mut(&auth).is_some(), "the holder reaches it");
    for (what, cap) in &not_authority {
        assert!(k.iommu_backend_mut(cap).is_none(), "{what} does not reach the attached backend");
    }
    assert!(k.iospace_create(&auth).is_ok(), "and it is the same capability that creates spaces");
}

/// **The IOMMU authority is not a public mint (F10, IOMMU-TITAN-1).** `sealed_iommu_cap` is `pub(crate)`: only `boot_root_task` produces the authority. The other public
/// Device-capability mint, `sealed_irq_cap`, would have minted the identical capability for the IOMMU object, so it strips every right from a reserved authority
/// object: what it returns for `IOMMU_OBJECT` is refused by every IOMMU call, before and after a backend is attached. The source of both is pinned, so a regression
/// that makes the mint public again, or lets the interrupt-line mint through, is convicted here and not only by a reviewer.
/// Planted faults: `sealed_iommu_cap` made `pub`; `sealed_irq_cap` no longer strips the rights of the IOMMU object.
#[test]
fn the_iommu_authority_cannot_be_minted_outside_the_boot() {
    // 1. the interrupt-line mint, asked for the IOMMU object with every right, is inert -- on a kernel with a backend attached, against every IOMMU call
    let mut f = fixture();
    let inert = f.k.sealed_irq_cap(IOMMU_OBJECT, Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT));
    assert_eq!(f.k.iospace_create(&inert), Err(IoError::Denied), "it creates no space");
    assert!(f.k.iommu_backend_mut(&inert).is_none(), "it does not reach the backend");
    let sp = f.k.iospace_create(&f.auth).expect("the boot's capability still does");
    assert_eq!(f.k.iospace_attach_device(&sp, &inert, DEV), Err(IoError::Denied), "it binds no device");
    assert_eq!(f.k.iospace_destroy(&sp, &inert), Err(IoError::Denied), "it destroys no space");
    // while an ordinary interrupt line is unchanged by the strip: the boot still hands the device capabilities it always did
    let line = f.k.sealed_irq_cap(0x10, Rights::READ.union(Rights::WRITE));
    assert!(line.allows(Rights::WRITE), "an interrupt line keeps its rights");
    // 2. the boot description's own capability for the IOMMU object is the genuine one (WRITE kept) and the same object
    let (_k, genuine, _) = booted(*b"synt.microkernel.iospace.test.12synt.microkernel.iospace.test.12", Rights::WRITE);
    assert!(genuine.allows(Rights::WRITE) && genuine.object() == IOMMU_OBJECT, "the boot's capability carries what the boot description named");
    // 3. the source: no public mint of the authority, and the interrupt-line mint strips the reserved object
    let io_src = include_str!("../src/iospace.rs");
    assert!(io_src.contains("pub(crate) fn sealed_iommu_cap"), "the authority is minted only inside the kernel crate");
    assert!(!io_src.contains("pub fn sealed_iommu_cap"), "no public mint of the IOMMU authority");
    let ipc_src = include_str!("../src/ipcx.rs");
    assert!(ipc_src.contains("let Some(object) = irq_line_object(line) else { return self.cap_authority.mint(ObjKind::Device, line, Rights::from_bits_truncate(0)) };"), "the interrupt-line mint strips the rights of any id outside the line range, the IOMMU object included");
}

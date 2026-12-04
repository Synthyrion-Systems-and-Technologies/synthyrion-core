// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B24 -- A GUEST'S ASSIGNED DEVICE REACHES THE GUEST'S MEMORY AND NOTHING ELSE** (KERNEL-VIRT lane, 2026-10-25). The kernel binds an EMPTY IO space to a guest's EPT as its device MIRROR
//! (`ept_bind_iospace`, `vcpu/guestio.rs`): from then on the device can reach exactly the pages the guest's EPT maps, writable only where the guest's mapping is, and only through
//! `ept_map` / `ept_unmap`. HOST evidence over a MOCK IOMMU that models what a device can reach (the same shape as `tests/iospace.rs`); the VT-d / AMD-Vi hardware behind the port is the
//! lower-OS crate's evidence, and the QEMU `intel-iommu` run of a device DMA-ing through a guest domain is NOT done here.
//! The device's reach is observed TWICE: through the mock hardware (`World::dma`, which knows nothing of the kernel's bookkeeping) and through `guest_dma_check`.
//! Each test names the planted faults that turn it RED:
//!   cargo test -p microkernel --test guest_io --features plant_b24_bind_nonempty       (a space that already maps pages becomes a mirror)
//!   cargo test -p microkernel --test guest_io --features plant_b24_direct_map_ok       (a direct map into a guest's IO space is accepted)
//!   cargo test -p microkernel --test guest_io --features plant_b24_unmap_leaves_io     (a guest-unmapped page stays reachable by its device)
//!   cargo test -p microkernel --test guest_io --features plant_b24_destroy_keeps_io    (destroying the guest's EPT leaves its device mapped)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use hypervisor::{Access, Perms};
use microkernel::{BootDevice, DmaFault, GuestIoError, HvError, IoError, IoMmu, Kernel, RetypeKind, RevokeStep, SpaceHandle, IOMMU_OBJECT};

#[derive(Default)]
struct MSpace {
    maps: BTreeMap<u64, (u64, bool)>,
    tlb: BTreeMap<u64, (u64, bool)>,
}

#[derive(Default)]
struct World {
    spaces: BTreeMap<SpaceHandle, MSpace>,
    devices: BTreeMap<u16, SpaceHandle>,
    next: SpaceHandle,
    fail_unmap: bool,
    /// Refuse the Nth `map` call from now on (1 = the next one).
    fail_map_in: Option<usize>,
}

impl World {
    /// One DMA from `dev` to `iova`, as the HARDWARE would see it: the physical address it reaches, or why not. A cached translation is honoured (the stale window `unmap` must close).
    fn dma(&mut self, dev: u16, iova: u64, write: bool) -> Result<u64, &'static str> {
        let h = *self.devices.get(&dev).ok_or("device bound to no space: denied")?;
        let s = self.spaces.get_mut(&h).ok_or("no such space")?;
        let page = iova & !0xFFF;
        if let Some((pa, w)) = s.tlb.get(&page).copied() {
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
        let mut w = self.0.borrow_mut();
        if let Some(n) = w.fail_map_in {
            if n <= 1 {
                w.fail_map_in = None;
                return Err(IoError::Hardware);
            }
            w.fail_map_in = Some(n - 1);
        }
        w.spaces.get_mut(&s).ok_or(IoError::Invalid)?.maps.insert(iova, (pa, write));
        Ok(())
    }
    fn unmap(&mut self, s: SpaceHandle, iova: u64) -> Result<(), IoError> {
        let mut w = self.0.borrow_mut();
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
const DEV_B: u16 = 0x20;

struct Fix {
    k: Kernel,
    w: Rc<RefCell<World>>,
    auth: SealedCap,
    root: SealedCap,
    hv: SealedCap,
}

fn fixture() -> Fix {
    let mut k = Kernel::with_secret(*b"synt.microkernel.guest.io.test.1synt.microkernel.guest.io.test.1");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let rt = k.boot_root_task(&[64], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], 6).expect("boot");
    let (auth, root) = (rt.devices[0], rt.untyped[0]);
    let w = Rc::new(RefCell::new(World::default()));
    k.attach_iommu(&auth, Box::new(Mock(w.clone()))).expect("attach");
    Fix { k, w, auth, root, hv }
}

fn frame(f: &mut Fix) -> SealedCap {
    f.k.retype(&f.root, RetypeKind::Frame, 1).expect("a frame").remove(0)
}

/// A guest: an EPT, an IO space with `dev` attached, bound.
fn guest(f: &mut Fix, dev: u16) -> (SealedCap, SealedCap) {
    let ept = f.k.ept_create(&f.hv).expect("an EPT");
    let sp = f.k.iospace_create(&f.auth).expect("an IO space");
    f.k.iospace_attach_device(&sp, &f.auth, dev).expect("attach the guest's device");
    f.k.ept_bind_iospace(&ept, &sp).expect("bind");
    (ept, sp)
}

fn revoke_all(k: &mut Kernel, ut: &SealedCap) {
    loop {
        match k.revoke_untyped_step(ut, 8).expect("revoke") {
            RevokeStep::Done { .. } => break,
            RevokeStep::More { .. } => {}
        }
    }
}

/// **Binding needs MAP | WRITE on BOTH ends, an EMPTY space, and is one-to-one.** Forged and lesser capabilities, a space that already maps a page, a second space on a guest and a space that is already
/// another guest's are each refused, and a refusal changes nothing. Planted fault (`plant_b24_bind_nonempty`): the empty-space rule is dropped -> the pre-mapped window becomes the guest's -> RED.
#[test]
fn binding_needs_both_capabilities_an_empty_space_and_is_one_to_one() {
    let mut f = fixture();
    let ept = f.k.ept_create(&f.hv).expect("ept");
    let ept2 = f.k.ept_create(&f.hv).expect("ept 2");
    let sp = f.k.iospace_create(&f.auth).expect("space");
    let sp2 = f.k.iospace_create(&f.auth).expect("space 2");
    let other = Kernel::with_secret(*b"synt.microkernel.guest.io.test.2synt.microkernel.guest.io.test.2");
    let forged = other.sealed_hv_cap(Rights::WRITE);
    assert_eq!(f.k.ept_bind_iospace(&ept.attenuate(Rights::READ.union(Rights::MAP)), &sp), Err(GuestIoError::Denied), "no WRITE on the EPT");
    assert_eq!(f.k.ept_bind_iospace(&ept, &sp.attenuate(Rights::READ.union(Rights::MAP))), Err(GuestIoError::Denied), "no WRITE on the space");
    assert_eq!(f.k.ept_bind_iospace(&ept, &sp.attenuate(Rights::READ.union(Rights::WRITE))), Err(GuestIoError::Denied), "no MAP on the space");
    assert_eq!(f.k.ept_bind_iospace(&forged, &sp), Err(GuestIoError::Denied), "a forged EPT capability");
    assert_eq!(f.k.ept_iospace(&ept), Some(None), "every refusal changed nothing");
    // a space that already maps a page (made BEFORE the bind, by the ordinary map) cannot become a mirror
    let fr = frame(&mut f);
    assert_eq!(f.k.iospace_map(&sp2, &fr, 0x5000, true), Ok(()));
    assert_eq!(f.k.ept_bind_iospace(&ept, &sp2), Err(GuestIoError::NotEmpty), "a space that maps a page is not empty");
    assert_eq!(f.k.ept_iospace(&ept), Some(None));
    // one to one
    assert_eq!(f.k.ept_bind_iospace(&ept, &sp), Ok(()));
    let sp3 = f.k.iospace_create(&f.auth).expect("space 3");
    assert_eq!(f.k.ept_bind_iospace(&ept, &sp3), Err(GuestIoError::AlreadyBound), "a guest has one device mirror");
    assert_eq!(f.k.ept_bind_iospace(&ept2, &sp), Err(GuestIoError::AlreadyBound), "a space is one guest's");
}

/// **The device reaches exactly what the guest maps, write only where the guest may write.** Observed through the mock HARDWARE and through `guest_dma_check`, which agree: a read-write guest page is
/// reachable for read and write, a read-only one for read only, an unmapped one not at all, and a device not attached to the guest's space has no path (`NotThisGuest`).
#[test]
fn the_device_reaches_what_the_guest_maps_with_the_guest_write_right() {
    let mut f = fixture();
    let (ept, _sp) = guest(&mut f, DEV);
    let (fa, fb) = (frame(&mut f), frame(&mut f));
    let (pa_a, pa_b) = (f.k.retyped_frame_phys(&fa).unwrap(), f.k.retyped_frame_phys(&fb).unwrap());
    assert_eq!(f.k.ept_map(&ept, 0x10_0000, &fa, Perms::rw()), Ok(()));
    assert_eq!(f.k.ept_map(&ept, 0x20_0000, &fb, Perms::ro()), Ok(()));
    // hardware view
    assert_eq!(f.w.borrow_mut().dma(DEV, 0x10_0008, true).map(|p| p & !0xFFF), Ok(pa_a & !0xFFF));
    assert_eq!(f.w.borrow_mut().dma(DEV, 0x20_0000, false).map(|p| p & !0xFFF), Ok(pa_b & !0xFFF));
    assert!(f.w.borrow_mut().dma(DEV, 0x20_0000, true).is_err(), "the guest maps it read-only: the device cannot write it");
    assert!(f.w.borrow_mut().dma(DEV, 0x30_0000, false).is_err(), "an unmapped guest page is unreachable");
    // kernel view
    assert_eq!(f.k.guest_dma_check(&ept, DEV, 0x10_0008, true).map(|p| p & !0xFFF), Ok(pa_a & !0xFFF));
    assert_eq!(f.k.guest_dma_check(&ept, DEV, 0x20_0000, false).map(|p| p & !0xFFF), Ok(pa_b & !0xFFF));
    assert_eq!(f.k.guest_dma_check(&ept, DEV, 0x20_0000, true), Err(DmaFault::ReadOnly));
    assert_eq!(f.k.guest_dma_check(&ept, DEV, 0x30_0000, false), Err(DmaFault::NotMapped));
    assert_eq!(f.k.guest_dma_check(&ept, DEV_B, 0x10_0000, false), Err(DmaFault::NotThisGuest), "a device that is not this guest's");
    assert_eq!(f.k.guest_dma_check(&ept.attenuate(Rights::MAP), DEV, 0x10_0000, false), Err(DmaFault::Denied), "READ on the EPT is needed to ask");
    assert_eq!(f.k.guest_io_invariant(&ept), Ok(()));
}

/// **The IO space of a guest is a mirror: a direct map or unmap is refused.** Through the sealed forms; the refused map leaves the mock hardware without the page. Planted fault
/// (`plant_b24_direct_map_ok`): the refusal is dropped -> the device is given a page the guest's EPT does not map -> RED.
#[test]
fn a_direct_map_into_a_guests_io_space_is_refused() {
    let mut f = fixture();
    let (ept, sp) = guest(&mut f, DEV);
    let (fa, fb) = (frame(&mut f), frame(&mut f));
    assert_eq!(f.k.iospace_map(&sp, &fa, 0x7000, true), Err(IoError::Denied), "the guest's EPT does not map it");
    assert!(f.w.borrow_mut().dma(DEV, 0x7000, false).is_err(), "and the hardware does not hold it");
    assert_eq!(f.k.ept_map(&ept, 0x7000, &fb, Perms::rw()), Ok(()));
    assert_eq!(f.k.iospace_unmap(&sp, 0x7000), Err(IoError::Denied), "only ept_unmap removes a mirrored page");
    assert!(f.w.borrow_mut().dma(DEV, 0x7000, true).is_ok(), "the mirrored page is still reachable");
    assert_eq!(f.k.guest_io_invariant(&ept), Ok(()));
}

/// **ept_unmap takes the page from the DEVICE first, and a backend refusal keeps BOTH.** After the unmap neither the guest nor the device reaches the page. With the hardware refusing the unmap, the
/// call fails and the guest still maps the page (never "gone from the guest, still reachable by the device"). Planted fault (`plant_b24_unmap_leaves_io`): the IO page is left -> the device still
/// DMAs into a page the guest unmapped -> RED.
#[test]
fn ept_unmap_removes_the_device_first_and_a_refusal_keeps_both() {
    let mut f = fixture();
    let (ept, _sp) = guest(&mut f, DEV);
    let fa = frame(&mut f);
    assert_eq!(f.k.ept_map(&ept, 0x9000, &fa, Perms::rw()), Ok(()));
    assert!(f.w.borrow_mut().dma(DEV, 0x9000, true).is_ok(), "reachable (and now cached in the mock's translation cache)");
    f.w.borrow_mut().fail_unmap = true;
    assert_eq!(f.k.ept_unmap(&ept, 0x9000), Err(HvError::Invalid), "the hardware would not remove the device's page: nothing is removed");
    assert_eq!(f.k.ept_mapped_pages(&ept), Some(1), "the guest still maps it: the device never outlives the guest's mapping");
    assert_eq!(f.k.guest_io_invariant(&ept), Ok(()));
    f.w.borrow_mut().fail_unmap = false;
    assert_eq!(f.k.ept_unmap(&ept, 0x9000), Ok(()));
    assert!(f.w.borrow_mut().dma(DEV, 0x9000, false).is_err(), "the device lost the page (and its cached translation)");
    assert!(f.w.borrow_mut().dma(DEV, 0x9000, true).is_err());
    assert_eq!(f.k.guest_dma_check(&ept, DEV, 0x9000, false), Err(DmaFault::NotMapped));
    assert_eq!(f.k.ept_mapped_pages(&ept), Some(0));
}

/// **A page the IOMMU refuses is not half-mapped.** A mirror map refused by the hardware takes the EPT page back (the guest never has a page its device could not be given); at bind, the EPT's
/// existing pages are mirrored in all-or-none (a refusal on the second leaves the IO space empty and the EPT unbound).
#[test]
fn a_refused_mirror_map_is_not_half_done() {
    let mut f = fixture();
    let (ept, _sp) = guest(&mut f, DEV);
    let (fa, fb) = (frame(&mut f), frame(&mut f));
    f.w.borrow_mut().fail_map_in = Some(1);
    assert_eq!(f.k.ept_map(&ept, 0x4000, &fa, Perms::rw()), Err(HvError::Invalid), "the hardware refused the device's page");
    assert_eq!(f.k.ept_mapped_pages(&ept), Some(0), "so the guest does not keep it either");
    assert_eq!(f.k.ept_map(&ept, 0x4000, &fb, Perms::rw()), Ok(()), "and the retry works");
    // at bind: an EPT that already maps two pages, the second mirror map refused
    let ept2 = f.k.ept_create(&f.hv).expect("ept 2");
    let sp2 = f.k.iospace_create(&f.auth).expect("space 2");
    let (f1, f2) = (frame(&mut f), frame(&mut f));
    assert_eq!(f.k.ept_map(&ept2, 0x1000, &f1, Perms::rw()), Ok(()));
    assert_eq!(f.k.ept_map(&ept2, 0x2000, &f2, Perms::ro()), Ok(()));
    f.w.borrow_mut().fail_map_in = Some(2);
    assert_eq!(f.k.ept_bind_iospace(&ept2, &sp2), Err(GuestIoError::Io(IoError::Hardware)));
    assert_eq!(f.k.iospace_mapped(&sp2), Some(0), "the first mirrored page was taken out again");
    assert_eq!(f.k.ept_iospace(&ept2), Some(None), "and the EPT is not bound");
    assert_eq!(f.k.ept_bind_iospace(&ept2, &sp2), Ok(()), "a clean bind mirrors both existing pages");
    assert_eq!(f.k.iospace_mapped(&sp2), Some(2));
    assert_eq!(f.k.guest_io_invariant(&ept2), Ok(()));
}

/// **Destroying the guest's EPT takes the device's window with it; destroying the IO space leaves the guest's pages.** Planted fault (`plant_b24_destroy_keeps_io`): the EPT dies and its IO
/// space still maps the guest's memory -> RED.
#[test]
fn destroying_the_ept_releases_the_device_and_destroying_the_io_space_unbinds() {
    let mut f = fixture();
    let (ept, sp) = guest(&mut f, DEV);
    let fa = frame(&mut f);
    assert_eq!(f.k.ept_map(&ept, 0xA000, &fa, Perms::rw()), Ok(()));
    assert!(f.w.borrow_mut().dma(DEV, 0xA000, true).is_ok());
    assert_eq!(f.k.ept_destroy(&ept), Ok(()));
    assert_eq!(f.k.iospace_mapped(&sp), Some(0), "the guest is gone: its device mapped nothing");
    assert!(f.w.borrow_mut().dma(DEV, 0xA000, false).is_err(), "and the hardware agrees");
    // a second guest: destroy the IO space, the EPT stays as it was
    let (ept2, sp2) = guest(&mut f, DEV_B);
    let fb = frame(&mut f);
    assert_eq!(f.k.ept_map(&ept2, 0xB000, &fb, Perms::rw()), Ok(()));
    assert_eq!(f.k.iospace_destroy(&sp2, &f.auth), Ok(()));
    assert_eq!(f.k.ept_iospace(&ept2), Some(None), "unbound");
    assert_eq!(f.k.ept_mapped_pages(&ept2), Some(1), "the guest keeps its page");
    assert!(f.w.borrow_mut().dma(DEV_B, 0xB000, false).is_err(), "the device lost its space (deny)");
}

/// **A frame's death takes it from the device AND the guest.** Revoking the region the frame came from leaves neither a mapping in the EPT nor a window in the IO space, and the mirror invariant holds.
#[test]
fn a_dead_frame_leaves_both_the_guest_and_the_device() {
    let mut f = fixture();
    let (ept, sp) = guest(&mut f, DEV);
    let ut2 = f.k.create_root_untyped(8).expect("a frame region");
    let fr = f.k.retype(&ut2, RetypeKind::Frame, 1).expect("frame").remove(0);
    assert_eq!(f.k.ept_map(&ept, 0xC000, &fr, Perms::rw()), Ok(()));
    assert!(f.w.borrow_mut().dma(DEV, 0xC000, true).is_ok());
    revoke_all(&mut f.k, &ut2);
    assert_eq!(f.k.ept_mapped_pages(&ept), Some(0), "the guest lost it");
    assert_eq!(f.k.iospace_mapped(&sp), Some(0), "the device lost it");
    assert!(f.w.borrow_mut().dma(DEV, 0xC000, false).is_err(), "the hardware agrees");
    assert_eq!(f.k.guest_io_invariant(&ept), Ok(()));
}

/// **Two guests cannot reach each other.** Both map guest-physical 0x1000, to different frames; each device reaches its OWN guest's frame only, and `guest_dma_check` against the other guest's EPT says
/// `NotThisGuest`. Destroying one guest leaves the other's device mapping intact.
#[test]
fn two_guests_devices_cannot_reach_each_other() {
    let mut f = fixture();
    let (ea, _sa) = guest(&mut f, DEV);
    let (eb, _sb) = guest(&mut f, DEV_B);
    let (fa, fb) = (frame(&mut f), frame(&mut f));
    let (pa_a, pa_b) = (f.k.retyped_frame_phys(&fa).unwrap(), f.k.retyped_frame_phys(&fb).unwrap());
    assert_eq!(f.k.ept_map(&ea, 0x1000, &fa, Perms::rw()), Ok(()));
    assert_eq!(f.k.ept_map(&eb, 0x1000, &fb, Perms::rw()), Ok(()));
    assert_eq!(f.w.borrow_mut().dma(DEV, 0x1000, true).map(|p| p & !0xFFF), Ok(pa_a & !0xFFF), "guest A's device: guest A's frame");
    assert_eq!(f.w.borrow_mut().dma(DEV_B, 0x1000, true).map(|p| p & !0xFFF), Ok(pa_b & !0xFFF), "guest B's device: guest B's frame");
    assert_ne!(pa_a, pa_b);
    assert_eq!(f.k.guest_dma_check(&eb, DEV, 0x1000, false), Err(DmaFault::NotThisGuest), "A's device against B's guest");
    assert_eq!(f.k.guest_dma_check(&ea, DEV_B, 0x1000, false), Err(DmaFault::NotThisGuest));
    assert_eq!(f.k.ept_destroy(&ea), Ok(()));
    assert!(f.w.borrow_mut().dma(DEV, 0x1000, false).is_err(), "A is gone");
    assert!(f.w.borrow_mut().dma(DEV_B, 0x1000, true).is_ok(), "B is untouched");
    assert_eq!(f.k.guest_io_invariant(&eb), Ok(()));
}

/// **The mirror invariant holds over a long deterministic sequence of operations, and the mock hardware's reach EQUALS the guest's reach on every page of the universe.** 400 steps of map (read-write,
/// read-only), unmap, remap to a different frame, over 12 guest-physical pages; after every step `guest_io_invariant` is `Ok` and, for each page, the device can DMA exactly when the guest maps it (and
/// write exactly when the guest may).
#[test]
fn the_mirror_holds_over_a_long_sequence_of_operations() {
    let mut f = fixture();
    let (ept, _sp) = guest(&mut f, DEV);
    let frames: Vec<SealedCap> = (0..6).map(|_| frame(&mut f)).collect();
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for step in 0..400u32 {
        let page = 0x1000 * (1 + next() % 12);
        match next() % 3 {
            0 => {
                let perms = if next() % 2 == 0 { Perms::rw() } else { Perms::ro() };
                let fr = &frames[(next() % 6) as usize];
                let _ = f.k.ept_map(&ept, page, fr, perms); // AlreadyMapped is a fine answer
            }
            1 => {
                let _ = f.k.ept_unmap(&ept, page);
            }
            _ => {
                let _ = f.k.ept_unmap(&ept, page);
                let _ = f.k.ept_map(&ept, page, &frames[(next() % 6) as usize], Perms::rw());
            }
        }
        assert_eq!(f.k.guest_io_invariant(&ept), Ok(()), "step {step}: the device reaches a page the guest does not");
        for p in 1..=12u64 {
            let g = 0x1000 * p;
            let guest_read = f.k.ept_access(&ept, g, Access::Read).is_ok();
            let guest_write = f.k.ept_access(&ept, g, Access::Write).is_ok();
            assert_eq!(f.w.borrow_mut().dma(DEV, g, false).is_ok(), guest_read, "step {step} page {g:#x}: device read reach differs from the guest's");
            assert_eq!(f.w.borrow_mut().dma(DEV, g, true).is_ok(), guest_write, "step {step} page {g:#x}: device write reach differs from the guest's");
        }
    }
}

/// **EPT-STATE-1: a destroyed EPT no longer names its IO space.** The device-mirror binding is a word of the IO space's own record (`iospace/record.rs`); destroying the EPT clears it, so the space
/// (empty again after the release) can mirror a NEW guest. Planted fault (`plant_ept_destroy_keeps_binding`): the word stays, the dead EPT still "owns" the space, and the new bind is refused
/// `AlreadyBound` -> RED:
///   cargo test -p microkernel --test guest_io --features plant_ept_destroy_keeps_binding
#[test]
fn a_destroyed_ept_leaves_its_io_space_free_for_a_new_guest() {
    let mut f = fixture();
    let (ept, sp) = guest(&mut f, DEV);
    assert_eq!(f.k.ept_destroy(&ept), Ok(()));
    assert_eq!(f.k.iospace_mapped(&sp), Some(0), "the release left the space empty");
    let ept2 = f.k.ept_create(&f.hv).expect("a second EPT");
    assert_eq!(f.k.ept_bind_iospace(&ept2, &sp), Ok(()), "the space no longer names the destroyed EPT, so it can mirror a new guest");
    assert_eq!(f.k.ept_iospace(&ept2).map(|s| s.is_some()), Some(true), "and the new guest sees its space");
}

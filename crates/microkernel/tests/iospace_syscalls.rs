// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **IO SPACES AS SYSTEM CALLS** (F10, lane B0-FS, 2026-10-23; owner ruling IOMMU-TITAN-1). The six rows 93..=98 of the ABI definition (`synthyrion_abi::def::CALLS`) answered by
//! `Kernel::syscall_iospace`: what the decoder accepts, what it refuses and with which status word, and that authority is decided by the capability the call
//! presents (the kernel's typed methods) and not by the decoder. A small mock IOMMU stands behind the port; the real backends are exercised in `synthyrion_kiommu`'s tests.
//!
//! Each test names the planted fault that turns it RED (`90_support/parity/sel4test/plants_f20_iospace.py`; the line carries `SYNTHYRION-PROBE-PLANTED`).

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use synthyrion_abi::def::{self, status, Gate};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::{
    BootDevice, IoCall, IoError, IoMmu, Kernel, RetypeKind, SpaceHandle, IOMMU_OBJECT, SYS_IOSPACE_ATTACH_DEVICE, SYS_IOSPACE_CREATE, SYS_IOSPACE_DESTROY, SYS_IOSPACE_INVALIDATE,
    SYS_IOSPACE_MAP, SYS_IOSPACE_UNMAP,
};

#[derive(Default)]
struct World {
    maps: BTreeMap<(SpaceHandle, u64), (u64, bool)>,
    devices: BTreeMap<u16, SpaceHandle>,
    next: SpaceHandle,
    /// When set `unmap` and `invalidate` fail with `Hardware`.
    stall: bool,
}

struct Mock(Rc<RefCell<World>>);

impl IoMmu for Mock {
    fn create_space(&mut self) -> Result<SpaceHandle, IoError> {
        let mut w = self.0.borrow_mut();
        w.next += 1;
        Ok(w.next)
    }
    fn destroy_space(&mut self, _s: SpaceHandle) -> Result<(), IoError> {
        Ok(())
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
        self.0.borrow_mut().maps.insert((s, iova), (pa, write));
        Ok(())
    }
    fn unmap(&mut self, s: SpaceHandle, iova: u64) -> Result<(), IoError> {
        let mut w = self.0.borrow_mut();
        if w.stall {
            return Err(IoError::Hardware);
        }
        w.maps.remove(&(s, iova)).map(|_| ()).ok_or(IoError::NotMapped)
    }
    fn invalidate(&mut self, _s: SpaceHandle) -> Result<(), IoError> {
        if self.0.borrow().stall {
            return Err(IoError::Hardware);
        }
        Ok(())
    }
    fn as_any(&self) -> &dyn core::any::Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn core::any::Any {
        self
    }
}

const DEV: u64 = 0x18;
const IOVA: u64 = 0x10_0000;

struct Fix {
    k: Kernel,
    w: Rc<RefCell<World>>,
    auth: SealedCap,
    root: SealedCap,
}

/// A kernel booted the only way the IOMMU authority exists (the boot names it as a device), with a backend attached by the holder.
fn fixture() -> Fix {
    fixture_with(*b"synt.microkernel.iospace.sys.001synt.microkernel.iospace.sys.001")
}

fn fixture_with(secret: [u8; 64]) -> Fix {
    let mut k = Kernel::with_secret(secret);
    let rt = k.boot_root_task(&[8], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], 6).expect("boot");
    let w = Rc::new(RefCell::new(World::default()));
    k.attach_iommu(&rt.devices[0], Box::new(Mock(w.clone()))).expect("attached");
    Fix { k, w, auth: rt.devices[0], root: rt.untyped[0] }
}

fn foreign_authority() -> SealedCap {
    let mut k = Kernel::with_secret(*b"synt.microkernel.iospace.sys.002synt.microkernel.iospace.sys.002");
    k.boot_root_task(&[8], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], 6).expect("boot").devices[0]
}

fn call(f: &mut Fix, selector: u32, cap: &SealedCap, arg_cap: Option<&SealedCap>, args: [u64; 4]) -> (u64, Option<SealedCap>) {
    let r = f.k.syscall_iospace(IoCall { selector, cap, arg_cap, args });
    (r.status, r.cap)
}

fn create(f: &mut Fix) -> SealedCap {
    let auth = f.auth;
    let (st, cap) = call(f, SYS_IOSPACE_CREATE, &auth, None, [0; 4]);
    assert_eq!(st, status::OK, "a space is created");
    cap.expect("the new capability comes back for the arch layer to write at out_ptr")
}

fn frame(f: &mut Fix) -> SealedCap {
    f.k.retype(&f.root, RetypeKind::Frame, 1).expect("a frame").remove(0)
}

/// **The ABI definition and the kernel agree on the six rows.** Selectors 93..=98 are the IO-space rows, named as the decoder's constants say, each presenting the
/// capability its row declares; the rows are `Wired` since the gate wiring (the capability address, not the sealed bytes, is what a trap presents; the typed decoder here stays for the sealed forms), and the new status words are in the table. Planted fault: a selector constant
/// of the decoder differs from the definition's row.
#[test]
fn the_abi_rows_and_the_decoder_agree() {
    let rows = [
        (SYS_IOSPACE_CREATE, "iospace_create", "device(IOMMU_OBJECT) WRITE"),
        (SYS_IOSPACE_ATTACH_DEVICE, "iospace_attach_device", "iospace WRITE"),
        (SYS_IOSPACE_MAP, "iospace_map", "iospace MAP"),
        (SYS_IOSPACE_UNMAP, "iospace_unmap", "iospace MAP"),
        (SYS_IOSPACE_INVALIDATE, "iospace_invalidate", "iospace MAP"),
        (SYS_IOSPACE_DESTROY, "iospace_destroy", "iospace WRITE"),
    ];
    for (sel, name, cap) in rows {
        let row = def::by_selector(Gate::Kernel, sel).unwrap_or_else(|| panic!("no row for selector {sel}"));
        assert_eq!(row.name, name, "selector {sel}");
        assert!(row.cap.starts_with(cap), "selector {sel}: the row presents {:?}, the decoder expects {cap:?}", row.cap);
        assert_eq!(def::by_name(Gate::Kernel, name).map(|r| r.selector), Some(sel), "{name} is found by name at the same selector");
    }
    assert_eq!(def::validate(def::CALLS), Ok(()));
    for (n, v) in [("NO_IOMMU", status::NO_IOMMU), ("BUSY", status::BUSY), ("HARDWARE", status::HARDWARE)] {
        assert!(def::STATUS_WORDS.contains(&(n, v)), "{n} is in the status table");
    }
}

/// **One status word per cause.** `IoError::status` maps every refusal to its own word of the table; no two causes share a word. Planted fault: a conflict is reported as
/// a malformed request.
#[test]
fn every_refusal_has_its_own_status_word() {
    let all = [
        (IoError::NoIommu, status::NO_IOMMU),
        (IoError::Denied, status::DENIED),
        (IoError::Invalid, status::INVALID),
        (IoError::Conflict, status::ALREADY_MAPPED),
        (IoError::NotMapped, status::UNMAPPED),
        (IoError::Busy, status::BUSY),
        (IoError::WriteXorExecute, status::WRITE_EXECUTE),
        (IoError::Exhausted, status::EXHAUSTED),
        (IoError::Hardware, status::HARDWARE),
    ];
    let mut seen = Vec::new();
    for (e, word) in all {
        assert_eq!(e.status(), word, "{e:?}");
        assert!(!seen.contains(&word), "{e:?} shares its status word with another cause");
        seen.push(word);
    }
}

/// **The whole life of a space through the system calls alone.** Create, bind a device, map a frame (the physical address comes from the frame object), the device
/// reaches it, unmap, invalidate, destroy. Planted fault: the decoder routes `iospace_unmap` to `invalidate` (the page stays mapped).
#[test]
fn a_space_lives_its_whole_life_through_the_system_calls() {
    let mut f = fixture();
    let (auth, space, fr) = (f.auth, create(&mut f), frame(&mut f));
    let pa = f.k.retyped_frame_phys(&fr).expect("its address");
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &space, Some(&auth), [DEV, 0, 0, 0]).0, status::OK);
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&fr), [IOVA, 0, 1, 0]).0, status::OK);
    assert_eq!(f.w.borrow().maps.get(&(1, IOVA)), Some(&(pa, true)), "the backend was given the frame's address and the write flag");
    assert_eq!(f.w.borrow().devices.get(&(DEV as u16)), Some(&1), "the device is bound to the space");
    assert_eq!(call(&mut f, SYS_IOSPACE_INVALIDATE, &space, None, [0; 4]).0, status::OK);
    assert_eq!(call(&mut f, SYS_IOSPACE_UNMAP, &space, None, [IOVA, 0, 0, 0]).0, status::OK);
    assert!(f.w.borrow().maps.is_empty(), "the page is gone");
    assert_eq!(call(&mut f, SYS_IOSPACE_UNMAP, &space, None, [IOVA, 0, 0, 0]).0, status::UNMAPPED, "a second unmap says so");
    assert_eq!(call(&mut f, SYS_IOSPACE_DESTROY, &space, Some(&auth), [0; 4]).0, status::OK);
    assert!(f.w.borrow().devices.is_empty(), "the device went back to deny");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&fr), [IOVA, 0, 0, 0]).0, status::DENIED, "a destroyed space maps nothing");
}

/// **Selectors that are not IO-space calls are refused, never dispatched as another call.** An unknown selector, a row of another call (`retype`, 48), the selector
/// just below and just above the six. Planted fault: the decoder accepts any selector as `iospace_map`.
#[test]
fn a_selector_that_is_not_an_io_space_call_is_invalid() {
    let mut f = fixture();
    let (auth, space, fr) = (f.auth, create(&mut f), frame(&mut f));
    for sel in [0u32, 48, 92, 99, 1000, u32::MAX] {
        assert_eq!(call(&mut f, sel, &space, Some(&fr), [IOVA, 0, 0, 0]).0, status::INVALID, "selector {sel}");
        assert_eq!(call(&mut f, sel, &auth, None, [0; 4]).0, status::INVALID, "selector {sel} with the authority");
    }
    assert!(f.w.borrow().maps.is_empty(), "nothing was mapped by any of them");
}

/// **`iospace_create`: the presented capability must be the IOMMU authority.** A forged (another kernel's), under-righted (READ), wrong-kind (the spawn authority, an
/// interrupt line) or space capability is `DENIED` and creates nothing; with no backend attached the answer is `NO_IOMMU`. Planted fault: the decoder creates a space
/// without consulting the capability.
#[test]
fn iospace_create_needs_the_iommu_authority() {
    let mut f = fixture();
    let (foreign, read_only, spawn, irq) = (foreign_authority(), f.auth.attenuate(Rights::READ), f.k.sealed_spawn_cap(Rights::WRITE), f.k.sealed_irq_cap(0x10, Rights::WRITE));
    let space = create(&mut f);
    for (what, cap) in [("another kernel's authority", foreign), ("a READ-only attenuation", read_only), ("the spawn authority", spawn), ("an interrupt line", irq), ("an IO-space capability", space)] {
        let (st, made) = call(&mut f, SYS_IOSPACE_CREATE, &cap, None, [0; 4]);
        assert_eq!((st, made), (status::DENIED, None), "{what}");
    }
    assert_eq!(f.w.borrow().next, 1, "only the one legitimate space reached the backend");
    // no backend attached: nowhere to send it
    let mut k = Kernel::with_secret(*b"synt.microkernel.iospace.sys.003synt.microkernel.iospace.sys.003");
    let rt = k.boot_root_task(&[8], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], 6).expect("boot");
    let r = k.syscall_iospace(IoCall { selector: SYS_IOSPACE_CREATE, cap: &rt.devices[0], arg_cap: None, args: [0; 4] });
    assert_eq!(r.status, status::NO_IOMMU);
}

/// **`iospace_attach_device`: the space capability needs WRITE, the IOMMU authority must be presented, and the device word is a bus/devfn.** A missing authority is
/// `INVALID`; a space capability presented as the authority, a READ-only space capability and a forged space are `DENIED`; a `devid` above 0xFFFF is `INVALID` and
/// binds nothing (it is not truncated onto device `devid & 0xFFFF`); a device already in a space is `BUSY`. Planted faults: a missing authority falls back to the
/// presented capability; the `devid` range check dropped.
#[test]
fn iospace_attach_device_is_refused_for_every_wrong_capability_and_word() {
    let mut f = fixture();
    let (auth, space, other) = (f.auth, create(&mut f), create(&mut f));
    let read_only = space.attenuate(Rights::READ);
    let foreign_space = {
        let mut g = fixture_with(*b"synt.microkernel.iospace.sys.004synt.microkernel.iospace.sys.004");
        create(&mut g)
    };
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &space, None, [DEV, 0, 0, 0]).0, status::INVALID, "no authority presented");
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &space, Some(&space), [DEV, 0, 0, 0]).0, status::DENIED, "a space capability is not the authority");
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &read_only, Some(&auth), [DEV, 0, 0, 0]).0, status::DENIED, "the space capability needs WRITE");
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &foreign_space, Some(&auth), [DEV, 0, 0, 0]).0, status::DENIED, "another kernel's space");
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &auth, Some(&auth), [DEV, 0, 0, 0]).0, status::DENIED, "the authority is not a space");
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &space, Some(&auth.attenuate(Rights::READ)), [DEV, 0, 0, 0]).0, status::DENIED, "a READ-only authority");
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &space, Some(&auth), [0x1_0000 | DEV, 0, 0, 0]).0, status::INVALID, "a devid above 0xFFFF");
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &space, Some(&auth), [u64::MAX, 0, 0, 0]).0, status::INVALID, "the largest word");
    assert!(f.w.borrow().devices.is_empty(), "none of those bound anything, and nothing was truncated onto device 0x18");
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &space, Some(&auth), [DEV, 0, 0, 0]).0, status::OK);
    assert_eq!(call(&mut f, SYS_IOSPACE_ATTACH_DEVICE, &other, Some(&auth), [DEV, 0, 0, 0]).0, status::BUSY, "a device is in one space");
}

/// **`iospace_map`: the space capability needs MAP, the frame capability must name a frame and carry MAP (and WRITE for a writable mapping), the write word is 0 or 1.**
/// A missing frame capability is `INVALID`; an untyped, a space, a READ-only frame (writable request), a forged space are `DENIED`; a `write` of 2 is `INVALID`; a taken
/// IOVA is `ALREADY_MAPPED`, an unaligned or out-of-range one `INVALID`, a writable mapping of a frozen frame `WRITE_EXECUTE`. Nothing reaches the backend on a refusal.
/// Planted faults: a missing frame capability falls back to the presented capability; any non-zero `write` word means writable.
#[test]
fn iospace_map_is_refused_for_every_wrong_capability_and_word() {
    let mut f = fixture();
    let (space, fr, fr2) = (create(&mut f), frame(&mut f), frame(&mut f));
    let (root, read_only_space) = (f.root, space.attenuate(Rights::READ));
    let read_only_frame = fr.attenuate(Rights::READ.union(Rights::MAP));
    let foreign_space = {
        let mut g = fixture_with(*b"synt.microkernel.iospace.sys.004synt.microkernel.iospace.sys.004");
        create(&mut g)
    };
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, None, [IOVA, 0, 0, 0]).0, status::INVALID, "no frame capability");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&root), [IOVA, 0, 0, 0]).0, status::DENIED, "an untyped region is not a frame");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&space), [IOVA, 0, 0, 0]).0, status::DENIED, "a space is not a frame");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &read_only_space, Some(&fr), [IOVA, 0, 0, 0]).0, status::DENIED, "the space capability needs MAP");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &foreign_space, Some(&fr), [IOVA, 0, 0, 0]).0, status::DENIED, "another kernel's space");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&read_only_frame), [IOVA, 0, 1, 0]).0, status::DENIED, "a writable mapping needs WRITE on the frame capability");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&fr), [IOVA, 0, 2, 0]).0, status::INVALID, "write = 2");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&fr), [IOVA, 0, u64::MAX, 0]).0, status::INVALID, "write = the largest word");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&fr), [IOVA + 1, 0, 0, 0]).0, status::INVALID, "unaligned");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&fr), [1 << 48, 0, 0, 0]).0, status::INVALID, "beyond 2^48");
    assert!(f.w.borrow().maps.is_empty(), "no refusal reached the backend");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&read_only_frame), [IOVA, 0, 0, 0]).0, status::OK, "a read-only frame capability still gives a READ mapping");
    assert_eq!(f.w.borrow().maps.get(&(1, IOVA)).map(|m| m.1), Some(false), "and the backend was told read-only");
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&fr), [IOVA, 0, 1, 0]).0, status::ALREADY_MAPPED, "the iova is taken");
    assert_eq!(f.k.freeze_frame(&fr2), Ok(()));
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&fr2), [IOVA + 0x1000, 0, 1, 0]).0, status::WRITE_EXECUTE, "a frozen frame is never device-writable");
}

/// **`iospace_unmap` and `iospace_invalidate`: the space capability needs MAP; a backend that did not answer is `HARDWARE` and the kernel's record is kept.** A
/// READ-only, forged, wrong-kind capability is `DENIED`. Planted fault: a backend failure is reported as success.
#[test]
fn iospace_unmap_and_invalidate_are_refused_for_every_wrong_capability_and_report_the_unit() {
    let mut f = fixture();
    let (auth, space, fr) = (f.auth, create(&mut f), frame(&mut f));
    assert_eq!(call(&mut f, SYS_IOSPACE_MAP, &space, Some(&fr), [IOVA, 0, 1, 0]).0, status::OK);
    let (read_only, foreign) = (space.attenuate(Rights::READ), foreign_authority());
    for sel in [SYS_IOSPACE_UNMAP, SYS_IOSPACE_INVALIDATE] {
        assert_eq!(call(&mut f, sel, &read_only, None, [IOVA, 0, 0, 0]).0, status::DENIED, "selector {sel}: READ-only space capability");
        assert_eq!(call(&mut f, sel, &foreign, None, [IOVA, 0, 0, 0]).0, status::DENIED, "selector {sel}: another kernel's capability");
        assert_eq!(call(&mut f, sel, &auth, None, [IOVA, 0, 0, 0]).0, status::DENIED, "selector {sel}: the IOMMU authority is not a space");
    }
    assert_eq!(f.w.borrow().maps.len(), 1, "no refusal touched the mapping");
    f.w.borrow_mut().stall = true;
    assert_eq!(call(&mut f, SYS_IOSPACE_UNMAP, &space, None, [IOVA, 0, 0, 0]).0, status::HARDWARE, "the unit did not answer");
    assert_eq!(call(&mut f, SYS_IOSPACE_INVALIDATE, &space, None, [0; 4]).0, status::HARDWARE);
    assert_eq!(f.k.iospace_mapped(&space), Some(1), "the kernel still accounts for a page the hardware may reach");
    f.w.borrow_mut().stall = false;
    assert_eq!(call(&mut f, SYS_IOSPACE_UNMAP, &space, None, [IOVA, 0, 0, 0]).0, status::OK, "and the retry finishes it");
}

/// **`iospace_destroy`: the space capability needs WRITE and the IOMMU authority must be presented.** A missing authority is `INVALID`; a space capability presented
/// as the authority, a READ-only space capability, a READ-only authority are `DENIED`, and the space is still alive after each refusal. Planted fault: a missing
/// authority falls back to the presented capability.
#[test]
fn iospace_destroy_is_refused_for_every_wrong_capability() {
    let mut f = fixture();
    let (auth, space) = (f.auth, create(&mut f));
    assert_eq!(call(&mut f, SYS_IOSPACE_DESTROY, &space, None, [0; 4]).0, status::INVALID, "no authority presented");
    assert_eq!(call(&mut f, SYS_IOSPACE_DESTROY, &space, Some(&space), [0; 4]).0, status::DENIED, "a space capability is not the authority");
    assert_eq!(call(&mut f, SYS_IOSPACE_DESTROY, &space.attenuate(Rights::READ), Some(&auth), [0; 4]).0, status::DENIED, "the space capability needs WRITE");
    assert_eq!(call(&mut f, SYS_IOSPACE_DESTROY, &space, Some(&auth.attenuate(Rights::READ)), [0; 4]).0, status::DENIED, "a READ-only authority");
    assert_eq!(call(&mut f, SYS_IOSPACE_DESTROY, &space, Some(&foreign_authority()), [0; 4]).0, status::DENIED, "another kernel's authority");
    assert_eq!(f.k.iospace_mapped(&space), Some(0), "the space is still alive after every refusal");
    assert_eq!(call(&mut f, SYS_IOSPACE_DESTROY, &space, Some(&auth), [0; 4]).0, status::OK);
    assert_eq!(f.k.iospace_mapped(&space), None, "and gone after the one that was allowed");
}

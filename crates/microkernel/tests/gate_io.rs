// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The I/O-port rows (110-113, F19) and the IO-space rows (93-98, F20) THROUGH THE KERNEL GATE** (lane KERNEL-IOMMU, 2026-10-25). A ring-3 program reaches these rows with `rdi` = the
//! capability's address in its own CSpace and `r9` = the depth; the capabilities a call needs besides the presented one (the IOMMU authority, the frame) are addresses too, and a capability
//! a call CREATES is installed in a slot the caller names. These tests drive `Kernel::kernel_gate` / `serve` with that register image, in the shape the ring-3 gate test uses, and check the
//! answer: the status word, the value, and what the caller does next (`After::Return`, or `After::Port` for an allowed port access, which the ARCH layer performs).
//!
//! Strength: HOST-TESTED against a call-counting mock IOMMU backend (the real ones are `titan/synthyrion_kiommu`); the port instruction itself is the arch layer's (`gate_scene.rs`).
//! Each test names the planted faults that turn it RED (`90_support/parity/sel4test/plants_gate_io.py`; the line carries `SYNTHYRION-PROBE-PLANTED`).
#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::rc::Rc;

use synthyrion_abi::def::{self, status, Gate};
use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{ring_ok, After, BootDevice, GateCall, IoError, IoMmu, Kernel, PortAccess, RetypeKind, SpaceHandle, UserMem, IOMMU_OBJECT, IOPORT_CONTROL_OBJECT, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, WIRED};

const DEPTH: u64 = 6;
/// Slots of the root task's CNode (6 bits): the boot put the untyped region at 5, then the devices in the order they were named.
const S_UT: u64 = SLOT_FIRST_UNTYPED as u64;
const S_IOMMU: u64 = S_UT + 1;
const S_PORTCTL: u64 = S_UT + 2;

struct Nomem;

impl UserMem for Nomem {
    fn read(&self, _addr: u64, _out: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, _addr: u64, _data: &[u8]) -> bool {
        false
    }
}

#[derive(Default)]
struct Calls {
    creates: usize,
    attaches: usize,
    maps: usize,
    unmaps: usize,
    invalidates: usize,
    destroys: usize,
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
    fn attach_device(&mut self, _s: SpaceHandle, _d: u16) -> Result<(), IoError> {
        self.0.borrow_mut().attaches += 1;
        Ok(())
    }
    fn detach_device(&mut self, _s: SpaceHandle, _d: u16) -> Result<(), IoError> {
        Ok(())
    }
    fn map(&mut self, _s: SpaceHandle, _i: u64, _pa: u64, _w: bool) -> Result<(), IoError> {
        self.0.borrow_mut().maps += 1;
        Ok(())
    }
    fn unmap(&mut self, _s: SpaceHandle, _i: u64) -> Result<(), IoError> {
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

struct World {
    k: Kernel,
    t: u64,
    calls: Rc<RefCell<Calls>>,
    next: u64,
}

/// A booted root task holding the IOMMU authority (slot 6) and the IOPortControl (slot 7), its CSpace bound, the mock backend attached when `backend`.
fn world(backend: bool) -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.io.tests.1synt.microkernel.gate.io.tests.1");
    let rt = k
        .boot_root_task(&[64], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }, BootDevice { object: IOPORT_CONTROL_OBJECT, rights: Rights::WRITE }], DEPTH as u8)
        .expect("boot");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    let calls = Rc::new(RefCell::new(Calls::default()));
    if backend {
        k.attach_iommu(&rt.devices[0], Box::new(Mock(calls.clone()))).expect("attach");
    }
    World { k, t: rt.info.root_task, calls, next: rt.info.first_free as u64 }
}

impl World {
    fn slot(&mut self) -> u64 {
        let s = self.next;
        self.next += 1;
        s
    }

    fn gate(&mut self, selector: u64, cptr: u64, args: [u64; 4]) -> (u64, u64, After) {
        self.gate_at(selector, cptr, DEPTH, args)
    }

    fn gate_at(&mut self, selector: u64, cptr: u64, depth: u64, args: [u64; 4]) -> (u64, u64, After) {
        let g = self.k.kernel_gate(self.t, GateCall { selector, cptr, depth, args }, &mut Nomem);
        (g.status, g.value, g.after)
    }

    fn frame(&mut self) -> u64 {
        let s = self.slot();
        assert_eq!(self.k.cs_retype(self.t, (S_UT, DEPTH as u8), RetypeKind::Frame, 1, (SLOT_ROOT_CNODE as u64, DEPTH as u8), s as usize), Ok(()));
        s
    }
}

const RW: u64 = 3; // Rights::READ | Rights::WRITE as the gate's rights word
const R_ONLY: u64 = 1;

/// **The four I/O-port rows through the gate.** `ioport_issue` installs the new capability in the slot the caller names (a child of the control's slot); `ioport_in` / `ioport_out` answer OK
/// with `After::Port(access)` and the value 0 (the ARCH layer performs the access), and every refusal returns to the caller with NO access: a width that is not 1/2/4, a port or a value that is
/// not a port or a value (never truncated), a port outside the range, a missing right, an empty slot, a capability of another kind, a depth the CSpace cannot satisfy, a revoked capability.
/// `ioport_revoke` kills the capability in every copy. Rows 111 and 112 are not ring-eligible, 110 and 113 are.
/// Planted faults: an allowed access returned as `After::Return`; a refusal that carries an access; the port or width truncated; the rights word not checked; a lookup failure answered as DENIED;
/// the depth check dropped; the control's kind not checked.
#[test]
fn the_io_port_rows_through_the_gate_return_the_access_for_the_arch_layer_and_refuse_with_none() {
    let mut w = world(false);
    let dest = w.slot();
    assert_eq!(w.gate(110, S_PORTCTL, [0x1000, 0x100F, RW, dest]), (st::OK, 0, After::Return), "issue");
    let v = w.k.cs_lookup(w.t, dest, DEPTH as u8).unwrap().expect("the IOPort capability was installed in the slot the caller named");
    assert_eq!((v.kind, v.rights), (ObjKind::Device, Rights::READ.union(Rights::WRITE)));
    // the allowed accesses: OK, value 0, and the access for the arch layer
    assert_eq!(w.gate(111, dest, [0x1001, 2, 0, 0]), (st::OK, 0, After::Port(PortAccess { port: 0x1001, width: 2, write: None })));
    assert_eq!(w.gate(112, dest, [0x1002, 1, 0x7F, 0]), (st::OK, 0, After::Port(PortAccess { port: 0x1002, width: 1, write: Some(0x7F) })));
    assert_eq!(w.gate(111, dest, [0x100C, 4, 0, 0]), (st::OK, 0, After::Port(PortAccess { port: 0x100C, width: 4, write: None })), "the last four bytes of the range");
    // every refusal returns to the caller with no access
    for (what, got, want) in [
        ("width 3", w.gate(111, dest, [0x1001, 3, 0, 0]), st::INVALID),
        ("width 0x101 is not truncated onto 1", w.gate(111, dest, [0x1001, 0x101, 0, 0]), st::INVALID),
        ("port 0x1_1001 is not truncated onto 0x1001", w.gate(111, dest, [0x1_1001, 1, 0, 0]), st::INVALID),
        ("a port above the range", w.gate(111, dest, [0x1010, 1, 0, 0]), st::DENIED),
        ("an access that runs past the range", w.gate(111, dest, [0x100D, 4, 0, 0]), st::DENIED),
        ("a value wider than the width", w.gate(112, dest, [0x1002, 1, 0x100, 0]), st::INVALID),
        ("a value above 32 bits", w.gate(112, dest, [0x1002, 4, 0x1_0000_0000, 0]), st::INVALID),
    ] {
        assert_eq!((got.0, got.1, got.2), (want, 0, After::Return), "{what}");
    }
    // a read-only copy cannot `out` and can still `in`
    let ro = w.slot();
    assert_eq!(w.gate(61, ro, [dest, R_ONLY, 0, 0]).0, st::OK, "cnode_copy of the capability with READ only");
    assert_eq!(w.gate(112, ro, [0x1002, 1, 1, 0]), (st::DENIED, 0, After::Return), "no WRITE");
    assert!(matches!(w.gate(111, ro, [0x1002, 1, 0, 0]).2, After::Port(_)), "READ is enough for an `in`");
    // wrong capabilities: an empty slot, a Memory capability, the control (not an IOPort), the IOPort (not a control)
    let empty = w.slot();
    assert_eq!(w.gate(111, empty, [0x1001, 1, 0, 0]), (st::LOOKUP, 0, After::Return), "an empty slot");
    assert_eq!(w.gate(111, S_UT, [0x1001, 1, 0, 0]), (st::DENIED, 0, After::Return), "a Memory capability");
    assert_eq!(w.gate(111, S_PORTCTL, [0x1001, 1, 0, 0]), (st::DENIED, 0, After::Return), "the control is not an IOPort");
    let d2 = w.slot();
    assert_eq!(w.gate(110, dest, [0x2000, 0x200F, RW, d2]), (st::DENIED, 0, After::Return), "an IOPort cannot issue");
    assert_eq!(w.gate_at(111, dest, 0, [0x1001, 1, 0, 0]), (st::INVALID, 0, After::Return), "depth 0");
    assert_eq!(w.gate_at(111, dest, 65, [0x1001, 1, 0, 0]), (st::INVALID, 0, After::Return), "depth 65");
    assert_eq!(w.gate_at(111, dest, DEPTH + 256, [0x1001, 1, 0, 0]), (st::INVALID, 0, After::Return), "depth 262 would wrap to 6 in a u8: refused, never truncated onto the real depth");
    assert_eq!(w.gate_at(111, dest, DEPTH + (1 << 32), [0x1001, 1, 0, 0]), (st::INVALID, 0, After::Return), "a depth above 32 bits is refused too");
    assert_eq!(w.gate_at(111, 0xFFFF_FFFF, 8, [0x1001, 1, 0, 0]).0, st::INVALID, "an address that does not resolve at that depth");
    // issue's own refusals
    let d3 = w.slot();
    assert_eq!(w.gate(110, S_PORTCTL, [0x1008, 0x1010, RW, d3]), (status::BUSY, 0, After::Return), "an overlap is BUSY");
    assert_eq!(w.gate(110, S_PORTCTL, [0xCF8, 0xCF9, RW, d3]), (st::DENIED, 0, After::Return), "a never-grantable port");
    assert_eq!(w.gate(110, S_PORTCTL, [0x1_2000, 0x1_200F, RW, d3]), (st::INVALID, 0, After::Return), "first/last above 0xFFFF");
    assert_eq!(w.gate(110, S_PORTCTL, [0x2000, 0x1_200F, RW, d3]), (st::INVALID, 0, After::Return), "last above 0xFFFF with a valid first: not truncated onto 0x200F");
    assert_eq!(w.gate(110, S_PORTCTL, [0x1_2000, 0x200F, RW, d3]), (st::INVALID, 0, After::Return), "first above 0xFFFF with a valid last: not truncated onto 0x2000");
    assert_eq!(w.gate(110, S_PORTCTL, [0x2000, 0x1000, RW, d3]), (st::INVALID, 0, After::Return), "last < first");
    assert_eq!(w.gate(110, S_PORTCTL, [0x2000, 0x200F, 0xF0, d3]).0, st::INVALID, "a rights word with bits that are not rights");
    assert_eq!(w.gate(110, S_PORTCTL, [0x2000, 0x200F, 4, d3]).0, st::INVALID, "a right that is neither READ nor WRITE");
    assert_eq!(w.gate(110, S_PORTCTL, [0x2000, 0x200F, RW, dest]).0, st::ALREADY_MAPPED, "an occupied destination");
    assert!(w.k.cs_lookup(w.t, d3, DEPTH as u8).unwrap().is_none(), "no refused issue installed anything");
    // revoke: the capability dies in every copy
    assert_eq!(w.gate(113, dest, [0x1003, 0, 0, 0]).0, st::DENIED, "an IOPort cannot revoke");
    assert_eq!(w.gate(113, S_PORTCTL, [0x1_1003, 0, 0, 0]).0, st::INVALID, "port above 0xFFFF");
    assert_eq!(w.gate(113, S_PORTCTL, [0x1800, 0, 0, 0]).0, st::INVALID, "a port in no live range");
    assert_eq!(w.gate(113, S_PORTCTL, [0x1003, 0, 0, 0]), (st::OK, 0, After::Return));
    for c in [dest, ro] {
        assert_eq!(w.gate(111, c, [0x1001, 1, 0, 0]), (st::INVALID, 0, After::Return), "the revoked capability, slot {c}");
    }
    // the ring: an `in`/`out` needs the arch layer, issue and revoke do not
    assert!(!ring_ok(111) && !ring_ok(112), "a ring entry cannot carry a port access");
    assert!(ring_ok(110) && ring_ok(113));
}

/// **The six IO-space rows through the gate.** Create installs the space capability in the slot the caller names as a child of the authority's slot and asks the backend for NOTHING when the
/// destination is refused; attach/destroy need the IOMMU authority as a capability in the caller's CSpace; map takes the frame as a CAPABILITY ADDRESS, `write` is 0 or 1 (never "anything
/// non-zero"), `devid` is never truncated; the statuses are the definition's (NO_IOMMU 14, BUSY 15, ALREADY_MAPPED 6, UNMAPPED 9); a lookup failure is the gate's LOOKUP; a destroyed
/// space is dead through every address. Rows 93-98 are all ring-eligible (they always return to the caller).
/// Planted faults: `devid` truncated; `write` accepted as any non-zero word; a lookup failure answered as DENIED; the frame resolved from the space address; the authority not required for destroy.
#[test]
fn the_io_space_rows_through_the_gate_use_capability_addresses_and_the_definitions_status_words() {
    // no backend: every call is NO_IOMMU, nothing is created
    let mut bare = world(false);
    let d = bare.slot();
    assert_eq!(bare.gate(93, S_IOMMU, [d, 0, 0, 0]), (status::NO_IOMMU, 0, After::Return), "no backend attached");
    assert!(bare.k.cs_lookup(bare.t, d, DEPTH as u8).unwrap().is_none());

    let mut w = world(true);
    let space = w.slot();
    // the authority must be the IOMMU authority: the root CNode, the IOPort control and an empty slot are not
    assert_eq!(w.gate(93, SLOT_ROOT_CNODE as u64, [space, 0, 0, 0]).0, st::DENIED, "the root CNode is not the authority");
    assert_eq!(w.gate(93, S_PORTCTL, [space, 0, 0, 0]).0, st::DENIED, "the IOPort control is not the IOMMU authority");
    let empty = w.slot();
    assert_eq!(w.gate(93, empty, [space, 0, 0, 0]).0, st::LOOKUP, "an empty slot");
    assert_eq!(w.gate(93, S_IOMMU, [S_UT, 0, 0, 0]).0, st::ALREADY_MAPPED, "an occupied destination");
    assert_eq!(w.calls.borrow().creates, 0, "ATOMIC: no refusal asked the backend for a space");
    assert_eq!(w.gate(93, S_IOMMU, [space, 0, 0, 0]), (st::OK, 0, After::Return));
    let v = w.k.cs_lookup(w.t, space, DEPTH as u8).unwrap().expect("installed");
    assert_eq!((v.kind, v.rights), (ObjKind::Device, Rights::READ.union(Rights::WRITE).union(Rights::MAP)));
    assert_eq!(w.calls.borrow().creates, 1);
    // attach: devid is never truncated; the authority is an address; the space needs WRITE
    assert_eq!(w.gate(94, space, [0x1_0018, S_IOMMU, 0, 0]), (st::INVALID, 0, After::Return), "devid 0x10018 is not 0x0018");
    assert_eq!(w.gate(94, space, [0x18, space, 0, 0]).0, st::DENIED, "a space is not the authority");
    assert_eq!(w.gate(94, S_IOMMU, [0x18, S_IOMMU, 0, 0]).0, st::DENIED, "the authority is not a space");
    assert_eq!(w.calls.borrow().attaches, 0);
    assert_eq!(w.gate(94, space, [0x18, S_IOMMU, 0, 0]), (st::OK, 0, After::Return));
    assert_eq!(w.gate(94, space, [0x18, S_IOMMU, 0, 0]), (status::BUSY, 0, After::Return), "a device is in one space");
    // map: the frame is an address; write is 0 or 1
    let fr = w.frame();
    assert_eq!(w.gate(95, space, [0x10_0000, fr, 2, 0]), (st::INVALID, 0, After::Return), "write = 2 is not a flag");
    assert_eq!(w.gate(95, space, [0x10_0001, fr, 1, 0]).0, st::INVALID, "unaligned");
    assert_eq!(w.gate(95, space, [0x10_0000, S_IOMMU, 1, 0]).0, st::DENIED, "an authority is not a frame");
    assert_eq!(w.gate(95, space, [0x10_0000, empty, 1, 0]).0, st::LOOKUP, "an empty frame slot");
    assert_eq!(w.calls.borrow().maps, 0, "no refusal reached the backend");
    assert_eq!(w.gate(95, space, [0x10_0000, fr, 1, 0]), (st::OK, 0, After::Return));
    assert_eq!(w.gate(95, space, [0x10_0000, fr, 0, 0]), (st::ALREADY_MAPPED, 0, After::Return), "the address is taken");
    assert_eq!(w.k.iospace_total_mappings(), 1);
    // unmap, invalidate
    assert_eq!(w.gate(96, space, [0x20_0000, 0, 0, 0]), (status::UNMAPPED, 0, After::Return), "nothing mapped there");
    assert_eq!(w.gate(96, space, [0x10_0000, 0, 0, 0]), (st::OK, 0, After::Return));
    assert_eq!(w.gate(97, space, [0; 4]), (st::OK, 0, After::Return));
    assert_eq!((w.calls.borrow().unmaps, w.calls.borrow().invalidates), (1, 1));
    // destroy needs the authority; afterwards the space is dead through its address
    assert_eq!(w.gate(98, space, [space, 0, 0, 0]).0, st::DENIED, "a space is not the authority");
    assert_eq!(w.calls.borrow().destroys, 0);
    assert_eq!(w.gate(98, space, [S_IOMMU, 0, 0, 0]), (st::OK, 0, After::Return));
    assert_eq!(w.calls.borrow().destroys, 1);
    assert_eq!(w.gate(95, space, [0x10_0000, fr, 1, 0]).0, st::DENIED, "the space capability is dead");
    assert_eq!(w.gate(97, space, [0; 4]).0, st::DENIED);
    for s in 93..=98u32 {
        assert!(ring_ok(s), "selector {s} always returns to the caller and may be carried by a ring");
    }
    assert_eq!(w.gate_at(96, space, 0, [0; 4]).0, st::INVALID, "depth 0");
}

/// **The ten rows are WIRED, are rows of the definition marked Wired, and nothing else changed:** the dispatcher serves exactly the selectors the definition marks Wired (the definition's own test
/// pins the same), the ten selectors are in `WIRED`, and an unserved neighbour (119, 122: free selectors) still answers NOT_WIRED with nothing changed.
/// Planted fault: a selector dropped from `WIRED`.
#[test]
fn the_ten_rows_are_wired_in_the_dispatcher_and_the_definition() {
    for s in [93u32, 94, 95, 96, 97, 98, 110, 111, 112, 113] {
        assert!(WIRED.contains(&s), "selector {s} is not in WIRED");
        let row = def::by_selector(Gate::Kernel, s).unwrap_or_else(|| panic!("selector {s} is no row of the definition"));
        assert_eq!(row.status, def::Status::Wired, "{} is served but not marked Wired", row.name);
    }
    let mut w = world(true);
    for s in [119u64, 122, 99_999] {
        assert_eq!(w.gate(s, S_PORTCTL, [0; 4]), (st::NOT_WIRED, 0, After::Return), "selector {s}");
    }
}

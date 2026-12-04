// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **IOPORT: x86 I/O port ranges as capability objects** (F19, lane KERNEL-IOMMU, 2026-10-24). seL4's `IOPortControl` (held by the root task) issues `IOPort`
//! capabilities over port ranges and the driver's `in`/`out` are invocations of them. These tests drive `microkernel::ioport` through the sealed forms, the by-pointer
//! `cs_*` forms and the system-call decoder. The port access is a closure that records whether it ran: a refused access must never reach it.
//!
//! Strength: HOST-TESTED (logic only; the instruction and the I/O bitmap are the arch layer's).
//! Each test names the planted faults that turn it RED (`90_support/parity/sel4test/plants_f19_ioport.py`; the line carries `SYNTHYRION-PROBE-PLANTED`).
#![forbid(unsafe_code)]
#![allow(deprecated)]

use std::cell::Cell;

use synthyrion_abi::def::{self, status};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{
    port_never_grantable, BootDevice, IoPortCall, IoPortError, Kernel, PortAccess, RetypeKind, IOPORT_BASE, IOPORT_CONTROL_OBJECT, MAX_IOPORT_RANGES, NEVER_GRANTABLE_PORTS, SYS_IOPORT_IN,
    SYS_IOPORT_ISSUE, SYS_IOPORT_OUT, SYS_IOPORT_REVOKE,
};

const RW: Rights = Rights::READ.union(Rights::WRITE);

/// Boot a root task with the IOPortControl as a boot device: **the only way to obtain it**. Returns the kernel and the control capability.
fn booted(secret: [u8; 64]) -> (Kernel, SealedCap) {
    let mut k = Kernel::with_secret(secret);
    let rt = k.boot_root_task(&[8], &[BootDevice { object: IOPORT_CONTROL_OBJECT, rights: Rights::WRITE }], 6).expect("boot");
    (k, rt.devices[0])
}

fn every_right() -> Rights {
    Rights::READ.union(Rights::WRITE).union(Rights::EXECUTE).union(Rights::MAP).union(Rights::GRANT)
}

/// The ARCH LAYER as the tests model it: it performs exactly the access the kernel returned, and nothing when the kernel returned a refusal. It counts how often the
/// "hardware" ran, so "a refused access never reaches the port" is a count that stays put.
#[derive(Default)]
struct Hw {
    reads: Cell<u32>,
    writes: Cell<u32>,
    last: Cell<(u16, u8, u32)>,
}

impl Hw {
    /// Perform an allowed `in`: the word read is 0xA5. A refusal performs nothing.
    fn rd(&self, r: Result<PortAccess, IoPortError>) -> Result<u32, IoPortError> {
        let a = r?;
        assert_eq!(a.write, None, "an `in` call returned a write access");
        self.reads.set(self.reads.get() + 1);
        self.last.set((a.port, a.width, 0));
        Ok(0xA5)
    }
    /// Perform an allowed `out`. A refusal performs nothing.
    fn wr(&self, r: Result<PortAccess, IoPortError>) -> Result<(), IoPortError> {
        let a = r?;
        let Some(v) = a.write else { panic!("an `out` call returned a read access") };
        self.writes.set(self.writes.get() + 1);
        self.last.set((a.port, a.width, v));
        Ok(())
    }
}

/// **Only the boot holds the IOPortControl; no generic mint produces it or an IOPort.** The boot's control issues; a Device capability for `IOPORT_CONTROL_OBJECT` made by the
/// interrupt-line mint (any rights), a control with no WRITE, a control of another kernel, a task capability and a forged IOPort id all fail to issue; the generic mints are
/// inert for every IOPort id too.
/// Planted faults: the control check removed from `ioport_issue`; the reserved array without `IOPORT_CONTROL_OBJECT` (this goes RED through `reserved_mint`'s coverage test and here).
#[test]
fn only_the_boot_holds_the_ioport_control_and_no_generic_mint_produces_it_or_a_port() {
    let (mut k, control) = booted(*b"synt.microkernel.ioport.tests.01synt.microkernel.ioport.tests.01");
    assert!(k.ioport_issue(&control, 0x200, 0x20F, RW).is_ok(), "control: the boot's capability issues");
    let fake = k.sealed_irq_cap(IOPORT_CONTROL_OBJECT, every_right());
    assert_eq!(k.ioport_issue(&fake, 0x300, 0x30F, RW), Err(IoPortError::Denied), "a generic interrupt-line mint is inert for the control object");
    let fake_task = k.sealed_task_cap(IOPORT_CONTROL_OBJECT, every_right());
    assert_eq!(k.ioport_issue(&fake_task, 0x300, 0x30F, RW), Err(IoPortError::Denied), "a generic task mint is inert too");
    let (_other, foreign) = booted(*b"synt.microkernel.ioport.tests.02synt.microkernel.ioport.tests.02");
    assert_eq!(k.ioport_issue(&foreign, 0x300, 0x30F, RW), Err(IoPortError::Denied), "a GENUINE control of another kernel (only the MAC tells them apart)");
    // no WRITE on the control: the boot named READ only
    let mut k2 = Kernel::with_secret(*b"synt.microkernel.ioport.tests.03synt.microkernel.ioport.tests.03");
    let rt = k2.boot_root_task(&[8], &[BootDevice { object: IOPORT_CONTROL_OBJECT, rights: Rights::READ }], 6).expect("boot");
    assert_eq!(k2.ioport_issue(&rt.devices[0], 0x300, 0x30F, RW), Err(IoPortError::Denied), "a control without WRITE issues nothing");
    // an IOPort capability is not the control
    let port = k.ioport_issue(&control, 0x400, 0x40F, RW).unwrap();
    assert_eq!(k.ioport_issue(&port, 0x500, 0x50F, RW), Err(IoPortError::Denied), "an IOPort cannot issue");
    assert_eq!(k.ioport_revoke(&port, 0x400), Err(IoPortError::Denied), "an IOPort cannot revoke");
    // a forged IOPort id from the generic mints confers nothing
    for id in [IOPORT_BASE, IOPORT_BASE | (1 << 8), IOPORT_BASE | (1 << 8) | 1, IOPORT_BASE | 0xFFFF] {
        for cap in [k.sealed_irq_cap(id, every_right()), k.sealed_task_cap(id, every_right())] {
            assert_eq!(k.ioport_in(&cap, 0x400, 1), Err(IoPortError::Denied), "{id:#x}: a generic mint is inert for an IOPort id");
        }
    }
    assert_eq!(k.ioport_live_ranges(), 2, "exactly the two issued ranges are live");
}

/// **Issue refuses what is not a range, what no one may hold and what is already issued, and a refusal changes nothing.** `last < first`; no rights, a right that is not
/// READ or WRITE; every never-grantable port (a range that merely TOUCHES one is refused: the last port below it, the first above it and a range straddling it are checked
/// at every boundary); a range overlapping a live one at either end, inside it and around it; the full table. Adjacent ranges are allowed.
/// Planted faults: the overlap check removed; the never-grantable check removed; the rights check removed; the `last < first` check removed.
#[test]
fn issue_refuses_bad_ranges_missing_rights_overlaps_and_never_grantable_ports_and_changes_nothing() {
    let (mut k, control) = booted(*b"synt.microkernel.ioport.tests.04synt.microkernel.ioport.tests.04");
    assert!(k.ioport_issue(&control, 0x1000, 0x10FF, RW).is_ok());
    let live = k.ioport_live_ranges();
    assert_eq!(k.ioport_issue(&control, 0x20, 0x10, RW), Err(IoPortError::Invalid), "last < first");
    assert_eq!(k.ioport_issue(&control, 0x2000, 0x2000, Rights::EMPTY), Err(IoPortError::Invalid), "no rights");
    assert_eq!(k.ioport_issue(&control, 0x2000, 0x2000, Rights::MAP), Err(IoPortError::Invalid), "a right that is not READ or WRITE");
    assert_eq!(k.ioport_issue(&control, 0x2000, 0x2000, Rights::READ.union(Rights::GRANT)), Err(IoPortError::Invalid), "READ plus a foreign right");
    // never grantable: each range of the list at its boundaries
    for (a, b) in NEVER_GRANTABLE_PORTS {
        assert_eq!(k.ioport_issue(&control, a, a, Rights::READ), Err(IoPortError::NeverGrantable), "first port of {a:#x}..={b:#x}");
        assert_eq!(k.ioport_issue(&control, b, b, Rights::READ), Err(IoPortError::NeverGrantable), "last port of {a:#x}..={b:#x}");
        assert_eq!(k.ioport_issue(&control, a.saturating_sub(4), a, Rights::READ), Err(IoPortError::NeverGrantable), "a range ending on {a:#x}");
        assert_eq!(k.ioport_issue(&control, b, b.saturating_add(4), Rights::READ), Err(IoPortError::NeverGrantable), "a range starting on {b:#x}");
        assert_eq!(k.ioport_issue(&control, 0, 0xFFFF, Rights::READ), Err(IoPortError::NeverGrantable), "the whole port space contains {a:#x}");
    }
    // overlap with the live 0x1000..=0x10FF
    for (a, b, what) in [(0x0F00, 0x1000, "touches its first port"), (0x10FF, 0x1100, "touches its last port"), (0x1010, 0x1020, "inside"), (0x0D00, 0x2000, "around")] {
        assert_eq!(k.ioport_issue(&control, a, b, RW), Err(IoPortError::Overlap), "{a:#x}..={b:#x} {what}");
    }
    assert!(k.ioport_issue(&control, 0x0F00, 0x0FFF, RW).is_ok(), "adjacent below is not an overlap");
    assert!(k.ioport_issue(&control, 0x1100, 0x1100, RW).is_ok(), "adjacent above is not an overlap");
    assert_eq!(k.ioport_live_ranges(), live + 2, "the refusals changed nothing; the two adjacent issues are the only change");
    // the port just below and just above every never-grantable range is fine
    assert!(k.ioport_issue(&control, 0x5F, 0x5F, Rights::READ).is_ok(), "0x5F is below PS/2 and the speaker port");
    assert!(port_never_grantable(0x60) && !port_never_grantable(0x5F) && !port_never_grantable(0x62) && !port_never_grantable(0x63) && port_never_grantable(0x64));
    // the table is bounded: fill it, the next issue is Exhausted, a revoke frees a slot
    let mut made = 0usize;
    let mut p = 0x4000u16;
    while k.ioport_live_ranges() < MAX_IOPORT_RANGES {
        assert!(k.ioport_issue(&control, p, p, Rights::READ).is_ok());
        p += 2;
        made += 1;
    }
    assert!(made > 0);
    assert_eq!(k.ioport_issue(&control, 0x6000, 0x6000, Rights::READ), Err(IoPortError::Exhausted), "a full table refuses and changes nothing");
    assert_eq!(k.ioport_live_ranges(), MAX_IOPORT_RANGES);
    assert_eq!(k.ioport_revoke(&control, 0x4000), Ok(()));
    assert!(k.ioport_issue(&control, 0x6000, 0x6000, Rights::READ).is_ok(), "the freed slot is issuable again");
}

/// **`in` and `out` are checked by the capability, and a refused access never reaches the port.** READ is `in`, WRITE is `out`; the access must lie WHOLLY inside the issued
/// range (the first and last ports are in, one below and one above are out, a 4-byte access that starts inside and ends outside is out); the width is 1, 2 or 4; the value
/// fits the width. A capability of another kind, or of another kernel, does nothing. The closure records every run: after all the refusals it has not run.
/// Planted faults: `in` needs WRITE; `out` needs READ; the lower bound removed; the upper bound off by the width; the width check removed; the value-fits check removed.
#[test]
fn in_and_out_are_checked_by_the_capability_and_a_refused_access_never_reaches_the_port() {
    let (mut k, control) = booted(*b"synt.microkernel.ioport.tests.05synt.microkernel.ioport.tests.05");
    let ro = k.ioport_issue(&control, 0x1000, 0x100F, Rights::READ).unwrap();
    let wo = k.ioport_issue(&control, 0x2000, 0x200F, Rights::WRITE).unwrap();
    let rw = k.ioport_issue(&control, 0x3000, 0x300F, RW).unwrap();
    let hw = Hw::default();
    // the good cases
    assert_eq!(hw.rd(k.ioport_in(&ro, 0x1000, 1)), Ok(0xA5), "first port");
    assert_eq!(hw.rd(k.ioport_in(&ro, 0x100F, 1)), Ok(0xA5), "last port");
    assert_eq!(hw.rd(k.ioport_in(&ro, 0x100C, 4)), Ok(0xA5), "a 4-byte access ending on the last port");
    assert_eq!(hw.wr(k.ioport_out(&wo, 0x2000, 2, 0xBEEF)), Ok(()));
    assert_eq!(hw.last.get(), (0x2000, 2, 0xBEEF), "the hardware saw exactly the access that was allowed");
    assert_eq!(hw.wr(k.ioport_out(&rw, 0x300C, 4, 0xDEAD_BEEF)), Ok(()), "a 32-bit value fills a 4-byte access");
    assert_eq!(hw.rd(k.ioport_in(&rw, 0x3004, 2)), Ok(0xA5));
    let (r0, w0) = (hw.reads.get(), hw.writes.get());
    assert_eq!((r0, w0), (4, 2));
    // the refusals
    assert_eq!(hw.wr(k.ioport_out(&ro, 0x1000, 1, 1)), Err(IoPortError::Denied), "a READ-only port cannot be written");
    assert_eq!(hw.rd(k.ioport_in(&wo, 0x2000, 1)), Err(IoPortError::Denied), "a WRITE-only port cannot be read");
    assert_eq!(hw.rd(k.ioport_in(&ro, 0x0FFF, 1)), Err(IoPortError::OutOfRange), "one below the range");
    assert_eq!(hw.rd(k.ioport_in(&ro, 0x1010, 1)), Err(IoPortError::OutOfRange), "one above the range");
    assert_eq!(hw.rd(k.ioport_in(&ro, 0x100D, 4)), Err(IoPortError::OutOfRange), "starts inside, ends outside");
    assert_eq!(hw.rd(k.ioport_in(&ro, 0x0FFE, 4)), Err(IoPortError::OutOfRange), "starts outside, ends inside");
    assert_eq!(hw.rd(k.ioport_in(&ro, 0x1FFF, 1)), Err(IoPortError::OutOfRange), "another range's port");
    assert_eq!(hw.rd(k.ioport_in(&ro, 0xFFFF, 4)), Err(IoPortError::OutOfRange), "a 4-byte access running past port 0xFFFF");
    for w in [0u8, 3, 5, 8, 255] {
        assert_eq!(hw.rd(k.ioport_in(&ro, 0x1000, w)), Err(IoPortError::Invalid), "width {w}");
        assert_eq!(hw.wr(k.ioport_out(&wo, 0x2000, w, 0)), Err(IoPortError::Invalid), "width {w}");
    }
    assert_eq!(hw.wr(k.ioport_out(&wo, 0x2000, 1, 0x100)), Err(IoPortError::Invalid), "0x100 does not fit one byte");
    assert_eq!(hw.wr(k.ioport_out(&wo, 0x2000, 2, 0x1_0000)), Err(IoPortError::Invalid), "0x10000 does not fit two bytes");
    // a capability of another kind or another kernel
    let mem = k.sealed_wait_cap(5);
    assert_eq!(hw.rd(k.ioport_in(&mem, 0x1000, 1)), Err(IoPortError::Denied));
    let (mut other, other_control) = booted(*b"synt.microkernel.ioport.tests.06synt.microkernel.ioport.tests.06");
    let foreign = other.ioport_issue(&other_control, 0x1000, 0x100F, Rights::READ).unwrap();
    assert_eq!(foreign.object(), ro.object(), "the other kernel's capability has the SAME object id: only the MAC tells them apart");
    assert_eq!(hw.rd(k.ioport_in(&foreign, 0x1000, 1)), Err(IoPortError::Denied), "a genuine IOPort of another kernel");
    assert_eq!((hw.reads.get(), hw.writes.get()), (r0, w0), "NOT ONE refused access reached the port");
}

/// **Revoke withdraws access, at once, in every copy, and the range can be issued again to someone else without reviving the old capability.** After the control revokes
/// the range containing a port, `in`/`out` on the old capability are `Stale`; the same range issued again is a NEW capability that works while the old one stays dead
/// (the generation is part of the object id); a revoke of a port in no live range is `Invalid`; only the control revokes; revoking one range leaves its neighbours alone.
/// Planted faults: the live check removed from the lookup; the generation compare removed; the revoke leaves the range live.
#[test]
fn revoke_withdraws_access_in_every_copy_and_a_reissue_does_not_revive_the_old_capability() {
    let (mut k, control) = booted(*b"synt.microkernel.ioport.tests.07synt.microkernel.ioport.tests.07");
    let a = k.ioport_issue(&control, 0x1000, 0x100F, RW).unwrap();
    let b = k.ioport_issue(&control, 0x2000, 0x200F, RW).unwrap();
    let copy = a; // a sealed capability is a value: every copy is the same capability
    let hw = Hw::default();
    assert!(hw.rd(k.ioport_in(&copy, 0x1000, 1)).is_ok());
    assert_eq!(k.ioport_revoke(&a, 0x1000), Err(IoPortError::Denied), "an IOPort cannot revoke");
    assert_eq!(k.ioport_revoke(&control, 0x1800), Err(IoPortError::Invalid), "a port in no live range");
    assert_eq!(k.ioport_revoke(&control, 0x1005), Ok(()), "any port of the range names it");
    for cap in [a, copy] {
        assert_eq!(hw.rd(k.ioport_in(&cap, 0x1000, 1)), Err(IoPortError::Stale), "revoked: in");
        assert_eq!(hw.wr(k.ioport_out(&cap, 0x1000, 1, 1)), Err(IoPortError::Stale), "revoked: out");
    }
    assert_eq!(k.ioport_revoke(&control, 0x1000), Err(IoPortError::Invalid), "a second revoke finds no live range");
    assert!(hw.rd(k.ioport_in(&b, 0x2000, 1)).is_ok(), "the neighbour is untouched");
    let again = k.ioport_issue(&control, 0x1000, 0x100F, RW).expect("the freed ports are issuable again");
    assert!(hw.rd(k.ioport_in(&again, 0x1000, 1)).is_ok(), "the new capability works");
    assert_eq!(hw.rd(k.ioport_in(&a, 0x1000, 1)), Err(IoPortError::Stale), "the OLD capability stays dead although the same range is live again");
    assert_ne!(a.object(), again.object(), "the generation is part of the object id");
    assert_eq!(a.object() & !0xFF_FFFF_FFFF, IOPORT_BASE, "an IOPort id is the base, a generation and a slot");
    // a narrower reissue over part of the freed range is also a different object
    assert_eq!(k.ioport_revoke(&control, 0x1000), Ok(()));
    let narrow = k.ioport_issue(&control, 0x1004, 0x1007, Rights::READ).unwrap();
    assert_eq!(hw.rd(k.ioport_in(&narrow, 0x1000, 1)), Err(IoPortError::OutOfRange), "the narrow capability covers only its own ports");
    assert_eq!(hw.rd(k.ioport_in(&again, 0x1004, 1)), Err(IoPortError::Stale));
}

/// A task `t` with a CSpace of 16 slots (depth 4): slot 0 the root untyped, slot 1 a destination CNode `D` of 8 slots (reached with 7 bits `(1 << 3) | i`), slot 2 the
/// IOPortControl (WRITE), slot 3 a READ-only copy of it's place is made in D, slot 5 a Memory capability.
fn world() -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ioport.tests.08synt.microkernel.ioport.tests.08");
    let t = k.spawn();
    let ut = k.create_root_untyped(32).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), RW, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 2, ObjKind::Device, IOPORT_CONTROL_OBJECT, Rights::WRITE, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 5, ObjKind::Memory, ut.object(), RW, 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    (k, t)
}

const fn in_d(i: u64) -> (u64, u8) {
    ((1 << 3) | i, 7)
}

const CONTROL: (u64, u8) = (2, 4);

/// **The by-pointer forms act on the caller's OWN CSpace.** `cs_ioport_issue` installs the new IOPort capability in an EMPTY slot as a child of the control's slot; an occupied
/// destination, an unresolvable one, a control pointer that names a Memory capability or an empty slot, and a control without WRITE are refused and leave the table and the
/// CSpace as they were (ATOMIC: the range stays issuable). `cs_ioport_in`/`out` need the right in the CAPABILITY'S slot (a READ-only copy cannot `out`); `cs_ioport_revoke`
/// is the control's. A READ-only copy of an IOPort in another slot is a weaker capability for the same range.
/// Planted faults: the control's kind not checked; the occupied-destination check removed; the table committed before the install; the right not checked on `in`.
#[test]
fn the_by_pointer_forms_act_on_the_callers_own_cspace_and_a_refused_issue_changes_nothing() {
    let (mut k, t) = world();
    let hw = Hw::default();
    assert_eq!(k.cs_ioport_issue(t, CONTROL, 0x1000, 0x100F, RW, in_d(0)), Ok(()));
    let v = k.cs_lookup(t, in_d(0).0, 7).unwrap().expect("installed");
    assert_eq!((v.kind, v.rights), (ObjKind::Device, RW));
    assert_eq!(v.object & !0xFF_FFFF_FFFF, IOPORT_BASE);
    assert_eq!(hw.rd(k.cs_ioport_in(t, in_d(0), 0x1001, 1)), Ok(0xA5));
    assert_eq!(hw.wr(k.cs_ioport_out(t, in_d(0), 0x1002, 2, 0x1234)), Ok(()));
    assert_eq!(hw.last.get(), (0x1002, 2, 0x1234));
    // a READ-only copy of the port cannot `out`, and can still `in`
    assert_eq!(k.cs_copy(t, in_d(1), in_d(0), Rights::READ), Ok(()));
    assert_eq!(hw.wr(k.cs_ioport_out(t, in_d(1), 0x1002, 1, 1)), Err(IoPortError::Denied), "the copy has no WRITE");
    assert_eq!(hw.rd(k.cs_ioport_in(t, in_d(1), 0x1002, 1)), Ok(0xA5));
    // refusals that change nothing
    let live = k.ioport_live_ranges();
    assert_eq!(k.cs_ioport_issue(t, CONTROL, 0x2000, 0x200F, RW, in_d(0)), Err(IoPortError::Cs(microkernel::CsError::Occupied)), "an occupied destination");
    assert_eq!(k.ioport_live_ranges(), live, "ATOMIC: the table was not touched");
    assert_eq!(k.cs_ioport_issue(t, CONTROL, 0x2000, 0x200F, RW, (0b1111_1111, 8)), Err(IoPortError::Cs(microkernel::CsError::Lookup(microkernel::LookupFault::DepthMismatch))), "an unresolvable destination");
    assert_eq!(k.ioport_live_ranges(), live);
    assert_eq!(k.cs_ioport_issue(t, in_d(0), 0x2000, 0x200F, RW, in_d(2)), Err(IoPortError::Denied), "an IOPort is not the control");
    assert_eq!(k.cs_ioport_issue(t, (5, 4), 0x2000, 0x200F, RW, in_d(2)), Err(IoPortError::Denied), "a Memory capability is not the control");
    assert_eq!(k.cs_ioport_issue(t, in_d(7), 0x2000, 0x200F, RW, in_d(2)), Err(IoPortError::Cs(microkernel::CsError::Empty)), "an empty slot");
    assert_eq!(k.cs_ioport_issue(t, CONTROL, 0x1008, 0x1010, RW, in_d(2)), Err(IoPortError::Overlap), "an overlap");
    assert_eq!(k.ioport_live_ranges(), live);
    assert!(k.cs_lookup(t, in_d(2).0, 7).unwrap().is_none(), "no capability appeared in the refused issue's destination");
    // the same range is still issuable after the refusals (the failed destinations did not consume it)
    assert_eq!(k.cs_ioport_issue(t, CONTROL, 0x2000, 0x200F, RW, in_d(2)), Ok(()));
    // a control without WRITE (a READ-only copy of the control)
    assert_eq!(k.cs_copy(t, in_d(3), CONTROL, Rights::READ), Ok(()));
    assert_eq!(k.cs_ioport_issue(t, in_d(3), 0x3000, 0x300F, RW, in_d(4)), Err(IoPortError::Denied), "a control copy without WRITE");
    assert_eq!(k.cs_ioport_revoke(t, in_d(3), 0x1000), Err(IoPortError::Denied));
    // revoke by pointer
    assert_eq!(k.cs_ioport_revoke(t, CONTROL, 0x1003), Ok(()));
    assert_eq!(hw.rd(k.cs_ioport_in(t, in_d(0), 0x1001, 1)), Err(IoPortError::Stale), "revoked: the capability is still in the slot and is dead");
    assert_eq!(hw.rd(k.cs_ioport_in(t, in_d(1), 0x1001, 1)), Err(IoPortError::Stale), "and so is its copy");
    assert_eq!(hw.rd(k.cs_ioport_in(t, in_d(2), 0x2001, 1)), Ok(0xA5), "the other range is untouched");
    // the CSpace's own revoke deletes the issued capabilities (they are children of the control's slot) -- and, as stated, does NOT free the range
    assert!(k.cs_revoke_step(t, CONTROL, 64).is_ok());
    assert!(k.cs_lookup(t, in_d(2).0, 7).unwrap().is_none(), "the CSpace revoke removed the child capability");
    assert_eq!(
        k.cs_ioport_issue(t, CONTROL, 0x2000, 0x200F, RW, in_d(5)),
        Err(IoPortError::Overlap),
        "LIMIT, stated: deleting every capability does not free the range; only the control's revoke does"
    );
    assert_eq!(k.cs_ioport_revoke(t, CONTROL, 0x2000), Ok(()));
    assert_eq!(k.cs_ioport_issue(t, CONTROL, 0x2000, 0x200F, RW, in_d(5)), Ok(()), "after the control's revoke it is issuable again");
}

/// **The system-call decoder** answers exactly the four rows (their numbers are pinned to the ONE ABI definition), range-checks every word before it becomes a typed argument
/// (a port above 0xFFFF, a width above 255, unknown rights bits are `INVALID`, never truncated onto another port, width or right), maps each refusal to its own status word, and
/// runs the hardware closure only for an allowed access. A selector of another row, or of no row, is `INVALID` and reaches nothing.
/// Planted faults: a selector constant moved off its row; the port truncated (`as u16`); the status of an overlap changed; the unknown selector served as a revoke.
#[test]
fn the_decoder_answers_exactly_the_four_rows_range_checks_every_word_and_names_every_refusal() {
    // the rows
    for (sel, name) in [(SYS_IOPORT_ISSUE, "ioport_issue"), (SYS_IOPORT_IN, "ioport_in"), (SYS_IOPORT_OUT, "ioport_out"), (SYS_IOPORT_REVOKE, "ioport_revoke")] {
        let row = def::CALLS.iter().find(|c| c.name == name).unwrap_or_else(|| panic!("{name} is not an ABI row"));
        assert_eq!(row.selector, sel, "{name}: the decoder and the ABI table disagree");
        assert!((110..=115).contains(&sel), "{name}: outside the F19/F20 selector range");
    }
    let (mut k, control) = booted(*b"synt.microkernel.ioport.tests.09synt.microkernel.ioport.tests.09");
    let hw = Hw::default();
    fn call(selector: u32, cap: &SealedCap, args: [u64; 4]) -> IoPortCall<'_> {
        IoPortCall { selector, cap, args }
    }
    // issue
    let r = k.syscall_ioport(call(SYS_IOPORT_ISSUE, &control, [0x1000, 0x100F, RW.bits() as u64, 0]));
    assert_eq!(r.status, status::OK);
    let port = r.cap.expect("the issued capability is returned");
    assert_eq!(k.syscall_ioport(call(SYS_IOPORT_ISSUE, &control, [0x1008, 0x1010, RW.bits() as u64, 0])).status, status::BUSY, "an overlap is BUSY");
    assert_eq!(k.syscall_ioport(call(SYS_IOPORT_ISSUE, &control, [0xCF8, 0xCF9, RW.bits() as u64, 0])).status, status::DENIED, "a never-grantable port is DENIED");
    assert_eq!(k.syscall_ioport(call(SYS_IOPORT_ISSUE, &port, [0x2000, 0x200F, RW.bits() as u64, 0])).status, status::DENIED, "the wrong capability");
    for (a, why) in [
        ([0x1_1000u64, 0x100F, RW.bits() as u64, 0], "first above 0xFFFF (not truncated onto 0x1000)"),
        ([0x2000, 0x1_200F, RW.bits() as u64, 0], "last above 0xFFFF"),
        ([0x2000, 0x200F, Rights::ALL.bits() as u64, 0], "unknown rights bits"),
        ([0x2000, 0x200F, 1 << 40, 0], "rights word wider than 32 bits"),
        ([0x2000, 0x200F, RW.bits() as u64 | (1 << 20), 0], "an unknown rights bit (not silently dropped, leaving READ|WRITE)"),
        ([0x2000, 0x200F, 0, 0], "no rights"),
        ([0x2010, 0x2000, RW.bits() as u64, 0], "last < first"),
    ] {
        assert_eq!(k.syscall_ioport(call(SYS_IOPORT_ISSUE, &control, a)).status, status::INVALID, "{why}");
    }
    assert_eq!(k.ioport_live_ranges(), 1, "every refused issue left the table alone");
    // in and out: an OK reply carries the access for the arch layer, a refusal carries none
    let r = k.syscall_ioport(call(SYS_IOPORT_IN, &port, [0x1001, 2, 0, 0]));
    assert_eq!((r.status, r.access), (status::OK, Some(PortAccess { port: 0x1001, width: 2, write: None })));
    assert_eq!(hw.rd(r.access.ok_or(IoPortError::Denied)), Ok(0xA5));
    let r = k.syscall_ioport(call(SYS_IOPORT_OUT, &port, [0x1001, 1, 0x7F, 0]));
    assert_eq!((r.status, r.access), (status::OK, Some(PortAccess { port: 0x1001, width: 1, write: Some(0x7F) })));
    assert_eq!(hw.wr(r.access.ok_or(IoPortError::Denied)), Ok(()));
    assert_eq!(hw.last.get(), (0x1001, 1, 0x7F));
    let (r0, w0) = (hw.reads.get(), hw.writes.get());
    for (sel, args, want, why) in [
        (SYS_IOPORT_IN, [0x1_1001u64, 1, 0, 0], status::INVALID, "port above 0xFFFF is not truncated onto 0x1001"),
        (SYS_IOPORT_IN, [0x1001, 0x101, 0, 0], status::INVALID, "width 0x101 is not truncated onto 1"),
        (SYS_IOPORT_OUT, [0x1001, 1, 0x1_0000_0001, 0], status::INVALID, "a value wider than 32 bits"),
        (SYS_IOPORT_OUT, [0x1001, 1, 0x100, 0], status::INVALID, "a value that does not fit the width"),
        (SYS_IOPORT_IN, [0x1010, 1, 0, 0], status::DENIED, "outside the range"),
        (SYS_IOPORT_IN, [0x100F, 4, 0, 0], status::DENIED, "starts inside, ends outside"),
    ] {
        let r = k.syscall_ioport(call(sel, &port, args));
        assert_eq!(r.status, want, "{why}");
        assert_eq!(r.access, None, "{why}: a refusal carries no access for the arch layer to perform");
    }
    assert_eq!((hw.reads.get(), hw.writes.get()), (r0, w0), "no refused call reached the port");
    // revoke
    assert_eq!(k.syscall_ioport(call(SYS_IOPORT_REVOKE, &port, [0x1001, 0, 0, 0])).status, status::DENIED, "an IOPort cannot revoke");
    assert_eq!(k.syscall_ioport(call(SYS_IOPORT_REVOKE, &control, [0x1_1001, 0, 0, 0])).status, status::INVALID);
    assert_eq!(k.syscall_ioport(call(SYS_IOPORT_REVOKE, &control, [0x1001, 0, 0, 0])).status, status::OK);
    assert_eq!(k.syscall_ioport(call(SYS_IOPORT_IN, &port, [0x1001, 1, 0, 0])).status, status::INVALID, "a revoked capability is stale (INVALID)");
    // another row, or no row: with a range LIVE, so that a call served as a revoke or an issue would visibly change the table
    let live = k.syscall_ioport(call(SYS_IOPORT_ISSUE, &control, [0x5000, 0x500F, RW.bits() as u64, 0])).cap.expect("a live range");
    for sel in [0u32, 1, 93, 98, 109, 114, 115, 116, 1000] {
        assert_eq!(k.syscall_ioport(call(sel, &control, [0x5000, 0x500F, RW.bits() as u64, 0])).status, status::INVALID, "selector {sel}");
        assert_eq!(k.ioport_live_ranges(), 1, "selector {sel} changed the table");
    }
    assert!(k.ioport_in(&live, 0x5000, 1).is_ok(), "the live range survived every foreign selector");
}

/// **The never-grantable list is the driver gate's list, port by port.** Over all 65,536 ports the kernel's list and `synthyrion_driver::domain::port_is_reserved` agree, and the
/// scan is not empty. (A port the gate keeps reserved but the capability would issue is a hole; the reverse is a capability nobody can use.)
/// Planted fault: a port added to / removed from the kernel's list.
#[test]
fn the_never_grantable_list_is_the_driver_gates_list_port_by_port() {
    let mut reserved = 0u32;
    for p in 0..=u16::MAX {
        assert_eq!(port_never_grantable(p), synthyrion_driver::domain::port_is_reserved(p), "port {p:#x}: the kernel and the driver gate disagree");
        if port_never_grantable(p) {
            reserved += 1;
        }
    }
    assert!(reserved >= 20, "the scan found {reserved} reserved ports: too few to mean anything");
    assert_eq!(NEVER_GRANTABLE_PORTS.iter().map(|(a, b)| *b as u32 - *a as u32 + 1).sum::<u32>(), reserved, "the table's ranges are disjoint and are the whole list");
}

/// **The end of the port space and the end of a granted range are hard limits: an access that runs past either is refused, never clamped onto the last port.** A range that ends at
/// 0xFFFF (0xFFF0..=0xFFFF): a 1-byte access at 0xFFFF is allowed; 2 and 4 bytes at 0xFFFF run past the end of the port space and are refused; a 4-byte access at 0xFFFC is the last
/// one that fits and at 0xFFFD it does not; the same at the end of a range that stops short of 0xFFFF (a clamped end would accept the overrun there too). The decoder agrees.
/// Planted fault: the end computed with `saturating_add` in 16 bits (the clamp), which accepts 0xFFFF with width 4.
#[test]
fn an_access_that_runs_past_the_end_of_the_port_space_or_of_its_range_is_refused_not_clamped() {
    let (mut k, control) = booted(*b"synt.microkernel.ioport.tests.10synt.microkernel.ioport.tests.10");
    let top = k.ioport_issue(&control, 0xFFF0, 0xFFFF, RW).expect("a range ending at the last port");
    let hw = Hw::default();
    assert_eq!(hw.rd(k.ioport_in(&top, 0xFFFF, 1)), Ok(0xA5), "one byte at the last port");
    assert_eq!(hw.rd(k.ioport_in(&top, 0xFFFF, 2)), Err(IoPortError::OutOfRange), "two bytes at 0xFFFF run past the end of the port space");
    assert_eq!(hw.rd(k.ioport_in(&top, 0xFFFF, 4)), Err(IoPortError::OutOfRange), "four bytes at 0xFFFF");
    assert_eq!(hw.rd(k.ioport_in(&top, 0xFFFE, 4)), Err(IoPortError::OutOfRange), "four bytes at 0xFFFE");
    assert_eq!(hw.rd(k.ioport_in(&top, 0xFFFD, 4)), Err(IoPortError::OutOfRange), "four bytes at 0xFFFD");
    assert_eq!(hw.rd(k.ioport_in(&top, 0xFFFC, 4)), Ok(0xA5), "four bytes at 0xFFFC are the last that fit");
    assert_eq!(hw.rd(k.ioport_in(&top, 0xFFFE, 2)), Ok(0xA5), "two bytes at 0xFFFE");
    assert_eq!(hw.wr(k.ioport_out(&top, 0xFFFF, 4, 0)), Err(IoPortError::OutOfRange), "an `out` runs past the end too");
    assert_eq!(hw.wr(k.ioport_out(&top, 0xFFFD, 2, 0)), Ok(()), "two bytes at 0xFFFD end at 0xFFFE");
    // a range that stops short of the end of the port space
    let mid = k.ioport_issue(&control, 0x8000, 0x80FF, RW).expect("a range that stops at 0x80FF");
    assert_eq!(hw.rd(k.ioport_in(&mid, 0x80FF, 1)), Ok(0xA5));
    assert_eq!(hw.rd(k.ioport_in(&mid, 0x80FF, 2)), Err(IoPortError::OutOfRange), "two bytes at the last port of a range run past it");
    assert_eq!(hw.rd(k.ioport_in(&mid, 0x80FD, 4)), Err(IoPortError::OutOfRange));
    assert_eq!(hw.rd(k.ioport_in(&mid, 0x80FC, 4)), Ok(0xA5));
    // the decoder
    let call = |sel: u32, args: [u64; 4]| IoPortCall { selector: sel, cap: &top, args };
    assert_eq!(k.syscall_ioport(call(SYS_IOPORT_IN, [0xFFFF, 4, 0, 0])).access, None, "the decoder refuses it too");
    assert_eq!(k.syscall_ioport(call(SYS_IOPORT_IN, [0xFFFF, 1, 0, 0])).access, Some(PortAccess { port: 0xFFFF, width: 1, write: None }));
    // a refusal reached no port
    assert_eq!((hw.reads.get(), hw.writes.get()), (5, 1), "exactly the allowed accesses reached the port");
}

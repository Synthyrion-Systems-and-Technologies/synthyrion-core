// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **IOPORT: x86 I/O port ranges as capability objects** (F19, lane KERNEL-IOMMU, 2026-10-24). seL4 has `IOPortControl`, held by the root task, which issues `IOPort`
//! capabilities over port ranges; the `in` and `out` of a driver are invocations of such a capability and nothing else. This is SYNTHYRION's version, with the same
//! shape as the interrupt objects (F18: a control capability made only at boot, issued children, a generation that makes revocation real, by-pointer `cs_*` forms).
//!
//! | Object | Capability | How it is made |
//! |---|---|---|
//! | IOPortControl | `Device` kind, object [`IOPORT_CONTROL_OBJECT`] (`u64::MAX - 5`, a reserved authority object), WRITE | `boot_root_task` only (a boot device naming it); no generic mint can produce it (`reserved::is_reserved_authority`) |
//! | IOPort | `Device` kind, object [`IOPORT_BASE`] `\| generation << 8 \| slot`, READ (= `in`) and/or WRITE (= `out`) | [`Kernel::ioport_issue`] only, over a range no other live IOPort covers |
//!
//! **The kernel decides; the arch layer acts.** [`Kernel::ioport_in`] and [`Kernel::ioport_out`] do not touch a port. They check the capability and the access and return the
//! [`PortAccess`] the arch layer must perform (`in`/`out`, or a TSS I/O-permission bitmap for a ring-3 domain), or a refusal. A refused call returns no access, so there is
//! nothing for the arch layer to perform: the decision and the instruction are separate functions on purpose (the kernel never calls out into hardware code that could fault).
//!
//! **Refusals** (every one names its cause and changes nothing): a capability that does not verify, is of the wrong kind or object, or lacks the right (`Denied`); a
//! range or width that is not a range or width (`Invalid`); a range that overlaps a live one (`Overlap`); a range that contains a port NO capability may ever cover
//! (`NeverGrantable`: PCI configuration mechanism #1 with the reset register 0xCF9, the interrupt controllers, the timer, the keyboard controller, the CMOS and the
//! kernel's serial ports -- the same list as `synthyrion_driver::domain::port_is_reserved`, which a test compares port by port); an access outside the issued range (`OutOfRange`);
//! a revoked capability (`Stale`); a full table (`Exhausted`).
//!
//! **Revocation.** [`Kernel::ioport_revoke`] (the control's authority) removes the range and frees its ports for a later issue; every capability of the old generation,
//! in any CSpace, is dead at once (`Stale`), because the generation is part of the object id and a slot's generation only rises.
//!
//! **Bounds and budget.** [`MAX_IOPORT_RANGES`] fixed records (range, liveness and generation together), in the kernel object itself; nothing grows per call and the access path
//! (`ioport_in`, `ioport_out`, the `cs_` forms) performs no allocation (a slot lookup and a range compare). A slot whose generation reached `u32::MAX` is retired and is
//! never issued again (so a generation can never wrap onto an old capability): that is a stated limit, [`MAX_IOPORT_ISSUES_PER_SLOT`] issues per slot, and it shows up as
//! `Exhausted`, never as a silent reuse. The code is written for the kernel-math census (no array index with a runtime index, no unchecked arithmetic, no droppable temporary
//! on the decision paths): see `docs/kmath/KERNEL_MATH_CENSUS.md`.
//!
//! **LIMIT, stated at the mechanism's granularity.** Deleting every capability to an IOPort from every CSpace does NOT free its range (an IOPort is not charged to an
//! untyped region, so the last-capability destruction rule does not reach it): the range is freed by [`Kernel::ioport_revoke`], the control's authority. The same named
//! limit as the interrupt handler's. Nothing here has run on hardware: the access is returned, not performed; the instruction and the bitmap are the arch layer's (VM
//! and silicon evidence for the driver domains is in `boot_uefi`'s domain proofs, which keep using `synthyrion_driver`'s grants).
use synthyrion_abi::def::status;
use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};

use crate::cspace::CsError;
use crate::Kernel;

/// The IOPortControl authority's object id (a reserved authority object, next to the IOMMU authority at `u64::MAX - 3`; `u64::MAX - 4` is the interrupt control's).
pub const IOPORT_CONTROL_OBJECT: u64 = u64::MAX - 5;
/// IOPort object ids live under this tag: `IOPORT_BASE | generation << 8 | slot`. Bit 57 puts them at or above `KERNEL_OBJECT_FLOOR` (so no generic mint produces one) and
/// bit 54 (with bits 56 and 55 clear) keeps them apart from the hypervisor, EPT, scheduling-context, frame and untyped ranges, from the interrupt handlers' (`3 << 56`) and from the legacy
/// interrupt-line ids (`IRQ_LINE_BASE`, bits 57 and 55: `tests/object_ranges.rs` caught the first choice, which was that very value).
pub const IOPORT_BASE: u64 = (1 << 57) | (1 << 54);
/// Live port ranges the kernel holds at once.
pub const MAX_IOPORT_RANGES: usize = 64;
/// Issues one slot can ever make: its generation is a `u32` and a slot at `u32::MAX` is retired.
pub const MAX_IOPORT_ISSUES_PER_SLOT: u32 = u32::MAX;

/// The bits of an IOPort object id that are the tag: everything above the generation and the slot.
const ID_TAG_MASK: u64 = !((1u64 << 40) - 1);
const SLOT_MASK: u64 = 0xFF;

/// Ports no capability may ever cover, whatever the control holds, as inclusive ranges: the same list as `synthyrion_driver::domain::port_is_reserved` (a test compares the two
/// port by port over all 65,536 ports): PCI configuration mechanism #1 (0xCF9 is the reset control register), the two 8259s, the PIT, PS/2, the speaker/NMI port, CMOS and COM1/COM2.
pub const NEVER_GRANTABLE_PORTS: [(u16, u16); NEVER_GRANTABLE_COUNT] =
    [(0xCF8, 0xCFF), (0x20, 0x21), (0xA0, 0xA1), (0x40, 0x43), (0x60, 0x61), (0x64, 0x64), (0x70, 0x71), (0x2F8, 0x2FF), (0x3F8, 0x3FF)];
/// How many intervals [`NEVER_GRANTABLE_PORTS`] lists: the end of the counted scan of `range_touches_never_grantable` (a loop row of its own).
pub const NEVER_GRANTABLE_COUNT: usize = 9;

/// Whether the ports `first..=last` contain one no capability may cover: nine interval compares.
pub fn range_touches_never_grantable(first: u16, last: u16) -> bool {
    // F29 R15 (H2): a counted loop over the fixed list (`NEVER_GRANTABLE_COUNT` entries), the first interval it touches, as `iter().any` found it (no iterator, no closure)
    for k in 0..NEVER_GRANTABLE_COUNT {
        if let Some(&(a, b)) = NEVER_GRANTABLE_PORTS.get(k) {
            if first <= b && a <= last {
                return true;
            }
        }
    }
    false
}

/// Whether `p` is a port no capability may cover.
pub fn port_never_grantable(p: u16) -> bool {
    range_touches_never_grantable(p, p)
}

/// What the arch layer must perform for an allowed call: `port`, `width` (1, 2 or 4) and, for an `out`, the value (`None` is an `in`). The only thing `ioport_in` and
/// `ioport_out` hand back: a refusal hands back nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PortAccess {
    pub port: u16,
    pub width: u8,
    pub write: Option<u32>,
}

/// Why an IOPort call was refused. A refused call changes nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IoPortError {
    /// The capability does not verify, is of the wrong kind or object, or lacks the right.
    Denied,
    /// Not a range (`last < first`), no rights or a right that is not READ or WRITE, a width that is not 1, 2 or 4, a value wider than the width, or a revoke naming no live range.
    Invalid,
    /// The range overlaps a range that is live.
    Overlap,
    /// The range contains a port no capability may ever cover.
    NeverGrantable,
    /// The access is not wholly inside the range the capability was issued for.
    OutOfRange,
    /// The capability is of a generation that was revoked (or never issued).
    Stale,
    /// No free slot (the table is full or every free slot is retired).
    Exhausted,
    /// A capability pointer that does not resolve, names an empty slot, or a destination slot that cannot take the new capability.
    Cs(CsError),
}

impl IoPortError {
    /// The status word (`synthyrion_abi::def::status`) of a refusal. A range that overlaps a live one is BUSY (as a device already bound to an IO space is); a port that no
    /// capability may cover and an access outside the range are DENIED (a policy, not a malformed word).
    pub const fn status(self) -> u64 {
        match self {
            IoPortError::Denied | IoPortError::NeverGrantable | IoPortError::OutOfRange => status::DENIED,
            IoPortError::Invalid | IoPortError::Stale => status::INVALID,
            IoPortError::Overlap => status::BUSY,
            IoPortError::Exhausted => status::EXHAUSTED,
            IoPortError::Cs(_) => status::DENIED,
        }
    }
}

/// One record: the range, whether it is live, and the slot's generation (it only rises).
#[derive(Clone, Copy)]
struct PortRange {
    first: u16,
    last: u16,
    live: bool,
    gen: u32,
}

const NO_RANGE: PortRange = PortRange { first: 0, last: 0, live: false, gen: 0 };

/// Kernel-wide IOPort state: fixed, no heap.
#[derive(Clone)]
pub(crate) struct KernelP {
    ranges: [PortRange; MAX_IOPORT_RANGES],
}

impl Default for KernelP {
    fn default() -> Self {
        Self::EMPTY
    }
}

impl KernelP {
    /// The empty table as a CONSTANT, copied from read-only data. **Where the table lives matters to the boot stack** (measured with the depth gate, `SYNTHYRION_DEPTH_CHAIN=1`,
    /// plain boot image): as a NEW field of `Kernel` itself, whatever its size (a one-element table did it too, a zero-size one did not), `Kernel::build` kept a 9,392-byte
    /// temporary and the boot path went from 92,136 to 102,168 bytes, over the 98,304 budget. It is therefore a field of `iospace::KernelI` (an existing field of the
    /// kernel): the boot path grows by exactly the table's own size.
    pub(crate) const EMPTY: KernelP = KernelP { ranges: [NO_RANGE; MAX_IOPORT_RANGES] };
}

/// A planned issue: the slot, its new generation and the object id, not yet committed.
struct Plan {
    slot: usize,
    gen: u32,
    id: u64,
}

impl KernelP {
    fn plan(&self, first: u16, last: u16, rights: Rights) -> Result<Plan, IoPortError> {
        if last < first || rights.bits() == 0 || !Rights::READ.union(Rights::WRITE).contains(rights) {
            return Err(IoPortError::Invalid);
        }
        if range_touches_never_grantable(first, last) {
            return Err(IoPortError::NeverGrantable);
        }
        // F29 R15 (H2): two counted scans over the fixed table (MAX_IOPORT_RANGES records): any live range that overlaps, then the first free slot that is not retired (no iterator, no closure)
        for i in 0..MAX_IOPORT_RANGES {
            if let Some(r) = self.ranges.get(i) {
                if r.live && first <= r.last && r.first <= last {
                    return Err(IoPortError::Overlap);
                }
            }
        }
        let mut found: Option<usize> = None;
        for i in 0..MAX_IOPORT_RANGES {
            if let Some(r) = self.ranges.get(i) {
                if !r.live && r.gen < MAX_IOPORT_ISSUES_PER_SLOT {
                    found = Some(i);
                    break;
                }
            }
        }
        let Some(slot) = found else { return Err(IoPortError::Exhausted) };
        let Some(old) = self.ranges.get(slot) else { return Err(IoPortError::Exhausted) };
        // `checked_add`, not `saturating_add`: a clamped generation would equal the old one and bring every revoked capability of this slot back to life. (The slot search above
        // already excludes a slot whose generation is `u32::MAX`; this refuses by itself if that ever stopped being true.)
        let Some(gen) = old.gen.checked_add(1) else { return Err(IoPortError::Exhausted) };
        Ok(Plan { slot, gen, id: IOPORT_BASE | ((gen as u64) << 8) | slot as u64 })
    }

    fn commit(&mut self, plan: &Plan, first: u16, last: u16) {
        if let Some(r) = self.ranges.get_mut(plan.slot) {
            *r = PortRange { first, last, live: true, gen: plan.gen };
        }
    }

    /// The live range an IOPort object id names: `(first, last)`. `Stale` for a retired generation, a free slot or an id that is not an IOPort id.
    fn lookup(&self, id: u64) -> Result<(u16, u16), IoPortError> {
        if id & ID_TAG_MASK != IOPORT_BASE {
            return Err(IoPortError::Denied);
        }
        let gen = (id >> 8) as u32;
        match self.ranges.get((id & SLOT_MASK) as usize) {
            None => Err(IoPortError::Denied),
            Some(r) if r.live && r.gen == gen => Ok((r.first, r.last)),
            Some(_) => Err(IoPortError::Stale),
        }
    }

    /// Whether an access of `width` bytes at `port` lies wholly inside `(first, last)`. **No saturation here, on purpose**: a clamped end would let an access that runs past
    /// the end of the port space (0xFFFF, width 4) or past the end of a granted range look as if it stopped at the last port. The sums are done in `u32` (a port plus a width
    /// cannot overflow it) with `checked_add`, and an overflow, which cannot happen, would REFUSE. The end is held as "one past the last port" so no subtraction is needed.
    fn covers(range: (u16, u16), port: u16, width: u8) -> bool {
        let Some(end_excl) = (port as u32).checked_add(width as u32) else { return false };
        let Some(limit_excl) = (range.1 as u32).checked_add(1) else { return false };
        width >= 1 && (port as u32) >= range.0 as u32 && end_excl <= limit_excl
    }
}

/// A width of an I/O port access: 1, 2 or 4 bytes.
fn width_ok(width: u8) -> bool {
    matches!(width, 1 | 2 | 4)
}

/// Whether `value` fits in `width` bytes.
fn value_fits(width: u8, value: u32) -> bool {
    match width {
        1 => value <= 0xFF,
        2 => value <= 0xFFFF,
        4 => true,
        _ => false,
    }
}

/// The checks of one access against the range of a live capability: the width, the value (for an `out`) and the whole access inside the range.
fn check_access(range: (u16, u16), port: u16, width: u8, write: Option<u32>) -> Result<PortAccess, IoPortError> {
    if !width_ok(width) {
        return Err(IoPortError::Invalid);
    }
    if let Some(v) = write {
        if !value_fits(width, v) {
            return Err(IoPortError::Invalid);
        }
    }
    if !KernelP::covers(range, port, width) {
        return Err(IoPortError::OutOfRange);
    }
    Ok(PortAccess { port, width, write })
}

impl Kernel {
    /// The IOPortControl authority: a Device capability for [`IOPORT_CONTROL_OBJECT`] with WRITE, minted by this kernel. **Not a public mint**: only `boot_root_task` can produce it.
    pub(crate) fn sealed_ioport_control_cap(&self, rights: Rights) -> SealedCap {
        self.cap_authority.mint(ObjKind::Device, IOPORT_CONTROL_OBJECT, rights)
    }

    fn ioport_control_ok(&self, cap: &SealedCap) -> bool {
        self.cap_verify(cap) && cap.kind() == ObjKind::Device && cap.object() == IOPORT_CONTROL_OBJECT && cap.allows(Rights::WRITE)
    }

    /// The live range behind an IOPort capability that holds `need`, or why not.
    fn ioport_sealed(&self, cap: &SealedCap, need: Rights) -> Result<(u16, u16), IoPortError> {
        if !self.cap_verify(cap) || cap.kind() != ObjKind::Device || !cap.allows(need) {
            return Err(IoPortError::Denied);
        }
        self.io.ports.lookup(cap.object())
    }

    /// **Issue an IOPort capability** over the ports `first..=last` with `rights` (READ = `in`, WRITE = `out`). Needs the IOPortControl capability. Refused for a range that is
    /// not one, no or foreign rights, a never-grantable port, an overlap with a live range and a full table; nothing changes on a refusal.
    pub fn ioport_issue(&mut self, control: &SealedCap, first: u16, last: u16, rights: Rights) -> Result<SealedCap, IoPortError> {
        if !self.ioport_control_ok(control) {
            return Err(IoPortError::Denied);
        }
        let plan = self.io.ports.plan(first, last, rights)?;
        self.io.ports.commit(&plan, first, last);
        Ok(self.cap_authority.mint(ObjKind::Device, plan.id, rights))
    }

    /// **Revoke the live range that contains `port`.** Needs the IOPortControl capability. Every capability issued for it is dead (`Stale`) and its ports can be issued again.
    pub fn ioport_revoke(&mut self, control: &SealedCap, port: u16) -> Result<(), IoPortError> {
        if !self.ioport_control_ok(control) {
            return Err(IoPortError::Denied);
        }
        self.ioport_revoke_port(port)
    }

    fn ioport_revoke_port(&mut self, port: u16) -> Result<(), IoPortError> {
        // F29 R15 (H2): a counted scan over the fixed table (MAX_IOPORT_RANGES records), the first live range holding `port`, as `iter_mut().find` found it
        for i in 0..MAX_IOPORT_RANGES {
            if let Some(r) = self.io.ports.ranges.get_mut(i) {
                if r.live && r.first <= port && port <= r.last {
                    r.live = false;
                    return Ok(());
                }
            }
        }
        Err(IoPortError::Invalid)
    }

    /// **`in`**: the access to perform for a read of `width` bytes at `port`. Needs READ on a live IOPort capability whose range holds the whole access. Performs nothing itself.
    pub fn ioport_in(&self, cap: &SealedCap, port: u16, width: u8) -> Result<PortAccess, IoPortError> {
        let range = self.ioport_sealed(cap, Rights::READ)?;
        check_access(range, port, width, None)
    }

    /// **`out`**: the access to perform for a write of `value` (at most `width` bytes wide) to `port`. Needs WRITE. Performs nothing itself.
    pub fn ioport_out(&self, cap: &SealedCap, port: u16, width: u8, value: u32) -> Result<PortAccess, IoPortError> {
        let range = self.ioport_sealed(cap, Rights::WRITE)?;
        check_access(range, port, width, Some(value))
    }

    /// The live range of the IOPort capability `(cptr, depth)` names in `caller`'s own CSpace, which must hold `need`.
    fn cs_ioport(&self, caller: u64, ptr: (u64, u8), need: Rights) -> Result<(u16, u16), IoPortError> {
        match self.cs_cap(caller, ptr.0, ptr.1) {
            Ok((ObjKind::Device, object, rights, _)) if rights.contains(need) => self.io.ports.lookup(object),
            Ok(_) => Err(IoPortError::Denied),
            Err(e) => Err(IoPortError::Cs(e)),
        }
    }

    fn cs_ioport_control_ok(&self, caller: u64, ptr: (u64, u8)) -> Result<(), IoPortError> {
        match self.cs_cap(caller, ptr.0, ptr.1) {
            Ok((ObjKind::Device, IOPORT_CONTROL_OBJECT, rights, _)) if rights.contains(Rights::WRITE) => Ok(()),
            Ok(_) => Err(IoPortError::Denied),
            Err(e) => Err(IoPortError::Cs(e)),
        }
    }

    /// **Issue by pointer**: `control` names the IOPortControl capability in `caller`'s CSpace; the new IOPort capability is installed in the empty slot `dest`, as a CHILD of
    /// the control's slot. Atomic: any refusal (including an occupied or unresolvable `dest`) leaves the table and the CSpace as they were.
    pub fn cs_ioport_issue(&mut self, caller: u64, control: (u64, u8), first: u16, last: u16, rights: Rights, dest: (u64, u8)) -> Result<(), IoPortError> {
        self.cs_ioport_control_ok(caller, control)?;
        let plan = self.io.ports.plan(first, last, rights)?;
        if let Err(e) = self.cs_install_child(caller, control, dest, ObjKind::Device, plan.id, rights) {
            return Err(IoPortError::Cs(e));
        }
        self.io.ports.commit(&plan, first, last);
        Ok(())
    }

    /// **`in` by pointer.**
    pub fn cs_ioport_in(&self, caller: u64, cap: (u64, u8), port: u16, width: u8) -> Result<PortAccess, IoPortError> {
        let range = self.cs_ioport(caller, cap, Rights::READ)?;
        check_access(range, port, width, None)
    }

    /// **`out` by pointer.**
    pub fn cs_ioport_out(&self, caller: u64, cap: (u64, u8), port: u16, width: u8, value: u32) -> Result<PortAccess, IoPortError> {
        let range = self.cs_ioport(caller, cap, Rights::WRITE)?;
        check_access(range, port, width, Some(value))
    }

    /// **Revoke by pointer** (the control's authority).
    pub fn cs_ioport_revoke(&mut self, caller: u64, control: (u64, u8), port: u16) -> Result<(), IoPortError> {
        self.cs_ioport_control_ok(caller, control)?;
        self.ioport_revoke_port(port)
    }

    /// Live ranges the table holds (for the tests and the budget).
    pub fn ioport_live_ranges(&self) -> usize {
        self.io.ports.ranges.iter().filter(|r| r.live).count()
    }
}

/// `ioport_issue`'s selector in [`synthyrion_abi::def::CALLS`].
pub const SYS_IOPORT_ISSUE: u32 = 110;
/// `ioport_in`.
pub const SYS_IOPORT_IN: u32 = 111;
/// `ioport_out`.
pub const SYS_IOPORT_OUT: u32 = 112;
/// `ioport_revoke`.
pub const SYS_IOPORT_REVOKE: u32 = 113;

/// One IOPort call as the arch layer decoded it from the trap: the selector, the presented capability (the control for issue and revoke, the IOPort for in and out), and
/// the argument words `rsi, rdx, r10, r8` in the order of the call's row.
#[derive(Clone, Copy, Debug)]
pub struct IoPortCall<'a> {
    pub selector: u32,
    pub cap: &'a SealedCap,
    pub args: [u64; 4],
}

/// What the arch layer writes back: `rax` = `status`, and, for `ioport_issue`, `cap` at the caller's `out_ptr`. For `ioport_in` / `ioport_out` an `OK` status comes with the
/// `access` the arch layer must now perform (and, for an `in`, put the word it reads in `rdx`); a refused call has `access == None`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IoPortReply {
    pub status: u64,
    pub cap: Option<SealedCap>,
    pub access: Option<PortAccess>,
}

impl IoPortReply {
    fn refused(status: u64) -> Self {
        IoPortReply { status, cap: None, access: None }
    }

    fn ok() -> Self {
        IoPortReply { status: status::OK, cap: None, access: None }
    }

    fn of_access(r: Result<PortAccess, IoPortError>) -> Self {
        match r {
            Ok(a) => IoPortReply { status: status::OK, cap: None, access: Some(a) },
            Err(e) => Self::refused(e.status()),
        }
    }

    fn of_unit(r: Result<(), IoPortError>) -> Self {
        match r {
            Ok(()) => Self::ok(),
            Err(e) => Self::refused(e.status()),
        }
    }
}

impl Kernel {
    /// **Answer one IOPort system call.** Range-checks every word before it becomes a typed argument (a port above `0xFFFF`, a width above 255, a value above 32 bits and
    /// rights bits that are not READ or WRITE are `INVALID`, never truncated onto another port, width, value or right), then hands the capability UNCHANGED to the typed method,
    /// which decides authority. For `in` and `out` the reply carries the access to perform; nothing here touches a port.
    pub fn syscall_ioport(&mut self, call: IoPortCall<'_>) -> IoPortReply {
        let a = call.args;
        match call.selector {
            SYS_IOPORT_ISSUE => {
                let (Ok(first), Ok(last), Ok(bits)) = (u16::try_from(a[0]), u16::try_from(a[1]), u32::try_from(a[2])) else { return IoPortReply::refused(status::INVALID) };
                let rights = Rights::from_bits_truncate(bits);
                if rights.bits() != bits {
                    return IoPortReply::refused(status::INVALID);
                }
                match self.ioport_issue(call.cap, first, last, rights) {
                    Ok(c) => IoPortReply { status: status::OK, cap: Some(c), access: None },
                    Err(e) => IoPortReply::refused(e.status()),
                }
            }
            SYS_IOPORT_IN => {
                let (Ok(port), Ok(width)) = (u16::try_from(a[0]), u8::try_from(a[1])) else { return IoPortReply::refused(status::INVALID) };
                IoPortReply::of_access(self.ioport_in(call.cap, port, width))
            }
            SYS_IOPORT_OUT => {
                let (Ok(port), Ok(width), Ok(value)) = (u16::try_from(a[0]), u8::try_from(a[1]), u32::try_from(a[2])) else { return IoPortReply::refused(status::INVALID) };
                IoPortReply::of_access(self.ioport_out(call.cap, port, width, value))
            }
            SYS_IOPORT_REVOKE => {
                let Ok(port) = u16::try_from(a[0]) else { return IoPortReply::refused(status::INVALID) };
                IoPortReply::of_unit(self.ioport_revoke(call.cap, port))
            }
            _ => IoPortReply::refused(status::INVALID),
        }
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F18 -- IRQControl and IRQHandler objects** (lane SEL4-EQUIV, PARTIALS-FIRST-1; the API note is `docs/kernel/SYNTHYRION_F18_IRQ_CONTROL_2026-10-24.md`).
//!
//! seL4: the root task holds the single `IRQControl` capability; `IRQControl_Get(line)` mints an `IRQHandler` capability for that line (at most one at a time); the handler
//! binds a notification (`SetNotification`), re-enables the line after a delivery (`Ack`) and detaches (`Clear`). This kernel's interrupt path already had the binding
//! (`bind_irq`, `irq_fired`) but nothing was the AUTHORITY that creates a per-line capability: `sealed_irq_cap(line, ..)` is a generic mint that confers the authority over any
//! line on whoever calls it, a line could be handed to two holders, and the party that granted a line could not take it back.
//!
//! * IRQControl: a `Device` capability for [`IRQ_CONTROL_OBJECT`] (a reserved authority, minted only by `boot_root_task`).
//! * IRQHandler: a `Device` capability whose object is [`IRQ_HANDLER_BASE`] | generation << 16 | line, valid only while that generation is the line's current one. A revoke
//!   removes the line's entry, so every copy of the old capability is dead and the next `irq_handler_get` mints a new generation (a stale capability can never alias a new one).
//! * A line owned by a handler is MASKED when its interrupt is delivered: further interrupts on it are counted and not delivered until the handler ACKs (the rule that stops a
//!   driver being re-entered by its own line).
//! * `seal_irq_minting` (the schedule authority; one-way, opt-in) makes the generic `sealed_irq_cap` confer no rights on any line: from then on a handler is the only route.
//!   `seal_irq_after_boot` is the boot step (the root task must have been given the control); a kernel that never calls it keeps the legacy path.
//!
//! Budget: every table is indexed by a line below [`MAX_IRQ_LINES`] and holds one fixed record per line: nothing grows per call. A handler capability takes NO
//! revocation-epoch slot (its generation is its validity), so the epoch table, which the kernel holds inline, grows by one entry (the control object), not by 256.
use crate::*;
use alloc::boxed::Box;
use alloc::vec;
use synthyrion_capauth::SealedCap;

/// The IRQControl authority object (a reserved authority object: the generic mints confer nothing on it).
pub const IRQ_CONTROL_OBJECT: u64 = u64::MAX - 4;
/// The base of the IRQHandler object ids: `IRQ_HANDLER_BASE | (generation << 16) | line`.
pub const IRQ_HANDLER_BASE: u64 = (1 << 57) | (1 << 56);
/// Interrupt lines a handler can own: lines `0..MAX_IRQ_LINES`.
pub const MAX_IRQ_LINES: u64 = 256;
const GEN_SHIFT: u32 = 16;
const GEN_MASK: u64 = (1 << 40) - 1;
const LINE_MASK: u64 = 0xFFFF;

/// What a delivery through a handler capability did ([`Kernel::irq_fired_via`]): only `Delivered` signals anything.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IrqDelivery {
    /// The bound notification was signalled and the line is now masked until the handler acknowledges.
    Delivered,
    /// The capability is not a genuine IRQHandler (forged, a plain line capability, missing rights): nothing delivered.
    NotAHandler,
    /// A handler of an older generation (revoked): nothing delivered, whoever holds the line now.
    Stale,
    /// The line has no notification bound (or its notification is gone): nothing delivered.
    Unbound,
    /// The line was delivered before and not acknowledged: the interrupt is counted, not delivered.
    Masked,
}

/// **One interrupt line's whole IRQControl record (F29 R15, FIXED-IRQ-TABLE-1).** The three tables that were a `BTreeMap<line, generation>`, a `BTreeMap<line, (notification, badge)>`
/// and a `BTreeSet<line>` (each allocated on its first insert) are one fixed table of [`MAX_IRQ_LINES`] records indexed by the line: nothing allocates in a kernel entry, every
/// lookup is one `get`. `generation == 0` is "no handler" (the first issued generation is 1: `next_gen` starts at 0 and `irq_issue` stores its successor).
#[derive(Clone, Copy)]
struct IrqLine {
    /// the generation of the live handler for the line (0 = none).
    generation: u64,
    /// the (notification, badge) the line signals when it fires, when bound.
    bound: Option<(u64, u64)>,
    /// the line's interrupt was delivered and not yet acknowledged.
    masked: bool,
}

const NO_LINE: IrqLine = IrqLine { generation: 0, bound: None, masked: false };

/// The kernel's IRQControl state: who owns which line, which lines are masked, which are bound.
pub(crate) struct IrqCtl {
    /// One record per line `0..MAX_IRQ_LINES`, boxed ONCE when the kernel is built (the 256 x 32 B table must not enlarge the boot-stack frame of `Kernel::build`, the F18 trap); never grown.
    lines: Box<[IrqLine]>,
    next_gen: u64,
    /// interrupts that arrived on a masked line and were not delivered.
    coalesced: u64,
    /// the generic line mint is sealed (one-way).
    mint_sealed: bool,
    /// The boot handed the root task the IRQControl (`boot_root_task` set it where it mints the control): `seal_irq_after_boot` seals only then.
    control_given: bool,
}

impl Default for IrqCtl {
    /// Out of line on purpose: `Kernel::build` writes the whole kernel in place and its frame is gated (`tests/stack_frames.rs`, `tests/boot_stack_depth.rs`); a derived `Default`
    /// is inlined into it with its temporaries.
    #[inline(never)]
    fn default() -> Self {
        IrqCtl { lines: vec![NO_LINE; MAX_IRQ_LINES as usize].into_boxed_slice(), next_gen: 0, coalesced: 0, mint_sealed: false, control_given: false }
    }
}

impl IrqCtl {
    pub(crate) fn note_control_given(&mut self) {
        self.control_given = true;
    }

    pub(crate) fn mint_sealed(&self) -> bool {
        self.mint_sealed
    }

    /// The record of `line`; `None` for a line at or past [`MAX_IRQ_LINES`].
    fn line(&self, line: u64) -> Option<&IrqLine> {
        if line >= MAX_IRQ_LINES {
            return None;
        }
        self.lines.get(line as usize)
    }

    fn line_mut(&mut self, line: u64) -> Option<&mut IrqLine> {
        if line >= MAX_IRQ_LINES {
            return None;
        }
        self.lines.get_mut(line as usize)
    }
}

/// The identity of an IRQ handler object: the ONLY value `KernelAuthority::mint_irq_handler` accepts. Its field is private and its constructor is private to this module, so the
/// epoch-less mint cannot be pointed at any other object.
#[derive(Clone, Copy, Debug)]
pub(crate) struct IrqHandlerId(u64);

impl IrqHandlerId {
    fn of(line: u64, generation: u64) -> Self {
        IrqHandlerId(handler_object(line, generation))
    }
    pub(crate) fn object(self) -> u64 {
        self.0
    }
}

fn handler_object(line: u64, generation: u64) -> u64 {
    IRQ_HANDLER_BASE | ((generation & GEN_MASK) << GEN_SHIFT) | (line & LINE_MASK)
}

/// `(line, generation)` of a handler object id, or `None` for an id that is not in the handler range.
fn parse_handler_object(object: u64) -> Option<(u64, u64)> {
    if object >> 56 != 0b11 {
        return None;
    }
    Some((object & LINE_MASK, (object >> GEN_SHIFT) & GEN_MASK))
}

impl Kernel {
    /// The IRQControl capability (WRITE). Crate-private: the only code that can produce it is `boot_root_task`, which hands it to the root task; the generic mints cannot
    /// (`IRQ_CONTROL_OBJECT` is a reserved authority object).
    pub(crate) fn sealed_irq_control_cap(&self, rights: Rights) -> SealedCap {
        self.cap_authority.mint(ObjKind::Device, IRQ_CONTROL_OBJECT, rights)
    }

    fn control_ok(&self, c: &SealedCap) -> bool {
        self.cap_ok(c, ObjKind::Device, Rights::WRITE) && c.object() == IRQ_CONTROL_OBJECT
    }

    /// The line a LIVE handler capability names (`Denied` for a capability that does not verify, is not a handler or lacks READ|WRITE; `Invalid` for a stale generation).
    fn handler_line(&self, h: &SealedCap) -> Result<u64, SysResult> {
        if !(self.cap_ok(h, ObjKind::Device, Rights::WRITE) && h.allows(Rights::READ)) {
            return Err(SysResult::Denied);
        }
        self.live_handler_line(h.object())
    }

    /// The line of the handler object `object`, if its generation is the line's current one.
    pub(crate) fn live_handler_line(&self, object: u64) -> Result<u64, SysResult> {
        let Some((line, generation)) = parse_handler_object(object) else { return Err(SysResult::Denied) };
        match self.x.irqctl.line(line) {
            Some(l) if l.generation != 0 && l.generation == generation => Ok(line),
            _ => Err(SysResult::Invalid),
        }
    }

    /// Issue the handler of `line` (the table side of `IRQControl_Get`): `Invalid` for a line out of range, a line already issued or an exhausted generation counter.
    pub(crate) fn irq_issue(&mut self, line: u64) -> Result<u64, SysResult> {
        if line >= MAX_IRQ_LINES || self.irq_handler_issued(line) || self.x.irqctl.next_gen >= GEN_MASK {
            return Err(SysResult::Invalid);
        }
        // an exhausted counter is an explicit refusal, never a wrap or a saturation (a saturated generation would alias the previous handler)
        let Some(g) = self.x.irqctl.next_gen.checked_add(1) else { return Err(SysResult::Invalid) };
        let Some(l) = self.x.irqctl.line_mut(line) else { return Err(SysResult::Invalid) };
        l.generation = g;
        self.x.irqctl.next_gen = g;
        Ok(handler_object(line, g))
    }

    /// **IRQControl_Get**: mint the handler capability for `line` (READ | WRITE). Needs the IRQControl capability (WRITE). `Denied` without it; `Invalid` for a line out of range or
    /// already issued. Nothing changes on a refusal.
    pub fn irq_handler_get(&mut self, control: &SealedCap, line: u64) -> Result<SealedCap, SysResult> {
        if !self.control_ok(control) {
            return Err(SysResult::Denied);
        }
        let object = self.irq_issue(line)?;
        // no epoch slot: the line's generation decides whether this capability is live (see `mint_irq_handler`)
        let (line, generation) = parse_handler_object(object).ok_or(SysResult::Invalid)?;
        Ok(self.cap_authority.mint_irq_handler(IrqHandlerId::of(line, generation), Rights::READ.union(Rights::WRITE)))
    }

    /// **IRQHandler_SetNotification**: bind the handler's line to the notification a signal capability names (one binding per line). `Denied` for a bad handler or a signal
    /// capability that is not genuine; `Invalid` for a stale handler or a line that is already bound.
    pub fn irq_handler_set_notification(&mut self, handler: &SealedCap, signal: &SealedCap) -> SysResult {
        let line = match self.handler_line(handler) {
            Ok(l) => l,
            Err(e) => return e,
        };
        let Some((n, badge)) = self.signal_target(signal) else { return SysResult::Denied };
        self.irq_set(line, n, badge)
    }

    fn irq_set(&mut self, line: u64, n: u64, badge: u64) -> SysResult {
        if self.irq_handler_bound(line) || self.x.irqs.contains_key(&line) {
            return SysResult::Invalid;
        }
        let Some(l) = self.x.irqctl.line_mut(line) else { return SysResult::Invalid };
        l.bound = Some((n, badge));
        SysResult::Ok(0)
    }

    /// **IRQHandler_Ack**: re-enable the line after a delivery. Acknowledging a line that is not masked is not an error.
    pub fn irq_handler_ack(&mut self, handler: &SealedCap) -> SysResult {
        match self.handler_line(handler) {
            Ok(line) => self.irq_ack_line(line),
            Err(e) => e,
        }
    }

    fn irq_ack_line(&mut self, line: u64) -> SysResult {
        if let Some(l) = self.x.irqctl.line_mut(line) {
            l.masked = false;
        }
        SysResult::Ok(0)
    }

    /// **IRQHandler_Clear**: remove the line's notification binding and unmask it; the handler stays valid. `Invalid` when nothing is bound.
    pub fn irq_handler_clear(&mut self, handler: &SealedCap) -> SysResult {
        match self.handler_line(handler) {
            Ok(line) => self.irq_clear_line(line),
            Err(e) => e,
        }
    }

    fn irq_clear_line(&mut self, line: u64) -> SysResult {
        let Some(l) = self.x.irqctl.line_mut(line) else { return SysResult::Invalid };
        if l.bound.take().is_none() {
            return SysResult::Invalid;
        }
        l.masked = false;
        SysResult::Ok(0)
    }

    /// **Withdraw a line's handler** (the control's authority): the binding, the mask and the entry go; every capability of the old generation is dead and the line can be
    /// issued again. `Denied` without the control; `Invalid` for a line with no handler.
    pub fn irq_handler_revoke(&mut self, control: &SealedCap, line: u64) -> SysResult {
        if !self.control_ok(control) {
            return SysResult::Denied;
        }
        self.irq_revoke_line(line)
    }

    fn irq_revoke_line(&mut self, line: u64) -> SysResult {
        let Some(l) = self.x.irqctl.line_mut(line) else { return SysResult::Invalid };
        if l.generation == 0 {
            return SysResult::Invalid;
        }
        *l = NO_LINE;
        SysResult::Ok(0)
    }

    /// One-way: make the generic [`Kernel::sealed_irq_cap`] confer no rights on any line (needs the schedule authority). After this a line's authority comes only from a handler.
    pub fn seal_irq_minting(&mut self, auth: &SealedCap) -> Result<(), SysResult> {
        if !self.schedule_authority(auth) {
            return Err(SysResult::Denied);
        }
        self.x.irqctl.mint_sealed = true;
        Ok(())
    }

    /// **The boot step that makes the handler the only route.** Seal the generic line mint, but only for a root task that was actually GIVEN the IRQControl (the boot that built it
    /// minted the control, `IrqCtl::control_given`): sealing a kernel whose root task could never obtain a handler would strand every line. `Invalid` when the root holds no
    /// control (nothing changes); `Denied` without the schedule authority (the root's own, from `rt.schedule`). One shared function for every boot path, so the order
    /// "control handed over, then the mint sealed" is one piece of code, not a convention.
    pub fn seal_irq_after_boot(&mut self, rt: &RootTask) -> Result<(), SysResult> {
        if !self.x.irqctl.control_given {
            return Err(SysResult::Invalid);
        }
        self.seal_irq_minting(&rt.schedule)
    }

    /// The IRQControl capability for KERNEL-RESIDENT host code that runs a kernel without a root task (the driver-domain hosts): needs the schedule authority, the same authority
    /// that seals the mint, so it widens nothing a host did not already hold. A domain can never present it (it is a sealed capability of the host's own secret).
    pub fn host_irq_control_cap(&self, auth: &SealedCap) -> Result<SealedCap, SysResult> {
        if !self.schedule_authority(auth) {
            return Err(SysResult::Denied);
        }
        Ok(self.sealed_irq_control_cap(Rights::WRITE))
    }

    /// Whether `line` has a live handler.
    pub fn irq_handler_issued(&self, line: u64) -> bool {
        matches!(self.x.irqctl.line(line), Some(l) if l.generation != 0)
    }

    /// Whether `line` is masked (delivered, not yet acknowledged).
    pub fn irq_masked(&self, line: u64) -> bool {
        matches!(self.x.irqctl.line(line), Some(l) if l.masked)
    }

    /// How many interrupts arrived on a masked line and were not delivered.
    pub fn irq_coalesced(&self) -> u64 {
        self.x.irqctl.coalesced
    }

    /// Whether `line` is bound through a handler.
    pub fn irq_handler_bound(&self, line: u64) -> bool {
        matches!(self.x.irqctl.line(line), Some(l) if l.bound.is_some())
    }

    /// The delivery of a handler-owned line: `Some(delivered)` when `line` is bound through a handler (and the answer of `irq_fired`), `None` for a line the handler path does
    /// not own (the legacy path then runs).
    pub(crate) fn irq_fired_handler(&mut self, line: u64) -> Option<bool> {
        let Some(rec) = self.x.irqctl.line(line) else { return None };
        let Some((n, badge)) = rec.bound else { return None };
        if self.irq_masked(line) {
            self.x.irqctl.coalesced = self.x.irqctl.coalesced.saturating_add(1);
            return Some(false);
        }
        if !self.notification_word(n).is_some() {
            if let Some(l) = self.x.irqctl.line_mut(line) {
                l.bound = None; // its notification is gone: the binding is dropped (as the legacy path drops a revoked signal)
            }
            return Some(false);
        }
        self.raise(n, badge);
        if let Some(l) = self.x.irqctl.line_mut(line) {
            l.masked = true;
        }
        Some(true)
    }

    /// **F18 enforcement: an interrupt is delivered THROUGH ITS HANDLER CAPABILITY.** The delivery path of a host that owns a line (the UEFI driver-domain host) names the line by
    /// the handler it holds, not by a bare line number: the capability must verify, its generation must be the line's current one, the line must be bound to a notification and
    /// must not be masked (delivered and not yet acknowledged). Anything else delivers NOTHING and says which check refused. A delivery masks the line until the ack.
    pub fn irq_fired_via(&mut self, handler: &SealedCap) -> IrqDelivery {
        let line = match self.handler_line(handler) {
            Ok(l) => l,
            Err(SysResult::Invalid) => return IrqDelivery::Stale,
            Err(_) => return IrqDelivery::NotAHandler,
        };
        let masked = self.irq_masked(line);
        match self.irq_fired_handler(line) {
            Some(true) => IrqDelivery::Delivered,
            _ if masked => IrqDelivery::Masked,
            _ => IrqDelivery::Unbound,
        }
    }

    // ───────────────────────── by pointer: the capabilities are found in the CALLER's own CSpace ─────────────────────────

    fn cs_control_ok(&self, caller: u64, p: (u64, u8)) -> bool {
        matches!(self.cs_cap(caller, p.0, p.1), Ok((ObjKind::Device, o, r, _)) if o == IRQ_CONTROL_OBJECT && r.contains(Rights::WRITE))
    }

    fn cs_handler_line(&self, caller: u64, p: (u64, u8)) -> Result<u64, SysResult> {
        match self.cs_cap(caller, p.0, p.1) {
            Ok((ObjKind::Device, o, r, _)) if r.contains(Rights::WRITE) && r.contains(Rights::READ) => self.live_handler_line(o),
            _ => Err(SysResult::Denied),
        }
    }

    /// `IRQ_HANDLER_SET_NOTIFICATION` by pointer: `signal` is a Notification capability with WRITE in the caller's CSpace (its badge is the badge the line signals).
    pub fn cs_irq_handler_set_notification(&mut self, caller: u64, handler: (u64, u8), signal: (u64, u8)) -> SysResult {
        let line = match self.cs_handler_line(caller, handler) {
            Ok(l) => l,
            Err(e) => return e,
        };
        match self.cs_cap(caller, signal.0, signal.1) {
            Ok((ObjKind::Notification, n, r, badge)) if r.contains(Rights::WRITE) && self.notification_word(n).is_some() => self.irq_set(line, n, badge),
            _ => SysResult::Denied,
        }
    }

    /// `IRQ_HANDLER_ACK` by pointer.
    pub fn cs_irq_handler_ack(&mut self, caller: u64, handler: (u64, u8)) -> SysResult {
        match self.cs_handler_line(caller, handler) {
            Ok(line) => self.irq_ack_line(line),
            Err(e) => e,
        }
    }

    /// `IRQ_HANDLER_CLEAR` by pointer.
    pub fn cs_irq_handler_clear(&mut self, caller: u64, handler: (u64, u8)) -> SysResult {
        match self.cs_handler_line(caller, handler) {
            Ok(line) => self.irq_clear_line(line),
            Err(e) => e,
        }
    }

    /// `IRQ_CONTROL_REVOKE` by pointer.
    pub fn cs_irq_handler_revoke(&mut self, caller: u64, control: (u64, u8), line: u64) -> SysResult {
        if !self.cs_control_ok(caller, control) {
            return SysResult::Denied;
        }
        self.irq_revoke_line(line)
    }
}

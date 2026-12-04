// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A VCPU'S STATE LIVES IN THE FRAME IT WAS CHARGED** (F6/F7 HEAP-1, owner ruling HYPERVISOR-PLACE-1 answer 1, 2026-11-04). seL4 keeps a kernel object in the untyped memory it was
//! retyped from. The VCPU was the first of the virtualisation objects to move: its whole record -- the guest register file, the pending interrupt vectors, the one pending event, the
//! pending ARM virtual interrupts, the last exit, the binding and the state -- is [`VCPU_WORDS`] words (512 bytes) at the START of the frame `retype` charged for it, written and read
//! through the object-memory window (`objmem.rs`) exactly as a notification's four words are. The kernel keeps ONE index entry per VCPU (id -> frame) and nothing else.
//!
//! It is NOT a two-slot split and NOT a [`FMap`](crate::framemap::FMap) slot (a slot is 32 words and the record is twice that); it is its own object with its own frame, which has room
//! for 512 words. No new limit: the count stays [`MAX_VCPUS`]. The host emulation's capacity (`objmem::EMU_WORDS`) includes `MAX_VCPUS * VCPU_WORDS`.
//!
//! **No working copy.** The VCPU-thread path runs on the stack of whoever drives the guest (the boot stack in the hardware scene) and its frames are pinned small in
//! `tests/stack_frames.rs` (F27a R5c). So a function reads and writes exactly the words it needs, through the typed accessors below: the META word (backend, state, flags), the binding,
//! the registers (144 bytes, the caller's), the exit, the IRR (32 bytes), the pending event and the virtual-interrupt array (32 words, searched in place). Nothing builds a 512-byte
//! copy of the record.
//!
//! Layout (word offsets; the census below pins it):
//!   0 META   backend (bits 0-3) | state (4-7) | has pending event (8) | has exit (9) | intr: IF (10) STI (11) MOV-SS (12) NMI (13)
//!   1 EPT id + 1 (0 = unbound)      2 TASK id + 1 (0 = unbound)      3 exits taken      4 forced exits (VMX-preemption timer, F27a R5b)
//!   5..9 the IRR (256 pending vectors)      9 the pending event (kind | vector<<8 | insn_len<<16 | has error code<<24 | error code<<32)
//!   10..28 rip, rsp, rflags, gp[0..15]      28..32 the last exit (reason | instr_len<<32, qualification, gpa, rip)      32..64 the pending virtual interrupts
use super::*;

/// Words of one VCPU record: 64 words = 512 bytes, one eighth of the frame it is charged.
pub(crate) const VCPU_WORDS: usize = 64;

const W_META: usize = 0;
const W_EPT: usize = 1;
const W_TASK: usize = 2;
const W_EXITS: usize = 3;
const W_PREEMPT: usize = 4;
const W_IRR: usize = 5;
const W_EVENT: usize = 9;
const W_REGS: usize = 10;
const W_EXIT: usize = 28;
const W_VIRQ: usize = 32;

// the layout fills the record exactly, and the register file is rip, rsp, rflags and the fifteen general registers
const _: () = assert!(W_VIRQ + MAX_VIRQS == VCPU_WORDS);
const _: () = assert!(W_IRR + 4 == W_EVENT && W_EVENT + 1 == W_REGS);
const _: () = assert!(W_REGS + 3 + 15 == W_EXIT);
const _: () = assert!(W_EXIT + 4 == W_VIRQ);

/// An occupied entry of the virtual-interrupt array (bit 63); the INTID is in bits 0-31 and the priority in bits 32-39.
const VIRQ_PRESENT: u64 = 1 << 63;

const M_PENDING: u64 = 1 << 8;
const M_EXIT: u64 = 1 << 9;
const M_IF: u64 = 1 << 10;
const M_STI: u64 = 1 << 11;
const M_MOVSS: u64 = 1 << 12;
const M_NMI: u64 = 1 << 13;
/// F22c NMI tracking kept by the kernel (AMD does not report NMI blocking): an NMI was injected and its handler's `iret` has not completed / the IRET intercept fired and the VCPU is being single-stepped.
const M_NMIB: u64 = 1 << 14;
const M_NMIS: u64 = 1 << 15;
const M_EC: u64 = 1 << 24;

/// Where a VCPU's record is: the MODEL address of the frame it was charged, and whether that frame came from the allocator (the legacy creator before the seal) rather than from a region.
#[derive(Clone, Copy)]
pub(super) struct VcpuHome {
    pub(super) frame: u64,
    pub(super) legacy: bool,
}

/// The META word, decoded: the facts almost every VCPU call needs and nothing else (a few bytes of stack).
#[derive(Clone, Copy)]
pub(super) struct VcpuMeta {
    pub(super) backend: Backend,
    pub(super) state: VcpuState,
    pub(super) has_pending: bool,
    pub(super) has_exit: bool,
    /// Interrupt-shadow facts the arch layer reported at the last exit (IF itself is read from the guest RFLAGS).
    pub(super) intr: GuestIntrState,
}

fn backend_code(b: Backend) -> u64 {
    match b {
        Backend::Vmx => 0,
        Backend::Svm => 1,
        Backend::Arm => 2,
    }
}

fn backend_of(c: u64) -> Option<Backend> {
    match c {
        0 => Some(Backend::Vmx),
        1 => Some(Backend::Svm),
        2 => Some(Backend::Arm),
        _ => None,
    }
}

fn state_code(s: VcpuState) -> u64 {
    match s {
        VcpuState::Stopped => 0,
        VcpuState::Runnable => 1,
        VcpuState::Running => 2,
        VcpuState::Waiting => 3,
        VcpuState::Dead => 4,
    }
}

fn state_of(c: u64) -> Option<VcpuState> {
    match c {
        0 => Some(VcpuState::Stopped),
        1 => Some(VcpuState::Runnable),
        2 => Some(VcpuState::Running),
        3 => Some(VcpuState::Waiting),
        4 => Some(VcpuState::Dead),
        _ => None,
    }
}

fn kind_code(k: EventKind) -> u64 {
    match k {
        EventKind::ExternalInterrupt => 0,
        EventKind::Nmi => 1,
        EventKind::HardwareException => 2,
        EventKind::SoftwareInterrupt => 3,
    }
}

fn kind_of(c: u64) -> Option<EventKind> {
    match c {
        0 => Some(EventKind::ExternalInterrupt),
        1 => Some(EventKind::Nmi),
        2 => Some(EventKind::HardwareException),
        3 => Some(EventKind::SoftwareInterrupt),
        _ => None,
    }
}

/// An optional id as a word: the id plus one, 0 for `None`.
fn opt_word(v: Option<u64>) -> u64 {
    match v {
        Some(x) => x.saturating_add(1),
        None => 0,
    }
}

fn word_opt(w: u64) -> Option<u64> {
    w.checked_sub(1)
}

/// `mask` when `b`, else 0 (the masks are constants at every call: no shift by a variable, so no shift-overflow site).
fn bit(b: bool, mask: u64) -> u64 {
    if b {
        mask
    } else {
        0
    }
}

fn meta_decode(w: u64) -> Option<VcpuMeta> {
    Some(VcpuMeta {
        backend: backend_of(w & 0xF)?,
        state: state_of((w >> 4) & 0xF)?,
        has_pending: w & M_PENDING != 0,
        has_exit: w & M_EXIT != 0,
        intr: GuestIntrState { rflags_if: w & M_IF != 0, blocked_by_sti: w & M_STI != 0, blocked_by_mov_ss: w & M_MOVSS != 0, blocked_by_nmi: w & M_NMI != 0 },
    })
}

fn meta_encode(m: &VcpuMeta) -> u64 {
    backend_code(m.backend)
        | (state_code(m.state) << 4)
        | bit(m.has_pending, M_PENDING)
        | bit(m.has_exit, M_EXIT)
        | bit(m.intr.rflags_if, M_IF)
        | bit(m.intr.blocked_by_sti, M_STI)
        | bit(m.intr.blocked_by_mov_ss, M_MOVSS)
        | bit(m.intr.blocked_by_nmi, M_NMI)
}

fn virq_intid(w: u64) -> u32 {
    (w & 0xFFFF_FFFF) as u32
}

fn virq_prio(w: u64) -> u8 {
    ((w >> 32) & 0xFF) as u8
}

impl Kernel {
    /// The byte offset of word `i` of a record.
    fn vcpu_off(i: usize) -> u64 {
        (i as u64).saturating_mul(8)
    }

    /// Word `i` of VCPU `id`'s record, for a `&mut self` caller (a refused access is counted); `None` for a VCPU that does not exist.
    fn vw(&mut self, id: u64, i: usize) -> Option<u64> {
        let frame = self.h.vcpus.get(&id)?.frame;
        Some(self.obj_word(frame, Self::vcpu_off(i)))
    }

    /// [`Kernel::vw`] for a `&self` reader (a refused access reads as zero and is not counted).
    fn vw_peek(&self, id: u64, i: usize) -> Option<u64> {
        let frame = self.h.vcpus.get(&id)?.frame;
        Some(self.obj_peek_word(frame, Self::vcpu_off(i)))
    }

    /// Write word `i` of VCPU `id`'s record, only when it differs (nothing for a VCPU that does not exist).
    fn vset(&mut self, id: u64, i: usize, v: u64) {
        let Some(frame) = self.h.vcpus.get(&id).map(|h| h.frame) else { return };
        let off = Self::vcpu_off(i);
        if self.obj_peek_word(frame, off) != v {
            self.obj_set_word(frame, off, v);
        }
    }

    /// The META word of VCPU `id`. `None` for a VCPU that does not exist, or whose META holds a backend or state no VCPU writes (a record corrupted behind the kernel's back is refused,
    /// and counted as an object-memory fault, never interpreted).
    pub(super) fn vcpu_meta(&mut self, id: u64) -> Option<VcpuMeta> {
        let m = meta_decode(self.vw(id, W_META)?);
        if m.is_none() {
            self.obj_fault();
        }
        m
    }

    /// [`Kernel::vcpu_meta`] for a `&self` reader.
    pub(super) fn vcpu_meta_peek(&self, id: u64) -> Option<VcpuMeta> {
        meta_decode(self.vw_peek(id, W_META)?)
    }

    /// Write META. The two NMI-tracking bits (`M_NMIB`, `M_NMIS`) are NOT part of [`VcpuMeta`] (a decoded META that carried them grew the VCPU-path frames): they are kept as they stand.
    pub(super) fn vcpu_put_meta(&mut self, id: u64, m: &VcpuMeta) {
        let keep = self.vw_peek(id, W_META).unwrap_or(0) & (M_NMIB | M_NMIS);
        self.vset(id, W_META, meta_encode(m) | keep);
    }

    /// F22c NMI tracking, kept by the kernel (AMD does not report NMI blocking): `(blocked, stepping)`. `blocked`: an NMI was injected and its handler's `iret` has not completed. `stepping`:
    /// the IRET intercept fired and the VCPU is re-entered with TF set so exactly the `iret` runs. Both false for a VCPU that does not exist.
    pub(super) fn vcpu_nmi_of(&self, id: u64) -> (bool, bool) {
        let w = self.vw_peek(id, W_META).unwrap_or(0);
        (w & M_NMIB != 0, w & M_NMIS != 0)
    }

    pub(super) fn vcpu_nmi_put(&mut self, id: u64, blocked: bool, stepping: bool) {
        let w = self.vw_peek(id, W_META).unwrap_or(0) & !(M_NMIB | M_NMIS);
        self.vset(id, W_META, w | bit(blocked, M_NMIB) | bit(stepping, M_NMIS));
    }

    /// Set VCPU `id`'s state (nothing for a VCPU that is not there).
    pub(super) fn vcpu_set_state(&mut self, id: u64, state: VcpuState) {
        if let Some(mut m) = self.vcpu_meta(id) {
            m.state = state;
            self.vcpu_put_meta(id, &m);
        }
    }

    /// The EPT and the task VCPU `id` is bound to (`None` inside: unbound). `None` for a VCPU that does not exist.
    pub(super) fn vcpu_binding_of(&self, id: u64) -> Option<(Option<u64>, Option<u64>)> {
        Some((word_opt(self.vw_peek(id, W_EPT)?), word_opt(self.vw_peek(id, W_TASK)?)))
    }

    pub(super) fn vcpu_put_binding(&mut self, id: u64, ept: Option<u64>, task: Option<u64>) {
        self.vset(id, W_EPT, opt_word(ept));
        self.vset(id, W_TASK, opt_word(task));
    }

    /// The guest registers (rip, rsp, rflags, gp[0..15]).
    pub(super) fn vcpu_regs_of(&self, id: u64) -> Option<VcpuRegs> {
        let mut r = VcpuRegs { rip: self.vw_peek(id, W_REGS)?, rsp: self.vw_peek(id, W_REGS.saturating_add(1))?, rflags: self.vw_peek(id, W_REGS.saturating_add(2))?, gp: [0; 15] };
        for (i, x) in r.gp.iter_mut().enumerate() {
            *x = self.vw_peek(id, W_REGS.saturating_add(3).saturating_add(i)).unwrap_or(0);
        }
        Some(r)
    }

    pub(super) fn vcpu_put_regs(&mut self, id: u64, r: &VcpuRegs) {
        self.vset(id, W_REGS, r.rip);
        self.vset(id, W_REGS.saturating_add(1), r.rsp);
        self.vset(id, W_REGS.saturating_add(2), r.rflags);
        for (i, x) in r.gp.iter().enumerate() {
            self.vset(id, W_REGS.saturating_add(3).saturating_add(i), *x);
        }
    }

    /// Only the guest's rflags (the interrupt-flag read of `vcpu_enter`).
    pub(super) fn vcpu_rflags_of(&self, id: u64) -> u64 {
        self.vw_peek(id, W_REGS.saturating_add(2)).unwrap_or(0)
    }

    /// The last exit, `None` when there was none (or the VCPU does not exist).
    pub(super) fn vcpu_exit_of(&self, id: u64) -> Option<ExitInfo> {
        if !self.vcpu_meta_peek(id)?.has_exit {
            return None;
        }
        let r = self.vw_peek(id, W_EXIT)?;
        Some(ExitInfo {
            reason: (r & 0xFFFF_FFFF) as u32,
            qualification: self.vw_peek(id, W_EXIT.saturating_add(1))?,
            gpa: self.vw_peek(id, W_EXIT.saturating_add(2))?,
            rip: self.vw_peek(id, W_EXIT.saturating_add(3))?,
            instr_len: (r >> 32) as u32,
        })
    }

    pub(super) fn vcpu_put_exit(&mut self, id: u64, x: &ExitInfo) {
        self.vset(id, W_EXIT, u64::from(x.reason) | (u64::from(x.instr_len) << 32));
        self.vset(id, W_EXIT.saturating_add(1), x.qualification);
        self.vset(id, W_EXIT.saturating_add(2), x.gpa);
        self.vset(id, W_EXIT.saturating_add(3), x.rip);
        if let Some(mut m) = self.vcpu_meta(id) {
            m.has_exit = true;
            self.vcpu_put_meta(id, &m);
        }
    }

    /// Exits taken so far.
    pub(super) fn vcpu_exits_of(&self, id: u64) -> Option<u64> {
        self.vw_peek(id, W_EXITS)
    }

    pub(super) fn vcpu_bump_exits(&mut self, id: u64) {
        if let Some(n) = self.vw(id, W_EXITS) {
            self.vset(id, W_EXITS, n.saturating_add(1));
        }
    }

    /// Forced exits (VMX-preemption timer) taken so far.
    pub(super) fn vcpu_preempts_of(&self, id: u64) -> Option<u64> {
        self.vw_peek(id, W_PREEMPT)
    }

    pub(super) fn vcpu_bump_preempts(&mut self, id: u64) {
        if let Some(n) = self.vw(id, W_PREEMPT) {
            self.vset(id, W_PREEMPT, n.saturating_add(1));
        }
    }

    /// The pending vectors (the 256-bit IRR as four words).
    pub(super) fn vcpu_irq_of(&self, id: u64) -> Option<IrqQueue> {
        let mut irr = [0u64; 4];
        for (i, x) in irr.iter_mut().enumerate() {
            *x = self.vw_peek(id, W_IRR.saturating_add(i))?;
        }
        Some(IrqQueue::from_words(irr))
    }

    pub(super) fn vcpu_put_irq(&mut self, id: u64, q: &IrqQueue) {
        for (i, x) in q.words().iter().enumerate() {
            self.vset(id, W_IRR.saturating_add(i), *x);
        }
    }

    /// Mark `vector` pending (raising a pending vector again is the same single pending interrupt, as in an IRR): one word read, one word written. `false` for a VCPU that does not exist.
    pub(super) fn vcpu_irq_raise(&mut self, id: u64, vector: u8) -> bool {
        let i = W_IRR.saturating_add(usize::from(vector >> 6));
        let Some(w) = self.vw(id, i) else { return false };
        self.vset(id, i, w | (1u64 << (vector & 63)));
        true
    }

    /// How many distinct vectors are pending.
    pub(super) fn vcpu_irq_count(&self, id: u64) -> Option<u32> {
        let mut n = 0u32;
        for i in 0..4usize {
            n = n.saturating_add(self.vw_peek(id, W_IRR.saturating_add(i))?.count_ones());
        }
        Some(n)
    }

    /// The one pending non-external event, `None` when there is none (or the VCPU does not exist). A stored event no VCPU writes (a kind out of range) reads as none.
    pub(super) fn vcpu_event_of(&self, id: u64) -> Option<Event> {
        if !self.vcpu_meta_peek(id)?.has_pending {
            return None;
        }
        let e = self.vw_peek(id, W_EVENT)?;
        Some(Event {
            kind: kind_of(e & 0xFF)?,
            vector: ((e >> 8) & 0xFF) as u8,
            error_code: if e & M_EC != 0 { Some((e >> 32) as u32) } else { None },
            insn_len: ((e >> 16) & 0xFF) as u8,
        })
    }

    /// Store (or clear) the pending event and its META flag.
    pub(super) fn vcpu_put_event(&mut self, id: u64, ev: Option<Event>) {
        let w = match ev {
            Some(e) => kind_code(e.kind) | (u64::from(e.vector) << 8) | (u64::from(e.insn_len) << 16) | bit(e.error_code.is_some(), M_EC) | (u64::from(e.error_code.unwrap_or(0)) << 32),
            None => 0,
        };
        self.vset(id, W_EVENT, w);
        if let Some(mut m) = self.vcpu_meta(id) {
            m.has_pending = ev.is_some();
            self.vcpu_put_meta(id, &m);
        }
    }

    /// How many distinct virtual interrupts are pending (the array is searched in place).
    pub(super) fn vcpu_virq_count(&self, id: u64) -> Option<usize> {
        let mut n = 0usize;
        for i in 0..MAX_VIRQS {
            if self.vw_peek(id, W_VIRQ.saturating_add(i))? & VIRQ_PRESENT != 0 {
                n = n.saturating_add(1);
            }
        }
        Some(n)
    }

    /// Make `intid` pending with `prio`: `true` when it is now pending (newly, or already, keeping its first priority), `false` when MAX_VIRQS others are pending.
    pub(super) fn vcpu_virq_insert(&mut self, id: u64, intid: u32, prio: u8) -> bool {
        let mut free: Option<usize> = None;
        for i in 0..MAX_VIRQS {
            let w = self.vw_peek(id, W_VIRQ.saturating_add(i)).unwrap_or(0);
            if w & VIRQ_PRESENT == 0 {
                if free.is_none() {
                    free = Some(i);
                }
            } else if virq_intid(w) == intid {
                return true;
            }
        }
        match free {
            Some(i) => {
                self.vset(id, W_VIRQ.saturating_add(i), VIRQ_PRESENT | (u64::from(prio) << 32) | u64::from(intid));
                true
            }
            None => false,
        }
    }

    /// Remove and return the pending interrupt the hardware list register should take first: the numerically lowest priority value, then the lowest INTID.
    pub(super) fn vcpu_virq_take_best(&mut self, id: u64) -> Option<(u32, u8)> {
        let mut best: Option<(usize, u8, u32)> = None;
        for i in 0..MAX_VIRQS {
            let w = self.vw_peek(id, W_VIRQ.saturating_add(i)).unwrap_or(0);
            if w & VIRQ_PRESENT == 0 {
                continue;
            }
            let (intid, prio) = (virq_intid(w), virq_prio(w));
            // PLANT (`plant_hv_virq_order`): the LOWEST priority (numerically highest) goes first.
            #[cfg(not(feature = "plant_hv_virq_order"))]
            let better = match best {
                None => true,
                Some((_, bp, bi)) => (prio, intid) < (bp, bi),
            };
            #[cfg(feature = "plant_hv_virq_order")]
            let better = match best {
                None => true,
                Some((_, bp, bi)) => (prio, intid) > (bp, bi),
            };
            if better {
                best = Some((i, prio, intid));
            }
        }
        let (i, prio, intid) = best?;
        self.vset(id, W_VIRQ.saturating_add(i), 0);
        Some((intid, prio))
    }

    /// Write a NEW VCPU's record: the frame is zeroed first (a new VCPU never starts with what the frame held), then the META and the binding are stored.
    pub(super) fn vcpu_place(&mut self, id: u64, frame: u64, legacy: bool, backend: Backend, ept: Option<u64>, task: Option<u64>) -> bool {
        // `false` (nothing written) when the home index is full: the callers checked `MAX_VCPUS` first, so this is the same answer asked again, and it is refused, never ignored
        if !self.h.vcpus.insert(id, VcpuHome { frame, legacy }) {
            return false;
        }
        self.vcpu_scrub(frame);
        let m = VcpuMeta { backend, state: VcpuState::Stopped, has_pending: false, has_exit: false, intr: GuestIntrState::default() };
        self.vcpu_put_meta(id, &m);
        self.vcpu_put_binding(id, ept, task);
        true
    }

    /// Zero the record's frame words (a dead VCPU leaves nothing behind).
    pub(super) fn vcpu_scrub(&mut self, frame: u64) {
        for i in 0..VCPU_WORDS {
            self.obj_set_word(frame, Self::vcpu_off(i), 0);
        }
    }

    /// **The PHYSICAL address of the frame VCPU `id`'s record lives in** (HEAP-1): its charged frame for a retyped VCPU. Read-only, for the tests that read that frame through the memory they attached.
    pub fn vcpu_frame(&self, id: u64) -> Option<u64> {
        self.h.vcpus.get(&id).map(|h| self.spaces.real_phys(h.frame))
    }
}

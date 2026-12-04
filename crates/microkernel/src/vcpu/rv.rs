// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22 on RISC-V: the VCPU kernel object for RV64 with the hypervisor extension (H).** The same capability model as the x86 VCPU in `vcpu.rs`, with the RISC-V words for the same ideas:
//!
//!   * the **G-stage root is the EPT object** (`ept_create`, `ept_map`: a guest page is mapped only by presenting the host frame's capability, never more than the mapper held; W^X;
//!     protected ranges). The arch layer builds the hardware Sv39x4 table (`hgatp`) from `ept_model`, the way the x86 arch layer builds EPT from it;
//!   * a **VCPU** (kind Task, object `VCPU_BASE | n`, READ and WRITE) holds the guest register file (`pc` and `x1..x31`), the G-stage it runs under and the TASK it is bound to; it can be made
//!     **unbound** and bound once ([`Kernel::rvcpu_bind`]); an unbound VCPU can neither start nor be entered;
//!   * **events are injected through `hvip`**: [`Kernel::rvcpu_inject`] raises one of the three virtual supervisor interrupts (software, timer, external) and needs WRITE; the arch layer
//!     writes the pending set into `hvip` at the next entry ([`RvEntry::hvip`]). Raising a line again is one interrupt (it is a bit);
//!   * a **guest exit is a fault message**: the arch layer reports the trap's `scause`, `htval`, `stval` and `htinst` ([`RvExit`]) and the guest registers; the kernel raises a
//!     [`FaultKind::VmExit`] fault on the bound task (`addr` = the `scause`, `ip` = the guest pc) and the VMM, the task's fault handler, receives it through the ordinary `receive`. Its reply
//!     word 0 resumes the guest, any other word stops it. A guest page fault the G-stage model already satisfies (another VCPU mapped the page) is a stale exit and resumes WITHOUT a message.
//!     The exit kind the VMM serves first is the **SBI call**: an `ecall` from VS-mode (`scause` 10), whose arguments are in `a0..a7` of the register file the VMM reads.
//!
//! Written from the RISC-V Privileged specification (Hypervisor Extension). What is NOT here: the CSR accesses and the `sret` into VS-mode (the arch layer, `boot_riscv64`), a retype path
//! for the RISC-V VCPU (an RV VCPU is created with [`Kernel::rvcpu_create`] or [`Kernel::rvcpu_new_unbound`]; `retype` still knows only the x86 VCPU), the syscall numbers, and a timer/external
//! interrupt model. Each is a row in the equivalence table.
use super::*;
use synthyrion_capauth::SealedCap;
use hypervisor::Access;

/// `hvip` / `hideleg` bit: virtual supervisor software interrupt.
pub const RV_VSSIP: u64 = 1 << 2;
/// Virtual supervisor timer interrupt.
pub const RV_VSTIP: u64 = 1 << 6;
/// Virtual supervisor external interrupt.
pub const RV_VSEIP: u64 = 1 << 10;
/// `scause` of an `ecall` from VS-mode (the guest's SBI call).
pub const RV_EXIT_VS_ECALL: u64 = 10;
/// `scause` of an instruction guest-page fault.
pub const RV_EXIT_GUEST_FETCH: u64 = 20;
/// `scause` of a load guest-page fault.
pub const RV_EXIT_GUEST_LOAD: u64 = 21;
/// `scause` of a virtual-instruction exception.
pub const RV_EXIT_VIRTUAL_INSTRUCTION: u64 = 22;
/// `scause` of a store/AMO guest-page fault.
pub const RV_EXIT_GUEST_STORE: u64 = 23;

/// The three virtual supervisor interrupt lines `hvip` can raise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RvVirq {
    /// VSSIP: the guest sees SSIP (`scause` interrupt code 1).
    Software,
    /// VSTIP: the guest sees STIP (code 5).
    Timer,
    /// VSEIP: the guest sees SEIP (code 9).
    External,
}

impl RvVirq {
    /// The `hvip` bit.
    pub const fn bit(self) -> u64 {
        match self {
            RvVirq::Software => RV_VSSIP,
            RvVirq::Timer => RV_VSTIP,
            RvVirq::External => RV_VSEIP,
        }
    }
}

/// The guest register file: `pc` (the guest `sepc`) and `x[0..32]` (`x[0]` is always zero).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RvRegs {
    pub pc: u64,
    pub x: [u64; 32],
}

/// What the hardware reported for the last guest trap.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RvExit {
    /// `scause` (an exception code; the interrupt bit is clear for everything a VMM sees).
    pub scause: u64,
    /// `htval`: the faulting guest-physical address >> 2 for a guest page fault.
    pub htval: u64,
    /// `stval`: the guest virtual address (or, for a misaligned access, the low bits of the address).
    pub stval: u64,
    /// `htinst`: the trapped instruction in the hypervisor's transformed form (zero when the hart does not provide it).
    pub htinst: u64,
}

impl RvExit {
    /// The faulting guest-physical address of a guest page fault: `htval << 2 | stval & 3`.
    pub const fn gpa(&self) -> u64 {
        (self.htval << 2) | (self.stval & 3)
    }
}

/// **The VS-level CSRs a guest leaves in the hart** (F25d), one image per VCPU: the arch layer writes it into the hart at every entry and reads it back at every exit, so one VCPU's `vstvec`,
/// `vsscratch` or enabled interrupts are never inherited by the next. (`vsip` is not stored: it is the `hvip` line, which the kernel already keeps per VCPU.) The order of the fields is the order of
/// `synthyrion_rv64::hext::VS_CSRS`, which carries the CSR numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RvVsCsrs {
    pub vsstatus: u64,
    pub vsie: u64,
    pub vstvec: u64,
    pub vsscratch: u64,
    pub vsepc: u64,
    pub vscause: u64,
    pub vstval: u64,
    pub vsatp: u64,
    /// **The Sstc timer compare** (CSR 0x24D): the guest's `stimecmp`. The virtual supervisor timer interrupt (VSTIP) is pending while `time + htimedelta >= vstimecmp`, with NO `hvip` write. Its RESET value
    /// is all ones -- a zero here would be a timer that has already expired, and a fresh guest would take a timer interrupt the moment it enabled STIE.
    pub vstimecmp: u64,
}

impl Default for RvVsCsrs {
    fn default() -> Self {
        RvVsCsrs { vsstatus: 0, vsie: 0, vstvec: 0, vsscratch: 0, vsepc: 0, vscause: 0, vstval: 0, vsatp: 0, vstimecmp: u64::MAX }
    }
}

/// What the arch layer needs to enter the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RvEntry {
    /// This VCPU's VS-level CSR image, to be written into the hart before the `sret`.
    pub vs: RvVsCsrs,
    /// The guest registers (`pc` is written to `sepc`).
    pub regs: RvRegs,
    /// The virtual interrupts to write into `hvip` for this entry.
    pub hvip: u64,
    /// The EPT object id (`EPT_BASE | n`) whose mappings the arch layer turns into the Sv39x4 table behind `hgatp`.
    pub gstage: u64,
}

// F28d unit RV: a RISC-V VCPU's record (the G-stage and task it is bound to, its state, registers, last exit, exit count, `hvip` image and VS-level CSR image) is WORDS in the frame it is charged
// (`vcpu/rv_record.rs`); the kernel keeps only the index entry below.

/// RISC-V VCPU state of the kernel (a field of the x86 [`KernelH`], so the kernel struct is unchanged): one index entry per VCPU, id -> where its record is.
pub(crate) struct RvH {
    /// DESTROY-HEAP-1 kind A: a BOUNDED, non-allocating sorted index of at most `MAX_VCPUS` (16) records, shared with the x86 VCPUs (see `KernelH.vcpus`). Each RISC-V VCPU owns its record frame.
    pub(super) homes: crate::bidx::BoundedIdx<VcpuHome>,
    /// PLANT (`plant_rv_vs_shared`) only: the last VS image ANY VCPU saved -- the hart's behaviour when nothing switches it.
    #[cfg(feature = "plant_rv_vs_shared")]
    hart_vs: RvVsCsrs,
    /// PLANT (`plant_rv_virq_wrong_vcpu`) only: the `hvip` the PREVIOUS entry carried -- what a kernel that does not keep the virtual interrupt lines per VCPU would hand the next one.
    #[cfg(feature = "plant_rv_virq_wrong_vcpu")]
    prev_hvip: u64,
}

impl RvH {
    /// How many RISC-V VCPU objects exist (the shared table bound and the retype's capacity check).
    pub(super) fn count(&self) -> usize {
        self.homes.len()
    }
}

/// Hand-written and NOT inlined, like `KernelH`'s (the boot-stack-depth test convicts an inlined default with temporaries).
impl Default for RvH {
    #[inline(never)]
    fn default() -> Self {
        RvH {
            homes: crate::bidx::BoundedIdx::with_capacity(MAX_VCPUS, VcpuHome { frame: 0, legacy: false }),
            #[cfg(feature = "plant_rv_vs_shared")]
            hart_vs: RvVsCsrs::default(),
            #[cfg(feature = "plant_rv_virq_wrong_vcpu")]
            prev_hvip: 0,
        }
    }
}

impl Kernel {
    fn rv_of(&self, cap: &SealedCap, need: Rights) -> Result<u64, HvError> {
        self.note_check();
        if !self.cap_verify(cap) || cap.kind() != ObjKind::Task || !cap.allows(need) || !self.h.rv.homes.contains_key(&cap.object()) {
            return Err(HvError::Denied);
        }
        Ok(cap.object())
    }

    /// Is the VCPU this capability names a RISC-V one? (The gate's generic VCPU rows serve it by the object's own family.) PLANT (`plant_gate_rv_dispatch_x86`): never -- the generic rows treat every VCPU as x86.
    pub(crate) fn rv_object(&self, cap: &SealedCap) -> bool {
        #[cfg(feature = "plant_gate_rv_dispatch_x86")]
        {
            let _ = cap;
            false
        }
        #[cfg(not(feature = "plant_gate_rv_dispatch_x86"))]
        {
            self.h.rv.homes.contains_key(&cap.object())
        }
    }

    fn rv_task_has_vcpu(&self, task: u64) -> bool {
        // a counted walk over the index; each record is read in place
        for id in self.h.rv.homes.keys() {
            if self.rv_binding_of(*id).is_some_and(|b| b.1 == Some(task)) && self.rv_state_peek(*id).is_some_and(|s| s != VcpuState::Dead) {
                return true;
            }
        }
        self.vcpu_task_has_live(task)
    }

    fn rv_new(&mut self, ept: Option<u64>, task: Option<u64>) -> Result<SealedCap, HvError> {
        // checked, and a sum that overflows is refused like a full table (the census R1 rule: no overflow assertion on a new function)
        match self.h.vcpus.len().checked_add(self.h.rv.homes.len()) {
            Some(n) if n < MAX_VCPUS => {}
            _ => return Err(HvError::Exhausted),
        }
        // the legacy creator (before the seal) takes its record's frame from the allocator, uncharged, as the x86 one does; none left: no VCPU
        let Some(frame) = self.spaces.alloc_frame() else { return Err(HvError::Exhausted) };
        self.h.next_vcpu = self.h.next_vcpu.saturating_add(1);
        let id = VCPU_BASE | self.h.next_vcpu;
        if !self.rv_place(id, frame, true, ept, task) {
            let _ = self.spaces.free_frame(frame);
            return Err(HvError::Exhausted);
        }
        Ok(self.cap_authority.mint(ObjKind::Task, id, Rights::READ.union(Rights::WRITE)))
    }

    /// **A RISC-V VCPU made by `retype` (F25d).** Created UNBOUND like [`Kernel::hv_new_vcpu`]; the caller has shown its authority (the untyped). `None` when the shared VCPU table is full.
    pub(crate) fn hv_new_rvcpu(&mut self, frame: u64) -> Option<u64> {
        #[cfg(not(feature = "plant_hv_cap_precheck_dropped"))]
        match self.h.vcpus.len().checked_add(self.h.rv.homes.len()) {
            Some(n) if n < MAX_VCPUS => {}
            _ => return None,
        }
        self.h.next_vcpu = self.h.next_vcpu.saturating_add(1);
        let id = VCPU_BASE | self.h.next_vcpu;
        // its whole record lives in the frame it was charged (`vcpu/rv_record.rs`), as an x86 VCPU's does
        if !self.rv_place(id, frame, false, None, None) {
            return None;
        }
        Some(id)
    }

    /// **Create a RISC-V VCPU** under the G-stage `ept`, bound to `task`. Needs the hypervisor authority (WRITE), READ on the EPT and a Task capability with WRITE over the task; the task must
    /// exist and carry no live VCPU. Returns the VCPU capability (kind Task, READ and WRITE). Mirrors `vcpu_create`.
    pub fn rvcpu_create(&mut self, hv: &SealedCap, ept: &SealedCap, task_cap: &SealedCap) -> Result<SealedCap, HvError> {
        if !self.hv_authority(hv, Rights::WRITE) {
            return Err(HvError::Denied);
        }
        if self.creation_sealed() {
            return Err(HvError::Denied);
        }
        let eid = self.ept_of(ept, Rights::READ)?;
        if !self.cap_verify(task_cap) || task_cap.kind() != ObjKind::Task || !task_cap.allows(Rights::WRITE) {
            return Err(HvError::Denied);
        }
        let task = task_cap.object();
        if !self.tasks.contains_key(&task) || self.rv_task_has_vcpu(task) {
            return Err(HvError::Invalid);
        }
        self.rv_new(Some(eid), Some(task))
    }

    /// **Create a RISC-V VCPU UNBOUND**: it names no G-stage and no task, so it cannot be started or entered until [`Kernel::rvcpu_bind`] gives it both. Needs the hypervisor authority (WRITE).
    pub fn rvcpu_new_unbound(&mut self, hv: &SealedCap) -> Result<SealedCap, HvError> {
        if !self.hv_authority(hv, Rights::WRITE) {
            return Err(HvError::Denied);
        }
        if self.creation_sealed() {
            return Err(HvError::Denied);
        }
        self.rv_new(None, None)
    }

    /// **Bind an unbound VCPU to a task and a G-stage.** Needs WRITE on the VCPU, WRITE over the task and MAP on the EPT. Refused (`Invalid`, nothing changes): already bound (for life), Dead, no such
    /// task, or the task already carries a live VCPU.
    pub fn rvcpu_bind(&mut self, vcpu: &SealedCap, task_cap: &SealedCap, ept: &SealedCap) -> Result<(), HvError> {
        let id = self.rv_of(vcpu, Rights::WRITE)?;
        let eid = self.ept_of(ept, Rights::MAP)?;
        if !self.cap_verify(task_cap) || task_cap.kind() != ObjKind::Task || !task_cap.allows(Rights::WRITE) {
            return Err(HvError::Denied);
        }
        let task = task_cap.object();
        if !self.tasks.contains_key(&task) || self.rv_task_has_vcpu(task) {
            return Err(HvError::Invalid);
        }
        let (bound_ept, bound_task) = self.rv_binding_of(id).ok_or(HvError::Denied)?;
        let state = self.rv_state(id).ok_or(HvError::Denied)?;
        if bound_ept.is_some() || bound_task.is_some() || state == VcpuState::Dead {
            return Err(HvError::Invalid);
        }
        self.rv_put_binding(id, Some(eid), Some(task));
        Ok(())
    }

    /// Whether the VCPU is bound (needs READ): its G-stage id and task id.
    pub fn rvcpu_binding(&self, vcpu: &SealedCap) -> Option<(Option<u64>, Option<u64>)> {
        let id = self.rv_of(vcpu, Rights::READ).ok()?;
        self.rv_binding_of(id)
    }

    /// Set the guest registers (needs WRITE). Refused (`Invalid`) while the guest runs, for a dead VCPU, and when `x[0]` is not zero (the register is hard-wired).
    pub fn rvcpu_set_regs(&mut self, vcpu: &SealedCap, regs: RvRegs) -> Result<(), HvError> {
        let id = self.rv_of(vcpu, Rights::WRITE)?;
        let state = self.rv_state(id).ok_or(HvError::Denied)?;
        if matches!(state, VcpuState::Running | VcpuState::Dead) || regs.x[0] != 0 {
            return Err(HvError::Invalid);
        }
        self.rv_put_regs(id, &regs);
        Ok(())
    }

    /// The guest registers as of the last exit (needs READ).
    pub fn rvcpu_regs(&self, vcpu: &SealedCap) -> Option<RvRegs> {
        let id = self.rv_of(vcpu, Rights::READ).ok()?;
        self.rv_regs_of(id)
    }

    /// The last exit as the hardware reported it (needs READ).
    pub fn rvcpu_exit_info(&self, vcpu: &SealedCap) -> Option<RvExit> {
        let id = self.rv_of(vcpu, Rights::READ).ok()?;
        self.rv_exit_of(id)
    }

    /// How many exits the VCPU has had (needs READ).
    pub fn rvcpu_exit_count(&self, vcpu: &SealedCap) -> Option<u64> {
        let id = self.rv_of(vcpu, Rights::READ).ok()?;
        self.rv_exits_of(id)
    }

    /// The VCPU's state (needs READ).
    pub fn rvcpu_state(&self, vcpu: &SealedCap) -> Option<VcpuState> {
        let id = self.rv_of(vcpu, Rights::READ).ok()?;
        self.rv_state_peek(id)
    }

    /// **Raise a virtual interrupt line for the guest through `hvip`** (needs WRITE -- the device model / VMM holds it). The line is pending until cleared; raising it again is one interrupt. Refused
    /// for a dead VCPU. PLANT (`plant_rv_inject_noauth`): READ is enough to inject.
    pub fn rvcpu_inject(&mut self, vcpu: &SealedCap, line: RvVirq) -> Result<(), HvError> {
        #[cfg(not(feature = "plant_rv_inject_noauth"))]
        let need = Rights::WRITE;
        #[cfg(feature = "plant_rv_inject_noauth")]
        let need = Rights::READ;
        let id = self.rv_of(vcpu, need)?;
        if self.rv_state(id).ok_or(HvError::Denied)? == VcpuState::Dead {
            return Err(HvError::Invalid);
        }
        // PLANT (`plant_rv_virq_no_vstip`): a timer line is accepted and never raised -- no VSTIP ever reaches the guest.
        #[cfg(feature = "plant_rv_virq_no_vstip")]
        if line == RvVirq::Timer {
            return Ok(());
        }
        let hvip = self.rv_hvip_of(id).ok_or(HvError::Denied)?;
        self.rv_put_hvip(id, hvip | line.bit());
        Ok(())
    }

    /// Clear a virtual interrupt line (needs WRITE): what the VMM does for a timer or external line once the guest has been served.
    pub fn rvcpu_clear(&mut self, vcpu: &SealedCap, line: RvVirq) -> Result<(), HvError> {
        let id = self.rv_of(vcpu, Rights::WRITE)?;
        let hvip = self.rv_hvip_of(id).ok_or(HvError::Denied)?;
        self.rv_put_hvip(id, hvip & !line.bit());
        Ok(())
    }

    /// The `hvip` image that would be written at the next entry (needs READ).
    pub fn rvcpu_pending_hvip(&self, vcpu: &SealedCap) -> Option<u64> {
        let id = self.rv_of(vcpu, Rights::READ).ok()?;
        self.rv_hvip_of(id)
    }

    /// Make a stopped VCPU enterable (needs WRITE). `Invalid` unless it is Stopped AND bound to a G-stage and a task. PLANT (`plant_rv_unbound_start`): the binding is not required.
    pub fn rvcpu_start(&mut self, vcpu: &SealedCap) -> Result<(), HvError> {
        let id = self.rv_of(vcpu, Rights::WRITE)?;
        let (ept, task) = self.rv_binding_of(id).ok_or(HvError::Denied)?;
        let state = self.rv_state(id).ok_or(HvError::Denied)?;
        #[cfg(not(feature = "plant_rv_unbound_start"))]
        let bound = ept.is_some() && task.is_some();
        #[cfg(feature = "plant_rv_unbound_start")]
        let bound = {
            let _ = (ept, task);
            true
        };
        if state != VcpuState::Stopped || !bound {
            return Err(HvError::Invalid);
        }
        self.rv_set_state(id, VcpuState::Runnable);
        Ok(())
    }

    /// Delete a VCPU (needs WRITE); every capability to it stops verifying.
    pub fn rvcpu_destroy(&mut self, vcpu: &SealedCap) -> Result<(), HvError> {
        let id = self.rv_of(vcpu, Rights::WRITE)?;
        self.rv_drop(id);
        self.revoke_object_caps(id);
        Ok(())
    }

    /// A task is leaving the system: every RISC-V VCPU bound to it is Dead.
    pub(super) fn rv_task_retired(&mut self, task: u64) {
        let (ids, n) = self.rv_ids();
        // DESTROY-HEAP-1 kind B (R7): a constant range of MAX_VCPUS that stops at `n` (the ids found), no iterator adaptor, no closure passed to `is_some_and`
        for i in 0..MAX_VCPUS {
            if i >= n {
                break;
            }
            let Some(&id) = ids.get(i) else { break };
            let bound = match self.rv_binding_of(id) {
                Some((_, t)) => t == Some(task),
                None => false,
            };
            if bound {
                self.rv_set_state(id, VcpuState::Dead);
            }
        }
    }

    // ═══════════════════════════════════════ the arch layer's side (the trap path; no capability) ═══════════════

    /// The arch layer asks to enter RISC-V VCPU `id`: its registers, pending `hvip` and G-stage when it is Runnable, and it becomes Running. An unbound or non-runnable VCPU yields nothing.
    pub fn rvcpu_enter(&mut self, id: u64) -> Option<RvEntry> {
        let (ept, task) = self.rv_binding_of(id)?;
        let gstage = ept?;
        if self.rv_state(id)? != VcpuState::Runnable || task.is_none() {
            return None;
        }
        self.rv_set_state(id, VcpuState::Running);
        #[cfg(not(feature = "plant_rv_vs_shared"))]
        let vs = self.rv_vs_of(id)?;
        #[cfg(feature = "plant_rv_vs_shared")]
        let vs = self.h.rv.hart_vs;
        #[cfg(not(feature = "plant_rv_virq_wrong_vcpu"))]
        let hvip = self.rv_hvip_of(id)?;
        #[cfg(feature = "plant_rv_virq_wrong_vcpu")]
        let hvip = {
            let own = self.rv_hvip_of(id)?;
            core::mem::replace(&mut self.h.rv.prev_hvip, own)
        };
        let regs = self.rv_regs_of(id)?;
        Some(RvEntry { vs, regs, hvip, gstage })
    }

    /// **The arch layer saves the VS-level CSRs it read from the hart at an exit.** Accepted only while the VCPU is Running (a save for a VCPU that is not in guest mode would overwrite its image with
    /// another's); `false` when refused. PLANT (`plant_rv_vs_not_saved`): the save is dropped, so the next entry restores a stale image.
    pub fn rvcpu_save_vs(&mut self, id: u64, vs: RvVsCsrs) -> bool {
        #[cfg(feature = "plant_rv_vs_shared")]
        {
            self.h.rv.hart_vs = vs;
        }
        if self.rv_state(id) != Some(VcpuState::Running) {
            return false;
        }
        #[cfg(not(feature = "plant_rv_vs_not_saved"))]
        {
            self.rv_put_vs(id, &vs);
        }
        true
    }

    /// This VCPU's VS-level CSR image (needs READ).
    pub fn rvcpu_vs(&self, vcpu: &SealedCap) -> Option<RvVsCsrs> {
        let id = self.rv_of(vcpu, Rights::READ).ok()?;
        self.rv_vs_of(id)
    }

    /// Set this VCPU's VS-level CSR image (needs WRITE; refused `Invalid` while the guest runs and for a dead VCPU): how a VMM builds the guest's initial state, e.g. a `vstvec`.
    pub fn rvcpu_set_vs(&mut self, vcpu: &SealedCap, vs: RvVsCsrs) -> Result<(), HvError> {
        let id = self.rv_of(vcpu, Rights::WRITE)?;
        let state = self.rv_state(id).ok_or(HvError::Denied)?;
        if matches!(state, VcpuState::Running | VcpuState::Dead) {
            return Err(HvError::Invalid);
        }
        self.rv_put_vs(id, &vs);
        Ok(())
    }

    /// **A GUEST TRAP HAPPENED.** The arch layer reports the trap and the guest registers; the kernel decides. A stale guest page fault resumes; anything else becomes a
    /// [`FaultKind::VmExit`] fault on the bound task (`addr` = the `scause`, `ip` = the guest pc), delivered to its handler through `receive` (the VMM), and the VCPU waits for the answer.
    pub fn rvcpu_exited(&mut self, id: u64, exit: RvExit, regs: RvRegs) -> ExitDisposition {
        if self.rv_state(id) != Some(VcpuState::Running) {
            return ExitDisposition::NotRunning;
        }
        let mut regs = regs;
        regs.x[0] = 0;
        self.rv_put_regs(id, &regs);
        self.rv_put_exit(id, &exit);
        self.rv_bump_exits(id);
        let Some((Some(ept), Some(task))) = self.rv_binding_of(id) else { return ExitDisposition::NotRunning };
        let access = match exit.scause {
            RV_EXIT_GUEST_FETCH => Some(Access::Execute),
            RV_EXIT_GUEST_LOAD => Some(Access::Read),
            RV_EXIT_GUEST_STORE => Some(Access::Write),
            _ => None,
        };
        if let Some(access) = access {
            if self.ept_access_id(ept, exit.gpa(), access).is_ok() {
                self.rv_set_state(id, VcpuState::Runnable);
                return ExitDisposition::Resume;
            }
        }
        let disp = self.raise_fault(task, Fault { kind: FaultKind::VmExit, addr: exit.scause, ip: regs.pc });
        match disp {
            FaultDisposition::Delivered { handler } => {
                self.rv_set_state(id, VcpuState::Waiting);
                ExitDisposition::Delivered { handler }
            }
            FaultDisposition::Killed | FaultDisposition::NotRunning => {
                self.rv_set_state(id, VcpuState::Dead);
                ExitDisposition::Dead
            }
        }
    }

    /// Has the VMM answered? A Waiting VCPU whose task is no longer fault-suspended reads the reply word: 0 resumes the guest, anything else (or a restart with no word) stops it.
    pub fn rvcpu_poll(&mut self, id: u64) -> VcpuPoll {
        let Some((_, bound_task)) = self.rv_binding_of(id) else { return VcpuPoll::Dead };
        let Some(state) = self.rv_state(id) else { return VcpuPoll::Dead };
        let task = bound_task.unwrap_or(0);
        match state {
            VcpuState::Dead => VcpuPoll::Dead,
            VcpuState::Stopped => VcpuPoll::Stopped,
            VcpuState::Runnable | VcpuState::Running => VcpuPoll::Runnable,
            VcpuState::Waiting => {
                if !self.tasks.contains_key(&task) {
                    self.rv_set_state(id, VcpuState::Dead);
                    return VcpuPoll::Dead;
                }
                if self.faulted(task).is_some() {
                    return VcpuPoll::Waiting;
                }
                let word = self.take_fault_resume(task);
                let next = if word == Some(0) { VcpuState::Runnable } else { VcpuState::Stopped };
                self.rv_set_state(id, next);
                if next == VcpuState::Runnable {
                    VcpuPoll::Runnable
                } else {
                    VcpuPoll::Stopped
                }
            }
        }
    }
}

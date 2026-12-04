// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B5 -- TCB operations as capability-gated calls** (lane X86-KERNEL, docs/kernel/SYNTHYRION_SEL4_EQUIVALENCE_2026-10-19.md F8): configure, set priority
//! (SCHED-PRIO-1's maximum-controlled-priority rule), suspend / resume, read / write registers. seL4's TCB invocation set, over this kernel's `Task`
//! capability. Every call verifies the presented sealed capability under THIS kernel's authority first; nothing here takes a bare task id as authority.
//!
//! Rights: `suspend`, `resume`, `write_registers`, `configure` need WRITE on the Task capability; `read_registers` needs READ (a capability that was
//! attenuated to READ can look at a suspended task and can do nothing else to it).
//!
//! REGISTER OWNERSHIP stays in the arch layer: the model holds the SAVED context (`[u64; 18]`: rax rbx rcx rdx rsi rdi rbp rsp r8..r15, rip, rflags),
//! which the arch layer loads when it dispatches the task and stores when it descheduled it. The registers are readable and writable ONLY while the
//! task is suspended -- a running task's registers are not the kernel's to edit, and a write racing a dispatch would be a torn context.
//!
//! A suspended task is not dispatched, and no wake (a reply, a signal, a delivered message, `set_runnable`) reaches it: a message is queued, a reply is
//! kept, and the task runs again only after `resume`. A task that was blocked on a call or a notification when it was suspended stays blocked on that
//! until the answer arrives; `resume` ends only the suspension.
use crate::*;
use synthyrion_capauth::SealedCap;

/// Words in a saved register context.
pub const TCB_REGS: usize = 18;
/// Index of the instruction pointer in a saved context.
pub const TCB_RIP: usize = 16;
/// Index of the flags register in a saved context.
pub const TCB_RFLAGS: usize = 17;
/// RFLAGS bits a ring-3 task may never be handed: IOPL (12..=13), NT (14), VM (17), VIF (19), VIP (20). Bit 1 must be set (architectural).
pub const RFLAGS_FORBIDDEN: u64 = (3 << 12) | (1 << 14) | (1 << 17) | (1 << 19) | (1 << 20);

/// Whether a context may be loaded into a user task: the flags carry no privilege-bearing bit and the reserved bit 1 is set.
pub fn regs_valid(regs: &[u64; TCB_REGS]) -> bool {
    let f = regs[TCB_RFLAGS];
    #[cfg(feature = "plant_tcb_anyflags")]
    {
        let _ = f;
        return true;
    }
    #[cfg(not(feature = "plant_tcb_anyflags"))]
    {
        f & RFLAGS_FORBIDDEN == 0 && f & 2 != 0
    }
}

/// Bytes of an IPC buffer, and its alignment (seL4: 2^9).
pub const IPC_BUFFER_BYTES: u64 = 512;

/// What `tcb_configure` may change in one call (seL4 `TCB_Configure`). Every field is optional; the call is ALL-OR-NOTHING.
#[derive(Clone, Copy, Debug, Default)]
pub struct TcbConfig<'a> {
    /// Strict priority (must not exceed the authority's maximum controlled priority).
    pub priority: Option<u8>,
    /// Maximum controlled priority conferred on the target (must not exceed the authority's own).
    pub mcp: Option<u8>,
    /// Endpoint capability (WRITE) of the task that handles the target's faults.
    pub fault_handler: Option<&'a SealedCap>,
    /// Stride weight of the best-effort tier (at least 1).
    pub weight: Option<u64>,
}

impl Kernel {
    fn tcb_cap(&self, cap: &SealedCap, need: Rights) -> Result<u64, SysResult> {
        #[cfg(feature = "plant_tcb_nogate")]
        {
            let _ = need;
            return Ok(cap.object());
        }
        #[cfg(not(feature = "plant_tcb_nogate"))]
        {
            if !(self.cap_verify(cap) && cap.kind() == ObjKind::Task && cap.allows(need)) {
                return Err(SysResult::Denied);
            }
            let id = cap.object();
            if self.tasks.contains_key(&id) {
                Ok(id)
            } else {
                Err(SysResult::Invalid)
            }
        }
    }

    /// **Suspend** a task (WRITE on its Task capability): it is not dispatched until [`Kernel::tcb_resume`]. Idempotent. `Invalid` for an unknown task.
    pub fn tcb_suspend(&mut self, task_cap: &SealedCap) -> SysResult {
        match self.tcb_cap(task_cap, Rights::WRITE) {
            Ok(id) => self.suspend_id(id),
            Err(e) => e,
        }
    }

    /// The body of [`Kernel::tcb_suspend`] on a task id (the authority was established by the caller).
    fn suspend_id(&mut self, id: u64) -> SysResult {
        let Some(t) = self.tasks.get_mut(&id) else { return SysResult::Invalid };
        if t.x(&self.spaces.obj_ram).suspended.is_none() {
            let (was_runnable, was_held) = (t.core(&self.spaces.obj_ram).runnable, t.held_by_other(&self.spaces.obj_ram));
            t.update_x(&mut self.spaces.obj_ram, |p| p.suspended = Some((was_runnable, was_held)));
            #[cfg(not(feature = "plant_tcb_keeprunning"))]
            {
                t.update_core(&mut self.spaces.obj_ram, |p| p.runnable = false);
            }
        }
        SysResult::Ok(0)
    }

    /// **Resume** a suspended task (WRITE). Ends only the suspension: a task that was blocked on a call, a wait or a fault stays blocked on that. `Invalid`
    /// when the task is not suspended.
    pub fn tcb_resume(&mut self, task_cap: &SealedCap) -> SysResult {
        match self.tcb_cap(task_cap, Rights::WRITE) {
            Ok(id) => self.resume_id(id),
            Err(e) => e,
        }
    }

    /// The body of [`Kernel::tcb_resume`] on a task id.
    fn resume_id(&mut self, id: u64) -> SysResult {
        let Some(t) = self.tasks.get_mut(&id) else { return SysResult::Invalid };
        let Some((was_runnable, was_held)) = t.update_x(&mut self.spaces.obj_ram, |p| p.suspended.take()) else { return SysResult::Invalid };
        // it runs again when nothing else holds it and it was either runnable, or held only by something that has since ended
        if !t.held_by_other(&self.spaces.obj_ram) && (was_runnable || was_held) {
            self.wake_task(id);
        }
        SysResult::Ok(0)
    }

    /// Whether `id` is suspended by a TCB suspension.
    pub fn tcb_is_suspended(&self, id: u64) -> bool {
        self.tasks.get(&id).is_some_and(|t| t.x(&self.spaces.obj_ram).suspended.is_some())
    }

    /// **Write the saved register context** (WRITE) of a SUSPENDED task. `Invalid` when the task is running, or the context would hand it privilege
    /// ([`regs_valid`]); nothing changes in either case.
    pub fn tcb_write_registers(&mut self, task_cap: &SealedCap, regs: &[u64; TCB_REGS]) -> SysResult {
        match self.tcb_cap(task_cap, Rights::WRITE) {
            Ok(id) => self.write_registers_id(id, regs),
            Err(e) => e,
        }
    }

    /// The body of [`Kernel::tcb_write_registers`] on a task id.
    fn write_registers_id(&mut self, id: u64, regs: &[u64; TCB_REGS]) -> SysResult {
        let Some(t) = self.tasks.get_mut(&id) else { return SysResult::Invalid };
        #[cfg(not(feature = "plant_tcb_runningregs"))]
        if t.x(&self.spaces.obj_ram).suspended.is_none() {
            return SysResult::Invalid;
        }
        if !regs_valid(regs) {
            return SysResult::Invalid;
        }
        t.update_x(&mut self.spaces.obj_ram, |p| p.ctx = Some(*regs));
        SysResult::Ok(0)
    }

    /// **Read the saved register context** (READ) of a SUSPENDED task; all zero until a context was written. `Err(Invalid)` when the task is running.
    pub fn tcb_read_registers(&self, task_cap: &SealedCap) -> Result<[u64; TCB_REGS], SysResult> {
        let id = self.tcb_cap(task_cap, Rights::READ)?;
        self.read_registers_id(id)
    }

    /// The body of [`Kernel::tcb_read_registers`] on a task id.
    fn read_registers_id(&self, id: u64) -> Result<[u64; TCB_REGS], SysResult> {
        let t = self.tasks.get(&id).ok_or(SysResult::Invalid)?;
        #[cfg(not(feature = "plant_tcb_runningregs"))]
        if t.x(&self.spaces.obj_ram).suspended.is_none() {
            return Err(SysResult::Invalid);
        }
        Ok(t.x(&self.spaces.obj_ram).ctx.unwrap_or([0; TCB_REGS]))
    }

    /// **Configure** a task in one call (seL4 `TCB_Configure`): priority and maximum controlled priority under the authority's own MCP, a fault
    /// handler, a stride weight. `authority_task` presents its own Task capability and a Task capability (WRITE) for the target. ALL-OR-NOTHING:
    /// every field is checked before any is applied, and a refusal changes nothing.
    pub fn tcb_configure(&mut self, authority_task: u64, authority_cap: &SealedCap, target_cap: &SealedCap, cfg: &TcbConfig<'_>) -> SysResult {
        let ok = |c: &SealedCap| self.cap_verify(c) && c.kind() == ObjKind::Task && c.allows(Rights::WRITE);
        if !ok(authority_cap) || !ok(target_cap) || authority_cap.object() != authority_task {
            return SysResult::Denied;
        }
        let target = target_cap.object();
        let handler = match cfg.fault_handler {
            Some(ep) if !self.cap_ok(ep, ObjKind::Endpoint, Rights::WRITE) => return SysResult::Denied,
            Some(ep) => Some(ep.object()),
            None => None,
        };
        self.configure_ids(authority_task, target, cfg.priority, cfg.mcp, handler, cfg.weight)
    }

    /// The body of [`Kernel::tcb_configure`] on ids: `handler` is the fault handler's task id, its endpoint authority already verified by the caller.
    fn configure_ids(&mut self, authority_task: u64, target: u64, priority: Option<u8>, mcp: Option<u8>, handler: Option<u64>, weight: Option<u64>) -> SysResult {
        let Some(amcp) = self.tasks.get(&authority_task).map(|a| a.x(&self.spaces.obj_ram).mcp) else { return SysResult::Invalid };
        if !self.tasks.contains_key(&target) {
            return SysResult::Invalid;
        }
        // ---- check everything first
        if priority.is_some_and(|p| p > amcp) || mcp.is_some_and(|m| m > amcp) {
            return SysResult::Denied;
        }
        #[cfg(feature = "plant_tcb_partial")]
        if let (Some(p), Some(t)) = (priority, self.tasks.get_mut(&target)) {
            t.update_core(&mut self.spaces.obj_ram, |pc| pc.prio = Some(p)); // the plant: applied BEFORE the remaining checks could refuse
        }
        if handler.is_some_and(|h| h == target || !self.tasks.contains_key(&h)) {
            return SysResult::Invalid;
        }
        // ---- then apply
        let Some(t) = self.tasks.get_mut(&target) else { return SysResult::Invalid };
        if let Some(p) = priority {
            t.update_core(&mut self.spaces.obj_ram, |pc| pc.prio = Some(p));
        }
        if let Some(m) = mcp {
            t.update_x(&mut self.spaces.obj_ram, |p| p.mcp = m);
        }
        if let Some(h) = handler {
            t.update_x(&mut self.spaces.obj_ram, |p| p.fault_handler = Some(h));
        }
        if let Some(w) = weight {
            t.update_core(&mut self.spaces.obj_ram, |p| p.weight = w.max(1));
        }
        SysResult::Ok(0)
    }

    /// **Bind an IPC buffer to a task** (F8; seL4 `TCB_SetIPCBuffer`): WRITE on its Task capability. `vaddr` must be [`IPC_BUFFER_BYTES`]-aligned and the whole buffer must lie inside ONE page range the
    /// task has mapped in its own address space; `0` unbinds. A task still awaiting its sandbox placement has no address space and is `Denied`. A refusal changes nothing.
    /// What this is and is not: the kernel RECORDS and VALIDATES the binding (aligned, backed, per task); SYNTHYRION's messages are registers plus the inbox, so no message is copied through it today.
    pub fn tcb_set_ipc_buffer(&mut self, task_cap: &SealedCap, vaddr: u64) -> SysResult {
        match self.tcb_cap(task_cap, Rights::WRITE) {
            Ok(id) => self.set_ipc_buffer_id(id, vaddr),
            Err(e) => e,
        }
    }

    fn set_ipc_buffer_id(&mut self, id: u64, vaddr: u64) -> SysResult {
        let Some(t) = self.tasks.get(&id) else { return SysResult::Invalid };
        if t.core(&self.spaces.obj_ram).awaiting_placement {
            return SysResult::Denied;
        }
        if vaddr != 0 {
            #[cfg(not(feature = "plant_tcb_ipcbuf_unaligned"))]
            if vaddr % IPC_BUFFER_BYTES != 0 {
                return SysResult::Invalid;
            }
            #[cfg(not(feature = "plant_tcb_ipcbuf_unbacked"))]
            if !self.region_backs(id, vaddr, IPC_BUFFER_BYTES) {
                return SysResult::Invalid;
            }
        }
        let Some(t) = self.tasks.get_mut(&id) else { return SysResult::Invalid };
        t.update_x(&mut self.spaces.obj_ram, |p| p.ipc_buffer = vaddr);
        SysResult::Ok(0)
    }

    /// The IPC buffer bound to `id`, or `None` if none is bound OR the page backing it has since been unmapped (the binding is re-checked on every read, so an `Unmap` can never leave a buffer
    /// pointing at memory the task no longer has).
    pub fn ipc_buffer_of(&self, id: u64) -> Option<u64> {
        let t = self.tasks.get(&id)?;
        let v = t.x(&self.spaces.obj_ram).ipc_buffer;
        #[cfg(not(feature = "plant_tcb_ipcbuf_stale"))]
        if v != 0 && !self.region_backs(id, v, IPC_BUFFER_BYTES) {
            return None;
        }
        if v == 0 {
            None
        } else {
            Some(v)
        }
    }

    // ═══════════════════════════ F8 by pointer: the TCB calls act on a Task capability found in the CALLER's own CSpace ═══════════════════════════

    /// The task a pointer in `caller`'s CSpace names, for a Task capability holding `need`. A pointer that does not resolve, an empty slot, a capability of
    /// another kind or one without the right is `Denied` (the caller named nothing it may use that way); a capability whose task is gone is `Invalid`.
    fn cs_tcb_target(&self, caller: u64, ptr: (u64, u8), need: Rights) -> Result<u64, SysResult> {
        let (kind, object, rights, _) = self.cs_cap(caller, ptr.0, ptr.1).map_err(|_| SysResult::Denied)?;
        if kind != ObjKind::Task {
            return Err(SysResult::Denied);
        }
        if !rights.contains(need) {
            return Err(SysResult::Denied);
        }
        if self.tasks.contains_key(&object) {
            Ok(object)
        } else {
            Err(SysResult::Invalid)
        }
    }

    pub(crate) fn cs_tcb_target_pub(&self, caller: u64, ptr: (u64, u8), need: Rights) -> Result<u64, SysResult> {
        self.cs_tcb_target(caller, ptr, need)
    }

    /// Give a freshly retyped task the scheduling partition of its retyper (`None`, the retyper's partition being unknown, leaves it as it was). A partition equal to the
    /// task's own home partition is stored as "no move", the same normal form [`Kernel::move_task_partition_sealed`] keeps.
    pub(crate) fn birth_partition(&mut self, task: u64, partition: Option<u64>) {
        let Some(part) = partition else { return };
        if let Some(t) = self.tasks.get_mut(&task) {
            let home = if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root };
            t.update_x(&mut self.spaces.obj_ram, |p| p.sched_partition = if part == home { None } else { Some(part) });
        }
    }

    /// **Suspend by pointer** (WRITE on the Task capability the pointer names in the caller's CSpace). Same effect as [`Kernel::tcb_suspend`].
    pub fn cs_tcb_suspend(&mut self, caller: u64, task: (u64, u8)) -> SysResult {
        match self.cs_tcb_target(caller, task, Rights::WRITE) {
            Ok(id) => self.suspend_id(id),
            Err(e) => e,
        }
    }

    /// **Resume by pointer** (WRITE). Same effect as [`Kernel::tcb_resume`].
    pub fn cs_tcb_resume(&mut self, caller: u64, task: (u64, u8)) -> SysResult {
        match self.cs_tcb_target(caller, task, Rights::WRITE) {
            Ok(id) => self.resume_id(id),
            Err(e) => e,
        }
    }

    /// **Write the saved register context by pointer** (WRITE). Same effect and refusals as [`Kernel::tcb_write_registers`].
    pub fn cs_tcb_write_registers(&mut self, caller: u64, task: (u64, u8), regs: &[u64; TCB_REGS]) -> SysResult {
        match self.cs_tcb_target(caller, task, Rights::WRITE) {
            Ok(id) => self.write_registers_id(id, regs),
            Err(e) => e,
        }
    }

    /// **Read the saved register context by pointer** (READ). Same effect and refusals as [`Kernel::tcb_read_registers`].
    pub fn cs_tcb_read_registers(&self, caller: u64, task: (u64, u8)) -> Result<[u64; TCB_REGS], SysResult> {
        let id = self.cs_tcb_target(caller, task, Rights::READ)?;
        self.read_registers_id(id)
    }

    /// **Configure by pointer** (seL4 `TCB_Configure`): the target is the Task capability (WRITE) the pointer names; the AUTHORITY is the caller itself (its own
    /// maximum controlled priority bounds `priority` and `mcp`). The fault handler is an Endpoint capability (WRITE) named by a pointer in the caller's CSpace.
    /// ALL-OR-NOTHING exactly as [`Kernel::tcb_configure`]: every field is checked before any is applied.
    pub fn cs_tcb_configure(&mut self, caller: u64, task: (u64, u8), priority: Option<u8>, mcp: Option<u8>, fault_handler: Option<(u64, u8)>, weight: Option<u64>) -> SysResult {
        let target = match self.cs_tcb_target(caller, task, Rights::WRITE) {
            Ok(id) => id,
            Err(e) => return e,
        };
        let handler = match fault_handler {
            None => None,
            Some(p) => match self.cs_cap(caller, p.0, p.1) {
                Ok((ObjKind::Endpoint, object, rights, _)) if rights.contains(Rights::WRITE) => Some(object),
                _ => return SysResult::Denied,
            },
        };
        self.configure_ids(caller, target, priority, mcp, handler, weight)
    }

    /// **Bind an IPC buffer by pointer** (F8; seL4 `TCB_SetIPCBuffer`): WRITE on the target's Task capability. See [`Kernel::tcb_set_ipc_buffer`].
    pub fn cs_tcb_set_ipc_buffer(&mut self, caller: u64, task: (u64, u8), vaddr: u64) -> SysResult {
        match self.cs_tcb_target(caller, task, Rights::WRITE) {
            Ok(id) => self.set_ipc_buffer_id(id, vaddr),
            Err(e) => e,
        }
    }

    /// **Set the priority by pointer** (seL4 `TCB_SetPriority`): bounded by the caller's own maximum controlled priority.
    pub fn cs_tcb_set_priority(&mut self, caller: u64, task: (u64, u8), priority: u8) -> SysResult {
        self.cs_tcb_configure(caller, task, Some(priority), None, None, None)
    }

    /// **Set the maximum controlled priority by pointer** (seL4 `TCB_SetMCPriority`): bounded by the caller's own.
    pub fn cs_tcb_set_mcp(&mut self, caller: u64, task: (u64, u8), mcp: u8) -> SysResult {
        self.cs_tcb_configure(caller, task, None, Some(mcp), None, None)
    }
}

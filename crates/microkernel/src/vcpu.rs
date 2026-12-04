// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B14 -- THE VCPU KERNEL OBJECT** (owner ruling HYPERVISOR-PLACE-1, 2026-10-19: "the hypervisor should not be a part of the kernel unless you think it should"; coordinator
//! recommendation, answered "as recommended"): only the IRREDUCIBLE privileged part of virtualisation lives in the kernel, as capability-checked objects, and everything else
//! (device models, virtio, guest boot/firmware/ACPI, guest management) is a user-level VMM that holds capabilities and answers messages.
//!
//! What is in the kernel, and nothing more:
//!   * **EPT objects.** A guest-physical address space is a kernel object (capability kind Memory, object `EPT_BASE | n`). A mapping is made only by presenting a capability for the
//!     HOST FRAME it names (a retyped frame, `objects.rs`): `ept_map(ept_cap, gpa, frame_cap, perms)` needs MAP on the EPT, MAP plus the matching READ/WRITE on the frame, and the
//!     guest never gets more than the mapper held (a frame capability attenuated to read-only maps read-only). The mapping table is `hypervisor::Ept`: W^X refused, overlap
//!     refused, protected host ranges unreachable. When a frame is deleted (revoked untyped) every mapping of it goes with it.
//!   * **VCPU objects** (kind Task, object `VCPU_BASE | n`): the guest register file, the EPT it runs under, and the TASK it is bound to. A VCPU is bound to a task the way a
//!     thread is bound to a scheduling entity: its VM-exits are that task's FAULTS.
//!   * **VM-exit delivered as a fault message.** When the arch layer (VMLAUNCH/VMRESUME, `synthyrion_hal`) reports an exit, `vcpu_exited` raises a [`FaultKind::VmExit`] fault on the bound
//!     task: the task is suspended and the exit reaches its fault HANDLER -- the VMM, another task, possibly in another address space -- through the ordinary `receive` as
//!     `Received::Fault`. The VMM reads the exit (`vcpu_exit_info`), the registers (`vcpu_regs`), changes them or the EPT, and answers the one-shot reply capability: reply word 0
//!     resumes the guest, any other word stops it. No handler means the VCPU is dead (the platform's behaviour for a fault with no supervisor).
//!   * An EPT violation the model says is already satisfied (another VCPU mapped the page meanwhile) is a stale exit and resumes WITHOUT a message.
//!
//! What is NOT here: the VMXON/VMCS/VMLAUNCH instructions (ring 0 arch layer, `synthyrion_hal`), a way for ring 3 to call these methods (they are `Kernel` methods like the KERNEL-IPC
//! ones; the syscall numbers are a separate, coordinated change), VPID/ASID management, nested virtualisation, and any device model. Each is a row in the equivalence table.
use super::*;
use synthyrion_capauth::SealedCap;
use alloc::vec::Vec;
use hypervisor::inject::{amd_eventinj, can_inject, intel_entry_info, Deliver, Event, EventKind, GuestIntrState, Inject, IrqQueue, RFLAGS_TF};
use hypervisor::vgic::{lr_pending, VirqBatch, BATCH_CAP};
use hypervisor::{Access, AccessFault, Perms, Range};

mod guestio;
mod ept_tables;
pub(crate) mod io_tree;
mod record;
pub use guestio::{DmaFault, GuestIoError};
#[cfg(any(test, feature = "host-emu"))]
pub(crate) use record::VCPU_WORDS;
use ept_tables::TableRec;
use record::VcpuHome;

// F22 on RISC-V: the same VCPU object model for RV64 with the H extension (`vcpu/rv.rs`).
mod rv;
// F28d unit RV: a RISC-V VCPU's state is words in the frame it is charged (`vcpu/rv_record.rs`), as the x86 VCPU's is (`vcpu/record.rs`).
mod rv_record;
pub use rv::{RvEntry, RvExit, RvRegs, RvVirq, RvVsCsrs, RV_EXIT_GUEST_FETCH, RV_EXIT_GUEST_LOAD, RV_EXIT_GUEST_STORE, RV_EXIT_VIRTUAL_INSTRUCTION, RV_EXIT_VS_ECALL, RV_VSEIP, RV_VSSIP, RV_VSTIP};

/// EPT object ids. Kind Memory; the untyped/frame/scheduling-context ids live in higher bits, the endpoint/notification tags are a different kind.
pub const EPT_BASE: u64 = 1 << 58;
/// VCPU object ids (kind Task; task ids are small, [`SCHEDULE_OBJECT`] is 0).
pub const VCPU_BASE: u64 = 0x0C00_0000_0000_0000; // bits 59 and 58: disjoint from IOSPACE_BASE (1 << 59) and EPT_BASE (1 << 58); tests/object_ranges.rs
/// The authority to create EPTs and VCPUs and to declare host ranges no guest may reach: kind Device, this object.
pub const HV_OBJECT: u64 = 1 << 57;
/// Most EPT objects and VCPUs the kernel will hold.
pub const MAX_EPTS: usize = 16;

/// **GUEST-WX-1: the named right to map write+execute pages into ONE guest EPT.** It is the `EXECUTE` bit of the EPT object capability (no other object's capability uses it for this): an EPT
/// capability from `ept_create` does not carry it; one from `ept_create_guest` does, and attenuation can clear it but never set it. Without it `ept_map` keeps strict W^X.
pub const EPT_GUEST_WX: Rights = Rights::EXECUTE;
pub const MAX_VCPUS: usize = 16;
/// Most virtual interrupts one ARM VCPU may hold pending (F22c): a bounded set, a further distinct INTID is refused `Exhausted`.
pub const MAX_VIRQS: usize = 32;
/// Most protected host ranges.
pub const MAX_PROTECTED: usize = 16;
/// VMX basic exit reason 48: EPT violation (SDM Vol.3 Appendix C).
pub const VMEXIT_EPT_VIOLATION: u32 = 48;
/// VMX basic exit reason 7: interrupt window (SDM Vol.3 Appendix C). AMD's VINTR intercept is translated to the same number.
pub const VMEXIT_INTERRUPT_WINDOW: u32 = 7;
/// VMX basic exit reason 8: NMI window (SDM Vol.3 Appendix C). F22c: the kernel's own exit, exactly as the interrupt window is.
pub const VMEXIT_NMI_WINDOW: u32 = hypervisor::svm::NEUTRAL_NMI_WINDOW;
/// F22c, AMD only: the IRET intercept and the single-step #DB, translated by `hypervisor::svm::to_neutral` to numbers outside the Intel range; both are the kernel's own.
pub const VMEXIT_SVM_IRET: u32 = hypervisor::svm::NEUTRAL_SVM_IRET;
pub const VMEXIT_SVM_STEP: u32 = hypervisor::svm::NEUTRAL_SVM_STEP;
/// Intel basic exit reason 52: the VMX-PREEMPTION TIMER expired. The arch layer arms the timer so that a guest which never exits on its own (a spin loop) is taken out of guest mode on a
/// schedule; the exit is the kernel's own business (F27a R5b) and is never a message to the VMM.
pub const VMEXIT_PREEMPTION_TIMER: u32 = 52;

/// Why a VCPU / EPT call was refused. A refused call changes nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HvError {
    /// The capability does not verify, lacks the right, or names an object that is not (or no longer) what the call needs.
    Denied,
    /// A malformed request: unaligned or empty mapping, a task that does not exist or is already bound, a VCPU in the wrong state.
    Invalid,
    /// The table is full.
    Exhausted,
    /// The guest-physical range is already mapped.
    AlreadyMapped,
    /// The mapping asked for write AND execute.
    WriteExecute,
    /// The host frame lies in a range no guest may reach.
    HitsProtected,
    /// The table that holds this mapping's entry is not installed (E1): retype a table and `ept_install_table` it at the level `ept_missing_level` names. Nothing was allocated.
    MissingLevel,
}

/// The guest register file the kernel keeps for a VCPU. `gp` is `rax, rcx, rdx, rbx, rbp, rsi, rdi, r8..r15` -- the order of `hypervisor::runloop::GuestRegs`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VcpuRegs {
    pub rip: u64,
    pub rsp: u64,
    pub rflags: u64,
    pub gp: [u64; 15],
}

/// What the hardware reported for the last VM-exit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExitInfo {
    /// Basic exit reason (the low 16 bits of the VMCS exit-reason field).
    pub reason: u32,
    pub qualification: u64,
    /// Guest-physical address (EPT violations).
    pub gpa: u64,
    pub rip: u64,
    pub instr_len: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcpuState {
    /// Created or stopped: not enterable until `vcpu_start`.
    Stopped,
    /// Enterable: the arch layer may `vcpu_enter` it.
    Runnable,
    /// In guest mode right now.
    Running,
    /// Its last exit is at the VMM; waiting for the reply.
    Waiting,
    /// Gone: its task died, or an exit found no handler.
    Dead,
}

/// What the arch layer needs to enter the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VcpuEntry {
    /// Which CPU family runs this guest (the arch layer picks VMLAUNCH/VMRESUME or VMRUN from it).
    pub backend: Backend,
    /// What to put into the guest on this entry (F22c): nothing, one external interrupt, or ask for a window exit.
    pub inject: Inject,
    pub regs: VcpuRegs,
    /// The EPT object (`EPT_BASE | n`) the guest runs under; the arch layer builds the hardware tables from `ept_model`.
    pub ept: u64,
}

/// The hardware backend a VCPU runs on. The kernel object, the EPT model, the fault message and the VMM's view are identical for both; only the arch layer differs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// Intel VT-x with EPT.
    Vmx,
    /// AMD-V (SVM) with nested paging.
    Svm,
    /// **F22b / F22c: ARM virtualization extensions** -- a guest at EL1 under the kernel at EL2, stage-2 translation (`hypervisor::stage2`) and GICv2 virtual interrupts
    /// (`hypervisor::vgic`). Its VCPU takes virtual interrupts by `vcpu_inject_virq`, not x86 vectors or events.
    Arm,
}

/// What `vcpu_exited` did with an exit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitDisposition {
    /// A stale EPT violation (the model already allows the access): re-enter at once, no message.
    Resume,
    /// The exit is a fault message at `handler`; the VCPU waits.
    Delivered { handler: u64 },
    /// No live handler (or the task cannot take a fault): the VCPU is dead.
    Dead,
    /// The VCPU does not exist, or was not in guest mode.
    NotRunning,
}

/// What `vcpu_poll` found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcpuPoll {
    /// Re-enter it.
    Runnable,
    /// The VMM has not answered yet.
    Waiting,
    /// The VMM stopped it (reply word other than 0, or the task was restarted).
    Stopped,
    Dead,
}

// EPT-STATE-1: an EPT object's kernel record is ONE packed word (`vcpu/eptrec.rs`); the device-mirror binding is a word of the IO space's own record.
mod eptrec;
pub(crate) use eptrec::EptRec;

/// A frame-death scan under way (PREEMPTIBLE-LONG-OPS-1): the host range of the dying frame, the id the walk of the EPT trees has reached (`eid_next`: the first EPT id not yet finished, so an EPT
/// made or destroyed meanwhile neither shifts the walk nor is visited twice) and the resume point inside that tree.
#[derive(Clone, Copy)]
pub(crate) struct ScanJob {
    frame_obj: u64,
    base: u64,
    len: u64,
    eid_next: u64,
    cursor: u64,
}

/// What `hv_frame_scan_begin` answered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ScanBegin {
    /// The job is now pending: call `hv_frame_scan_step` until it is `Done`.
    Started,
    /// Another frame's scan is pending: finish that one first.
    Busy,
}

/// What `hv_frame_scan_step` answered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ScanStep {
    /// No job pending, or the last one just finished: the frame's mappings are all gone.
    Done,
    /// More positions remain: call again (the work done so far is in `hv_take_scan_cost`).
    Pending,
}

/// Kernel-wide state of this file.
pub(crate) struct KernelH {
    /// DESTROY-HEAP-1 kind A: the EPT objects (id -> packed `EptRec`: the root table frame, legacy flag, backend) as a BOUNDED, non-allocating sorted index of at most `MAX_EPTS` (16) records. Each EPT owns its root table frame (a frame the retype charged or the legacy creator drew), so it can never hold more entries than the arena has frames; `hv_new_ept` refuses a 17th (`None`).
    epts: crate::bidx::BoundedIdx<u64>,
    next_ept: u64,
    /// HEAP-1: the ONLY thing the kernel keeps per VCPU is where its record is (`vcpu/record.rs`): the record itself is in the frame the retype charged.
    /// DESTROY-HEAP-1 kind A: a BOUNDED, non-allocating sorted index of at most `MAX_VCPUS` (16, shared with the RISC-V VCPUs: `vcpus.len() + rv.homes.len() < MAX_VCPUS` is checked before a creation). Each VCPU owns its record frame.
    vcpus: crate::bidx::BoundedIdx<VcpuHome>,
    /// F22 on RISC-V: the RV64 VCPUs (`vcpu/rv.rs`); the id counter below is shared so ids never collide.
    rv: rv::RvH,
    /// HEAP-1 (E1): the retyped paging-structure tables (id -> frame, and where each is linked); the ENTRIES are words in the frames.
    tables: crate::bidx::BoundedIdx<TableRec>,
    next_table: u64,
    /// HEAP-1 E3: installed tables visited by frame-death scans since the revoke step last took the count.
    scan_cost: u64,
    /// PREEMPTIBLE-LONG-OPS-1: the ONE pending frame-death scan (a frame object whose guest mappings are still being removed, a bounded step at a time).
    scan_job: Option<ScanJob>,
    next_vcpu: u64,
    /// Protected host ranges: a FIXED table (F29 R15: no heap push on the ringable `hv_protect` path), the first `protected_n` entries are live.
    protected: [Range; MAX_PROTECTED],
    protected_n: usize,
    /// How many times the kernel's OWN capability checks (`hv_authority`, `ept_of`, `vcpu_of`) have run: a statistic that lets a test observe whether a gate refusal happened BEFORE the kernel was entered
    /// (a wrapping count, never read by a decision). `Cell`: the checks take `&self`.
    checks: core::cell::Cell<u64>,
}

/// Hand-written and NOT inlined: the derived `Default` was inlined into `Kernel::build` (and so into `efi_main`'s deepest chain) together with its temporaries when `checks` was added, which cost
/// about 9.4 KB of boot stack on every image with a kernel (F18's `IrqCtl::default` and captransfer's `bff13ad67` hit the same trap; `tests/boot_stack_depth.rs` convicts it).
impl Default for KernelH {
    #[inline(never)]
    fn default() -> Self {
        KernelH { epts: crate::bidx::BoundedIdx::with_capacity(MAX_EPTS, 0), next_ept: 0, vcpus: crate::bidx::BoundedIdx::with_capacity(MAX_VCPUS, VcpuHome { frame: 0, legacy: false }), rv: rv::RvH::default(), tables: crate::bidx::BoundedIdx::with_capacity(0, TableRec::EMPTY), next_table: 0, scan_cost: 0, scan_job: None, next_vcpu: 0, protected: [Range { start: 0, end: 0 }; MAX_PROTECTED], protected_n: 0, checks: core::cell::Cell::new(0) }
    }
}

impl KernelH {
    /// The tables of a kernel over `frames` arena frames: the table index gets its structural capacity now (reserved once, never grown). Out of line, as `default` is. The default index is EMPTY (no allocation behind
    /// it), so it is moved out and forgotten: an assignment would run its destructor, a census BLOCKED row.
    #[inline(never)]
    pub(crate) fn sized(frames: usize) -> Self {
        let mut h = KernelH::default();
        core::mem::forget(core::mem::replace(&mut h.tables, crate::bidx::BoundedIdx::with_capacity(crate::bidx::table_capacity(frames), TableRec::EMPTY)));
        h
    }
}

impl Kernel {
    // ═══════════════════════════════════════════ authority ═══════════════════════════════════════════

    /// **Mint the hypervisor authority** (kind Device, object [`HV_OBJECT`]). WRITE creates EPTs and VCPUs and declares protected ranges.
    pub fn sealed_hv_cap(&self, rights: Rights) -> SealedCap {
        self.cap_authority.mint(ObjKind::Device, HV_OBJECT, rights)
    }

    fn hv_authority(&self, cap: &SealedCap, need: Rights) -> bool {
        self.note_check();
        // PLANT (`plant_hv_kernel_norights`): the KERNEL's own look at the right is dropped (the gate's is a separate layer; each has its own plant and its own test).
        #[cfg(feature = "plant_hv_kernel_norights")]
        let right_ok = {
            let _ = need;
            true
        };
        #[cfg(not(feature = "plant_hv_kernel_norights"))]
        let right_ok = cap.allows(need);
        self.cap_verify(cap) && cap.kind() == ObjKind::Device && cap.object() == HV_OBJECT && right_ok
    }

    fn note_check(&self) {
        self.h.checks.set(self.h.checks.get().wrapping_add(1));
    }

    /// How many capability checks the hypervisor objects' kernel methods have made (a statistic for tests: a call the gate refuses must leave it unchanged).
    pub fn hv_kernel_checks(&self) -> u64 {
        self.h.checks.get()
    }

    /// The slot path's look at the hypervisor authority (WRITE): the kernel's own `hv_authority`, reachable from `cspace.rs`.
    pub(crate) fn hv_slot_authority(&self, cap: &SealedCap) -> bool {
        self.hv_authority(cap, Rights::WRITE)
    }

    /// Name the hardware family of a space just made by the slot path (`retype_ept_on` does the same for the kernel API).
    pub(crate) fn hv_set_ept_backend(&mut self, eid: u64, backend: Backend) {
        if let Some(mut r) = self.ept_rec(eid) {
            r.backend = Some(backend);
            // rewritten IN PLACE (`get_mut`): the record is not a new object, so this is not a creation site (the retype-only census lists `epts.entry` as the one)
            if let (Some(w), Some(slot)) = (r.pack(), self.h.epts.get_mut(&eid)) {
                *slot = w;
            }
        }
    }

    /// The record of EPT `eid` (its one word, unpacked), or `None` for no such EPT. Plain matches: no closure, no generic callee.
    pub(crate) fn ept_rec(&self, eid: u64) -> Option<EptRec> {
        match self.h.epts.get(&eid) {
            Some(w) => Some(EptRec::unpack(*w)),
            None => None,
        }
    }

    /// The hardware family of EPT `eid` (`None` for either, or for no such EPT).
    pub(crate) fn ept_backend_of(&self, eid: u64) -> Option<Backend> {
        match self.ept_rec(eid) {
            Some(r) => r.backend,
            None => None,
        }
    }

    /// Declare a host-physical range no guest mapping may ever reach (the kernel's own pages, a vault). Needs WRITE on the authority.
    /// Does `[lo, hi)` overlap a range the hypervisor declared protected? (A device region may not.)
    pub(crate) fn hv_overlaps_protected(&self, lo: u64, hi: u64) -> bool {
        let mut hit = false;
        for i in 0..MAX_PROTECTED {
            if i >= self.h.protected_n {
                break;
            }
            if let Some(r) = self.h.protected.get(i) {
                if lo < r.end && r.start < hi {
                    hit = true;
                }
            }
        }
        hit
    }

    pub fn hv_protect(&mut self, hv: &SealedCap, base: u64, len: u64) -> Result<(), HvError> {
        if !self.hv_authority(hv, Rights::WRITE) {
            return Err(HvError::Denied);
        }
        if len == 0 || base.checked_add(len).is_none() {
            return Err(HvError::Invalid);
        }
        let n = self.h.protected_n;
        match self.h.protected.get_mut(n) {
            Some(slot) => *slot = Range::new(base, len),
            None => return Err(HvError::Exhausted),
        }
        self.h.protected_n = n.saturating_add(1);
        Ok(())
    }

    // ═══════════════════════════════════════════ EPT objects ═══════════════════════════════════════════

    /// **Create an EPT object** (an empty guest-physical address space) and return its capability (READ, WRITE, MAP, GRANT). Needs WRITE on the authority.
    pub fn ept_create(&mut self, hv: &SealedCap) -> Result<SealedCap, HvError> {
        if !self.hv_authority(hv, Rights::WRITE) {
            return Err(HvError::Denied);
        }
        // F6/F7-f: after `seal_object_creation` an EPT can only be made by `retype_ept`, which charges an untyped region.
        // PLANT (`plant_f7_ept_unsealed`): the heap creator stays open after the seal.
        if self.creation_sealed() && !cfg!(feature = "plant_f7_ept_unsealed") {
            return Err(HvError::Denied);
        }
        let Some(id) = self.hv_new_ept_legacy() else { return Err(HvError::Exhausted) };
        Ok(self.cap_authority.mint(ObjKind::Memory, id, Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT)))
    }

    /// **Create a GUEST-RAM EPT object** (GUEST-WX-1): like [`Kernel::ept_create`], but the capability it returns also carries the NAMED RIGHT [`EPT_GUEST_WX`] -- the authority to map
    /// writable+executable pages into this one guest address space (a guest decompresses and runs code in its own memory; stage-2 rights are the guest's own business, as in seL4). Needs WRITE
    /// **and GRANT** on the hypervisor authority (stronger than `ept_create`'s WRITE). The default stays W^X: an ordinary `ept_create` capability, or this one attenuated without the right,
    /// cannot map W+X, and no SYNTHYRION or host mapping (the VSpace) ever can. PLANT (`plant_hv_wx_noauth`): the GRANT requirement on the authority is dropped.
    pub fn ept_create_guest(&mut self, hv: &SealedCap) -> Result<SealedCap, HvError> {
        #[cfg(not(feature = "plant_hv_wx_noauth"))]
        let need = Rights::WRITE.union(Rights::GRANT);
        #[cfg(feature = "plant_hv_wx_noauth")]
        let need = Rights::WRITE;
        if !self.hv_authority(hv, need) {
            return Err(HvError::Denied);
        }
        if self.creation_sealed() && !cfg!(feature = "plant_f7_ept_unsealed") {
            return Err(HvError::Denied);
        }
        let Some(id) = self.hv_new_ept_legacy() else { return Err(HvError::Exhausted) };
        Ok(self.cap_authority.mint(ObjKind::Memory, id, Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT).union(EPT_GUEST_WX)))
    }

    /// How many EPT objects exist (the retype's capacity check).
    pub(crate) fn hv_ept_count(&self) -> usize {
        self.h.epts.len()
    }

    /// The legacy (pre-seal) creator's EPT: its root table comes from the allocator, uncharged. `None` when [`MAX_EPTS`] exist or no frame is left.
    fn hv_new_ept_legacy(&mut self) -> Option<u64> {
        // PLANT `plant_hv_cap_precheck_dropped`: the length pre-check is gone and the index's own refusal is the only guard (the test stays green alone, and is RED with `plant_bidx_cap_unchecked` too)
        #[cfg(not(feature = "plant_hv_cap_precheck_dropped"))]
        if self.h.epts.len() >= MAX_EPTS {
            return None;
        }
        let frame = self.spaces.alloc_frame()?;
        let id = self.hv_new_ept(frame, true);
        if id.is_none() {
            let _ = self.spaces.free_frame(frame);
        }
        id
    }

    /// Make an empty EPT object whose root table is the frame at MODEL address `frame` (no authority check: the callers are `ept_create` and the retype). `None` when [`MAX_EPTS`] exist.
    pub(crate) fn hv_new_ept(&mut self, frame: u64, legacy: bool) -> Option<u64> {
        // PLANT `plant_hv_cap_precheck_dropped`: the length pre-check is gone and the index's own refusal is the only guard (the test stays green alone, and is RED with `plant_bidx_cap_unchecked` too)
        #[cfg(not(feature = "plant_hv_cap_precheck_dropped"))]
        if self.h.epts.len() >= MAX_EPTS {
            return None;
        }
        self.h.next_ept = self.h.next_ept.saturating_add(1);
        let id = EPT_BASE | self.h.next_ept;
        // `entry` + `insert`, not `BTreeMap::insert`: `insert` returns the value it replaces and building that `Option<u64>` is a call the entry form never makes (the census classifies the replace path BLOCKED). A fresh id is vacant by
        // construction; an occupied one would be a refusal, never an overwrite. The protected-range Vec is built INSIDE the vacant arm so the occupied path drops nothing.
        // the record is packed BEFORE the entry is taken: a root that does not fit the field (not frame aligned, or at or above 2^56) is a refusal, never a truncation
        let word = EptRec { root: frame, legacy, backend: None }.pack()?;
        // an occupied id is a refusal, never an overwrite (the counter never repeats one); a full index refuses too (`insert` answers false, nothing changed)
        if self.h.epts.contains_key(&id) || !self.h.epts.insert(id, word) {
            return None;
        }
        self.hv_init_root(frame);
        Some(id)
    }

    /// The EPT object is being deleted (its untyped was revoked): it leaves the table with every guest mapping, its epoch slot is freed, and every VCPU bound to it is Dead
    /// (it can never be entered again: its guest-physical address space is gone).
    pub(crate) fn hv_destroy_ept(&mut self, eid: u64) {
        // B24: the device mirror goes first (every mirrored page unmapped from the IO space), then the guest's space
        self.hv_mirror_release(eid);
        self.hv_release_tables(eid);
        let gone = self.h.epts.remove(&eid);
        if let Some(w) = gone {
            let e = EptRec::unpack(w);
            if e.legacy {
                let _ = self.spaces.free_frame(e.root);
            }
        }
        // EPT-STATE-1: the IO space this guest mirrored into no longer names it (the binding is a word of the IO space's record). PLANT (`plant_ept_destroy_keeps_binding`): the word stays -- a dead EPT id is
        // still named as the space's guest.
        #[cfg(not(feature = "plant_ept_destroy_keeps_binding"))]
        self.io_unbind_guest_of_ept(eid);
        self.cap_authority.release_object(ObjKind::Memory, eid);
        // PLANT (`plant_hv_ept_vcpu_alive`): the VCPUs bound to the space are left runnable -- the arch layer is told to enter against a table that is gone.
        #[cfg(not(feature = "plant_hv_ept_vcpu_alive"))]
        {
            let (ids, n) = self.vcpu_ids();
            // DESTROY-HEAP-1 kind B (R7): a constant range of MAX_VCPUS that stops at `n` (the ids found), no iterator adaptor
            for i in 0..MAX_VCPUS {
                if i >= n {
                    break;
                }
                let Some(&id) = ids.get(i) else { break };
                if let Some((Some(e), t)) = self.vcpu_binding_of(id) {
                    if e == eid {
                        self.vcpu_put_binding(id, None, t);
                        self.vcpu_set_state(id, VcpuState::Dead);
                    }
                }
            }
        }
    }

    /// **Delete an EPT / NPT space by capability** (WRITE): its mappings, its capabilities and (as for the retype's death) the VCPUs bound to it. A space made by `retype_ept` keeps its frame charged to its
    /// untyped until that is revoked.
    pub fn ept_destroy(&mut self, ept: &SealedCap) -> Result<(), HvError> {
        let id = self.ept_of(ept, Rights::WRITE)?;
        self.hv_destroy_ept(id);
        Ok(())
    }

    /// The hardware family a space is for (needs READ): `Some(None)` for a space either backend may use, `Some(Some(b))` for one made by `retype_ept_on`.
    pub fn ept_backend(&self, ept: &SealedCap) -> Option<Option<Backend>> {
        let id = self.ept_of(ept, Rights::READ).ok()?;
        match self.ept_rec(id) {
            Some(r) => Some(r.backend),
            None => None,
        }
    }

    /// **F6/F7-f: retype an EPT out of region `ut`** (needs WRITE on it AND WRITE on the hypervisor authority `hv`). Charged ONE frame; dies with the region. `Denied` without either authority,
    /// `Exhausted` when the region or `MAX_EPTS` is full.
    pub fn retype_ept(&mut self, ut: &SealedCap, hv: &SealedCap) -> Result<SealedCap, crate::ObjError> {
        let id = self.obj_cap(ut, Rights::WRITE, true)?;
        if !self.hv_authority(hv, Rights::WRITE) {
            return Err(crate::ObjError::Denied);
        }
        let made = self.retype_in(id, crate::RetypeKind::Ept, 1)?;
        let m = made.first().ok_or(crate::ObjError::Invalid)?;
        // RETYPE-RIGHTS-CEILING-1: never more than the untyped capability's rights (plant `plant_retype_no_ceiling`).
        let ceiling = if cfg!(feature = "plant_retype_no_ceiling") { Rights::ALL } else { ut.rights() };
        Ok(self.cap_authority.mint(ObjKind::Memory, m.object, Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT).intersection(ceiling)))
    }

    /// **F22b / B25: [`Self::retype_ept`] for a named hardware family** -- Intel EPT (`Backend::Vmx`) or AMD NPT (`Backend::Svm`). Same authority, same charge (ONE frame), same death with the region; the space
    /// additionally refuses what that family cannot express (an NPT entry is present = readable: no execute-only, no write-only) and binds only VCPUs of its own family.
    pub fn retype_ept_on(&mut self, ut: &SealedCap, hv: &SealedCap, backend: Backend) -> Result<SealedCap, crate::ObjError> {
        let cap = self.retype_ept(ut, hv)?;
        self.hv_set_ept_backend(cap.object(), backend);
        Ok(cap)
    }

    /// **F6-SCENES: a RETYPED guest-RAM EPT** (GUEST-WX-1 on the real-memory path): [`Self::retype_ept_on`] whose capability also carries the NAMED RIGHT [`EPT_GUEST_WX`] (the authority to map
    /// write+execute pages into this one guest address space). Needs WRITE **and GRANT** on the hypervisor authority (stronger than `retype_ept_on`'s WRITE), exactly as [`Self::ept_create_guest`];
    /// the object is charged one frame to `ut` and its tables are retyped (`ept_provision`), so nothing is created from the kernel heap and the call works after object creation is sealed.
    /// PLANT (`plant_hv_wx_noauth`, shared with `ept_create_guest`): the GRANT requirement on the authority is dropped.
    pub fn retype_ept_guest_on(&mut self, ut: &SealedCap, hv: &SealedCap, backend: Backend) -> Result<SealedCap, crate::ObjError> {
        #[cfg(not(feature = "plant_hv_wx_noauth"))]
        let need = Rights::WRITE.union(Rights::GRANT);
        #[cfg(feature = "plant_hv_wx_noauth")]
        let need = Rights::WRITE;
        if !self.hv_authority(hv, need) {
            return Err(crate::ObjError::Denied);
        }
        let cap = self.retype_ept_on(ut, hv, backend)?;
        Ok(self.cap_authority.mint(ObjKind::Memory, cap.object(), cap.rights().union(EPT_GUEST_WX)))
    }

    /// The EPT a capability names, if it is a genuine, unrevoked EPT capability holding `need`.
    fn ept_of(&self, cap: &SealedCap, need: Rights) -> Result<u64, HvError> {
        self.note_check();
        // PLANT (`plant_hv_kernel_norights`): see `hv_authority`.
        #[cfg(feature = "plant_hv_kernel_norights")]
        let right_ok = {
            let _ = need;
            true
        };
        #[cfg(not(feature = "plant_hv_kernel_norights"))]
        let right_ok = cap.allows(need);
        if !self.cap_verify(cap) || cap.kind() != ObjKind::Memory || !right_ok || !self.h.epts.contains_key(&cap.object()) {
            return Err(HvError::Denied);
        }
        Ok(cap.object())
    }

    /// **Map one 4 KiB guest-physical page to the host frame `frame` names**, with `perms`. Needs MAP on the EPT; the frame capability must carry MAP and, for what the guest is
    /// given, READ (read or execute) and WRITE (write): a mapping can never exceed the rights its mapper held. Refused: unaligned `gpa`, no access at all, a second mapping of
    /// the same guest page, write+execute, a host frame in a protected range.
    pub fn ept_map(&mut self, ept: &SealedCap, gpa: u64, frame: &SealedCap, perms: Perms) -> Result<(), HvError> {
        let id = self.ept_of(ept, Rights::MAP)?;
        if gpa & 0xFFF != 0 || !(perms.read || perms.write || perms.execute) {
            return Err(HvError::Invalid);
        }
        // The backend's permission rule (no execute-only or write-only entry in an AMD nested table or an ARM stage-2 table: a present entry is readable) is enforced in ONE place, the leaf ENCODER
        // (`hypervisor::svm::npt_leaf_entry`, `hypervisor::stage2::s2_leaf_entry`), which refuses with `NotReadable`; `ept_install_leaf` maps that to `Invalid` before anything is written. The
        // capability call used to repeat the rule; it no longer does (one rule, one place). Planted faults: `plant_hv_npt_anyperm` / `plant_hv_arm_anyperm` drop it in the encoders.
        let mut need = Rights::MAP;
        if perms.read || perms.execute {
            need = need.union(Rights::READ);
        }
        if perms.write {
            need = need.union(Rights::WRITE);
        }
        // PLANT (`plant_hv_noframecheck`): the frame capability is judged for MAP only -- a read-only frame capability maps writable.
        #[cfg(feature = "plant_hv_noframecheck")]
        let need = Rights::MAP;
        let fid = self.obj_cap(frame, need, false).map_err(|_| HvError::Denied)?;
        // F29B `frame_death_scan`: a frame whose death scan is pending takes no new guest mapping (a leaf written behind the scan's cursor would outlive the frame)
        #[cfg(not(feature = "plant_f29b_scan_map_allowed"))]
        if self.hv_frame_scan_pending() == Some(fid) {
            return Err(HvError::Denied);
        }
        // F27a U2b: the frame may be a 2 MiB frame (B13 `Frame2M`): the mapping is then the WHOLE frame, 2 MiB, at a 2 MiB-aligned guest address (the hardware tables emit one PD leaf for it).
        // A 1 GiB frame is refused (the modelled arena cannot hold one, and no guest needs it yet).
        let rcap = self.cap_authority.mint(ObjKind::Memory, fid, Rights::READ);
        let len: u64 = match self.frame_size(&rcap).ok_or(HvError::Denied)? {
            synthyrion_vmm::bigpage::PageSize::K4 => 4096,
            synthyrion_vmm::bigpage::PageSize::M2 => 2 << 20,
            synthyrion_vmm::bigpage::PageSize::G1 => return Err(HvError::Invalid),
        };
        // PLANT (`plant_hv_large_noalign`): the alignment of a large mapping is not checked -- a 2 MiB frame maps at an address that is not 2 MiB-aligned.
        #[cfg(not(feature = "plant_hv_large_noalign"))]
        if gpa & (len - 1) != 0 {
            return Err(HvError::Invalid);
        }
        if len != 4096 && self.io_space_of_guest(id).is_some() {
            return Err(HvError::Invalid); // a large frame is not mirrored into a device IO space yet (B24 mirrors 4 KiB pages)
        }
        let host = self.frame_base(&rcap).ok_or(HvError::Denied)?;
        let hr = Range::new(host, len);
        // F29 U10 part 2b: a counted scan over the protected ranges (at most MAX_PROTECTED: `hv_protect` refuses a push at that length), not `iter().any` with a closure
        let mut hit = false;
        let mut pi = 0usize;
        while pi < self.h.protected_n {
            if let Some(p) = self.h.protected.get(pi) {
                if p.overlaps(&hr) {
                    hit = true;
                }
            }
            pi = pi.saturating_add(1);
        }
        if hit {
            return Err(HvError::HitsProtected);
        }
        // GUEST-WX-1: write+execute needs the named right on THIS EPT capability (never a global flag); without it W^X is refused below.
        // PLANT (`plant_hv_wx_noright`): any EPT capability may map W+X.
        #[cfg(not(feature = "plant_hv_wx_noright"))]
        let wx_ok = ept.allows(EPT_GUEST_WX);
        #[cfg(feature = "plant_hv_wx_noright")]
        let wx_ok = true;
        if !self.h.epts.contains_key(&id) {
            return Err(HvError::Denied);
        }
        self.ept_install_leaf(id, gpa, len, host, perms, wx_ok)?;
        // B24: a guest with an assigned device mirrors the page into its IO space (the EPT first, then the device); a refusal takes the EPT page back
        self.hv_mirror_map(id, gpa, fid, perms.write)
    }

    /// **Unmap** the guest page at `gpa`. Needs MAP on the EPT. `Invalid` when nothing was mapped there.
    pub fn ept_unmap(&mut self, ept: &SealedCap, gpa: u64) -> Result<(), HvError> {
        let id = self.ept_of(ept, Rights::MAP)?;
        // B24: the device loses the page BEFORE the guest does (device reach stays inside guest reach at every instant); a page the IO space does not hold is not an error
        if self.ept_leaf_starts_at(id, gpa) {
            self.hv_mirror_unmap(id, gpa)?;
        }
        if self.ept_unmap_id(id, gpa) {
            Ok(())
        } else {
            Err(HvError::Invalid)
        }
    }

    /// The hardware's view of the question: would a guest access of this kind at `gpa` be allowed, and where does it land? Needs READ on the EPT. This is the function the
    /// arch layer's tables must agree with, and what `vcpu_exited` consults for a stale violation.
    pub fn ept_access(&self, ept: &SealedCap, gpa: u64, access: Access) -> Result<u64, AccessFault> {
        match self.ept_of(ept, Rights::READ) {
            Ok(id) => self.ept_access_id(id, gpa, access),
            Err(_) => Err(AccessFault::Unmapped),
        }
    }

    fn ept_access_id(&self, id: u64, gpa: u64, access: Access) -> Result<u64, AccessFault> {
        // PLANT (`plant_hv_noperm`): the permissions are not consulted -- any mapped page allows any access.
        #[cfg(feature = "plant_hv_noperm")]
        {
            let _ = access;
            return self.ept_translate_id(id, gpa).ok_or(AccessFault::Unmapped);
        }
        #[cfg(not(feature = "plant_hv_noperm"))]
        self.ept_walk_access(id, gpa, access)
    }

    /// The EPT's id (needs READ), for the arch layer to walk its leaves with [`Kernel::ept_leaf_from`] and build the hardware tables from.
    pub fn ept_id_of(&self, ept: &SealedCap) -> Option<u64> {
        self.ept_of(ept, Rights::READ).ok()
    }

    /// How many guest pages the EPT maps (needs READ).
    pub fn ept_mapped_pages(&self, ept: &SealedCap) -> Option<usize> {
        let id = self.ept_of(ept, Rights::READ).ok()?;
        self.h.epts.get(&id).map(|_| self.ept_leaf_count(id))
    }

    /// **One BOUNDED step of the frame-death scan for the dying frame object `frame_obj`** (F29B `frame_death_scan`; HEAP-1 E3, owner-approved: no reverse table, PREEMPTIBLE-LONG-OPS-1). Returns
    /// `true` when no guest mapping of the frame is left (the frame has none to scan, or the scan has just finished) and `false` when positions remain: the caller leaves the object alive and charged,
    /// and the next call continues from the cursor in the pending job. The frame's HOST ADDRESS is compared with the host address in every leaf of every EPT tree, by the counted, resumable
    /// [`Kernel::ept_scan_step`]; ONE call is ONE slice: one `hv_frame_scan_step` of at most `EPT_SCAN_UNITS` (64) positions of one tree, so the trees and the slices are later calls, never a loop here (a tree that
    /// finishes ends the call). The positions spent are added to `scan_cost`, which `revoke_untyped_step` charges to its budget. One job is pending at a time: a call for another frame
    /// while one is pending advances THAT job one step (so a pending job is finished by whoever comes next, never stuck behind a caller that does not return) and answers `false`.
    pub(crate) fn hv_frame_death_step(&mut self, frame_obj: u64, frame: Option<(u64, u64)>) -> bool {
        // `frame` = (host address, byte length) of the dying object, read by the CALLER which already holds the object (this step never looks the object up: no `frame_obj_by_id`, no locator walk)
        let Some((base, len)) = frame else {
            return true; // not a live frame object: nothing maps it
        };
        match self.h.scan_job {
            Some(j) if j.frame_obj == frame_obj => {}
            Some(_) => {
                let _ = self.hv_frame_scan_step(ept_tables::EPT_SCAN_UNITS);
                return false;
            }
            None => {
                if !matches!(self.hv_frame_scan_begin(frame_obj, base, len), ScanBegin::Started) {
                    return true;
                }
            }
        }
        // ONE slice a call (F29B ruling: one call prices one slice): the trees are walked by EPT id across calls, so the loop over trees is the CALLER's, never this function's
        // PLANT (`plant_f29b_scan_ignores_pending`): a scan that is not finished is reported as finished: the frame dies with guest mappings left
        #[cfg(feature = "plant_f29b_scan_ignores_pending")]
        if matches!(self.hv_frame_scan_step(ept_tables::EPT_SCAN_UNITS), ScanStep::Pending) {
            self.h.scan_job = None;
            return true;
        }
        matches!(self.hv_frame_scan_step(ept_tables::EPT_SCAN_UNITS), ScanStep::Done)
    }

    /// **One BOUNDED step of a frame-death scan of the EPT `ept`** (needs MAP; PREEMPTIBLE-LONG-OPS-1): every leaf whose host range overlaps `[base, base + len)` is cleared, at most
    /// [`ept_tables::EPT_SCAN_UNITS`] positions a call; `cursor` is the resume point (`0` starts) and `Ok(true)` says the tree is finished. Repeated calls finish the scan, each position once.
    pub fn ept_scan_host_range(&mut self, ept: &SealedCap, base: u64, len: u64, cursor: &mut u64, units: u64) -> Result<bool, HvError> {
        let id = self.ept_of(ept, Rights::MAP)?;
        Ok(self.ept_scan_step(id, base, len, cursor, units).0)
    }

    /// **Start the bounded scan for a dying frame object** (PREEMPTIBLE-LONG-OPS-1). One job is pending at a time: `Busy` when another frame's is. No tree is touched here.
    pub(crate) fn hv_frame_scan_begin(&mut self, frame_obj: u64, base: u64, len: u64) -> ScanBegin {
        if self.h.scan_job.is_some() {
            return ScanBegin::Busy;
        }
        self.h.scan_job = Some(ScanJob { frame_obj, base, len, eid_next: 0, cursor: 0 });
        ScanBegin::Started
    }

    /// **Spend at most `units` positions (clamped to `EPT_SCAN_UNITS`) on the pending scan**: the trees are walked by EPT id from the job's cursor, one `range` query and one bounded
    /// `ept_scan_step` a call. The positions spent are added to `scan_cost` (the revoke step charges them to its budget).
    pub(crate) fn hv_frame_scan_step(&mut self, units: u64) -> ScanStep {
        let Some(mut job) = self.h.scan_job else { return ScanStep::Done };
        let next = self.h.epts.first_from(job.eid_next).map(|(k, _)| k);
        let Some(eid) = next else {
            self.h.scan_job = None;
            return ScanStep::Done;
        };
        let (done, used) = self.ept_scan_step(eid, job.base, job.len, &mut job.cursor, units);
        // the charge is the positions the call examined (at most EPT_SCAN_UNITS) plus the one range query
        self.h.scan_cost = self.h.scan_cost.saturating_add(1).saturating_add(used);
        if done {
            job.eid_next = eid.saturating_add(1);
            job.cursor = 0;
        }
        self.h.scan_job = Some(job);
        ScanStep::Pending
    }

    /// The frame object whose scan is pending, if any (a re-issue of its range must be refused while it is).
    pub(crate) fn hv_frame_scan_pending(&self) -> Option<u64> {
        self.h.scan_job.map(|j| j.frame_obj)
    }

    /// The table-scan work recorded since the last call (installed tables visited by frame-death scans), for the revoke step to charge.
    pub(crate) fn hv_take_scan_cost(&mut self) -> usize {
        let c = self.h.scan_cost;
        self.h.scan_cost = 0;
        usize::try_from(c).unwrap_or(usize::MAX)
    }

    // ═══════════════════════════════════════════ VCPU objects ═══════════════════════════════════════════

    /// **Create a VCPU** under `ept`, bound to `task` (the task whose faults its VM-exits are). Needs the hypervisor authority (WRITE), READ on the EPT and a Task capability
    /// with WRITE over `task`; the task must exist and not already carry a VCPU. Returns the VCPU capability (kind Task, READ and WRITE).
    pub fn vcpu_create(&mut self, hv: &SealedCap, ept: &SealedCap, task_cap: &SealedCap) -> Result<SealedCap, HvError> {
        self.vcpu_create_on(hv, ept, task_cap, Backend::Vmx)
    }

    /// [`Self::vcpu_create`] with the backend named (F22b): the same object, run by VMLAUNCH/VMRESUME (`Vmx`) or by VMRUN (`Svm`).
    pub fn vcpu_create_on(&mut self, hv: &SealedCap, ept: &SealedCap, task_cap: &SealedCap, backend: Backend) -> Result<SealedCap, HvError> {
        if !self.hv_authority(hv, Rights::WRITE) {
            return Err(HvError::Denied);
        }
        // F6/F7-f: after `seal_object_creation` a VCPU can only be made by `retype` (`RetypeKind::Vcpu`, then `vcpu_bind`).
        // PLANT (`plant_f7_vcpu_unsealed`): the heap creator stays open after the seal.
        if self.creation_sealed() && !cfg!(feature = "plant_f7_vcpu_unsealed") {
            return Err(HvError::Denied);
        }
        let eid = self.ept_of(ept, Rights::READ)?;
        if !self.cap_verify(task_cap) || task_cap.kind() != ObjKind::Task || !task_cap.allows(Rights::WRITE) {
            return Err(HvError::Denied);
        }
        let task = task_cap.object();
        if !self.tasks.contains_key(&task) || self.task_has_live_vcpu(task) {
            return Err(HvError::Invalid);
        }
        #[cfg(not(feature = "plant_hv_cap_precheck_dropped"))]
        // the bound is SHARED with the RISC-V VCPUs (found while writing the capacity tests: the x86 creators counted only the x86 table, so 16 x86 and 16 RISC-V could coexist through them; the RISC-V creators and the retype already counted the sum)
        if self.hv_vcpu_count() >= MAX_VCPUS {
            return Err(HvError::Exhausted);
        }
        // the legacy creator (before the seal) takes its record's frame from the allocator, uncharged, as a notification made that way does; none left: no VCPU
        let Some(frame) = self.spaces.alloc_frame() else { return Err(HvError::Exhausted) };
        self.h.next_vcpu = self.h.next_vcpu.saturating_add(1);
        let id = VCPU_BASE | self.h.next_vcpu;
        if !self.vcpu_place(id, frame, true, backend, Some(eid), Some(task)) {
            let _ = self.spaces.free_frame(frame);
            return Err(HvError::Exhausted);
        }
        Ok(self.cap_authority.mint(ObjKind::Task, id, Rights::READ.union(Rights::WRITE)))
    }

    fn vcpu_of(&self, cap: &SealedCap, need: Rights) -> Result<u64, HvError> {
        self.note_check();
        // PLANT (`plant_hv_kernel_norights`): see `hv_authority`.
        #[cfg(feature = "plant_hv_kernel_norights")]
        let right_ok = {
            let _ = need;
            true
        };
        #[cfg(not(feature = "plant_hv_kernel_norights"))]
        let right_ok = cap.allows(need);
        if !self.cap_verify(cap) || cap.kind() != ObjKind::Task || !right_ok || !self.h.vcpus.contains_key(&cap.object()) {
            return Err(HvError::Denied);
        }
        Ok(cap.object())
    }

    /// Set the guest registers. Needs WRITE; refused (`Invalid`) while the guest is in guest mode, and for a dead VCPU.
    pub fn vcpu_set_regs(&mut self, vcpu: &SealedCap, regs: VcpuRegs) -> Result<(), HvError> {
        let id = self.vcpu_of(vcpu, Rights::WRITE)?;
        let m = self.vcpu_meta(id).ok_or(HvError::Denied)?;
        if matches!(m.state, VcpuState::Running | VcpuState::Dead) {
            return Err(HvError::Invalid);
        }
        self.vcpu_put_regs(id, &regs);
        Ok(())
    }

    /// The guest registers as of the last exit (needs READ).
    pub fn vcpu_regs(&self, vcpu: &SealedCap) -> Option<VcpuRegs> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_regs_of(id)
    }

    /// The last VM-exit (needs READ): reason, qualification, guest-physical address, RIP.
    pub fn vcpu_exit_info(&self, vcpu: &SealedCap) -> Option<ExitInfo> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_exit_of(id)
    }

    /// How many exits the VCPU has taken (needs READ).
    pub fn vcpu_exit_count(&self, vcpu: &SealedCap) -> Option<u64> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_exits_of(id)
    }

    /// The preemption count of VCPU `id` for the ARCH LAYER (like `vcpu_poll` / `vcpu_enter`, which also take an id): 0 for an unknown VCPU. The capability-checked reader is `vcpu_preemptions`.
    pub fn vcpu_preemption_count(&self, id: u64) -> u64 {
        self.vcpu_preempts_of(id).unwrap_or(0)
    }

    /// Forced exits (VMX-preemption timer) the VCPU has taken (needs READ). The guest ran for a slice and was taken off the CPU without a message to the VMM.
    pub fn vcpu_preemptions(&self, vcpu: &SealedCap) -> Option<u64> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_preempts_of(id)
    }

    pub fn vcpu_state(&self, vcpu: &SealedCap) -> Option<VcpuState> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_meta_peek(id).map(|m| m.state)
    }

    /// The backend this VCPU runs on (needs READ).
    pub fn vcpu_backend(&self, vcpu: &SealedCap) -> Option<Backend> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_meta_peek(id).map(|m| m.backend)
    }

    /// **Raise an external interrupt for the guest** (needs WRITE -- the device model / VMM holds it). The vector is made pending (raising it again is one interrupt, as in an
    /// IRR); it is injected at the next entry at which the guest can take it. Refused for a dead VCPU.
    pub fn vcpu_inject(&mut self, vcpu: &SealedCap, vector: u8) -> Result<(), HvError> {
        let id = self.vcpu_of(vcpu, Rights::WRITE)?;
        let m = self.vcpu_meta(id).ok_or(HvError::Denied)?;
        if m.state == VcpuState::Dead || m.backend == Backend::Arm {
            return Err(HvError::Invalid); // an ARM VCPU takes virtual interrupts by `vcpu_inject_virq`, not x86 vectors
        }
        if !self.vcpu_irq_raise(id, vector) {
            return Err(HvError::Denied);
        }
        Ok(())
    }

    /// **F22c (ARM): raise a virtual interrupt for the guest, BY CAPABILITY** (needs WRITE on the VCPU -- the device model / VMM holds it). `intid` must be injectable (16..=1019: SGIs carry
    /// a source CPU and 1020.. are special) and the VCPU must be an ARM one. The INTID becomes pending (raising it again is one interrupt) with `priority`; the arch layer takes it at the
    /// next entry (`vcpu_virq_take`) and writes it to a GICH list register. Refused (`Invalid`, nothing queued): a bad INTID, an x86 VCPU, a dead VCPU; `Exhausted` when
    /// [`MAX_VIRQS`] distinct INTIDs are already pending.
    pub fn vcpu_inject_virq(&mut self, vcpu: &SealedCap, intid: u32, priority: u8) -> Result<(), HvError> {
        // PLANT (`plant_hv_virq_noauth`): the VCPU capability need only carry READ -- a read-only holder injects.
        #[cfg(feature = "plant_hv_virq_noauth")]
        let need = Rights::READ;
        #[cfg(not(feature = "plant_hv_virq_noauth"))]
        let need = Rights::WRITE;
        let id = self.vcpu_of(vcpu, need)?;
        let m = self.vcpu_meta(id).ok_or(HvError::Denied)?;
        // PLANT (`plant_hv_virq_anybackend`): the backend is not checked -- an x86 VCPU accepts an ARM virtual interrupt.
        #[cfg(not(feature = "plant_hv_virq_anybackend"))]
        if m.backend != Backend::Arm {
            return Err(HvError::Invalid);
        }
        if m.state == VcpuState::Dead {
            return Err(HvError::Invalid);
        }
        // PLANT (`plant_hv_virq_norange`): the INTID is not range-checked -- an SGI or a special INTID reaches a list register.
        #[cfg(not(feature = "plant_hv_virq_norange"))]
        if lr_pending(intid, priority).is_none() {
            return Err(HvError::Invalid);
        }
        if !self.vcpu_virq_insert(id, intid, priority) {
            return Err(HvError::Exhausted);
        }
        Ok(())
    }

    /// How many distinct virtual interrupts are pending for an ARM guest (needs READ).
    pub fn vcpu_pending_virqs(&self, vcpu: &SealedCap) -> Option<usize> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_virq_count(id)
    }

    /// **The arch layer's side of F22c: hand over up to `free` pending virtual interrupts** (the number of EMPTY list registers it found), highest priority first (the numerically lowest
    /// priority value, then the lowest INTID), at most [`BATCH_CAP`]. A taken interrupt leaves the pending set -- it is now the hardware's, in a list register; one that does not fit
    /// stays pending for the next entry, never dropped. Only a Running ARM VCPU gives any (an entry in progress).
    pub fn vcpu_virq_take(&mut self, id: u64, free: usize) -> VirqBatch {
        let mut batch = VirqBatch::empty();
        let Some(m) = self.vcpu_meta(id) else { return batch };
        if m.backend != Backend::Arm || m.state != VcpuState::Running {
            return batch;
        }
        // PLANT (`plant_hv_virq_overtake`): the free-register count is not honoured -- up to BATCH_CAP are taken whatever fits, and the surplus is LOST.
        #[cfg(not(feature = "plant_hv_virq_overtake"))]
        let room = free.min(BATCH_CAP);
        #[cfg(feature = "plant_hv_virq_overtake")]
        let room = {
            let _ = free;
            BATCH_CAP
        };
        for _ in 0..room {
            // (`plant_hv_virq_order` lives in `vcpu_virq_take_best`: the LOWEST priority goes first)
            let Some((intid, prio)) = self.vcpu_virq_take_best(id) else { break };
            let _ = batch.push(intid, prio);
        }
        batch
    }

    /// **Inject an event into the guest (F22c)** -- needs WRITE on the VCPU, the way `vcpu_inject` does. An external interrupt is `vcpu_inject`'s pending vector. An NMI, a hardware exception or
    /// a software interrupt is validated NOW against what BOTH backends refuse at entry (`hypervisor::inject`: NMI vector 2, exception vector <= 31 and not 2 on AMD, error code only for an exception
    /// and <= 16 bits, instruction length 1..=15 for `INT n` only), because an illegal event makes the VM entry (Intel) or VMRUN (AMD) FAIL, and a guest must not be able to be wedged by its VMM's
    /// arithmetic. Refused (`Invalid`, nothing queued): an illegal event, a dead VCPU, a second event while one is pending. The event is injected at the first entry the delivery rule allows (`vcpu_enter`).
    pub fn vcpu_inject_event(&mut self, vcpu: &SealedCap, ev: Event) -> Result<(), HvError> {
        // PLANT (`plant_hv_inject_noauth`): the VCPU capability is not required to carry WRITE -- a read-only holder injects.
        #[cfg(feature = "plant_hv_inject_noauth")]
        let need = Rights::READ;
        #[cfg(not(feature = "plant_hv_inject_noauth"))]
        let need = Rights::WRITE;
        let id = self.vcpu_of(vcpu, need)?;
        let m = self.vcpu_meta(id).ok_or(HvError::Denied)?;
        if m.state == VcpuState::Dead {
            return Err(HvError::Invalid);
        }
        // PLANT (`plant_hv_inject_novalidate`): the event is queued unchecked -- an illegal one reaches the hardware and fails the entry.
        #[cfg(not(feature = "plant_hv_inject_novalidate"))]
        {
            let legal = match m.backend {
                Backend::Vmx => intel_entry_info(&ev, true, false).map(|_| ()),
                Backend::Svm => amd_eventinj(&ev).map(|_| ()),
                // an ARM guest takes no x86 event: its injection is `vcpu_inject_virq`
                Backend::Arm => return Err(HvError::Invalid),
            };
            if legal.is_err() {
                return Err(HvError::Invalid);
            }
        }
        if ev.kind == EventKind::ExternalInterrupt {
            if !self.vcpu_irq_raise(id, ev.vector) {
                return Err(HvError::Denied);
            }
            return Ok(());
        }
        if m.has_pending {
            return Err(HvError::Invalid);
        }
        self.vcpu_put_event(id, Some(ev));
        Ok(())
    }

    /// The event waiting to be injected, if any (needs READ).
    pub fn vcpu_pending_event(&self, vcpu: &SealedCap) -> Option<Option<Event>> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_meta_peek(id).map(|_| self.vcpu_event_of(id))
    }

    /// How many distinct vectors are pending for the guest (needs READ).
    pub fn vcpu_pending_irqs(&self, vcpu: &SealedCap) -> Option<u32> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_irq_count(id)
    }

    /// Make a stopped VCPU enterable (needs WRITE). `Invalid` unless it is Stopped.
    pub fn vcpu_start(&mut self, vcpu: &SealedCap) -> Result<(), HvError> {
        let id = self.vcpu_of(vcpu, Rights::WRITE)?;
        let m = self.vcpu_meta(id).ok_or(HvError::Denied)?;
        let (ept, task) = self.vcpu_binding_of(id).ok_or(HvError::Denied)?;
        if m.state != VcpuState::Stopped || ept.is_none() || task.is_none() {
            return Err(HvError::Invalid);
        }
        self.vcpu_set_state(id, VcpuState::Runnable);
        Ok(())
    }

    /// Delete a VCPU (needs WRITE); every capability to it stops verifying.
    pub fn vcpu_destroy(&mut self, vcpu: &SealedCap) -> Result<(), HvError> {
        let id = self.vcpu_of(vcpu, Rights::WRITE)?;
        self.vcpu_drop(id);
        self.revoke_object_caps(id);
        Ok(())
    }

    /// **A VCPU made by `retype` (F22a).** The kernel object is created UNBOUND: it names no EPT and no task, so it cannot be started, entered or exited. The caller has already
    /// shown its authority (the untyped), as for a task or a scheduling context; the object holds no power until `vcpu_bind` gives it an EPT and a task.
    ///
    /// **HEAP-1:** `frame` is the MODEL address of the frame `retype` charged for it; the VCPU's whole record is written there (`vcpu/record.rs`) and the kernel keeps only the id -> frame entry.
    pub(crate) fn hv_new_vcpu(&mut self, backend: Backend, frame: u64) -> Option<u64> {
        #[cfg(not(feature = "plant_hv_cap_precheck_dropped"))]
        if self.hv_vcpu_count() >= MAX_VCPUS {
            return None;
        }
        self.h.next_vcpu = self.h.next_vcpu.saturating_add(1);
        let id = VCPU_BASE | self.h.next_vcpu;
        if !self.vcpu_place(id, frame, false, backend, None, None) {
            return None;
        }
        Some(id)
    }

    /// A VCPU leaves the table and its frame goes back holding nothing of it (a legacy frame returns to the allocator).
    fn vcpu_drop(&mut self, id: u64) {
        let Some(home) = self.h.vcpus.remove(&id) else { return };
        self.vcpu_scrub(home.frame);
        if home.legacy {
            let _ = self.spaces.free_frame(home.frame);
        }
    }

    /// The ids of every VCPU in a fixed array (and how many): a walk over the VCPUs loads each record by id, with no allocation.
    fn vcpu_ids(&self) -> ([u64; MAX_VCPUS], usize) {
        let mut ids = [0u64; MAX_VCPUS];
        let mut n = 0usize;
        // DESTROY-HEAP-1 kind B (R7): a counted cursor over the index (`first_from`), a constant range of MAX_VCPUS (the index holds at most that many), no iterator adaptor
        let mut cursor = 0u64;
        for _ in 0..MAX_VCPUS {
            let Some((k, _)) = self.h.vcpus.first_from(cursor) else { break };
            if let Some(slot) = ids.get_mut(n) {
                *slot = k;
            }
            n = n.saturating_add(1);
            cursor = k.saturating_add(1);
        }
        (ids, n)
    }

    /// Is a VCPU of this table (x86 / ARM) bound to `task` and not Dead? (The RISC-V module asks, for its one-VCPU-per-task rule.) A counted walk over the ids; the records are read in place.
    fn vcpu_task_has_live(&self, task: u64) -> bool {
        let (ids, n) = self.vcpu_ids();
        // DESTROY-HEAP-1 kind B (U-B3): a counted loop with early return, no closure passed to an iterator consumer (`any` / `is_some_and`)
        for i in 0..n {
            let Some(&id) = ids.get(i) else { break };
            let bound = match self.vcpu_binding_of(id) {
                Some((_, t)) => t == Some(task),
                None => false,
            };
            if !bound {
                continue;
            }
            if let Some(m) = self.vcpu_meta_peek(id) {
                if m.state != VcpuState::Dead {
                    return true;
                }
            }
        }
        false
    }

    /// VCPU `id` is Dead if it is bound to `task` (a task leaving the system).
    fn vcpu_set_task_dead(&mut self, id: u64, task: u64) {
        if self.vcpu_binding_of(id).is_some_and(|b| b.1 == Some(task)) {
            self.vcpu_set_state(id, VcpuState::Dead);
        }
    }

    /// Whether a VCPU that is not Dead is bound to `task`.
    fn task_has_live_vcpu(&self, task: u64) -> bool {
        for id in self.h.vcpus.keys() {
            if self.vcpu_binding_of(*id).is_some_and(|b| b.1 == Some(task)) && self.vcpu_meta_peek(*id).is_some_and(|m| m.state != VcpuState::Dead) {
                return true;
            }
        }
        false
    }

    /// How many VCPU objects exist (the retype's capacity check).
    pub(crate) fn hv_vcpu_count(&self) -> usize {
        self.h.vcpus.len().saturating_add(self.h.rv.count())
    }

    /// The VCPU object is being deleted (its untyped was revoked): it leaves the table and its epoch slot is freed, so every capability that named it stops verifying.
    pub(crate) fn hv_destroy_vcpu(&mut self, vid: u64) {
        self.vcpu_drop(vid);
        // PLANT (`plant_rv_retype_nodestroy`): revoking the untyped leaves a RISC-V VCPU alive and its capabilities valid.
        #[cfg(not(feature = "plant_rv_retype_nodestroy"))]
        self.rv_drop(vid);
        self.cap_authority.release_object(ObjKind::Task, vid);
    }

    /// A task is leaving the system: every VCPU bound to it is Dead (its exits had nowhere to go), and it can never be entered again.
    pub(crate) fn hv_task_retired(&mut self, task: u64) {
        self.rv_task_retired(task);
        let (ids, n) = self.vcpu_ids();
        // DESTROY-HEAP-1 kind B (R7): a constant range of MAX_VCPUS that stops at `n` (the ids found), no iterator adaptor
        for i in 0..MAX_VCPUS {
            if i >= n {
                break;
            }
            let Some(&id) = ids.get(i) else { break };
            self.vcpu_set_task_dead(id, task);
        }
    }

    /// **Bind a VCPU to a TCB and an EPT (F22a).** Needs WRITE on the VCPU, a Task capability with WRITE over the TCB, and MAP on the EPT. Refused (`Invalid`, nothing changes): the
    /// VCPU is already bound (a binding is for life, as in seL4), is Dead, the task does not exist, or the task already carries a live VCPU. The task's VM-exits become that task's faults.
    pub fn vcpu_bind(&mut self, vcpu: &SealedCap, task_cap: &SealedCap, ept: &SealedCap) -> Result<(), HvError> {
        let id = self.vcpu_of(vcpu, Rights::WRITE)?;
        let eid = self.ept_of(ept, Rights::MAP)?;
        // PLANT (`plant_hv_bind_noauth`): the task capability is not required to carry WRITE -- any Task capability binds.
        #[cfg(feature = "plant_hv_bind_noauth")]
        let need_task = Rights::from_bits_truncate(0);
        #[cfg(not(feature = "plant_hv_bind_noauth"))]
        let need_task = Rights::WRITE;
        if !self.cap_verify(task_cap) || task_cap.kind() != ObjKind::Task || !task_cap.allows(need_task) {
            return Err(HvError::Denied);
        }
        let task = task_cap.object();
        // a capability over a VCPU or a scheduling context is of kind Task too: only an id that IS a live task row is a TCB
        if !self.tasks.contains_key(&task) {
            return Err(HvError::Invalid);
        }
        if self.task_has_live_vcpu(task) {
            return Err(HvError::Invalid);
        }
        // F22b / B25: a VCPU runs under a space made for ITS hardware family (a space made without one is for either)
        // PLANT (`plant_hv_bind_nobackend`): the backend match is not checked -- an Intel VCPU binds to an NPT space and the reverse.
        #[cfg(not(feature = "plant_hv_bind_nobackend"))]
        if let (Some(eb), Some(vb)) = (self.ept_backend_of(eid), self.vcpu_meta_peek(id).map(|m| m.backend)) {
            if eb != vb {
                return Err(HvError::Invalid);
            }
        }
        let m = self.vcpu_meta(id).ok_or(HvError::Denied)?;
        let (bound_ept, bound_task) = self.vcpu_binding_of(id).ok_or(HvError::Denied)?;
        // PLANT (`plant_hv_rebind`): the already-bound refusal is dropped -- a VCPU can be moved to another task or EPT after it has run.
        #[cfg(not(feature = "plant_hv_rebind"))]
        if bound_ept.is_some() || bound_task.is_some() || m.state == VcpuState::Dead {
            return Err(HvError::Invalid);
        }
        #[cfg(feature = "plant_hv_rebind")]
        let _ = (m, bound_ept, bound_task);
        self.vcpu_put_binding(id, Some(eid), Some(task));
        Ok(())
    }

    /// Whether the VCPU is bound (needs READ): its EPT id and task id.
    pub fn vcpu_binding(&self, vcpu: &SealedCap) -> Option<(Option<u64>, Option<u64>)> {
        let id = self.vcpu_of(vcpu, Rights::READ).ok()?;
        self.vcpu_binding_of(id)
    }

    // ═══════════════════════════════════════════ the arch layer's side (the trap path; no capability) ═══════════════════════════════════════════

    /// The arch layer asks to enter VCPU `id` (the id inside the capability): its registers and EPT when it is Runnable, and it becomes Running.
    pub fn vcpu_enter(&mut self, id: u64) -> Option<VcpuEntry> {
        let mut m = self.vcpu_meta(id)?;
        let (bound_ept, bound_task) = self.vcpu_binding_of(id)?;
        let ept = bound_ept?;
        if m.state != VcpuState::Runnable || bound_task.is_none() {
            return None;
        }
        m.state = VcpuState::Running;
        // F22c NMI window, AMD second half: the IRET intercept fired and the guest is re-entered for exactly ONE instruction -- the `iret` -- with TF set in the registers handed to the arch
        // layer (the VCPU's own registers keep the guest's flags). A pending NMI and any pending vector wait: NMIs stay blocked until the single-step trap says the `iret` is done.
        let (mut nmi_blocked, nmi_stepping) = self.vcpu_nmi_of(id);
        #[cfg(not(feature = "plant_hv_nmi_nostep"))]
        if nmi_stepping {
            let mut regs = self.vcpu_regs_of(id)?;
            regs.rflags |= RFLAGS_TF;
            self.vcpu_put_meta(id, &m);
            return Some(VcpuEntry { backend: m.backend, inject: Inject::NmiStep, regs, ept });
        }
        // F22c: an event the VMM asked for (NMI / exception / software interrupt) goes first -- on x86 an exception or an NMI is taken before an external interrupt. It is injected NOW when
        // the delivery rule allows (an NMI waits for NMI blocking and the STI / MOV-SS shadows to end; an exception or a software interrupt is never held), else it STAYS pending and
        // the kernel asks for a window. NMI-WINDOW exiting is not used: a held NMI is re-decided at every later entry (limit stated in 12.8 of the interface doc).
        let mut state = GuestIntrState { rflags_if: self.vcpu_rflags_of(id) & (1 << 9) != 0, ..m.intr };
        // NMI blocking: Intel REPORTS it (interruptibility-state bit 3, read back after every exit); AMD does not without virtual NMI, so the kernel's own record -- an NMI was
        // injected and no `iret` has completed since -- is the truth there.
        state.blocked_by_nmi = match m.backend {
            Backend::Vmx => m.intr.blocked_by_nmi,
            _ => nmi_blocked,
        };
        let mut inject = Inject::None;
        let mut held = false;
        let mut held_nmi = false;
        if let Some(ev) = self.vcpu_event_of(id) {
            // PLANT (`plant_hv_nmi_noblock`): the delivery rule is not consulted for a pending event -- an NMI is injected into a guest that is blocking NMIs or sits in an STI shadow.
            #[cfg(feature = "plant_hv_nmi_noblock")]
            let d = Deliver::Now;
            #[cfg(not(feature = "plant_hv_nmi_noblock"))]
            let d = can_inject(ev.kind, &state);
            match d {
                Deliver::Now => {
                    m.has_pending = false;
                    self.vcpu_put_event(id, None);
                    inject = Inject::Event(ev);
                    // the handler this NMI starts blocks further NMIs until its `iret` completes
                    // PLANT (`plant_hv_nmi_noblocktrack`): the kernel forgets that an injected NMI blocks the next one -- a second NMI is injected INTO the first one's handler (nested).
                    #[cfg(not(feature = "plant_hv_nmi_noblocktrack"))]
                    if ev.kind == EventKind::Nmi {
                        nmi_blocked = true;
                        self.vcpu_nmi_put(id, true, false);
                    }
                }
                Deliver::Window => {
                    held = true;
                    held_nmi = ev.kind == EventKind::Nmi;
                }
            }
        }
        // F22c: the highest pending vector goes in if the guest can take it NOW (IF set, no STI / MOV-SS shadow), else the arch layer is told to wait for a window.
        if inject == Inject::None {
            let mut q = self.vcpu_irq_of(id)?;
            inject = match q.next(&state) {
                None => Inject::None,
                // PLANT (`plant_hv_noinjectgate`): the delivery rule is not consulted -- an interrupt is injected into a guest that has IF clear.
                #[cfg(feature = "plant_hv_noinjectgate")]
                Some((ev, _)) => {
                    q.accept(ev.vector);
                    self.vcpu_put_irq(id, &q);
                    Inject::Vector(ev.vector)
                }
                #[cfg(not(feature = "plant_hv_noinjectgate"))]
                Some((ev, Deliver::Now)) => {
                    q.accept(ev.vector);
                    self.vcpu_put_irq(id, &q);
                    Inject::Vector(ev.vector)
                }
                #[cfg(not(feature = "plant_hv_noinjectgate"))]
                Some((_, Deliver::Window)) => Inject::Window,
            };
            if held && inject == Inject::None {
                inject = Inject::Window;
            }
        }
        // F22c NMI window: a held NMI asks for the exit that fires when ITS blocking ends, not for the interrupt window (which fires on IF and says nothing about NMI blocking: a handler
        // entered through an interrupt gate runs with IF clear). Intel: NMI-window exiting whatever holds the NMI (blocking by NMI, STI or MOV SS -- one control covers all three).
        // AMD: the IRET watch, when it is NMI blocking that holds it; a pure STI shadow still ends by itself and keeps the interrupt window.
        // PLANT (`plant_hv_nmi_nowindow`): the held NMI never asks for its window -- it is re-decided only when something else makes the VCPU exit.
        #[cfg(not(feature = "plant_hv_nmi_nowindow"))]
        if held_nmi && matches!(inject, Inject::None | Inject::Window) && (m.backend == Backend::Vmx || nmi_blocked) {
            inject = Inject::NmiWindow;
        }
        self.vcpu_put_meta(id, &m);
        Some(VcpuEntry { backend: m.backend, inject, regs: self.vcpu_regs_of(id)?, ept })
    }

    /// The arch layer reports the interruptibility facts it read at the exit (Intel interruptibility-state, AMD INTERRUPT_SHADOW / V_NMI_MASK): STI shadow, MOV-SS shadow,
    /// NMI blocking. IF is not reported: the kernel reads it from the guest RFLAGS.
    pub fn vcpu_report_intr_state(&mut self, id: u64, blocked_by_sti: bool, blocked_by_mov_ss: bool, blocked_by_nmi: bool) {
        if let Some(mut m) = self.vcpu_meta(id) {
            m.intr = GuestIntrState { rflags_if: false, blocked_by_sti, blocked_by_mov_ss, blocked_by_nmi };
            self.vcpu_put_meta(id, &m);
        }
    }

    /// **A VM-EXIT HAPPENED ON AN AMD-V CPU.** The arch layer reports the VMCB's EXITCODE / EXITINFO1 / EXITINFO2 as they are; this is the ONE place they are translated
    /// (`hypervisor::svm::to_neutral`) to the neutral [`ExitInfo`] the VMM reads, so a VMM written against Intel's reasons runs unchanged on an AMD host. A VCPU created for
    /// the other backend refuses it.
    pub fn vcpu_exited_svm(&mut self, id: u64, exitcode: u64, exitinfo1: u64, exitinfo2: u64, rip: u64, instr_len: u32, regs: VcpuRegs) -> ExitDisposition {
        match self.vcpu_meta_peek(id) {
            Some(m) if m.backend == Backend::Svm => {}
            _ => return ExitDisposition::NotRunning,
        }
        let n = hypervisor::svm::to_neutral(exitcode, exitinfo1, exitinfo2);
        // PLANT (`plant_hv_svm_native`): the SVM-native form reaches the VMM untranslated -- reason = the raw EXITCODE (0x400 for a nested page fault), qualification = EXITINFO1.
        #[cfg(feature = "plant_hv_svm_native")]
        let n = hypervisor::svm::NeutralExit { reason: exitcode as u32, qualification: exitinfo1, gpa: exitinfo2 };
        self.vcpu_exited(id, ExitInfo { reason: n.reason, qualification: n.qualification, gpa: n.gpa, rip, instr_len }, regs)
    }

    /// **A VM-EXIT HAPPENED ON AN ARM CPU (EL1 guest, EL2 kernel).** The arch layer reports `ESR_EL2`, `HPFAR_EL2`, `FAR_EL2` and the guest's `ELR_EL2` as they are; this is the ONE place
    /// they are translated (`hypervisor::stage2::to_neutral`) to the neutral [`ExitInfo`], so a stage-2 translation / permission fault is the same EPT-violation message the VMM already reads
    /// (a stale one -- the model already allows the access -- resumes without a message) and an HVC is a VMCALL. A VCPU of another backend refuses it.
    /// The guest's registers ride in [`VcpuRegs`] as `rip` = ELR_EL2, `rsp` = SP_EL1, `rflags` = SPSR_EL2 and `gp[0..15]` = x0..x14; the rest of x0..x30 is the arch layer's.
    pub fn vcpu_exited_arm(&mut self, id: u64, esr: u64, hpfar: u64, far: u64, regs: VcpuRegs) -> ExitDisposition {
        match self.vcpu_meta_peek(id) {
            Some(m) if m.backend == Backend::Arm => {}
            _ => return ExitDisposition::NotRunning,
        }
        let n = hypervisor::stage2::to_neutral(esr, hpfar, far);
        self.vcpu_exited(id, ExitInfo { reason: n.reason, qualification: n.qualification, gpa: n.gpa, rip: regs.rip, instr_len: 4 }, regs)
    }

    /// **A VM-EXIT HAPPENED.** The arch layer reports the exit and the guest registers; the kernel decides. A stale EPT violation resumes; anything else becomes a
    /// [`FaultKind::VmExit`] fault on the bound task, delivered to its handler through `receive` (the VMM), and the VCPU waits for the answer.
    pub fn vcpu_exited(&mut self, id: u64, exit: ExitInfo, regs: VcpuRegs) -> ExitDisposition {
        let Some(m) = self.vcpu_meta(id) else { return ExitDisposition::NotRunning };
        // F27a R5a: an exit is only ever REPORTED for a VCPU the arch layer entered (state Running). A VCPU that was never started, is waiting for its VMM's answer, was stopped or is dead has no
        // guest on the CPU to exit. PLANT (`plant_hv_exit_unbound`): the state is not consulted -- an exit "reported" for a stopped or waiting VCPU is accepted and delivered.
        #[cfg(not(feature = "plant_hv_exit_unbound"))]
        if m.state != VcpuState::Running {
            return ExitDisposition::NotRunning;
        }
        self.vcpu_put_regs(id, &regs);
        self.vcpu_put_exit(id, &exit);
        self.vcpu_bump_exits(id);
        let Some((Some(ept), Some(task))) = self.vcpu_binding_of(id) else { return ExitDisposition::NotRunning };
        // F22c: an interrupt-WINDOW exit (Intel basic reason 7; AMD VINTR, translated to 7) is the kernel's own business -- the guest became interruptible while a vector is
        // pending -- and is never a message to the VMM: the VCPU is simply re-entered, and `vcpu_enter` then hands the vector over.
        if exit.reason == VMEXIT_INTERRUPT_WINDOW {
            self.vcpu_set_state(id, VcpuState::Runnable);
            return ExitDisposition::Resume;
        }
        // F22c NMI window. All three exits are the kernel's own business, never a message to the VMM; each leaves the VCPU Runnable and resumes it.
        // Intel's NMI-window exit says NMI blocking (and any STI / MOV-SS shadow) has ended: the next `vcpu_enter` injects the held NMI.
        if exit.reason == VMEXIT_NMI_WINDOW {
            let (_, stepping) = self.vcpu_nmi_of(id);
            self.vcpu_nmi_put(id, false, stepping);
            self.vcpu_set_state(id, VcpuState::Runnable);
            return ExitDisposition::Resume;
        }
        // AMD: the guest is about to execute an `iret` while the IRET watch is on. Any `iret` ends NMI blocking on x86, but only AFTER it has run -- so the next entry runs just that
        // instruction (TF) and the #DB it raises is the moment to unblock. A guest that already has TF set cannot be single-stepped this way (its own trap would be indistinguishable):
        // for it the NMI is released AT the `iret` instead -- a STATED LIMIT (12.13 of the interface doc), the only case in which an NMI can nest.
        if exit.reason == VMEXIT_SVM_IRET {
            {
                // PLANT (`plant_hv_nmi_unblock_at_iret`): the NMI is released at the `iret` itself, before it has run -- the held NMI is injected on top of the handler's frame.
                #[cfg(feature = "plant_hv_nmi_unblock_at_iret")]
                let guest_steps_itself = true;
                #[cfg(not(feature = "plant_hv_nmi_unblock_at_iret"))]
                let guest_steps_itself = regs.rflags & RFLAGS_TF != 0;
                let (blocked, stepping) = self.vcpu_nmi_of(id);
                if guest_steps_itself {
                    self.vcpu_nmi_put(id, false, stepping);
                } else {
                    self.vcpu_nmi_put(id, blocked, true);
                }
                self.vcpu_set_state(id, VcpuState::Runnable);
            }
            return ExitDisposition::Resume;
        }
        // AMD: the single-step trap after that one instruction: the `iret` has completed, NMI blocking is over.
        if exit.reason == VMEXIT_SVM_STEP {
            if self.vcpu_nmi_of(id).1 {
                self.vcpu_nmi_put(id, false, false);
                self.vcpu_set_state(id, VcpuState::Runnable);
                return ExitDisposition::Resume;
            }
        }
        // F27a R5b: a VMX-preemption-timer expiry is the arch layer's forced exit of a guest that did not exit by itself (a spin loop): the VCPU stays Runnable, the VMM is NOT asked, the count
        // moves, and the driver (which sees reason 52) gives the CPU to the scheduler before re-entering. PLANT (`plant_hv_preempt_delivers`): it is raised as a fault like any other exit, so the VMM
        // is woken on every tick and the run no longer spends its slice on the guest.
        #[cfg(not(feature = "plant_hv_preempt_delivers"))]
        if exit.reason == VMEXIT_PREEMPTION_TIMER {
            self.vcpu_set_state(id, VcpuState::Runnable);
            self.vcpu_bump_preempts(id); // a diagnostic counter
            return ExitDisposition::Resume;
        }
        if exit.reason == VMEXIT_EPT_VIOLATION {
            let q = exit.qualification;
            let access = if q & hypervisor::EPTQ_ACCESS_FETCH != 0 {
                Access::Execute
            } else if q & hypervisor::EPTQ_ACCESS_WRITE != 0 {
                Access::Write
            } else {
                Access::Read
            };
            if self.ept_access_id(ept, exit.gpa, access).is_ok() {
                self.vcpu_set_state(id, VcpuState::Runnable);
                return ExitDisposition::Resume;
            }
        }
        let disp = self.raise_fault(task, Fault { kind: FaultKind::VmExit, addr: u64::from(exit.reason), ip: regs.rip });
        // the record is read again AFTER the fault was raised: retiring the task may have marked it Dead already
        match disp {
            FaultDisposition::Delivered { handler } => {
                self.vcpu_set_state(id, VcpuState::Waiting);
                ExitDisposition::Delivered { handler }
            }
            FaultDisposition::Killed | FaultDisposition::NotRunning => {
                self.vcpu_set_state(id, VcpuState::Dead);
                ExitDisposition::Dead
            }
        }
    }

    /// Has the VMM answered? A Waiting VCPU whose task is no longer fault-suspended reads the reply word: 0 resumes the guest, anything else (or a restart with no word)
    /// stops it. A VCPU whose task is gone is Dead.
    pub fn vcpu_poll(&mut self, id: u64) -> VcpuPoll {
        let Some(m) = self.vcpu_meta_peek(id) else { return VcpuPoll::Dead };
        let task = self.vcpu_binding_of(id).and_then(|b| b.1).unwrap_or(0);
        let state = m.state;
        match state {
            VcpuState::Dead => VcpuPoll::Dead,
            VcpuState::Stopped => VcpuPoll::Stopped,
            VcpuState::Runnable | VcpuState::Running => VcpuPoll::Runnable,
            VcpuState::Waiting => {
                if !self.tasks.contains_key(&task) {
                    self.vcpu_set_state(id, VcpuState::Dead);
                    return VcpuPoll::Dead;
                }
                if self.faulted(task).is_some() {
                    return VcpuPoll::Waiting;
                }
                let word = self.take_fault_resume(task);
                let next = if word == Some(0) { VcpuState::Runnable } else { VcpuState::Stopped };
                self.vcpu_set_state(id, next);
                if next == VcpuState::Runnable {
                    VcpuPoll::Runnable
                } else {
                    VcpuPoll::Stopped
                }
            }
        }
    }
}

/// DESTROY-HEAP-1 kind A (vcpus, rv homes, epts): the three bounded indexes refuse the record past their capacity BY NAME, keep every entry they hold, and give a slot back when a record is destroyed. The tests call the
/// creators directly (the retype's own `MAX_*` check sits in front of them in the syscall path, so the INDEX's refusal is not reachable through it). PLANT `plant_hv_cap_precheck_dropped` (the creators' length
/// pre-checks gone, the index the only guard): the EPT and the x86-only VCPU test stay GREEN (defense in depth: each index refuses its own 17th); with `plant_bidx_cap_unchecked` as well (a full index aliases the
/// newcomer onto the last record) they are RED by name. The SHARED x86 + RISC-V bound lives ONLY in the pre-check (each index holds 16 on its own), so that test is RED under the first plant alone.
#[cfg(test)]
mod capacity_tests {
    use super::*;

    const SECRET: [u8; 64] = *b"synt.microkernel.hvcap.test.0001synt.microkernel.hvcap.test.0001";

    fn fr(i: usize) -> u64 {
        crate::space::FRAME_ARENA_BASE + (i as u64) * crate::space::FRAME_SIZE
    }

    #[test]
    fn a_full_ept_index_refuses_the_next_ept_by_name_and_keeps_every_entry() {
        let mut k = Kernel::with_secret(SECRET);
        let ids: alloc::vec::Vec<u64> = (0..MAX_EPTS).map(|i| k.hv_new_ept(fr(100 + i), false).expect("room")).collect();
        assert_eq!(k.hv_ept_count(), MAX_EPTS);
        assert_eq!(k.hv_new_ept(fr(100 + MAX_EPTS), false), None, "the 17th EPT is refused");
        assert_eq!(k.hv_ept_count(), MAX_EPTS, "a refusal changes nothing");
        for id in &ids {
            assert!(k.h.epts.contains_key(id), "EPT {id:#x} is still there after the refusal");
        }
        k.hv_destroy_ept(ids[3]);
        assert_eq!(k.hv_ept_count(), MAX_EPTS - 1, "a destroyed EPT gives its slot back");
        assert!(k.hv_new_ept(fr(300), false).is_some(), "and the next one fits");
    }

    #[test]
    fn a_full_vcpu_index_refuses_the_next_vcpu_by_name_and_keeps_every_entry() {
        let mut k = Kernel::with_secret(SECRET);
        let ids: alloc::vec::Vec<u64> = (0..MAX_VCPUS).map(|i| k.hv_new_vcpu(Backend::Vmx, fr(400 + i)).expect("room")).collect();
        assert_eq!(k.hv_vcpu_count(), MAX_VCPUS);
        assert_eq!(k.hv_new_vcpu(Backend::Vmx, fr(400 + MAX_VCPUS)), None, "the 17th VCPU is refused");
        assert_eq!(k.hv_vcpu_count(), MAX_VCPUS, "a refusal changes nothing");
        for id in &ids {
            assert!(k.h.vcpus.contains_key(id), "VCPU {id:#x} is still there after the refusal");
        }
        k.hv_destroy_vcpu(ids[5]);
        assert_eq!(k.hv_vcpu_count(), MAX_VCPUS - 1, "a destroyed VCPU gives its slot back");
        assert!(k.hv_new_vcpu(Backend::Vmx, fr(500)).is_some(), "and the next one fits");
    }

    /// The RISC-V VCPUs share the x86 bound: with half the slots x86 and the rest RISC-V the next of either kind is refused.
    #[test]
    fn the_riscv_and_x86_vcpus_share_one_bound_and_both_indexes_refuse_by_name() {
        let mut k = Kernel::with_secret(SECRET);
        let half = MAX_VCPUS / 2;
        let mut ids = alloc::vec::Vec::new();
        for i in 0..half {
            ids.push(k.hv_new_vcpu(Backend::Vmx, fr(600 + i)).expect("x86 room"));
        }
        for i in 0..MAX_VCPUS - half {
            ids.push(k.hv_new_rvcpu(fr(700 + i)).expect("riscv room"));
        }
        assert_eq!(k.hv_vcpu_count(), MAX_VCPUS);
        assert_eq!(k.hv_new_vcpu(Backend::Vmx, fr(800)), None, "an x86 VCPU past the shared bound is refused");
        assert_eq!(k.hv_new_rvcpu(fr(801)), None, "a RISC-V VCPU past the shared bound is refused");
        assert_eq!(k.hv_vcpu_count(), MAX_VCPUS);
        for id in &ids {
            assert!(k.h.vcpus.contains_key(id) || k.h.rv.homes.contains_key(id), "VCPU {id:#x} is still there after the refusals");
        }
    }
}

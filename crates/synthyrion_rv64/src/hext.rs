// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The RISC-V hypervisor extension (H), the encodings an HS-mode kernel needs to run a guest** (F25d / F22 on RISC-V).
//!
//! Facts from the RISC-V Privileged Architecture specification, chapter "Hypervisor Extension" (version 1.0, ratified): the `hstatus` fields, the guest-page-fault
//! causes, `hgatp` and the Sv39x4 G-stage translation (a 41-bit guest-physical address, a 16 KiB root table, G-stage leaf entries that must have U=1), and the rule
//! that `htval` holds the faulting guest-physical address shifted right by two. Nothing is ported from another kernel. Pure values; no `unsafe`, no `alloc`.
//!
//! Every constructor REFUSES what the specification reserves (a misaligned root, a VMID that does not fit, a writable AND executable leaf, W without R) instead of
//! building a value the hardware would treat as "reserved".

/// CSR numbers (Privileged spec, hypervisor-level CSRs).
/// **The VS-level CSRs a guest leaves in the hart, in the order of `microkernel::RvVsCsrs`** (F25d): `(name, CSR number)` from the privileged specification, hypervisor extension chapter ("Virtual
/// Supervisor Registers"). `vsip` (0x244) is not here: it is the `hvip` line the kernel keeps per VCPU.
pub const VS_CSRS: [(&str, u16); 9] = [
    ("vsstatus", 0x200),
    ("vsie", 0x204),
    ("vstvec", 0x205),
    ("vsscratch", 0x240),
    ("vsepc", 0x241),
    ("vscause", 0x242),
    ("vstval", 0x243),
    ("vsatp", 0x280),
    ("vstimecmp", 0x24D),
];
/// `henvcfg` (0x60A): bit 63 STCE enables the Sstc `stimecmp` for VS-mode (it aliases `vstimecmp`). `hcounteren` (0x606): bit 1 TM lets the guest read `time`.
pub const CSR_HENVCFG: u16 = 0x60A;
pub const CSR_HCOUNTEREN: u16 = 0x606;
pub const HENVCFG_STCE: u64 = 1 << 63;
pub const HCOUNTEREN_TM: u64 = 1 << 1;
pub const CSR_HSTATUS: u16 = 0x600;
/// `hedeleg`.
pub const CSR_HEDELEG: u16 = 0x602;
/// `hideleg`.
pub const CSR_HIDELEG: u16 = 0x603;
/// `htval`.
pub const CSR_HTVAL: u16 = 0x643;
/// `htinst`.
pub const CSR_HTINST: u16 = 0x64A;
/// `hgatp`.
pub const CSR_HGATP: u16 = 0x680;

/// `hstatus.GVA`: the trap's `stval` holds a guest VIRTUAL address.
pub const HSTATUS_GVA: u64 = 1 << 6;
/// `hstatus.SPV`: the hart was virtualised (V=1) when the trap was taken; also selects V on `sret`.
pub const HSTATUS_SPV: u64 = 1 << 7;
/// `hstatus.VSXL` is bits 33:32 (the XLEN of VS-mode); 2 means 64 bits.
pub const fn hstatus_vsxl(hstatus: u64) -> u64 {
    (hstatus >> 32) & 3
}

/// `hgatp.MODE`: no G-stage translation (guest-physical equals host-physical).
pub const HGATP_MODE_BARE: u64 = 0;
/// `hgatp.MODE`: Sv39x4.
pub const HGATP_MODE_SV39X4: u64 = 8;
/// Largest VMID (the field is 14 bits wide on RV64).
pub const VMID_MAX: u64 = (1 << 14) - 1;
/// The Sv39x4 root table is four pages, 16 KiB aligned.
pub const ROOT_BYTES: u64 = 16 * 1024;
/// Page size.
pub const PAGE: u64 = 4096;
/// Sv39x4 guest-physical addresses are 41 bits.
pub const GPA_LIMIT: u64 = 1 << 41;

/// Why a value was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HextError {
    /// The Sv39x4 root is not 16 KiB aligned (observed address).
    RootMisaligned(u64),
    /// The VMID does not fit 14 bits (observed).
    VmidTooWide(u64),
    /// The host-physical page number does not fit the 44-bit PPN field (observed address).
    PpnTooWide(u64),
    /// A table or page address is not 4 KiB aligned (observed address).
    Misaligned(u64),
    /// A leaf with W set and R clear (reserved by the specification).
    WriteWithoutRead,
    /// A leaf with W and X both set: the kernel's W^X rule (the specification allows it; SYNTHYRION does not build it).
    WriteAndExecute,
    /// A leaf with no permission at all (R=W=X=0 is a pointer to the next level, not a leaf).
    NoPermission,
    /// A guest-physical address beyond the 41 bits Sv39x4 can name (observed).
    GpaTooWide(u64),
}

/// Encode `hgatp` (RV64): MODE in 63:60, VMID in 57:44, PPN of the root in 43:0. The Sv39x4 root must be 16 KiB aligned.
pub fn hgatp(mode: u64, vmid: u64, root_pa: u64) -> Result<u64, HextError> {
    if vmid > VMID_MAX {
        return Err(HextError::VmidTooWide(vmid));
    }
    if mode == HGATP_MODE_SV39X4 && root_pa % ROOT_BYTES != 0 {
        return Err(HextError::RootMisaligned(root_pa));
    }
    if root_pa % PAGE != 0 {
        return Err(HextError::Misaligned(root_pa));
    }
    let ppn = root_pa >> 12;
    if ppn >> 44 != 0 {
        return Err(HextError::PpnTooWide(root_pa));
    }
    Ok((mode << 60) | (vmid << 44) | ppn)
}

/// Decode `hgatp` into `(mode, vmid, ppn)`.
pub const fn decode_hgatp(v: u64) -> (u64, u64, u64) {
    (v >> 60, (v >> 44) & VMID_MAX, v & ((1 << 44) - 1))
}

/// G-stage PTE bits (the same layout as a supervisor PTE, but the walk is a guest-physical one).
pub const PTE_V: u64 = 1;
/// Read.
pub const PTE_R: u64 = 1 << 1;
/// Write.
pub const PTE_W: u64 = 1 << 2;
/// Execute.
pub const PTE_X: u64 = 1 << 3;
/// User: a G-stage leaf MUST have U=1 (all guest accesses are treated as user accesses by the G-stage), or the access takes a guest page fault.
pub const PTE_U: u64 = 1 << 4;
/// Accessed.
pub const PTE_A: u64 = 1 << 6;
/// Dirty.
pub const PTE_D: u64 = 1 << 7;

/// The permissions of a guest page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GPerms {
    /// Read.
    pub r: bool,
    /// Write.
    pub w: bool,
    /// Execute.
    pub x: bool,
}

impl GPerms {
    /// Read + execute (guest code).
    pub const RX: GPerms = GPerms { r: true, w: false, x: true };
    /// Read + write (guest data).
    pub const RW: GPerms = GPerms { r: true, w: true, x: false };
}

/// A G-stage LEAF entry mapping a guest page onto the host page at `host_pa`. U, A and D are set (U is required; A and D so a store never needs a hardware update).
/// W^X is enforced here, and W without R is refused as the specification reserves it.
pub fn g_leaf(host_pa: u64, p: GPerms) -> Result<u64, HextError> {
    if host_pa % PAGE != 0 {
        return Err(HextError::Misaligned(host_pa));
    }
    if (host_pa >> 12) >> 44 != 0 {
        return Err(HextError::PpnTooWide(host_pa));
    }
    if p.w && !p.r {
        return Err(HextError::WriteWithoutRead);
    }
    if p.w && p.x {
        return Err(HextError::WriteAndExecute);
    }
    if !(p.r || p.w || p.x) {
        return Err(HextError::NoPermission);
    }
    let mut e = ((host_pa >> 12) << 10) | PTE_V | PTE_A | PTE_D;
    // PLANT (`plant_g_leaf_no_u`, proofs only): the U bit is left off.
    if !cfg!(feature = "plant_g_leaf_no_u") {
        e |= PTE_U;
    }
    if p.r {
        e |= PTE_R;
    }
    if p.w {
        e |= PTE_W;
    }
    if p.x {
        e |= PTE_X;
    }
    Ok(e)
}

/// A G-stage NON-LEAF entry pointing at the next-level table at `next_pa` (V only; R=W=X=0 marks a pointer).
pub fn g_table(next_pa: u64) -> Result<u64, HextError> {
    if next_pa % PAGE != 0 {
        return Err(HextError::Misaligned(next_pa));
    }
    if (next_pa >> 12) >> 44 != 0 {
        return Err(HextError::PpnTooWide(next_pa));
    }
    Ok(((next_pa >> 12) << 10) | PTE_V)
}

/// The index into the table at `level` (2 = root, 1, 0) for a guest-physical address. The root has 11 index bits (2048 entries, the x4 of Sv39x4); the others have 9.
pub fn gpa_index(level: u32, gpa: u64) -> Result<usize, HextError> {
    if gpa >= GPA_LIMIT {
        return Err(HextError::GpaTooWide(gpa));
    }
    Ok(match level {
        2 => ((gpa >> 30) & 0x7FF) as usize,
        1 => ((gpa >> 21) & 0x1FF) as usize,
        _ => ((gpa >> 12) & 0x1FF) as usize,
    })
}

/// What kind of access took a guest page fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuestFault {
    /// Instruction guest-page fault (scause 20).
    Instruction,
    /// Load guest-page fault (scause 21).
    Load,
    /// Store/AMO guest-page fault (scause 23).
    Store,
}

/// Decode `scause` as a guest page fault (exceptions only; the interrupt bit set means it is not one).
pub fn guest_fault(scause: u64) -> Option<GuestFault> {
    match scause {
        20 => Some(GuestFault::Instruction),
        21 => Some(GuestFault::Load),
        23 => Some(GuestFault::Store),
        _ => None,
    }
}

/// The faulting guest-physical address: `htval` holds bits 55:2 of it, `stval`'s low two bits supply bits 1:0 for a misaligned access (zero otherwise).
pub const fn guest_fault_gpa(htval: u64, stval: u64) -> u64 {
    (htval << 2) | (stval & 3)
}

/// Everything the HS-mode trap handler read after a trap taken from the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Observed {
    /// `scause`.
    pub scause: u64,
    /// `stval` (a guest virtual address when `hstatus.GVA` is set).
    pub stval: u64,
    /// `htval`.
    pub htval: u64,
    /// `sepc`: the guest pc of the faulting instruction.
    pub sepc: u64,
    /// `hstatus` as it was at the trap.
    pub hstatus: u64,
}

/// The verdict on a guest run that was designed to end in ONE guest page fault. A pure function of what was observed (so a verdict no input can change is impossible
/// to hide): each variant names the observed value that disagreed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The fault is the designed one.
    AsDesigned,
    /// `hstatus.SPV` is clear: the trap did not come from the guest.
    NotFromGuest,
    /// The scause is not the wanted guest page fault (observed scause).
    WrongCause(u64),
    /// The faulting guest-physical address is not the wanted one (observed).
    WrongGpa(u64),
    /// `hstatus.GVA` is clear although `stval` should hold a guest virtual address.
    GvaClear,
    /// The guest pc is not the wanted instruction (observed).
    WrongPc(u64),
    /// Two-stage guests only: `stval` is not the wanted guest VIRTUAL address (observed).
    WrongGva(u64),
}

/// Judge a guest run against the designed fault.
pub fn judge(o: &Observed, want: GuestFault, want_gpa: u64, want_pc: u64) -> Verdict {
    if o.hstatus & HSTATUS_SPV == 0 {
        return Verdict::NotFromGuest;
    }
    if guest_fault(o.scause) != Some(want) {
        return Verdict::WrongCause(o.scause);
    }
    let gpa = guest_fault_gpa(o.htval, o.stval);
    if gpa & !3 != want_gpa & !3 {
        return Verdict::WrongGpa(gpa);
    }
    if o.hstatus & HSTATUS_GVA == 0 {
        return Verdict::GvaClear;
    }
    if o.sepc != want_pc {
        return Verdict::WrongPc(o.sepc);
    }
    Verdict::AsDesigned
}

// ───────────────────────── two-stage translation and virtual interrupts (F25d, step 2) ─────────────────────────

/// `vsatp`: the guest's own `satp` (what the guest reads and writes as `satp` while V=1).
pub const CSR_VSATP: u16 = 0x280;
/// `hie`, `hip`, `hvip`.
pub const CSR_HIE: u16 = 0x604;
/// `hip`.
pub const CSR_HIP: u16 = 0x644;
/// `hvip`: the virtual-interrupt pending bits the hypervisor injects.
pub const CSR_HVIP: u16 = 0x645;

/// `hvip` / `hideleg` bit: virtual supervisor software interrupt (the guest sees it as SSIP, `scause` code 1).
pub const VSSIP: u64 = 1 << 2;
/// Virtual supervisor timer interrupt (the guest sees STIP, code 5).
pub const VSTIP: u64 = 1 << 6;
/// Virtual supervisor external interrupt (the guest sees SEIP, code 9).
pub const VSEIP: u64 = 1 << 10;
/// `hedeleg` bits that hand the VS-stage page faults (instruction 12, load 13, store/AMO 15) to the guest's own trap handler. Guest-page-faults (20..23) and the VS ecall
/// (10) cannot be delegated away from HS-mode: they always reach the hypervisor.
pub const HEDELEG_VS_PAGE_FAULTS: u64 = (1 << 12) | (1 << 13) | (1 << 15);

/// The `scause` the GUEST reads for a virtual supervisor software interrupt: interrupt bit set, code 1 (SSIP).
pub const GUEST_SCAUSE_SSIP: u64 = (1 << 63) | 1;
/// The `scause` of an ordinary load page fault (code 13): what a miss in the guest's own (VS-stage) table looks like to the guest.
pub const SCAUSE_LOAD_PAGE_FAULT: u64 = 13;

/// A two-stage address: where the guest's VS-stage table sits is a GUEST-physical address, so the same `satp` layout is used with a guest-physical root.
pub fn vsatp_sv39(root_gpa: u64, asid: u16) -> Result<u64, HextError> {
    if root_gpa % PAGE != 0 {
        return Err(HextError::Misaligned(root_gpa));
    }
    if root_gpa >= GPA_LIMIT {
        return Err(HextError::GpaTooWide(root_gpa));
    }
    Ok(crate::satp_sv39(root_gpa, asid))
}

/// Verdict on the guest's two-stage store: the word it wrote through VS-stage then G-stage must be in the data page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreVerdict {
    /// The mark is in the data page.
    Reached,
    /// The data page holds something else (observed word).
    Missing(u64),
}

/// Judge the two-stage store.
pub fn judge_store(word: u64, mark: u64) -> StoreVerdict {
    if word == mark {
        StoreVerdict::Reached
    } else {
        StoreVerdict::Missing(word)
    }
}

/// Verdict on a VS-stage miss: it must be a PAGE fault (not a guest page fault) that the GUEST's handler took, with the guest virtual address in `stval`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VsFaultVerdict {
    /// Taken by the guest, load page fault, at the wanted guest virtual address.
    AtTheGuestLevel,
    /// The guest handler never ran (it left its record empty).
    NotTakenByTheGuest,
    /// The guest saw another cause (observed): e.g. 21, a guest page fault, which would mean the G-stage was the one that missed.
    WrongCause(u64),
    /// The right cause at another address (observed).
    WrongAddress(u64),
}

/// Judge what the guest's own trap handler recorded for a VS-stage miss.
pub fn judge_vs_fault(scause: u64, stval: u64, want_gva: u64) -> VsFaultVerdict {
    if scause == 0 && stval == 0 {
        return VsFaultVerdict::NotTakenByTheGuest;
    }
    if scause != SCAUSE_LOAD_PAGE_FAULT {
        return VsFaultVerdict::WrongCause(scause);
    }
    if stval != want_gva {
        return VsFaultVerdict::WrongAddress(stval);
    }
    VsFaultVerdict::AtTheGuestLevel
}

/// Verdict on a virtual interrupt injected through `hvip`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterruptVerdict {
    /// The guest's handler ran and read the SSIP cause.
    Delivered,
    /// The guest never saw it (its record is empty): not delegated, not enabled, or not injected.
    NeverSeen,
    /// The guest saw another cause (observed).
    WrongCause(u64),
}

/// Judge what the guest's interrupt handler recorded.
pub fn judge_interrupt(scause: u64) -> InterruptVerdict {
    match scause {
        0 => InterruptVerdict::NeverSeen,
        GUEST_SCAUSE_SSIP => InterruptVerdict::Delivered,
        other => InterruptVerdict::WrongCause(other),
    }
}

/// Judge the exit of a two-stage guest: the G-stage missed behind a VALID VS-stage mapping. Like [`judge`], and in addition `stval` must hold the guest VIRTUAL address
/// (which differs from the guest-physical address in `htval`; that difference is the proof the two stages are told apart).
pub fn judge_two_stage_exit(o: &Observed, want_gpa: u64, want_gva: u64, want_pc: u64) -> Verdict {
    match judge(o, GuestFault::Load, want_gpa, want_pc) {
        Verdict::AsDesigned => {
            if o.stval != want_gva {
                Verdict::WrongGva(o.stval)
            } else {
                Verdict::AsDesigned
            }
        }
        v => v,
    }
}

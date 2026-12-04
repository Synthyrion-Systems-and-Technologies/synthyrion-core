// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS -- RISC-V 64 architecture encodings (`synthyrion_rv64`).
//!
//! Pure value-level encode/decode of the RISC-V facts the boot root needs, so they are tested on any host and shared by every RISC-V port. Facts from the RISC-V Privileged
//! Architecture specification (supervisor-level ISA: `scause`, `sstatus`, `satp`, the Sv39 page-table format) and the RISC-V Supervisor Binary Interface specification (extension
//! and function ids); nothing is ported from another kernel. No `unsafe`, no `alloc`.
#![no_std]
#![forbid(unsafe_code)]

// ───────────────────────────── scause ─────────────────────────────

/// A decoded `scause`: the top bit says interrupt or exception, the rest is the code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cause {
    SupervisorSoftwareInterrupt,
    SupervisorTimerInterrupt,
    SupervisorExternalInterrupt,
    InstructionMisaligned,
    InstructionAccessFault,
    IllegalInstruction,
    Breakpoint,
    LoadMisaligned,
    LoadAccessFault,
    StoreMisaligned,
    StoreAccessFault,
    /// `ecall` from U-mode (code 8): the user task gate.
    EcallFromU,
    /// `ecall` from S-mode (code 9).
    EcallFromS,
    InstructionPageFault,
    LoadPageFault,
    StorePageFault,
    /// Anything else, carrying (is_interrupt, code).
    Other(bool, u64),
}

pub const SCAUSE_INTERRUPT: u64 = 1 << 63;

/// Decode `scause`.
pub const fn decode_scause(scause: u64) -> Cause {
    let intr = scause & SCAUSE_INTERRUPT != 0;
    let code = scause & !SCAUSE_INTERRUPT;
    if intr {
        return match code {
            1 => Cause::SupervisorSoftwareInterrupt,
            5 => Cause::SupervisorTimerInterrupt,
            9 => Cause::SupervisorExternalInterrupt,
            _ => Cause::Other(true, code),
        };
    }
    match code {
        0 => Cause::InstructionMisaligned,
        1 => Cause::InstructionAccessFault,
        2 => Cause::IllegalInstruction,
        3 => Cause::Breakpoint,
        4 => Cause::LoadMisaligned,
        5 => Cause::LoadAccessFault,
        6 => Cause::StoreMisaligned,
        7 => Cause::StoreAccessFault,
        8 => Cause::EcallFromU,
        9 => Cause::EcallFromS,
        12 => Cause::InstructionPageFault,
        13 => Cause::LoadPageFault,
        // PLANT (`plant_scause_wrong`, proofs only): a store page fault is reported as a load page fault.
        15 if cfg!(feature = "plant_scause_wrong") => Cause::LoadPageFault,
        15 => Cause::StorePageFault,
        _ => Cause::Other(false, code),
    }
}

/// What the faulting access was trying to do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
    Exec,
}

/// Why the access was refused: a page fault (the translation or its permission bits said no) or an access fault (a physical-memory-protection or bus refusal).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultClass {
    Page,
    AccessFault,
}

/// A decoded memory fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemFault {
    pub access: Access,
    pub class: FaultClass,
}

/// The memory fault an `scause` describes, or `None` when it is not one (alignment faults are not memory-permission faults and are not folded in).
pub const fn mem_fault(scause: u64) -> Option<MemFault> {
    Some(match decode_scause(scause) {
        Cause::InstructionPageFault => MemFault { access: Access::Exec, class: FaultClass::Page },
        Cause::LoadPageFault => MemFault { access: Access::Read, class: FaultClass::Page },
        Cause::StorePageFault => MemFault { access: Access::Write, class: FaultClass::Page },
        Cause::InstructionAccessFault => MemFault { access: Access::Exec, class: FaultClass::AccessFault },
        Cause::LoadAccessFault => MemFault { access: Access::Read, class: FaultClass::AccessFault },
        Cause::StoreAccessFault => MemFault { access: Access::Write, class: FaultClass::AccessFault },
        _ => return None,
    })
}

// ───────────────────────────── sstatus / sie / sip ─────────────────────────────

/// `sstatus.SIE`: supervisor interrupts enabled.
pub const SSTATUS_SIE: u64 = 1 << 1;
/// `sstatus.SPIE`: SIE before the trap; `sret` copies it back into SIE.
pub const SSTATUS_SPIE: u64 = 1 << 5;
/// `sstatus.SPP`: the privilege the trap came from (1 = S, 0 = U); `sret` returns to it.
pub const SSTATUS_SPP: u64 = 1 << 8;
/// `sstatus.SUM`: S-mode may access U pages (clear: it may not).
pub const SSTATUS_SUM: u64 = 1 << 18;
/// `sie`/`sip` bit positions.
pub const SIE_SSIE: u64 = 1 << 1;
pub const SIE_STIE: u64 = 1 << 5;
pub const SIE_SEIE: u64 = 1 << 9;

/// The `sstatus` a user task starts with: `sret` goes to U-mode (SPP clear) with interrupts enabled afterwards (SPIE set), and S-mode keeps SUM clear.
pub const USER_SSTATUS: u64 = SSTATUS_SPIE;

// ───────────────────────────── Sv39 ─────────────────────────────

pub const PTE_V: u64 = 1 << 0;
pub const PTE_R: u64 = 1 << 1;
pub const PTE_W: u64 = 1 << 2;
pub const PTE_X: u64 = 1 << 3;
pub const PTE_U: u64 = 1 << 4;
pub const PTE_G: u64 = 1 << 5;
pub const PTE_A: u64 = 1 << 6;
pub const PTE_D: u64 = 1 << 7;

/// Page permissions. `user` pages are reachable from U-mode (and never executed by S-mode: the spec forbids S-mode instruction fetch from a U page).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Perms {
    pub r: bool,
    pub w: bool,
    pub x: bool,
    pub user: bool,
}

impl Perms {
    pub const KERN_RX: Perms = Perms { r: true, w: false, x: true, user: false };
    pub const KERN_RO: Perms = Perms { r: true, w: false, x: false, user: false };
    pub const KERN_RW: Perms = Perms { r: true, w: true, x: false, user: false };
}

/// Why a PTE could not be built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PteError {
    /// The address is not aligned to the page size of the level, or does not fit the 56-bit physical address.
    BadAddress,
    /// Writable and executable at once (W^X), or no permission at all (that would encode a table pointer, not a leaf), or write without read (a reserved encoding).
    BadPerms,
}

const PA_MAX: u64 = 1 << 56;

/// The user-reachable permissions: code is read+execute at U, data is read(+write) and never executable. Asking for write and execute returns `None` (W^X).
pub const fn user_perms(writable: bool, executable: bool) -> Option<Perms> {
    if writable && executable {
        return None;
    }
    // PLANT (`plant_user_perms_wrong`, proofs only): a user DATA page is also executable.
    Some(Perms { r: true, w: writable, x: executable || (cfg!(feature = "plant_user_perms_wrong") && writable), user: true })
}

/// A leaf PTE for `pa` with `p`. `align` is the page size of the level (4 KiB, 2 MiB or 1 GiB). Accessed and Dirty are set so a first touch never faults (the spec lets an
/// implementation either update them or fault; setting them makes the answer the same on both). W^X is enforced HERE: no leaf is ever both writable and executable.
pub const fn leaf_pte(pa: u64, p: Perms, align: u64) -> Result<u64, PteError> {
    if pa & (align - 1) != 0 || pa >= PA_MAX {
        return Err(PteError::BadAddress);
    }
    // PLANT (`plant_wx_allowed`, proofs only): the W^X refusal is skipped.
    if p.w && p.x && !cfg!(feature = "plant_wx_allowed") {
        return Err(PteError::BadPerms);
    }
    if !(p.r || p.x) || (p.w && !p.r) {
        return Err(PteError::BadPerms);
    }
    let mut e = PTE_V | PTE_A | ((pa >> 12) << 10);
    if p.r {
        e |= PTE_R;
    }
    if p.w {
        e |= PTE_W | PTE_D;
    }
    if p.x {
        e |= PTE_X;
    }
    if p.user {
        e |= PTE_U;
    }
    Ok(e)
}

pub const PAGE_4K: u64 = 1 << 12;
pub const PAGE_2M: u64 = 1 << 21;
pub const PAGE_1G: u64 = 1 << 30;

/// A pointer to the next-level table: valid, with R=W=X=0 (that is what marks it as a pointer).
pub const fn table_pte(next_pa: u64) -> Result<u64, PteError> {
    if next_pa & (PAGE_4K - 1) != 0 || next_pa >= PA_MAX {
        return Err(PteError::BadAddress);
    }
    Ok(PTE_V | ((next_pa >> 12) << 10))
}

pub const fn pte_valid(e: u64) -> bool {
    e & PTE_V != 0
}

/// True for a leaf (any of R, W, X set).
pub const fn pte_is_leaf(e: u64) -> bool {
    e & (PTE_R | PTE_W | PTE_X) != 0
}

/// The physical address a PTE names.
pub const fn pte_addr(e: u64) -> u64 {
    ((e >> 10) & ((1 << 44) - 1)) << 12
}

/// True when the PTE grants both write and execute (what W^X forbids): the check a page-table audit runs over every entry.
pub const fn pte_violates_wx(e: u64) -> bool {
    e & PTE_V != 0 && e & PTE_W != 0 && e & PTE_X != 0
}

/// The three Sv39 virtual page numbers of `va`: [VPN2 (1 GiB), VPN1 (2 MiB), VPN0 (4 KiB)].
pub const fn va_indices(va: u64) -> [usize; 3] {
    [((va >> 30) & 0x1ff) as usize, ((va >> 21) & 0x1ff) as usize, ((va >> 12) & 0x1ff) as usize]
}

/// True when `va` is canonical in Sv39 (bits 63:39 equal bit 38).
pub const fn va_canonical(va: u64) -> bool {
    let top = (va as i64) >> 38;
    top == 0 || top == -1
}

pub const SATP_MODE_BARE: u64 = 0;
pub const SATP_MODE_SV39: u64 = 8;

/// `satp` for Sv39 with the given root table (4 KiB-aligned) and ASID.
pub const fn satp_sv39(root_pa: u64, asid: u16) -> u64 {
    (SATP_MODE_SV39 << 60) | ((asid as u64) << 44) | ((root_pa >> 12) & ((1 << 44) - 1))
}

// ───────────────────────────── SBI (the Supervisor Binary Interface) ─────────────────────────────

/// SBI extension ids (the `a7` of an `ecall` from S-mode) and the functions this kernel uses (`a6`).
pub mod asid;
/// The hypervisor extension (H): hgatp, the Sv39x4 G-stage, guest page faults.
pub mod hext;

pub mod sbi {
    pub const EID_BASE: u64 = 0x10;
    pub const BASE_GET_SPEC_VERSION: u64 = 0;
    pub const BASE_PROBE_EXTENSION: u64 = 3;
    /// "TIME": `sbi_set_timer(stime_value)`.
    pub const EID_TIME: u64 = 0x5449_4D45;
    pub const TIME_SET_TIMER: u64 = 0;
    /// "HSM" (hart state management): start, stop, status.
    pub const EID_HSM: u64 = 0x48_534D;
    pub const HSM_HART_START: u64 = 0;
    pub const HSM_HART_STOP: u64 = 1;
    pub const HSM_HART_GET_STATUS: u64 = 2;
    /// HSM states returned by `hart_get_status`.
    pub const HSM_STARTED: u64 = 0;
    pub const HSM_STOPPED: u64 = 1;
    /// "sPI": inter-processor interrupt, `sbi_send_ipi(hart_mask, hart_mask_base)`.
    pub const EID_IPI: u64 = 0x73_5049;
    pub const IPI_SEND_IPI: u64 = 0;
    /// "RFNC" (remote fence): `remote_sfence_vma_asid(hart_mask, hart_mask_base, start_addr, size, asid)` runs `sfence.vma` for one ASID on the named harts and returns when they have.
    pub const EID_RFENCE: u64 = 0x5246_4E43;
    pub const RFENCE_SFENCE_VMA: u64 = 1;
    pub const RFENCE_SFENCE_VMA_ASID: u64 = 2;
    /// "SRST": system reset.
    pub const EID_SRST: u64 = 0x5352_5354;
    pub const SRST_SYSTEM_RESET: u64 = 0;
    pub const SRST_TYPE_SHUTDOWN: u64 = 0;
    pub const SRST_TYPE_COLD_REBOOT: u64 = 1;
    pub const SRST_REASON_NONE: u64 = 0;
    pub const SRST_REASON_SYSTEM_FAILURE: u64 = 1;
    /// Return codes (`a0`).
    pub const SUCCESS: i64 = 0;
    pub const ERR_FAILED: i64 = -1;
    pub const ERR_NOT_SUPPORTED: i64 = -2;
    pub const ERR_INVALID_PARAM: i64 = -3;
    pub const ERR_DENIED: i64 = -4;
    pub const ERR_INVALID_ADDRESS: i64 = -5;
    pub const ERR_ALREADY_AVAILABLE: i64 = -6;
}

// ───────────────────────────── the user task gate ─────────────────────────────

/// The `sepc` step over an `ecall` (always a 4-byte instruction: `ecall` has no compressed form).
pub const ECALL_LEN: u64 = 4;

/// True when the cause is an `ecall` from U-mode: the entry to the user task gate (number in `a7`, arguments `a0..a3`, results `a0..a3`).
pub const fn is_user_gate(scause: u64) -> bool {
    matches!(decode_scause(scause), Cause::EcallFromU)
}

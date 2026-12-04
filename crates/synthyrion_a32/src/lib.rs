// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS -- AArch32 (ARMv7-A with the Large Physical Address Extension) architecture encodings (`synthyrion_a32`, B18 / F25c).
//!
//! WHERE THE FACTS COME FROM. The Arm Architecture Reference Manual ARMv7-A and ARMv7-R edition (DDI 0406C): the CPSR mode field (B1.3.1), the exception vector table and the
//! return-address rules (B1.8), the long-descriptor translation format (B3.6) and its fault-status encodings (B3.13), TTBCR/MAIR0/SCTLR (B4.1), the SVC instruction encoding (A8.8).
//! Nothing here is ported from another kernel. Pure values, no `unsafe`, no `alloc`; the coprocessor accesses live in the boot root.
//!
//! SIZING FACTS (the 32-bit question, answered by measurement in `docs/kernel/SYNTHYRION_AARCH32_SIZING_2026-10-24.md`): a virtual address is 32 bits, a physical address 40 bits with LPAE,
//! so a physical address and every kernel object id stay `u64` and only pointers are 32 bits; the translation is three levels (level 1 holds FOUR 1 GiB entries).
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

pub use synthyrion_a64::abort::{Abort, Access, FaultStatus};
/// The GICv2 register map and the interrupt-id decode of QEMU `virt` are the same facts for both ARM widths (memory-mapped distributor and CPU interface): one copy, in `synthyrion_a64::gic`.
pub use synthyrion_a64::gic;
pub mod asid;
pub mod maint;
pub mod root;
pub use synthyrion_a64::{block_desc_l1, block_desc_l2, page_desc_l3, table_desc, Ap, Attrs, DescError, Sh, ATTR_DEVICE, ATTR_NORMAL};

// ───────────────────────────── CPSR / modes ─────────────────────────────

/// CPSR.M[4:0] (ARM ARM B1.3.1).
pub const MODE_USR: u32 = 0x10;
pub const MODE_FIQ: u32 = 0x11;
pub const MODE_IRQ: u32 = 0x12;
pub const MODE_SVC: u32 = 0x13;
pub const MODE_MON: u32 = 0x16;
pub const MODE_ABT: u32 = 0x17;
pub const MODE_HYP: u32 = 0x1A;
pub const MODE_UND: u32 = 0x1B;
pub const MODE_SYS: u32 = 0x1F;
/// CPSR mask bits: I (IRQ) bit 7, F (FIQ) bit 6, A (async abort) bit 8; T (Thumb) bit 5.
pub const CPSR_I: u32 = 1 << 7;
pub const CPSR_F: u32 = 1 << 6;
pub const CPSR_A: u32 = 1 << 8;
pub const CPSR_T: u32 = 1 << 5;
/// The CPSR a user task starts with: User mode, ARM state, IRQ/FIQ/abort all UNMASKED (a user task runs with interrupts enabled).
pub const CPSR_USER_START: u32 = MODE_USR;

/// Was the interrupted context unprivileged (SPSR.M == User)?
pub const fn is_user(spsr: u32) -> bool {
    spsr & 0x1f == MODE_USR
}

// ───────────────────────────── exception vectors ─────────────────────────────

/// Vector offsets from VBAR (SCTLR.V = 0): the eight words the CPU branches to (B1.8.1).
pub const VEC_RESET: u32 = 0x00;
pub const VEC_UNDEF: u32 = 0x04;
pub const VEC_SVC: u32 = 0x08;
pub const VEC_PREFETCH_ABORT: u32 = 0x0C;
pub const VEC_DATA_ABORT: u32 = 0x10;
pub const VEC_HYP_TRAP: u32 = 0x14;
pub const VEC_IRQ: u32 = 0x18;
pub const VEC_FIQ: u32 = 0x1C;

/// The exceptions this port takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exc {
    Undef,
    Svc,
    PrefetchAbort,
    DataAbort,
    Irq,
}

/// How far past the instruction the exception was taken on the banked LR sits (B1.8.3 "preferred return address"): an SVC and an UNDEF leave LR at the NEXT instruction (bias 0: the
/// resume address is LR itself), a prefetch abort leaves LR = faulting instruction + 4, a data abort LR = faulting instruction + 8, an IRQ LR = interrupted instruction + 4.
pub const fn lr_bias(e: Exc) -> u32 {
    match e {
        Exc::Svc | Exc::Undef => 0,
        // PLANT (`plant_a32_vector_adjust`, proofs only): a prefetch abort uses the data-abort bias.
        Exc::PrefetchAbort => {
            if cfg!(feature = "plant_a32_vector_adjust") {
                8
            } else {
                4
            }
        }
        Exc::DataAbort => 8,
        Exc::Irq => 4,
    }
}

/// The address of the instruction that was executing when the exception was taken (ARM state): `lr` is the banked link register the CPU wrote. For SVC and UNDEF that instruction is
/// the one BEFORE `lr` (the `svc` itself); for the others it is `lr - bias`.
pub const fn faulting_pc(e: Exc, lr: u32) -> u32 {
    match e {
        Exc::Svc | Exc::Undef => lr.wrapping_sub(4),
        _ => lr.wrapping_sub(lr_bias(e)),
    }
}

/// The address execution resumes at when the interrupted instruction is to be RETRIED (IRQ, aborts) or SKIPPED (SVC, UNDEF: the next instruction): what the stub stores as the frame's pc.
pub const fn retry_or_next_pc(e: Exc, lr: u32) -> u32 {
    match e {
        Exc::Svc | Exc::Undef => lr,
        _ => faulting_pc(e, lr),
    }
}

// ───────────────────────────── fault status (LPAE format) ─────────────────────────────

/// DFSR/IFSR bit 9: set when the register is in the LPAE (long-descriptor) format; the status code is then bits 5:0 (B3.13.3).
pub const FSR_LPAE: u32 = 1 << 9;
/// DFSR bit 11: WnR, the abort was caused by a write.
pub const DFSR_WNR: u32 = 1 << 11;

/// Decode a data (`is_inst == false`) or instruction (`true`) fault status register in the LPAE format. `None` when the register is not in the long-descriptor format (a short-format
/// register is not what this port ever configures: seeing one is a bug the caller must report).
pub const fn decode_fsr(fsr: u32, is_inst: bool, from_user: bool) -> Option<Abort> {
    if fsr & FSR_LPAE == 0 {
        return None;
    }
    let fsc = (fsr & 0x3f) as u8;
    let level = fsc & 3;
    // the same 0b0001LL / 0b0010LL / 0b0011LL families the long-descriptor format shares with AArch64 (B3.13.3)
    let status = match fsc >> 2 {
        0b0001 => FaultStatus::Translation { level },
        0b0010 => FaultStatus::AccessFlag { level },
        0b0011 => FaultStatus::Permission { level },
        _ => FaultStatus::Other(fsc),
    };
    // PLANT (`plant_a32_fsr_wrong`, proofs only): a write is reported as a read.
    let write = fsr & DFSR_WNR != 0 && !cfg!(feature = "plant_a32_fsr_wrong");
    let access = if is_inst {
        Access::Exec
    } else if write {
        Access::Write
    } else {
        Access::Read
    };
    Some(Abort { access, status, from_lower_el: from_user })
}

// ───────────────────────────── page attributes (PL1&0 long descriptors) ─────────────────────────────

/// Attributes of kernel RAM. In the AArch32 PL1&0 long-descriptor format `XN` (descriptor bit 54) forbids execution at EVERY privilege level and `PXN` (bit 53) additionally forbids
/// it at PL1, so a kernel text page is `XN = 0, PXN = 0` and every non-text page sets both. (AArch64's EL1&0 regime is different: there bit 54 is UXN and applies to EL0 only. Spelling
/// the AArch64 rule here makes the kernel's own text a permission fault: `tests/attrs.rs` proves it.) Writable and executable together is refused: `None`.
pub const fn kernel_attrs(writable: bool, executable: bool) -> Option<Attrs> {
    if writable && executable {
        return None;
    }
    // PLANT (`plant_a32_xn_a64_rule`, proofs only): XN is always set (the AArch64 spelling), so the executable kernel page is not executable.
    let xn = !executable || cfg!(feature = "plant_a32_xn_a64_rule");
    Some(Attrs { attr_index: ATTR_NORMAL, ap: if writable { Ap::El1Rw } else { Ap::El1Ro }, sh: Sh::Inner, pxn: !executable, uxn: xn })
}

/// Attributes of a user page: read/write at PL0 and PL1 or read-only at both, `PXN` always set (the kernel never executes user memory), `XN` clear only for user code. W+X: `None`.
pub const fn user_attrs(writable: bool, executable: bool) -> Option<Attrs> {
    if writable && executable {
        return None;
    }
    Some(Attrs { attr_index: ATTR_NORMAL, ap: if writable { Ap::AllRw } else { Ap::AllRo }, sh: Sh::Inner, pxn: true, uxn: !executable })
}

/// Device memory: never executable at any level.
pub const DEVICE: Attrs = Attrs { attr_index: ATTR_DEVICE, ap: Ap::El1Rw, sh: Sh::NonShareable, pxn: true, uxn: true };

/// Physical addresses with LPAE are 40 bits (B3.6): is `pa` representable?
pub const fn pa_fits_lpae(pa: u64) -> bool {
    pa >> 40 == 0
}

// ───────────────────────────── TTBCR / MAIR0 / SCTLR ─────────────────────────────

/// TTBCR for the long-descriptor format with ONE 32-bit translation range in TTBR0: EAE (bit 31) = 1, T0SZ = 0 (the whole 4 GiB: level 1 has four entries), IRGN0 = ORGN0 = write-back
/// write-allocate (0b01), SH0 = inner shareable (0b11), EPD1 (bit 23) = 1 so no walk is ever made through TTBR1.
pub const TTBCR_LPAE: u32 = (1 << 31) | (0b01 << 8) | (0b01 << 10) | (0b11 << 12) | (1 << 23);
/// MAIR0: Attr0 = Device-nGnRnE (0x00), Attr1 = Normal inner/outer write-back read/write-allocate (0xFF).
pub const MAIR0_VALUE: u32 = 0x0000_ff00;
/// SCTLR bits set when turning the MMU on: M (bit 0), C (bit 2), I (bit 12). SCTLR.A (alignment check, bit 1) stays clear: unaligned access on Normal memory is allowed.
pub const SCTLR_M: u32 = 1 << 0;
pub const SCTLR_C: u32 = 1 << 2;
pub const SCTLR_I: u32 = 1 << 12;
/// SCTLR.V (bit 13) selects the high vectors at 0xFFFF0000; this port keeps it clear and programs VBAR.
pub const SCTLR_V: u32 = 1 << 13;
/// TTBR0 is a 64-bit register in the long-descriptor format: the table's physical address (it must be 32-byte aligned for the 4-entry level-1 table) and an ASID in bits 55:48.
pub const fn ttbr0_value(table_pa: u64, asid: u8) -> u64 {
    (table_pa & 0x0000_00ff_ffff_ffe0) | ((asid as u64) << 48)
}

/// Level-1 index (VA[31:30], 4 entries), level-2 index (VA[29:21]), level-3 index (VA[20:12]) of a 32-bit VA with T0SZ = 0.
pub const fn va_indices(va: u32) -> [usize; 3] {
    [(va >> 30) as usize, ((va >> 21) & 0x1ff) as usize, ((va >> 12) & 0x1ff) as usize]
}

// ───────────────────────────── SVC ─────────────────────────────

/// Is `insn` an ARM-state `svc` (cond:4 | 1111 | imm24; the cond 0b1111 space is not an SVC)? The 24-bit immediate is returned.
pub const fn decode_svc(insn: u32) -> Option<u32> {
    if (insn >> 24) & 0xf == 0xf && (insn >> 28) != 0xf {
        Some(insn & 0x00ff_ffff)
    } else {
        None
    }
}

// ───────────────────────────── generic timer (CP15 c14) and PSCI ─────────────────────────────

/// CNTP_CTL bits (same meaning as the AArch64 CNTP_CTL_EL0).
pub const TIMER_CTL_ENABLE: u32 = 1;
pub const TIMER_CTL_IMASK: u32 = 2;

/// PSCI function ids for 32-bit callers (Arm PSCI specification DEN 0022: the SMC32 convention, CPU_ON is 0x8400_0003).
pub const PSCI_VERSION: u32 = 0x8400_0000;
pub const PSCI_CPU_ON_32: u32 = 0x8400_0003;
pub const PSCI_SYSTEM_OFF: u32 = 0x8400_0008;

// ───────────────────────────── Hyp mode (the kernel part of ARM virtualization, F25c) ─────────────────────────────
//
// Facts: Arm ARM ARMv7-A with the Virtualization Extensions (B1.8 Hyp mode entry, B3.13 HSR, the Hyp vector table at HVBAR). The kernel OWNS Hyp mode and keeps it: it installs the Hyp vector table, and a
// PL1 caller reaches it with `hvc`. This is the kernel's minimal part per HYPERVISOR-PLACE-1 (no VMM, no guest, no stage-2 tables): a trap entry, a decoder for why it was taken and a refusal of what it
// does not know. HVC calls take the function id in r0 and the argument in r1 and return the result in r0.

/// HSR (Hyp Syndrome Register) bits 31:26 are the exception class.
pub const HSR_EC_SHIFT: u32 = 26;
/// Exception classes (Arm ARM B3.13.6): trapped WFI/WFE, HVC, SMC.
pub const HSR_EC_WFX: u32 = 0x01;
pub const HSR_EC_HVC: u32 = 0x12;
pub const HSR_EC_SMC: u32 = 0x13;
/// HCR bit 13: trap WFI executed at PL1/PL0 to Hyp (TWI).
pub const HCR_TWI: u32 = 1 << 13;

/// The exception class of an HSR value.
pub const fn hsr_ec(hsr: u32) -> u32 {
    // PLANT (`plant_a32_hsr_wrong`, proofs only): the class is read from bit 25, so an HVC (class 0x12) decodes as 0x24 and a WFI trap as 0x02.
    if cfg!(feature = "plant_a32_hsr_wrong") {
        return hsr >> (HSR_EC_SHIFT - 1);
    }
    hsr >> HSR_EC_SHIFT
}

/// The 16-bit immediate of an HVC trap (HSR[15:0]), or `None` when the class is not HVC.
pub const fn hsr_hvc_imm(hsr: u32) -> Option<u16> {
    if hsr_ec(hsr) == HSR_EC_HVC {
        Some((hsr & 0xFFFF) as u16)
    } else {
        None
    }
}

/// The kernel's HVC function ids ("HY" in the high half), the answers, and the refusal.
pub const HVC_FN_VERSION: u32 = 0x4859_0000;
pub const HVC_FN_ECHO: u32 = 0x4859_0001;
/// The CPSR mode field the handler itself runs in (must be Hyp), and the HVBAR it runs from.
pub const HVC_FN_MODE: u32 = 0x4859_0002;
pub const HVC_FN_HVBAR: u32 = 0x4859_0003;
/// Argument 1 sets HCR.TWI (WFI at PL1 traps to Hyp), argument 0 clears it.
pub const HVC_FN_SET_TWI: u32 = 0x4859_0004;
pub const HVC_VERSION: u32 = 0x0001_0000;
pub const HVC_ERR_UNKNOWN: u32 = 0xFFFF_FFFF;

/// The pure part of the HVC dispatcher: the functions that need no machine state. `None` = the handler must read a register (MODE, HVBAR, SET_TWI) or does not know the id.
pub const fn hvc_pure(func: u32, arg: u32) -> Option<u32> {
    match func {
        HVC_FN_VERSION => Some(HVC_VERSION),
        // PLANT (`plant_a32_hvc_echo_wrong`, proofs only): the echo returns its argument unchanged instead of complemented.
        HVC_FN_ECHO => Some(if cfg!(feature = "plant_a32_hvc_echo_wrong") { arg } else { !arg }),
        _ => None,
    }
}

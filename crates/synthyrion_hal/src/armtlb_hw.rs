// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F21-G1: executing an AArch64 TLB invalidation and a table-base switch** -- the hardware edge under `synthyrion_vmm::armasid` (the pure decisions: which ASID, which operand, which instruction). This file
//! runs the instructions; it decides nothing. Facts: Arm Architecture Reference Manual for A-profile, D8 ("TLB maintenance instructions": the sequence is `DSB ISHST` so earlier page-table stores are
//! visible to the walker, the `TLBI`, `DSB ISH` so the invalidation has completed on every core of the inner-shareable domain, `ISB` so later instructions see it).
//!
//! Off AArch64 every function does nothing and says so (`false`): the host tests of the decisions are in `synthyrion_vmm`, the execution on real tables is `boot_aarch64/src/asid_scene.rs`.

use synthyrion_vmm::armasid::TlbOp;

/// Run the invalidation `op` with the architected barrier sequence; `true` when an instruction ran (AArch64), `false` off AArch64.
#[cfg(target_arch = "aarch64")]
pub fn tlbi(op: TlbOp) -> bool {
    let x = op.operand();
    // SAFETY: CLASS 6 (privileged-class instruction, EL1 or higher): a TLB invalidate changes no memory and no register the compiler owns; it can only force a re-walk of tables the kernel built. The barriers are the
    // sequence the Arm ARM requires (D8.13): `dsb ishst` before, `dsb ish` + `isb` after.
    #[allow(unsafe_code)]
    unsafe {
        match op {
            TlbOp::AsidE1Is { .. } => core::arch::asm!("dsb ishst", "tlbi aside1is, {x}", "dsb ish", "isb", x = in(reg) x, options(nostack)),
            TlbOp::VaE1Is { .. } => core::arch::asm!("dsb ishst", "tlbi vae1is, {x}", "dsb ish", "isb", x = in(reg) x, options(nostack)),
            TlbOp::VmallE1Is => core::arch::asm!("dsb ishst", "tlbi vmalle1is", "dsb ish", "isb", options(nostack)),
            TlbOp::Vmalls12E1Is => core::arch::asm!("dsb ishst", "tlbi vmalls12e1is", "dsb ish", "isb", options(nostack)),
            TlbOp::AllE1Is => core::arch::asm!("dsb ishst", "tlbi alle1is", "dsb ish", "isb", options(nostack)),
        }
    }
    true
}

/// Off AArch64 there is no TLBI.
#[cfg(not(target_arch = "aarch64"))]
pub fn tlbi(_op: TlbOp) -> bool {
    false
}

/// Write `TTBR0_EL1` (the table base with the ASID in 63:48; the caller built the value with `synthyrion_vmm::armasid::ttbr_value`) and synchronise. `true` on AArch64, `false` elsewhere.
#[cfg(target_arch = "aarch64")]
pub fn write_ttbr0_el1(value: u64) -> bool {
    // SAFETY: CLASS 6 (privileged-class instruction, EL1): the caller passes a value built from a complete translation table that maps the running code and stack (the scene's contract); `isb` makes the
    // new base effective for the next instruction.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("msr ttbr0_el1, {v}", "isb", v = in(reg) value, options(nostack))
    }
    true
}

/// Off AArch64 there is no `TTBR0_EL1`.
#[cfg(not(target_arch = "aarch64"))]
pub fn write_ttbr0_el1(_value: u64) -> bool {
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Off AArch64 nothing executes and the functions say so (so a host build can never claim an invalidation ran). On AArch64 the host test would be a privileged instruction at EL0: it lives in the scene.
    #[cfg(not(target_arch = "aarch64"))]
    #[test]
    fn off_aarch64_nothing_runs_and_the_answer_is_false() {
        assert!(!tlbi(TlbOp::VmallE1Is));
        assert!(!tlbi(TlbOp::AsidE1Is { asid: 1 }));
        assert!(!write_ttbr0_el1(0));
    }
}

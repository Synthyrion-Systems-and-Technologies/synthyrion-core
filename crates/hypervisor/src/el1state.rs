// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22b/F22c (ARM) -- THE EL1 SYSTEM-REGISTER STATE OF A GUEST, saved and restored per guest** (lane F22-ARM, 2026-11-03).
//!
//! Two guests on one core share the core's EL1 system registers: whatever guest A wrote into `SCTLR_EL1`, `TTBR0_EL1`, `VBAR_EL1`, `TPIDR_EL1` ... is still there when the VMM
//! enters guest B, unless the world switch moves it. This module is the SINGLE LIST of the registers that are moved and the pure save / restore over an abstract register file
//! ([`El1Regs`]), so the rule is testable on any host (a mock register file) and the arch layer (`boot_aarch64/src/vm_scene.rs`) runs the SAME list against the real
//! `MRS` / `MSR` instructions.
//!
//! Facts, from the Arm Architecture Reference Manual (ARM DDI 0487), the system-register descriptions. Every register below is accessible from EL2 by its `_EL1` name (and
//! `SP_EL0`, `TPIDR_EL0`, `TPIDRRO_EL0` by theirs); a guest at EL1 reads and writes them directly, with no trap, so the hypervisor must switch them.
//! The guest's VIRTUAL timer (`CNTV_CVAL_EL0`, `CNTV_CTL_EL0`) is in the list (F22 unit 2): a guest's pending timer must not fire into the next guest.
//! NOT in the list (stated limits): the stack pointer `SP_EL1` (the arch layer's context holds it), `ELR_EL2` / `SPSR_EL2` (ditto), the floating-point / SIMD registers, the debug and
//! performance-monitor registers, the physical-timer registers (`CNTP_*`; a guest has none: the hypervisor owns the physical timer) and `CNTVOFF_EL2` (an EL2 register, set per guest by the arch layer).
use alloc::vec::Vec;

/// One saved/restored EL1 register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum El1Reg {
    Sctlr,
    Ttbr0,
    Ttbr1,
    Tcr,
    Mair,
    Amair,
    Vbar,
    Cpacr,
    Contextidr,
    TpidrEl0,
    TpidrroEl0,
    TpidrEl1,
    Esr,
    Far,
    Afsr0,
    Afsr1,
    ElrEl1,
    SpsrEl1,
    SpEl0,
    Par,
    Csselr,
    Cntkctl,
    /// `CNTV_CVAL_EL0`: the virtual timer's compare value. Listed BEFORE `CNTV_CTL_EL0` so a restore programs the compare value before it enables the timer.
    CntvCval,
    /// `CNTV_CTL_EL0`: the virtual timer's enable / mask / status.
    CntvCtl,
}

/// The registers moved at a guest switch, in the order they are saved and restored.
pub const EL1_REGS: [El1Reg; 24] = [
    El1Reg::Sctlr,
    El1Reg::Ttbr0,
    El1Reg::Ttbr1,
    El1Reg::Tcr,
    El1Reg::Mair,
    El1Reg::Amair,
    El1Reg::Vbar,
    El1Reg::Cpacr,
    El1Reg::Contextidr,
    El1Reg::TpidrEl0,
    El1Reg::TpidrroEl0,
    El1Reg::TpidrEl1,
    El1Reg::Esr,
    El1Reg::Far,
    El1Reg::Afsr0,
    El1Reg::Afsr1,
    El1Reg::ElrEl1,
    El1Reg::SpsrEl1,
    El1Reg::SpEl0,
    El1Reg::Par,
    El1Reg::Csselr,
    El1Reg::Cntkctl,
    El1Reg::CntvCval,
    El1Reg::CntvCtl,
];

/// `SCTLR_EL1` at reset-like state for a fresh guest: the architectural RES1 bits (`0x00C5_0838`), MMU and caches off.
pub const SCTLR_EL1_FRESH: u64 = 0x00C5_0838;

/// An abstract EL1 register file: the real one is `MRS` / `MSR`, a test's is an array.
pub trait El1Regs {
    fn read(&mut self, r: El1Reg) -> u64;
    fn write(&mut self, r: El1Reg, v: u64);
}

/// One guest's saved EL1 registers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct El1State {
    pub v: Vec<(El1Reg, u64)>,
}

impl El1State {
    /// A fresh guest: every register zero except `SCTLR_EL1` = [`SCTLR_EL1_FRESH`].
    pub fn fresh() -> Self {
        El1State { v: EL1_REGS.iter().map(|r| (*r, if *r == El1Reg::Sctlr { SCTLR_EL1_FRESH } else { 0 })).collect() }
    }
    pub fn get(&self, r: El1Reg) -> Option<u64> {
        self.v.iter().find(|(k, _)| *k == r).map(|(_, x)| *x)
    }
}

/// Is `r` saved? (The plant `plant_el1_skip_tpidr` drops `TPIDR_EL1` from the save path.)
fn saves(r: El1Reg) -> bool {
    #[cfg(feature = "plant_el1_skip_tpidr")]
    if r == El1Reg::TpidrEl1 {
        return false;
    }
    let _ = r;
    true
}

/// Is `r` restored? (The plant `plant_el1_skip_vbar_restore` drops `VBAR_EL1` from the restore path.)
fn restores(r: El1Reg) -> bool {
    #[cfg(feature = "plant_el1_skip_vbar_restore")]
    if r == El1Reg::Vbar {
        return false;
    }
    let _ = r;
    true
}

/// Save the register file into `into`.
pub fn save<R: El1Regs>(hw: &mut R, into: &mut El1State) {
    for r in EL1_REGS {
        if !saves(r) {
            continue;
        }
        let x = hw.read(r);
        if let Some(slot) = into.v.iter_mut().find(|(k, _)| *k == r) {
            slot.1 = x;
        }
    }
}

/// Restore `from` into the register file.
pub fn restore<R: El1Regs>(hw: &mut R, from: &El1State) {
    for r in EL1_REGS {
        if !restores(r) {
            continue;
        }
        if let Some(x) = from.get(r) {
            hw.write(r, x);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    /// A mock register file: one word per register.
    struct Mock {
        w: Vec<(El1Reg, u64)>,
    }
    impl Mock {
        fn new() -> Self {
            Mock { w: EL1_REGS.iter().map(|r| (*r, 0u64)).collect() }
        }
        fn set(&mut self, r: El1Reg, v: u64) {
            self.w.iter_mut().find(|(k, _)| *k == r).unwrap().1 = v;
        }
        fn get(&self, r: El1Reg) -> u64 {
            self.w.iter().find(|(k, _)| *k == r).unwrap().1
        }
    }
    impl El1Regs for Mock {
        fn read(&mut self, r: El1Reg) -> u64 {
            self.get(r)
        }
        fn write(&mut self, r: El1Reg, v: u64) {
            self.set(r, v)
        }
    }

    /// Give every register of a guest a value only that guest would write.
    fn stamp(hw: &mut Mock, id: u64, round: u64) {
        for (i, r) in EL1_REGS.iter().enumerate() {
            hw.set(*r, (id << 32) | (round << 8) | i as u64);
        }
    }

    /// **Two guests alternating on one register file each get back exactly their own registers, every register, every round.**
    /// Planted faults: `plant_el1_skip_tpidr` (TPIDR_EL1 is not saved) and `plant_el1_skip_vbar_restore` (VBAR_EL1 is not restored) -> RED.
    #[test]
    fn two_guests_alternating_keep_their_own_el1_registers() {
        let mut hw = Mock::new();
        let (mut a, mut b) = (El1State::fresh(), El1State::fresh());
        // the first entry of each guest: its fresh state is loaded
        for round in 0..3u64 {
            // guest A runs: it starts from its state, then writes
            restore(&mut hw, &a);
            if round == 0 {
                assert_eq!(hw.get(El1Reg::Sctlr), SCTLR_EL1_FRESH, "a fresh guest starts from the architectural value");
            } else {
                for (i, r) in EL1_REGS.iter().enumerate() {
                    assert_eq!(hw.get(*r), (1u64 << 32) | ((round - 1) << 8) | i as u64, "guest A round {round} {r:?}");
                }
            }
            stamp(&mut hw, 1, round);
            save(&mut hw, &mut a);
            // guest B runs
            restore(&mut hw, &b);
            if round == 0 {
                assert_eq!(hw.get(El1Reg::Sctlr), SCTLR_EL1_FRESH);
            } else {
                for (i, r) in EL1_REGS.iter().enumerate() {
                    assert_eq!(hw.get(*r), (2u64 << 32) | ((round - 1) << 8) | i as u64, "guest B round {round} {r:?}");
                }
            }
            stamp(&mut hw, 2, round);
            save(&mut hw, &mut b);
        }
    }

    /// The list is complete and has no duplicates (a register listed twice would be saved twice and restored in a different order).
    #[test]
    fn the_register_list_has_no_duplicates() {
        let mut seen = vec![];
        for r in EL1_REGS {
            assert!(!seen.contains(&r), "{r:?} listed twice");
            seen.push(r);
        }
        assert_eq!(seen.len(), 24);
    }

    /// A fresh state is zero but for SCTLR_EL1.
    #[test]
    fn a_fresh_state_is_zero_but_for_sctlr() {
        let s = El1State::fresh();
        for r in EL1_REGS {
            let want = if r == El1Reg::Sctlr { SCTLR_EL1_FRESH } else { 0 };
            assert_eq!(s.get(r), Some(want), "{r:?}");
        }
    }
}

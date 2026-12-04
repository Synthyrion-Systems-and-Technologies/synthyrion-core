// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! CACHE / TLB MAINTENANCE SEQUENCES (F25c, unit "maint"). The boot image's TLB and branch-predictor maintenance is inline assembly that QEMU TCG cannot judge (it has no TLB tags, no predictor
//! and no caches to leave stale). What a host CAN prove is the ORDER the Arm ARM requires around each operation. So the instruction text of every sequence lives HERE, once, as a macro that expands
//! to the string the `asm!` block uses (`asm!(synthyrion_a32::seq_tlbi_all!(), ...)`), and the same string is parsed and checked on the host by [`check_sequence`]. The image cannot emit anything
//! this module has not checked, because it emits nothing else.
//!
//! The rules checked (Arm ARM ARMv7-A B3.10.1 / B2.2.4, "TLB maintenance operations and the memory order model", "Branch predictor maintenance"):
//!  R1  a TLB maintenance operation is preceded by a DSB, with at most plain register set-up between (earlier page-table writes are complete and visible to the table walker before the invalidate takes effect);
//!  R2  it is followed by a DSB (the invalidate has completed) and then an ISB (the instruction stream is synchronised), with nothing in between;
//!  R3  a branch predictor invalidate (BPIALL) is followed by a DSB and then an ISB;
//!  R4  a write to TTBR0 is followed by an ISB before anything else runs under the new translation context;
//!  R5  a sequence ends with an ISB.
//! This proves the ORDER of the text the image emits. It does NOT prove what a real core does with it (silicon effect untested; QEMU TCG does not model it).
//!
//! PLANT (`plant_a32_maint_no_dsb`, proofs only): the macros are defined WITHOUT the DSB that precedes the closing ISB, so the checks below must go RED.

/// Flush this core's whole TLB: DSB (publish table writes), TLBIALL, DSB, ISB.
#[cfg(not(feature = "plant_a32_maint_no_dsb"))]
#[macro_export]
macro_rules! seq_tlbi_all {
    () => {
        concat!("dsb ishst\n", "mov {t}, #0\n", "mcr p15, 0, {t}, c8, c7, 0\n", "dsb ish\n", "isb")
    };
}
#[cfg(feature = "plant_a32_maint_no_dsb")]
#[macro_export]
macro_rules! seq_tlbi_all {
    () => {
        concat!("dsb ishst\n", "mov {t}, #0\n", "mcr p15, 0, {t}, c8, c7, 0\n", "isb")
    };
}

/// Invalidate one ASID on every core of the inner-shareable domain: DSB, TLBIASIDIS, DSB, ISB.
#[cfg(not(feature = "plant_a32_maint_no_dsb"))]
#[macro_export]
macro_rules! seq_tlbi_asid_is {
    () => {
        concat!("dsb ishst\n", "mcr p15, 0, {a}, c8, c3, 2\n", "dsb ish\n", "isb")
    };
}
#[cfg(feature = "plant_a32_maint_no_dsb")]
#[macro_export]
macro_rules! seq_tlbi_asid_is {
    () => {
        concat!("dsb ishst\n", "mcr p15, 0, {a}, c8, c3, 2\n", "isb")
    };
}

/// Install a root: write TTBR0 (root and ASID in one 64-bit write), ISB, BPIALL, DSB, ISB.
#[cfg(not(feature = "plant_a32_maint_no_dsb"))]
#[macro_export]
macro_rules! seq_set_root {
    () => {
        concat!("mcrr p15, 0, {lo}, {hi}, c2\n", "isb\n", "mov {t}, #0\n", "mcr p15, 0, {t}, c7, c5, 6\n", "dsb ish\n", "isb")
    };
}
#[cfg(feature = "plant_a32_maint_no_dsb")]
#[macro_export]
macro_rules! seq_set_root {
    () => {
        concat!("mcrr p15, 0, {lo}, {hi}, c2\n", "isb\n", "mov {t}, #0\n", "mcr p15, 0, {t}, c7, c5, 6\n", "isb")
    };
}

/// The instruction text of each sequence, for the host check.
pub const TLBI_ALL: &str = seq_tlbi_all!();
pub const TLBI_ASID_IS: &str = seq_tlbi_asid_is!();
pub const SET_ROOT: &str = seq_set_root!();

/// What one line of a sequence is, as far as the ordering rules care.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Dsb,
    Isb,
    /// A TLB maintenance operation (`mcr p15, 0, rt, c8, cm, op2`).
    Tlbi,
    /// BPIALL (`mcr p15, 0, rt, c7, c5, 6`).
    Bpiall,
    /// A 64-bit write of TTBR0 (`mcrr p15, 0, lo, hi, c2`).
    Ttbr0Write,
    Other,
}

/// Classify one instruction line.
pub fn classify(line: &str) -> Op {
    let l = line.trim();
    if l.starts_with("dsb") {
        return Op::Dsb;
    }
    if l.starts_with("isb") {
        return Op::Isb;
    }
    if l.starts_with("mcrr") {
        return if l.contains("p15") && l.ends_with("c2") { Op::Ttbr0Write } else { Op::Other };
    }
    if l.starts_with("mcr") && l.contains("p15") {
        let mut f = l.split(',');
        let (crn, crm, opc2) = (f.nth(3).map(str::trim), f.next().map(str::trim), f.next().map(str::trim));
        return match (crn, crm, opc2) {
            (Some("c8"), _, _) => Op::Tlbi,
            (Some("c7"), Some("c5"), Some("6")) => Op::Bpiall,
            _ => Op::Other,
        };
    }
    Op::Other
}

const MAX_OPS: usize = 16;

/// Check one sequence (instructions separated by newlines) against R1..R5. `Err` names the rule that is broken. A sequence that contains NO maintenance operation at all is refused too:
/// a check that finds nothing to judge would pass anything.
pub fn check_sequence(seq: &str) -> Result<(), &'static str> {
    let mut ops = [Op::Other; MAX_OPS];
    let mut n = 0usize;
    for line in seq.split('\n').filter(|l| !l.trim().is_empty()) {
        match ops.get_mut(n) {
            Some(slot) => *slot = classify(line),
            None => return Err("sequence longer than the checker handles"),
        }
        n += 1;
    }
    let at = |i: usize| -> Option<Op> { if i < n { ops.get(i).copied() } else { None } };
    let mut judged = false;
    for i in 0..n {
        match at(i) {
            Some(Op::Tlbi) => {
                judged = true;
                // the nearest earlier instruction that is not a plain register set-up (`mov`) must be the DSB
                let mut k = i;
                let mut before = None;
                while k > 0 {
                    k -= 1;
                    if at(k) != Some(Op::Other) {
                        before = at(k);
                        break;
                    }
                }
                if before != Some(Op::Dsb) {
                    return Err("R1: a TLB maintenance operation is not preceded by a DSB");
                }
                if at(i + 1) != Some(Op::Dsb) || at(i + 2) != Some(Op::Isb) {
                    return Err("R2: a TLB maintenance operation is not followed by DSB then ISB");
                }
            }
            Some(Op::Bpiall) => {
                judged = true;
                if at(i + 1) != Some(Op::Dsb) || at(i + 2) != Some(Op::Isb) {
                    return Err("R3: BPIALL is not followed by DSB then ISB");
                }
            }
            Some(Op::Ttbr0Write) => {
                judged = true;
                if at(i + 1) != Some(Op::Isb) {
                    return Err("R4: a TTBR0 write is not followed by an ISB");
                }
            }
            _ => {}
        }
    }
    if !judged {
        return Err("no maintenance operation found: nothing was judged");
    }
    if n == 0 || at(n - 1) != Some(Op::Isb) {
        return Err("R5: the sequence does not end with an ISB");
    }
    Ok(())
}

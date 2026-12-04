// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! GICv2 and ARM generic-timer facts (B17, AArch64 port): register offsets, interrupt-id classes and the acknowledge-register decode.
//!
//! Facts from the Arm Generic Interrupt Controller Architecture Specification v2 (ARM IHI 0048) and the Arm Architecture Reference Manual (generic timer), and the QEMU `virt`
//! machine's documented memory map (distributor 0x0800_0000, CPU interface 0x0801_0000). Nothing here is ported from another kernel. Pure values: the register accesses live in the
//! boot root. No `unsafe`.

/// QEMU `virt`: GIC distributor base.
pub const GICD_BASE: usize = 0x0800_0000;
/// QEMU `virt`: GICv2 CPU interface base.
pub const GICC_BASE: usize = 0x0801_0000;

/// Distributor control register (bit 0 = enable group 0 forwarding; with one security state bit 0 enables forwarding).
pub const GICD_CTLR: usize = 0x000;
/// Interrupt controller type register (ITLinesNumber in bits 4:0, CPUNumber in 7:5).
pub const GICD_TYPER: usize = 0x004;
/// Set-enable registers, 32 interrupts each (`GICD_ISENABLER + 4 * (id / 32)`, bit `id % 32`).
pub const GICD_ISENABLER: usize = 0x100;
/// Priority registers, one byte per interrupt.
pub const GICD_IPRIORITYR: usize = 0x400;
/// CPU interface control register.
pub const GICC_CTLR: usize = 0x000;
/// Priority mask register: an interrupt is signalled only if its priority value is numerically BELOW this.
pub const GICC_PMR: usize = 0x004;
/// Interrupt acknowledge register (read: the interrupt id in bits 9:0).
pub const GICC_IAR: usize = 0x00C;
/// End-of-interrupt register (write the value read from IAR).
pub const GICC_EOIR: usize = 0x010;

/// Interrupt ids at or above this value (1020..=1023) are special; 1023 means "spurious, nothing pending".
pub const SPECIAL_BASE: u32 = 1020;
/// The spurious interrupt id.
pub const SPURIOUS: u32 = 1023;

/// PPI id of the EL1 physical timer (CNTP): PPI 14 = interrupt 16 + 14.
pub const INTID_TIMER_PHYS: u32 = 30;
/// PPI id of the EL2 physical timer (CNTHP): PPI 10.
pub const INTID_TIMER_HYP: u32 = 26;

/// What an acknowledge-register read means.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ack {
    /// Nothing pending (or a special id): do NOT write EOIR for this one.
    Spurious,
    /// A real interrupt `id` from `source` CPU (SGI only; 0 otherwise). EOIR must be written with the whole IAR value.
    Irq { id: u32, source: u8 },
}

/// Decode a value read from `GICC_IAR`.
pub const fn decode_iar(iar: u32) -> Ack {
    let id = iar & 0x3ff;
    // PLANT (`plant_gic_wrong`, proofs only): only id 1024 and up counts as special, so a spurious read (1023) is treated as a real interrupt.
    if id >= if cfg!(feature = "plant_gic_wrong") { 1024 } else { SPECIAL_BASE } {
        Ack::Spurious
    } else {
        Ack::Irq { id, source: ((iar >> 10) & 7) as u8 }
    }
}

/// (register offset from `GICD_BASE`, bit mask) that enables interrupt `id`.
pub const fn isenabler(id: u32) -> (usize, u32) {
    (GICD_ISENABLER + 4 * (id as usize / 32), 1u32 << (id % 32))
}

/// CNTP_CTL_EL0 / CNTHP_CTL_EL2: bit 0 ENABLE, bit 1 IMASK (1 = interrupt masked), bit 2 ISTATUS (read-only: condition met).
pub const TIMER_CTL_ENABLE: u64 = 1;
pub const TIMER_CTL_IMASK: u64 = 2;
pub const TIMER_CTL_ISTATUS: u64 = 4;

/// The `CNTP_TVAL` countdown that makes the timer fire after `ms` milliseconds at `freq` Hz (saturating to the 31-bit signed range the register holds).
pub const fn tval_for_ms(freq: u64, ms: u64) -> u32 {
    let t = (freq / 1000).saturating_mul(ms);
    if t > 0x7fff_ffff {
        0x7fff_ffff
    } else {
        t as u32
    }
}

/// Distributor software-generated-interrupt register: write to send an SGI.
pub const GICD_SGIR: usize = 0xF00;

/// The value to write to `GICD_SGIR`: send SGI `id` (0..=15) to the CPUs named by `targets` (bit n = CPU interface n, GICv2: up to 8). TargetListFilter = 0 (use the list).
/// `None` for an id above 15 or an empty target list (nothing would be signalled).
pub const fn sgir(targets: u8, id: u8) -> Option<u32> {
    if id > 15 || targets == 0 {
        return None;
    }
    // PLANT (`plant_gic_wrong`, proofs only): the target list is shifted into the wrong field.
    let t = if cfg!(feature = "plant_gic_wrong") { (targets as u32) << 15 } else { (targets as u32) << 16 };
    Some(t | id as u32)
}

/// Aff0 of an MPIDR_EL1 value: the core number within a cluster on QEMU `virt` and on the boards this port targets first.
pub const fn core_of_mpidr(mpidr: u64) -> usize {
    (mpidr & 0xff) as usize
}

/// PSCI CPU_ON return codes (Arm PSCI specification): the ones a caller must tell apart.
pub const PSCI_SUCCESS: i64 = 0;
pub const PSCI_ALREADY_ON: i64 = -4;
pub const PSCI_INVALID_PARAMETERS: i64 = -2;

// ───────────────────────────────────────── GICv3 (affinity routing, redistributors, system-register CPU interface) ─────────────────────────────────────────
//
// Facts from the Arm GIC Architecture Specification v3/v4 (IHI 0069): the distributor keeps the shared interrupts, each core has a REDISTRIBUTOR (two 64 KiB frames: the control frame
// and the SGI/PPI frame) and the CPU interface is the `ICC_*` system registers, not memory. QEMU `virt` with `gic-version=3` places the distributor at 0x0800_0000 and the
// redistributor region at 0x080A_0000, 128 KiB per core. Pure values; the register accesses live in the boot root.

/// GICD_PIDR2 (distributor peripheral id 2) of a GICv3/v4 distributor, in its 64 KiB frame: ArchRev in bits 7:4 (0x3 GICv3, 0x4 GICv4).
pub const GICD_PIDR2: usize = 0xFFE8;
/// The same identification register of a GICv2 distributor (ICPIDR2, inside its 4 KiB frame): ArchRev 0x2. Reading `GICD_PIDR2` on a GICv2 machine faults (nothing is mapped there),
/// so the GICv2 location is read FIRST and the v3 one only when the machine is not a GICv2.
pub const GICD_PIDR2_V2: usize = 0xFE8;
/// QEMU `virt` (gic-version=3): first redistributor frame.
pub const GICR_BASE: usize = 0x080A_0000;
/// One redistributor = RD_base frame + SGI_base frame, 64 KiB each.
pub const GICR_STRIDE: usize = 0x2_0000;
/// Offset of the SGI/PPI frame inside a redistributor.
pub const GICR_SGI_FRAME: usize = 0x1_0000;
/// Redistributor type register (64 bit): Affinity_Value in 63:32, Last in bit 4.
pub const GICR_TYPER: usize = 0x08;
/// Redistributor wake register: ProcessorSleep bit 1 (write 0 to wake), ChildrenAsleep bit 2 (read until 0).
pub const GICR_WAKER: usize = 0x14;
pub const GICR_WAKER_PROCESSOR_SLEEP: u32 = 1 << 1;
pub const GICR_WAKER_CHILDREN_ASLEEP: u32 = 1 << 2;
/// SGI frame: interrupt group, set-enable and priority registers for the private interrupts (SGIs 0..15, PPIs 16..31).
pub const GICR_IGROUPR0: usize = 0x080;
pub const GICR_ISENABLER0: usize = 0x100;
pub const GICR_IPRIORITYR: usize = 0x400;
/// Distributor control, GICv3 bits (one security state, non-secure view): EnableGrp1 bit 1, ARE (affinity routing) bit 4, RWP (register write pending) bit 31.
pub const GICD_CTLR_ENABLE_GRP1: u32 = 1 << 1;
pub const GICD_CTLR_ARE: u32 = 1 << 4;
pub const GICD_CTLR_RWP: u32 = 1 << 31;

/// The architecture revision a distributor reports in `GICD_PIDR2` (2 = GICv2, 3 = GICv3, 4 = GICv4), or `None` for a value that is not an ArchRev 1..=4.
pub const fn arch_rev(pidr2: u32) -> Option<u8> {
    let r = ((pidr2 >> 4) & 0xF) as u8;
    if r >= 1 && r <= 4 {
        Some(r)
    } else {
        None
    }
}

/// The affinity a `GICR_TYPER` value names (Aff3.Aff2.Aff1.Aff0 in bits 63:32), as the 32-bit value `Aff3<<24 | Aff2<<16 | Aff1<<8 | Aff0`.
pub const fn typer_affinity(typer: u64) -> u32 {
    (typer >> 32) as u32
}
/// Is this the LAST redistributor of the region (`GICR_TYPER.Last`, bit 4)?
pub const fn typer_last(typer: u64) -> bool {
    typer & (1 << 4) != 0
}
/// The affinity of an `MPIDR_EL1` value in the same 32-bit form: Aff3 is bits 39:32 of MPIDR, Aff2/1/0 are bits 23:0.
pub const fn mpidr_affinity(mpidr: u64) -> u32 {
    // PLANT (`plant_gic_wrong`, proofs only): Aff3 is taken from the wrong place (bits 31:24, the RES1/U/MT bits), so a core is matched to the wrong redistributor.
    let aff3 = if cfg!(feature = "plant_gic_wrong") { ((mpidr >> 24) & 0xff) as u32 } else { ((mpidr >> 32) & 0xff) as u32 };
    (aff3 << 24) | (mpidr & 0x00ff_ffff) as u32
}

/// Walk the redistributor region and return the index of the frame whose `GICR_TYPER` names `mpidr`'s affinity. `typer_of(i)` reads frame i's TYPER; the walk visits at most `max`
/// frames and stops after the one flagged Last. `None` when no frame matches (the core has no redistributor: its interrupts cannot work, and the caller must say so).
pub fn find_redistributor(mpidr: u64, max: usize, mut typer_of: impl FnMut(usize) -> u64) -> Option<usize> {
    let want = mpidr_affinity(mpidr);
    for i in 0..max {
        let t = typer_of(i);
        if typer_affinity(t) == want {
            return Some(i);
        }
        if typer_last(t) {
            return None;
        }
    }
    None
}

/// The value to write to `ICC_SGI1R_EL1` to send SGI `id` (0..=15) to the cores of ONE cluster named by `aff` = (Aff3, Aff2, Aff1) whose Aff0 values are the set bits of `targets`
/// (bit n = Aff0 n, up to 16). Layout: TargetList 15:0, Aff1 23:16, INTID 27:24, Aff2 39:32, IRM bit 40 (0 = use the list), Aff3 55:48. `None` for an id above 15 or an empty list.
pub const fn sgi1r(aff: (u8, u8, u8), targets: u16, id: u8) -> Option<u64> {
    if id > 15 || targets == 0 {
        return None;
    }
    // PLANT (`plant_gic_wrong`, proofs only): the INTID is placed at bit 20 instead of 24, so a different interrupt is sent.
    let id_shift = if cfg!(feature = "plant_gic_wrong") { 20 } else { 24 };
    Some(targets as u64 | ((aff.2 as u64) << 16) | ((id as u64) << id_shift) | ((aff.1 as u64) << 32) | ((aff.0 as u64) << 48))
}

/// Decode a value read from `ICC_IAR1_EL1`: the INTID is bits 23:0 (there is no source-CPU field in GICv3), ids 1020..=1023 are special.
pub const fn decode_iar_v3(iar: u64) -> Ack {
    let id = (iar & 0xff_ffff) as u32;
    if id >= SPECIAL_BASE {
        Ack::Spurious
    } else {
        Ack::Irq { id, source: 0 }
    }
}

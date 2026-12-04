// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22c (ARM) -- THE GICv2 MAINTENANCE INTERRUPT: refilling the list registers** (lane F22-ARM, 2026-11-03).
//!
//! Facts, from the Arm GIC Architecture Specification v2 (IHI 0048B), chapter 5 "Virtualization", the `GICH_HCR` and `GICH_MISR` register descriptions:
//!   * The virtual interface has a small number of list registers (`GICH_VTR.ListRegs + 1`, four on QEMU `virt`). More virtual interrupts can be pending in the kernel than fit; the surplus waits
//!     in the kernel's pending set (`Kernel::vcpu_virq_take` hands over only as many as there are free registers).
//!   * `GICH_HCR` bit 0 `En` enables the interface; bit 1 `UIE` (underflow interrupt enable) asks for a MAINTENANCE interrupt when no list register, or only one, holds a valid entry; bit 2 `LRENPIE`
//!     asks for one when an `EOI`-maintenance entry's list register has no pending entry for the guest's EOI; bit 3 `NPIE` (no pending interrupt enable) asks for one when no list register is pending.
//!   * `GICH_MISR` reports the cause: bit 0 `EOI`, bit 1 `U` (underflow), bit 2 `LRENP`, bit 3 `NP`, bits 4..=7 the group-enable / disable causes. It is a function of HCR and the list registers' state.
//!   * The maintenance interrupt is a PHYSICAL private peripheral interrupt, INTID 25, level-sensitive: it stays asserted while a MISR cause stays true. A hypervisor that leaves `UIE` set
//!     when it has nothing to refill takes the interrupt again at once and forever (a storm).
//! This module is the pure decision, so it is testable on any host; `boot_aarch64/src/vm_scene.rs::run_maint` runs it against the real registers in QEMU.

/// `GICH_HCR.En`.
pub const HCR_EN: u32 = 1;
/// `GICH_HCR.UIE`: maintenance interrupt on underflow (at most one valid list register).
pub const HCR_UIE: u32 = 1 << 1;
/// `GICH_HCR.LRENPIE`.
pub const HCR_LRENPIE: u32 = 1 << 2;
/// `GICH_HCR.NPIE`: maintenance interrupt when no list register is pending.
pub const HCR_NPIE: u32 = 1 << 3;
/// `GICH_MISR.U`.
pub const MISR_U: u32 = 1 << 1;
/// `GICH_MISR.NP`.
pub const MISR_NP: u32 = 1 << 3;
/// The physical INTID of the GIC maintenance interrupt (a PPI).
pub const MAINT_INTID: u32 = 25;

/// The `GICH_HCR` value for the next guest entry: the interface enabled, and a maintenance interrupt requested (underflow) exactly when interrupts are STILL waiting in the kernel after this
/// entry's list registers were filled -- the one event that lets the hypervisor refill. With nothing waiting it requests none.
pub fn hcr_for(left_in_kernel: usize) -> u32 {
    // PLANT (`plant_maint_never_requests`): the underflow interrupt is never requested -- a surplus interrupt waits in the kernel until the guest exits for some other reason.
    #[cfg(feature = "plant_maint_never_requests")]
    {
        let _ = left_in_kernel;
        return HCR_EN;
    }
    #[cfg(not(feature = "plant_maint_never_requests"))]
    if left_in_kernel > 0 {
        HCR_EN | HCR_UIE
    } else {
        HCR_EN
    }
}

/// What the hypervisor does with a maintenance interrupt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaintAction {
    /// Refill the free list registers from the kernel's pending set, then re-enter (`left_in_kernel` decides whether UIE stays requested).
    Refill,
    /// Nothing is waiting in the kernel: the interrupt must be silenced (clear UIE and NPIE) or it asserts again at once.
    Silence,
    /// The cause is not one this hypervisor asked for (stale or spurious).
    Ignore,
}

/// Decode a `GICH_MISR` value and decide. `left_in_kernel` is how many virtual interrupts still wait in the kernel's pending set.
pub fn on_maintenance(misr: u32, left_in_kernel: usize) -> MaintAction {
    let ours = misr & (MISR_U | MISR_NP);
    if ours == 0 {
        return MaintAction::Ignore;
    }
    // PLANT (`plant_maint_never_silences`): a maintenance interrupt with nothing to refill is answered with a refill of nothing and UIE stays set -- the level interrupt storms.
    #[cfg(feature = "plant_maint_never_silences")]
    {
        let _ = left_in_kernel;
        return MaintAction::Refill;
    }
    #[cfg(not(feature = "plant_maint_never_silences"))]
    if left_in_kernel > 0 {
        MaintAction::Refill
    } else {
        MaintAction::Silence
    }
}

/// The `GICH_HCR` value after answering a maintenance interrupt with `action`, given what still waits in the kernel afterwards.
pub fn hcr_after(action: MaintAction, left_in_kernel_after: usize) -> u32 {
    match action {
        MaintAction::Silence => HCR_EN,
        MaintAction::Refill | MaintAction::Ignore => hcr_for(left_in_kernel_after),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The register bits are the specification's.
    #[test]
    fn the_bits_are_the_specifications() {
        assert_eq!((HCR_EN, HCR_UIE, HCR_LRENPIE, HCR_NPIE), (1, 2, 4, 8));
        assert_eq!((MISR_U, MISR_NP), (2, 8));
        assert_eq!(MAINT_INTID, 25);
    }

    /// UIE is requested exactly when interrupts are still waiting in the kernel. Planted fault (`plant_maint_never_requests`): never requested -> RED.
    #[test]
    fn underflow_is_requested_only_while_something_waits() {
        assert_eq!(hcr_for(0), HCR_EN);
        assert_eq!(hcr_for(1), HCR_EN | HCR_UIE);
        assert_eq!(hcr_for(32), HCR_EN | HCR_UIE);
    }

    /// An underflow or no-pending cause with something waiting is a refill; with nothing waiting it is SILENCED; any other cause is ignored.
    /// Planted fault (`plant_maint_never_silences`): a maintenance interrupt with nothing to refill is still answered with a refill -> RED.
    #[test]
    fn a_maintenance_interrupt_refills_when_something_waits_and_is_silenced_when_nothing_does() {
        assert_eq!(on_maintenance(MISR_U, 2), MaintAction::Refill);
        assert_eq!(on_maintenance(MISR_NP, 1), MaintAction::Refill);
        assert_eq!(on_maintenance(MISR_U | MISR_NP, 3), MaintAction::Refill);
        assert_eq!(on_maintenance(MISR_U, 0), MaintAction::Silence);
        assert_eq!(on_maintenance(MISR_NP, 0), MaintAction::Silence);
        assert_eq!(on_maintenance(0, 5), MaintAction::Ignore);
        assert_eq!(on_maintenance(1, 5), MaintAction::Ignore, "the EOI cause is not one we asked for");
    }

    /// After a Silence UIE is clear (the level drops); after a Refill it stays requested only while a surplus remains.
    #[test]
    fn the_hcr_after_an_answer_clears_uie_when_nothing_is_left() {
        assert_eq!(hcr_after(MaintAction::Silence, 0), HCR_EN);
        assert_eq!(hcr_after(MaintAction::Refill, 0), HCR_EN);
        assert_eq!(hcr_after(MaintAction::Refill, 2), HCR_EN | HCR_UIE);
    }

    /// The whole drain, as the scene runs it: 6 pending, 4 registers. Entry 1 places 4 and requests UIE; the maintenance interrupt refills the other 2 and clears UIE; nothing is lost and
    /// the number of maintenance interrupts is exactly one.
    #[test]
    fn six_pending_over_four_registers_take_exactly_one_maintenance_interrupt() {
        let (mut pending, nlr) = (6usize, 4usize);
        let placed = pending.min(nlr);
        pending -= placed;
        let mut hcr = hcr_for(pending);
        assert_eq!(hcr, HCR_EN | HCR_UIE);
        let mut maint_taken = 0u32;
        // the guest drains the registers; underflow is raised
        let mut guard = 0;
        while hcr & HCR_UIE != 0 && guard < 8 {
            guard += 1;
            maint_taken += 1;
            match on_maintenance(MISR_U, pending) {
                MaintAction::Refill => {
                    let more = pending.min(nlr);
                    pending -= more;
                }
                MaintAction::Silence | MaintAction::Ignore => {}
            }
            hcr = hcr_after(MaintAction::Refill, pending);
        }
        assert_eq!((pending, maint_taken), (0, 1), "all delivered, exactly one maintenance interrupt");
        assert_eq!(hcr, HCR_EN);
    }
}

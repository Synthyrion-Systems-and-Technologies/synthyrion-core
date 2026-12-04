// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22c (ARM) -- THE GUEST'S VIRTUAL TIMER DELIVERED AS A VIRTUAL INTERRUPT** (lane F22-ARM, 2026-11-03).
//!
//! Facts, from the Arm Architecture Reference Manual (ARM DDI 0487), the generic-timer register descriptions, and the GIC architecture (IHI 0048B):
//!   * A guest at EL1 programs its VIRTUAL timer with `CNTV_CTL_EL0` (bit 0 `ENABLE`, bit 1 `IMASK`, bit 2 `ISTATUS`, read-only: the condition is met), `CNTV_CVAL_EL0` (compare value)
//!     and `CNTV_TVAL_EL0` (a 32-bit down-counter view of the same compare). The condition is met when `CNTVCT_EL0 - CNTV_CVAL_EL0 >= 0` (a signed 64-bit difference) and `ENABLE` is set;
//!     the timer's interrupt OUTPUT is asserted when the condition is met and `IMASK` is clear. `CNTVCT_EL0 = physical count - CNTVOFF_EL2`.
//!   * The output is a PHYSICAL private peripheral interrupt, INTID 27, level-sensitive. With `HCR_EL2.IMO` set it is taken at EL2, not by the guest. The hypervisor therefore turns the
//!     physical interrupt into a VIRTUAL one: it MASKS the timer (`IMASK`, so the level deasserts), ends the physical interrupt, and injects a virtual INTID 27 (`vcpu_inject_virq`). The guest's
//!     handler reads it from `GICV_IAR` and re-arms or disables the timer itself (writing `CNTV_CTL_EL0` clears the mask the hypervisor set).
//! This module is the pure rule, so it is testable on any host; `boot_aarch64/src/vm_scene.rs::run_timer` runs it against the real registers in QEMU.

/// `CNTV_CTL_EL0.ENABLE`.
pub const CTL_ENABLE: u64 = 1;
/// `CNTV_CTL_EL0.IMASK`.
pub const CTL_IMASK: u64 = 2;
/// `CNTV_CTL_EL0.ISTATUS` (read-only: the timer condition is met).
pub const CTL_ISTATUS: u64 = 4;
/// The virtual timer's PPI (INTID 27).
pub const VTIMER_INTID: u32 = 27;
/// The priority the virtual interrupt is injected with.
pub const VTIMER_PRIORITY: u8 = 0x80;

/// Is the timer condition met? `ENABLE` and `CNTVCT - CVAL >= 0` (a signed 64-bit difference).
pub const fn condition_met(vcnt: u64, cval: u64, ctl: u64) -> bool {
    ctl & CTL_ENABLE != 0 && (vcnt.wrapping_sub(cval) as i64) >= 0
}

/// Is the timer's interrupt output asserted for this `CNTV_CTL_EL0` value (as the guest's register reads: `ISTATUS` set by hardware)?
pub const fn asserts(ctl: u64) -> bool {
    ctl & CTL_ENABLE != 0 && ctl & CTL_IMASK == 0 && ctl & CTL_ISTATUS != 0
}

/// What the hypervisor does with a physical INTID-27 interrupt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    /// The timer is not asserting (a stale or spurious interrupt): end it and resume.
    Ignore,
    /// Mask the timer, end the physical interrupt, inject the virtual one.
    MaskAndInject,
}

/// The decision for a physical timer interrupt, from the guest timer's `CNTV_CTL_EL0`.
pub fn on_physical_ppi(ctl: u64) -> Action {
    // PLANT (`plant_vtimer_no_inject`): the fire is never turned into a virtual interrupt -- the guest never ticks.
    #[cfg(feature = "plant_vtimer_no_inject")]
    {
        let _ = ctl;
        return Action::Ignore;
    }
    #[cfg(not(feature = "plant_vtimer_no_inject"))]
    if asserts(ctl) {
        Action::MaskAndInject
    } else {
        Action::Ignore
    }
}

/// The `CNTV_CTL_EL0` value to write after a fire: the same, with the timer masked so its (level) output deasserts.
pub fn masked(ctl: u64) -> u64 {
    // PLANT (`plant_vtimer_no_mask`): the timer is left unmasked -- the level stays asserted and the physical interrupt storms.
    #[cfg(feature = "plant_vtimer_no_mask")]
    return ctl;
    #[cfg(not(feature = "plant_vtimer_no_mask"))]
    {
        ctl | CTL_IMASK
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The condition is a SIGNED 64-bit difference: met at equality and after, not before; a wrapped compare value is still 'in the future'.
    #[test]
    fn the_condition_is_a_signed_difference() {
        assert!(condition_met(100, 100, CTL_ENABLE));
        assert!(condition_met(101, 100, CTL_ENABLE));
        assert!(!condition_met(99, 100, CTL_ENABLE));
        assert!(!condition_met(100, 100, 0), "a disabled timer never meets the condition");
        // cval just past the count's wrap point: still in the future for a count just before it
        assert!(!condition_met(u64::MAX - 5, 3, CTL_ENABLE));
        assert!(condition_met(3, u64::MAX - 5, CTL_ENABLE), "the count wrapped past the compare value");
    }

    /// The output is asserted only when enabled, unmasked and the condition is met.
    #[test]
    fn the_output_needs_enable_unmasked_and_status() {
        assert!(asserts(CTL_ENABLE | CTL_ISTATUS));
        assert!(!asserts(CTL_ENABLE | CTL_ISTATUS | CTL_IMASK));
        assert!(!asserts(CTL_ENABLE));
        assert!(!asserts(CTL_ISTATUS));
        assert!(!asserts(0));
    }

    /// An asserting timer is masked and injected; a masked, disabled or not-yet-met one is ignored.
    /// Planted fault (`plant_vtimer_no_inject`): the fire is never injected -> RED.
    #[test]
    fn an_asserting_timer_is_injected_and_a_quiet_one_is_ignored() {
        assert_eq!(on_physical_ppi(CTL_ENABLE | CTL_ISTATUS), Action::MaskAndInject);
        assert_eq!(on_physical_ppi(CTL_ENABLE | CTL_ISTATUS | CTL_IMASK), Action::Ignore);
        assert_eq!(on_physical_ppi(CTL_ENABLE), Action::Ignore);
        assert_eq!(on_physical_ppi(0), Action::Ignore);
    }

    /// After the mask the output is deasserted (the level drops), and nothing else in the register changes.
    /// Planted fault (`plant_vtimer_no_mask`): the timer stays unmasked -> RED.
    #[test]
    fn masking_deasserts_the_output_and_changes_nothing_else() {
        let fired = CTL_ENABLE | CTL_ISTATUS;
        let m = masked(fired);
        assert!(!asserts(m), "the output must deassert after the mask");
        assert_eq!(m & CTL_ENABLE, CTL_ENABLE);
        assert_eq!(m & CTL_ISTATUS, CTL_ISTATUS);
        // the guest's own re-arm (a write of ENABLE alone) clears the mask
        assert!(!asserts(CTL_ENABLE));
    }
}

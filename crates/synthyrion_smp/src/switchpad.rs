// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE FIXED-TIME DOMAIN SWITCH (TIME-PROT-1, unit 3).** A flush takes a time that depends on what the outgoing domain did (the number of dirty L1D lines written back, the predictor state), so the time
//! the switch takes is itself a message from the outgoing domain to the incoming one. The fix is to make the switch take the SAME time whatever happened: measure the worst case, then after the flush and
//! the dispatch spin until `start + budget`, so the incoming domain starts at a fixed offset from the tick.
//!
//! * [`SwitchPad::from_samples`] -- the budget is the measured worst case over a calibration run, plus a stated margin (never fewer than [`MIN_SAMPLES`] samples: one sample has no worst case).
//! * [`switch_padded`] -- the padded switch over a [`Clock`] and a [`FlushMachine`]: does the flush, then waits out the budget, and REPORTS an overrun (the work took longer than the budget: the padding did
//!   not hold for this switch, which is a leak and is counted, never swallowed).
//!
//! STATED LIMITS (OPEN): the budget is a MEASURED worst case on THIS CPU and run type (a rare slower switch beats it: the overrun counter is the alarm and the budget is re-measured); interrupts taken
//! inside the switch lengthen it, so the boot code masks them for the whole switch; the pad hides the switch's duration, it does not hide what the incoming domain can learn by other means (those are the
//! flush, colouring and SMT items).
//!
//! PLANT (`plant_timeprot_nopad`): [`switch_padded`] does not wait, so the switch duration still depends on the work and the padding test goes RED.
use crate::timeprot::{domain_switch_flush, FlushDone, FlushMachine, FlushPlan};

/// Fewest calibration samples a worst case may be taken from.
pub const MIN_SAMPLES: usize = 64;

/// A time source in ticks (the TSC on x86).
pub trait Clock {
    /// Ticks now.
    fn now(&mut self) -> u64;
    /// Spin until `now() >= deadline`.
    fn spin_until(&mut self, deadline: u64) {
        while self.now() < deadline {}
    }
}

/// The fixed duration of a domain switch, in clock ticks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SwitchPad {
    /// The budget: every padded switch takes at least this long, and exactly this long when the work fits.
    pub budget: u64,
}

/// Why a budget could not be built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PadError {
    /// Fewer than [`MIN_SAMPLES`] samples.
    TooFewSamples,
}

impl SwitchPad {
    /// The budget = the largest sample plus `margin_percent` percent (rounded up). Refused for fewer than [`MIN_SAMPLES`] samples.
    pub fn from_samples(samples: &[u64], margin_percent: u64) -> Result<SwitchPad, PadError> {
        if samples.len() < MIN_SAMPLES {
            return Err(PadError::TooFewSamples);
        }
        let worst = samples.iter().copied().max().unwrap_or(0);
        Ok(SwitchPad { budget: worst.saturating_add((worst.saturating_mul(margin_percent)).div_ceil(100)) })
    }
}

/// What one padded switch did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SwitchReport {
    /// What the flush issued.
    pub flush: FlushDone,
    /// Ticks the work (flush) took, from `start`.
    pub work_ticks: u64,
    /// Ticks from `start` to the end of the switch (the budget when the work fit).
    pub total_ticks: u64,
    /// The work took LONGER than the budget: the switch was not constant-time. Counted by the caller.
    pub overrun: bool,
}

/// A machine and a clock that are ONE object (a simulator, or a CPU whose TSC the flush itself advances): both traits on one value.
pub trait MachineClock: FlushMachine + Clock {}
impl<T: FlushMachine + Clock> MachineClock for T {}

struct Pair<'a, M, C>(&'a mut M, &'a mut C);
impl<M: FlushMachine, C> FlushMachine for Pair<'_, M, C> {
    fn wrmsr(&mut self, msr: u32, value: u64) {
        self.0.wrmsr(msr, value)
    }
    fn verw_md_clear(&mut self) {
        self.0.verw_md_clear()
    }
    fn l1d_sweep(&mut self) {
        self.0.l1d_sweep()
    }
    fn l2_sweep(&mut self) {
        self.0.l2_sweep()
    }
    fn tlb_flush(&mut self) {
        self.0.tlb_flush()
    }
    fn llc_wbinvd(&mut self) {
        self.0.llc_wbinvd()
    }
}
impl<M, C: Clock> Clock for Pair<'_, M, C> {
    fn now(&mut self) -> u64 {
        self.1.now()
    }
    fn spin_until(&mut self, deadline: u64) {
        self.1.spin_until(deadline)
    }
}

/// **The padded domain switch.** `start` is the tick the switch began (taken by the caller at the earliest point: the timer tick entry). Flush per `plan`, then wait until `start + pad.budget`.
pub fn switch_padded(pad: &SwitchPad, plan: &FlushPlan, m: &mut impl FlushMachine, clock: &mut impl Clock, start: u64) -> SwitchReport {
    switch_padded_with(pad, plan, &mut Pair(m, clock), start)
}

/// [`switch_padded`] for one object that is both the machine and the clock.
pub fn switch_padded_with(pad: &SwitchPad, plan: &FlushPlan, t: &mut impl MachineClock, start: u64) -> SwitchReport {
    let flush = domain_switch_flush(plan, t);
    let after = t.now();
    let work_ticks = after.saturating_sub(start);
    let overrun = work_ticks > pad.budget;
    if !overrun && !cfg!(feature = "plant_timeprot_nopad") {
        t.spin_until(start.saturating_add(pad.budget));
    }
    let end = t.now();
    SwitchReport { flush, work_ticks, total_ticks: end.saturating_sub(start), overrun }
}

/// The padded-switch budget, calibrated with the WORST-CASE input (the caller dirties the caches, then times the flush): the 99th percentile of `samples` plus 50 percent. `None` for fewer than
/// [`MIN_SAMPLES`] samples (one sample has no worst case). The first silicon run (test server) showed the rule this replaced failing: it dropped every sample over 4x the median as a 'stall' and took the maximum
/// plus 300 percent, so a worst-case input that is itself slower than 4x the median was thrown away as a stall and the budget came out below the very switches it exists to hide. A stall (an SMI, a
/// hypervisor descheduling) is the caller's to filter: the scene drops samples over 20x the median before calling this. Shared by the time-protection scene and the SMP tick (`smp_tp.rs`).
pub fn budget_from(samples: &[u64]) -> Option<SwitchPad> {
    if samples.len() < MIN_SAMPLES {
        return None;
    }
    let mut v: alloc::vec::Vec<u64> = samples.to_vec();
    v.sort_unstable();
    let p99 = v[(v.len() * 99 / 100).min(v.len() - 1)];
    Some(SwitchPad { budget: p99.saturating_add(p99 / 2) })
}

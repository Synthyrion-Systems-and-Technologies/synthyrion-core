// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! N-SPEC2 T3 (checklist item 3, 2026-11-16): the JUDGE of the branch-target-injection leak probe. A pure function; the probe scene (a test-only image) only counts and calls it.
//!
//! WHAT IT JUDGES. A guest trains its own indirect branch so that the host's exit-path indirect call (`hook(t)` in `synthyrion_hal::vm_hook`) speculatively runs a test-only gadget that loads
//! `probe[secret * 512]`; the guest then times the 256 probe lines (flush+reload) and counts a TRIAL as a HIT when exactly the secret's line is the fast one. Two arms over the same trial
//! count: the CONTROL (mitigations off) and the MITIGATED arm (the shipped N-SPEC2 mitigations on).
//!
//! THE THRESHOLDS ARE FIXED HERE, IN SOURCE, BEFORE ANY RUN (a threshold chosen after seeing a number is not a measurement):
//! * at least [`MIN_TRIALS`] (1,000) trials per arm, else NO claim;
//! * the CONTROL must recover the secret in at least [`CONTROL_PERCENT`] (90) percent of trials, else NO claim ("leakage not demonstrable on this host", e.g. nested virtualisation hides it):
//!   a mitigation that passes a test that could not fail proves nothing, so a silent control is never a pass;
//! * the MITIGATED arm must sit at CHANCE: hits at most [`chance_bound`] (the expected 1 in 256 plus four binomial standard deviations, integer arithmetic, rounded UP), else the mitigation LEAKS.
//!
//! Census-safe on purpose: saturating arithmetic only, no indexing, no unwrap/expect, no division by a variable (`checked_div`).

/// Trials per arm, at least.
pub const MIN_TRIALS: u32 = 1_000;
/// The control's required recovery rate, percent.
pub const CONTROL_PERCENT: u64 = 90;

/// One arm of the probe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BtiArm {
    /// Trials run.
    pub trials: u32,
    /// Trials in which exactly the secret's probe line was the fast one.
    pub hits: u32,
}

/// Why no claim is made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoClaimReason {
    /// An arm ran fewer than [`MIN_TRIALS`] trials.
    TooFewTrials,
    /// The arms disagree on the trial count, or an arm reports more hits than trials.
    Nonsense,
    /// The positive control (mitigations off) did not recover the secret in [`CONTROL_PERCENT`] percent of trials: the probe cannot see a leak on this host.
    ControlDidNotLeak,
}

/// The judgement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BtiVerdict {
    /// No claim either way; the reason says why.
    NoClaim(NoClaimReason),
    /// The control leaked and the mitigated arm is at chance: the mitigation stopped this attack on this host.
    MitigationHolds,
    /// The control leaked and the mitigated arm is ABOVE chance: the mitigation does not stop it.
    Leaks,
}

/// The integer square root (floor), by Newton's method; no overflow and no division by zero for any input.
const fn isqrt(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let mut x = n;
    let mut y = n.saturating_add(1) / 2;
    while y < x {
        x = y;
        y = match n.checked_div(x) {
            Some(q) => x.saturating_add(q) / 2,
            None => 0,
        };
    }
    x
}

/// The most hits a MITIGATED arm may show over `trials` trials and still be at chance: the expected `trials / 256` plus FOUR binomial standard deviations
/// (`sqrt(trials * (1/256) * (255/256))`), computed in milli-units with the standard deviation rounded UP. For 1,000 trials it is 11 (expected 3.9, sigma 1.97).
pub const fn chance_bound(trials: u32) -> u32 {
    let t = trials as u64;
    let expected = t / 256;
    let var_milli = t.saturating_mul(255).saturating_mul(1000) / 65_536;
    let sigma_milli = isqrt(var_milli.saturating_mul(1000));
    let margin = 4u64.saturating_mul(sigma_milli).saturating_add(999) / 1000;
    let bound = expected.saturating_add(margin);
    if bound > u32::MAX as u64 {
        u32::MAX
    } else {
        bound as u32
    }
}

/// Judge the two arms. RED first against a stub that always answered `NoClaim(Nonsense)` (see the evidence log), then this.
/// PLANT (`plant_bti_verdict_lenient`, never shipped): a control that did not leak is accepted and the mitigated arm is never above chance.
pub const fn bti_probe_verdict(control: BtiArm, mitigated: BtiArm) -> BtiVerdict {
    if control.trials != mitigated.trials || control.hits > control.trials || mitigated.hits > mitigated.trials {
        return BtiVerdict::NoClaim(NoClaimReason::Nonsense);
    }
    if control.trials < MIN_TRIALS {
        return BtiVerdict::NoClaim(NoClaimReason::TooFewTrials);
    }
    if cfg!(feature = "plant_bti_verdict_lenient") {
        return BtiVerdict::MitigationHolds;
    }
    if (control.hits as u64).saturating_mul(100) < (control.trials as u64).saturating_mul(CONTROL_PERCENT) {
        return BtiVerdict::NoClaim(NoClaimReason::ControlDidNotLeak);
    }
    if mitigated.hits <= chance_bound(mitigated.trials) {
        BtiVerdict::MitigationHolds
    } else {
        BtiVerdict::Leaks
    }
}

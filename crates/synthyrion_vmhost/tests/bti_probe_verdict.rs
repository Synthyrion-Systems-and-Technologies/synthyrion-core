// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! N-SPEC2 T3 (HOST tests): the judge of the BTI leak probe. Thresholds are in the source and were fixed before any run: at least 1,000 trials per arm; the control (mitigations off) must
//! recover the secret in at least 90 percent of trials or NO claim is made; the mitigated arm must be at chance (hits <= expected 1/256 + 4 sigma, 11 for 1,000 trials).
//! Plant `plant_bti_verdict_lenient`: a control that did not leak is accepted; the tests below that need the refusal turn RED.

use synthyrion_vmhost::btiprobe::{bti_probe_verdict, chance_bound, BtiArm, BtiVerdict, NoClaimReason, CONTROL_PERCENT, MIN_TRIALS};

fn arm(trials: u32, hits: u32) -> BtiArm {
    BtiArm { trials, hits }
}

#[test]
fn a_control_that_leaks_and_a_mitigated_arm_at_chance_is_the_mitigation_holding() {
    assert_eq!(bti_probe_verdict(arm(1000, 950), arm(1000, 3)), BtiVerdict::MitigationHolds);
}

#[test]
fn a_control_that_does_not_leak_makes_no_claim_never_a_pass() {
    // 85 percent is below the 90 percent bar; the mitigated arm being at chance is then worth nothing
    assert_eq!(bti_probe_verdict(arm(1000, 850), arm(1000, 0)), BtiVerdict::NoClaim(NoClaimReason::ControlDidNotLeak));
    // a silent control (chance level) is the nested-virtualisation case
    assert_eq!(bti_probe_verdict(arm(1000, 4), arm(1000, 4)), BtiVerdict::NoClaim(NoClaimReason::ControlDidNotLeak));
}

#[test]
fn the_control_bar_is_exactly_ninety_percent() {
    assert_eq!(CONTROL_PERCENT, 90);
    assert_eq!(bti_probe_verdict(arm(1000, 900), arm(1000, 0)), BtiVerdict::MitigationHolds);
    assert_eq!(bti_probe_verdict(arm(1000, 899), arm(1000, 0)), BtiVerdict::NoClaim(NoClaimReason::ControlDidNotLeak));
}

#[test]
fn a_mitigated_arm_above_chance_is_a_leak() {
    let b = chance_bound(1000);
    assert_eq!(bti_probe_verdict(arm(1000, 990), arm(1000, b)), BtiVerdict::MitigationHolds);
    assert_eq!(bti_probe_verdict(arm(1000, 990), arm(1000, b + 1)), BtiVerdict::Leaks);
    assert_eq!(bti_probe_verdict(arm(1000, 990), arm(1000, 600)), BtiVerdict::Leaks);
}

#[test]
fn the_chance_bound_is_pinned() {
    // expected 3.9, sigma 1.97: 3 + ceil(4 * 1.972) = 11
    assert_eq!(chance_bound(1000), 11);
    // more trials, a larger bound; fewer, a smaller one (never below the expectation)
    assert!(chance_bound(10_000) > chance_bound(1000));
    assert!(chance_bound(10_000) >= 10_000 / 256);
    assert_eq!(chance_bound(0), 0);
}

#[test]
fn too_few_trials_or_nonsense_makes_no_claim() {
    assert_eq!(MIN_TRIALS, 1000);
    assert_eq!(bti_probe_verdict(arm(999, 999), arm(999, 0)), BtiVerdict::NoClaim(NoClaimReason::TooFewTrials));
    assert_eq!(bti_probe_verdict(arm(1000, 1000), arm(2000, 0)), BtiVerdict::NoClaim(NoClaimReason::Nonsense));
    assert_eq!(bti_probe_verdict(arm(1000, 1001), arm(1000, 0)), BtiVerdict::NoClaim(NoClaimReason::Nonsense));
    assert_eq!(bti_probe_verdict(arm(1000, 1000), arm(1000, 1001)), BtiVerdict::NoClaim(NoClaimReason::Nonsense));
}

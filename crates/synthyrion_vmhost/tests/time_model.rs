// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a two-CPU time model (HOST): the exit budget and the wall limit are DERIVED from the measured per-boot counts, and the trapped-TSC budget is never below what a boot was measured to need.
//! RED before the derivation (the budget was the untrapped 1.6 M for every build, which run 45 ran out of at 1.51 M reads with the boot unfinished).

use synthyrion_vmhost::timemodel::*;

#[test]
fn the_trapped_budget_covers_every_measured_exit_with_the_stated_margin() {
    let b = smp_exit_budget(true);
    let need = (OTHER_EXITS_MEASURED + RDTSC_READS_FLOOR) * (100 + MARGIN_PERCENT) / 100;
    assert!(b >= need, "budget {b} is below the measured need {need} (reads {RDTSC_READS_FLOOR} + other {OTHER_EXITS_MEASURED}, +{MARGIN_PERCENT}%)");
    assert!(b > UNTRAPPED_BUDGET, "run 45 ran out of {UNTRAPPED_BUDGET} exits at {RDTSC_READS_FLOOR} reads: the trapped budget must be larger");
}

#[test]
fn the_untrapped_budget_is_the_proven_one() {
    assert_eq!(smp_exit_budget(false), 1_600_000);
}

#[test]
fn the_wall_limit_outlasts_the_budget_at_the_measured_cost() {
    for v in [false, true] {
        let b = smp_exit_budget(v);
        let w = smp_wall_limit_secs(b);
        assert!(w * 1_000_000 >= b * WALL_US_PER_EXIT, "wall limit {w} s cannot run {b} exits at {WALL_US_PER_EXIT} us each");
        assert_eq!(w % 60, 0);
    }
    // the trapped run is the long one: over half an hour (the plan's 60 minute figure is this, rounded up)
    assert!(smp_wall_limit_secs(smp_exit_budget(true)) >= 30 * 60);
}

#[test]
fn a_budget_that_does_not_fit_u32_is_refused_never_truncated_or_saturated() {
    assert_eq!(budget_u32(u64::from(u32::MAX)), Some(u32::MAX));
    assert_eq!(budget_u32(smp_exit_budget(true)), Some(3_500_000));
    // 2^32 truncates to 0 (a boot that stops at once) and saturates to u32::MAX (a budget nobody derived): both are wrong, the answer is None
    assert_eq!(budget_u32(u64::from(u32::MAX) + 1), None);
    assert_eq!(budget_u32(u64::MAX), None);
}

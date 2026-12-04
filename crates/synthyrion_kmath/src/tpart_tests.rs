// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
use super::*;

#[test]
fn the_domain_is_the_one_stated() {
    assert_eq!(schedules().len(), 6 + 36 + 216);
    assert_eq!(task_sets().len(), 18 + 18 * 18 + 18 * 18 * 18);
}

/// The sweep over the real `partition_next` holds.
#[test]
fn only_the_window_partition_runs_and_its_window_is_never_lent() {
    match prove_time_partitioning() {
        TpartProof::Proven { schedules, task_sets, ticks } => {
            assert_eq!((schedules, task_sets), (258, 6174));
            assert!(ticks > 1_000_000, "only {ticks} ticks simulated");
        }
        other => panic!("{other:?}"),
    }
}

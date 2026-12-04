// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `DOM-VTD-FAULTS recorded=N` (drvlocal_wording, item 2): the run's printed total is the sum of EVERY phase that drained the unit's fault records. Run with
//! `--features plant_fault_total_drops_unmap` and these go RED (the unmap phase drained and printed its faults but never added them to the total, as on the test server W5 run).
#![forbid(unsafe_code)]
use synthyrion_driver::devdma::{fault_total, fault_total_line};

#[test]
fn the_total_is_the_sum_of_every_phase() {
    for live in [0u64, 1, 7] {
        for ub in [0u64, 2] {
            for ua in [0u64, 1, 5] {
                for end in [0u64, 3] {
                    assert_eq!(fault_total(live, ub, ua, end), live + ub + ua + end, "live={live} unmap-before={ub} unmap-after={ua} at-end={end}");
                }
            }
        }
    }
}

#[test]
fn the_testsrv_w5_run_is_not_zero() {
    // W5 on the test server: nothing live, nothing before, ONE fault after the revoke, nothing left at the end. The old line printed recorded=0 here.
    assert_eq!(fault_total(0, 0, 1, 0), 1);
    assert!(fault_total_line(0, 0, 1, 0).starts_with("DOM-VTD-FAULTS recorded=1 "), "{}", fault_total_line(0, 0, 1, 0));
}

#[test]
fn a_run_without_any_fault_still_says_zero() {
    // W1 normal: the proofs match `DOM-VTD-FAULTS recorded=0` and must keep matching.
    assert!(fault_total_line(0, 0, 0, 0).starts_with("DOM-VTD-FAULTS recorded=0 "));
}

#[test]
fn the_line_shows_its_own_arithmetic_and_ends_the_line() {
    let l = fault_total_line(2, 1, 4, 3);
    assert_eq!(l, "DOM-VTD-FAULTS recorded=10 (live 2 + unmap-before 1 + unmap-after 4 + at-end 3)\r\n");
}

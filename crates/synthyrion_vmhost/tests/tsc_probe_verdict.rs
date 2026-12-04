// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! G-TSC step 2c HOST tests: the verdict on a guest's RDTSC probe (least nonzero difference between consecutive reads, count of nonzero differences). The NATIVE CONTROL must show a fine clock (least difference
//! under the pre-stated 500-cycle ceiling) or no claim is made; the TRAPPED run must show every pair different and a least difference of at least the granule G = 2,000 cycles. Plant (cargo feature, never shipped):
//! `plant_tsc_verdict_lenient` (a trapped run passes with any nonzero least difference). Run: `cargo test -p synthyrion_vmhost --test tsc_probe_verdict` and with the plant.
use synthyrion_vmhost::timemodel::*;

const READS: u64 = 100_000;

#[test]
fn a_native_control_with_a_fine_clock_is_a_valid_control() {
    assert_eq!(tsc_probe_verdict(false, READS, 28, READS - 1), TscProbeVerdict::NativeControlOk);
    assert_eq!(tsc_probe_verdict(false, READS, 499, 90_000), TscProbeVerdict::NativeControlOk);
}

#[test]
fn a_control_at_or_above_the_ceiling_makes_no_claim() {
    assert_eq!(NATIVE_CONTROL_CEILING_CYCLES, 500, "stated before any run");
    assert_eq!(tsc_probe_verdict(false, READS, 500, READS - 1), TscProbeVerdict::ControlNotNative);
    assert_eq!(tsc_probe_verdict(false, READS, 2_000, READS - 1), TscProbeVerdict::ControlNotNative);
}

#[test]
fn a_trapped_run_needs_every_pair_different_and_the_granule() {
    assert_eq!(tsc_probe_verdict(true, READS, 2_000, READS - 1), TscProbeVerdict::TrappedOk);
    assert_eq!(tsc_probe_verdict(true, READS, 2_001, READS - 1), TscProbeVerdict::TrappedOk);
    assert_eq!(tsc_probe_verdict(true, READS, 1_999, READS - 1), TscProbeVerdict::NotTrapped, "one cycle under the granule is a trap that is not coarse enough");
    assert_eq!(tsc_probe_verdict(true, READS, 28, READS - 1), TscProbeVerdict::NotTrapped, "a native-resolution clock where a trap was claimed");
}

#[test]
fn a_trapped_run_whose_time_stood_still_is_stalled() {
    assert_eq!(tsc_probe_verdict(true, READS, 2_000, READS - 2), TscProbeVerdict::Stalled);
    assert_eq!(tsc_probe_verdict(true, READS, 2_000, 0), TscProbeVerdict::Stalled);
}

#[test]
fn no_reads_or_nonsense_is_no_reads() {
    assert_eq!(tsc_probe_verdict(true, 0, 2_000, 0), TscProbeVerdict::NoReads);
    assert_eq!(tsc_probe_verdict(false, 0, 28, 0), TscProbeVerdict::NoReads);
    assert_eq!(tsc_probe_verdict(true, 1, 2_000, 0), TscProbeVerdict::NoReads, "one read has no pair to difference");
    assert_eq!(tsc_probe_verdict(true, READS, 0, READS - 1), TscProbeVerdict::NoReads, "a least NONZERO difference of 0 is nonsense");
}

#[test]
fn every_verdict_is_reachable_so_a_constant_answer_cannot_pass() {
    let all = [
        tsc_probe_verdict(true, READS, 2_000, READS - 1),
        tsc_probe_verdict(false, READS, 28, READS - 1),
        tsc_probe_verdict(false, READS, 2_000, READS - 1),
        tsc_probe_verdict(true, READS, 28, READS - 1),
        tsc_probe_verdict(true, READS, 2_000, 1),
        tsc_probe_verdict(true, 0, 0, 0),
    ];
    for i in 0..all.len() {
        for j in 0..i {
            assert_ne!(all[i], all[j], "verdicts {i} and {j} are the same: {:?}", all[i]);
        }
    }
}

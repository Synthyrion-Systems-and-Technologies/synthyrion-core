// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests of the liveness targets. The row tests (driving these over the real pure functions) live beside the
//! kernel in `microkernel/tests/kernel_math.rs`; these print the measured outcome for the record.
use super::*;

#[test]
fn stride_progress_measured() {
    let r = prove_stride_progress();
    eprintln!("STRIDE PROGRESS: {r:#?}");
}

#[test]
fn partition_progress_measured() {
    let r = prove_partition_progress();
    eprintln!("PARTITION PROGRESS: {r:#?}");
}

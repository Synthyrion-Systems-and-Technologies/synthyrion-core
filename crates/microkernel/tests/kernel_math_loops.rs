// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-2 (C10 / K21): the four loops the first-party model checker refused in row V-548
//! (`stride_next`, `major_frame`, `window_at`, `partition_next`) proven panic-free by INDUCTION -- every back
//! edge cut, every loop-carried local left unconstrained, so one iteration from ANY state covers them all.
//! Run from this crate so an edit to `src/pure.rs` stales the row. The harness is `synthyrion_kmath::loops`; its
//! header states the method, the one premise (Rust's enum-validity invariant, applied only to a file that
//! forbids unsafe code, and counted) and the limits.
#![forbid(unsafe_code)]

use synthyrion_kmath::loops::{classify_file, kernel_pure_file, FnResult};

/// **Row (C10 loops)** -- every function of `src/pure.rs` is proven panic-free, the four loop-carrying ones by
/// induction, and nothing is a candidate panic or unknown.
#[test]
fn the_refused_kernel_loops_are_proven_panic_free_by_induction() {
    let r = classify_file(&kernel_pure_file()).expect("pure.rs compiles standalone");
    let by_induction = r.functions_in(|v| matches!(v, FnResult::ProvenByInduction { .. }));
    assert_eq!(by_induction, ["stride_next", "major_frame", "window_at", "partition_next"], "{r:?}");
    let open: Vec<_> = r
        .functions
        .iter()
        .filter(|(_, v)| !matches!(v, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. }))
        .collect();
    assert!(open.is_empty(), "not proven: {open:?}");
}

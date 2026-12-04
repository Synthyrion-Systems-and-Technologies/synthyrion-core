// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
use super::*;

/// The harness over the REAL kernel file: no candidate panic, at least the loop-free functions proven,
/// and the one loop (`stride_next`) disclosed as a refusal rather than counted.
#[test]
fn the_kernel_pure_file_has_no_candidate_panic() {
    match prove_kernel_pure(&kernel_pure_file()) {
        McProof::Clean { proven, refused } => {
            assert!(proven >= 9, "only {proven} checks proven over pure.rs");
            // Every refusal must be the checker's LOOP limit (a function iterating over a slice), never any other
            // reason; and the loop-carrying functions are named here so a new one is a visible change.
            assert!(refused.iter().all(|r| r.contains("CFG has") && r.contains("loop")), "a non-loop refusal: {refused:?}");
            let names: Vec<&str> = refused.iter().map(|r| r.split(' ').next().unwrap_or("")).collect();
            assert_eq!(names, ["stride_next", "major_frame", "window_at", "partition_next"], "refusals: {refused:?}");
        }
        other => panic!("{other:?}"),
    }
}

/// The harness CONVICTS a real divide-by-zero candidate: a scratch file with an unguarded divisor.
#[test]
fn an_unguarded_division_is_a_candidate_panic() {
    let dir = std::env::temp_dir().join(format!("synthyrion_kmath_mc_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join("hostile.rs");
    std::fs::write(&f, "pub fn advance(pass: u64, weight: u64) -> u64 { pass.saturating_add((1u64 << 20) / weight) }\n").unwrap();
    let r = prove_kernel_pure(&f);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(matches!(r, McProof::CandidatePanic { .. }), "{r:?}");
}

/// A file that does not compile standalone is Incomplete, never Clean.
#[test]
fn a_file_that_does_not_compile_alone_is_incomplete() {
    let dir = std::env::temp_dir().join(format!("synthyrion_kmath_mc_nc_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join("needs_crate.rs");
    std::fs::write(&f, "pub fn f() -> u64 { crate::nothing_here::X }\n").unwrap();
    let r = prove_kernel_pure(&f);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(matches!(r, McProof::Incomplete { .. }), "{r:?}");
}

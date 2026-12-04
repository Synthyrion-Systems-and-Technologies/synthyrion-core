// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use synthyrion_hal_arch::{NULL_DESC, TSS_AVAILABLE, pushes_error_code};

#[test]
fn null_desc_is_zero() {
    assert_eq!(NULL_DESC, 0u64, "NULL_DESC must be exactly 0");
}

#[test]
fn tss_available_is_0x89() {
    assert_eq!(TSS_AVAILABLE, 0x89u8, "TSS_AVAILABLE must be 0x89");
}

#[test]
fn pushes_error_code_behaviour() {
    // Vectors that must return true
    for &v in &[8u8, 10, 11, 12, 13, 14] {
        assert!(pushes_error_code(v), "vector {} should push an error code", v);
    }
    // A vector that must return false
    assert!(!pushes_error_code(0), "vector 0 must not push an error code");
    assert!(!pushes_error_code(32), "vector 32 must not push an error code");
}

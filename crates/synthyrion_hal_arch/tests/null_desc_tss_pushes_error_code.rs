// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use synthyrion_hal_arch::{NULL_DESC, TSS_AVAILABLE, pushes_error_code};

#[test]
fn null_desc_is_zero() {
    assert_eq!(NULL_DESC, 0u64, "NULL_DESC must be exactly 0");
}

#[test]
fn tss_available_has_correct_value() {
    assert_eq!(TSS_AVAILABLE, 0x89u8, "TSS_AVAILABLE must be 0x89");
}

#[test]
fn pushes_error_code_behaviour() {
    // Vectors that push an error code according to the spec: 8,10,11,12,13,14
    let with_error = [8u8, 10, 11, 12, 13, 14];
    for &v in &with_error {
        assert!(pushes_error_code(v), "vector {} should push an error code", v);
    }
    // A selection of vectors that do NOT push an error code
    let without_error = [0u8, 1, 2, 3, 4, 5, 6, 7, 9, 15, 31];
    for &v in &without_error {
        assert!(!pushes_error_code(v), "vector {} should NOT push an error code", v);
    }
}

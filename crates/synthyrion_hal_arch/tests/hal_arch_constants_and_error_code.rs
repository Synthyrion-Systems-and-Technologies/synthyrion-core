// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// Fault injection note: These tests verify fixed x86-64 constants and exception error-code behavior.
// A planted fault in synthyrion_hal_arch changing NULL_DESC, TSS_AVAILABLE, or pushes_error_code logic
// will cause these assertions to fail.

#![forbid(unsafe_code)]

#[test]
fn test_null_desc() {
    assert_eq!(synthyrion_hal_arch::NULL_DESC, 0u64);
}

#[test]
fn test_tss_available() {
    assert_eq!(synthyrion_hal_arch::TSS_AVAILABLE, 0x89u8);
}

#[test]
fn test_pushes_error_code() {
    let with_error = [8u8, 10, 11, 12, 13, 14];
    for &v in &with_error {
        assert!(
            synthyrion_hal_arch::pushes_error_code(v),
            "vector {} should push error code",
            v
        );
    }
    let without_error = [0u8, 1, 2, 3, 4, 5, 6, 7, 9, 15, 31];
    for &v in &without_error {
        assert!(
            !synthyrion_hal_arch::pushes_error_code(v),
            "vector {} should NOT push error code",
            v
        );
    }
}

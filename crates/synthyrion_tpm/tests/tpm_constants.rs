// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// tests/tpm_constants.rs
// This file contains tests for the constants TIS_BASE, LOCALITY_STRIDE, and MAX_COMMAND in the synthyrion_tpm crate.
// Each test verifies the exact values specified in the crate's documentation.

#![forbid(unsafe_code)]
use synthyrion_tpm::{TIS_BASE, LOCALITY_STRIDE, MAX_COMMAND};

#[test]
fn test_tis_base() {
    // Test that TIS_BASE matches the expected value from the specification
    assert_eq!(TIS_BASE, 0xFED4_0000);
}

#[test]
fn test_locality_stride() {
    // Test that LOCALITY_STRIDE matches the expected value from the specification
    assert_eq!(LOCALITY_STRIDE, 0x1000);
}

#[test]
fn test_max_command() {
    // Test that MAX_COMMAND matches the expected value from the specification
    assert_eq!(MAX_COMMAND, 128);
}

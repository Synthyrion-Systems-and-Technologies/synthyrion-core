// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// FAULT INJECTION: This test file requires the worker to plant a fault in the crate's source code.
// The test expects the SIG_LEN constant to be incorrect, causing the test to fail.
// The test verifies that the SIG_LEN constant matches the expected value from synthyrion_mldsa::SIG_LEN.

#![forbid(unsafe_code)]

use synthyrion_remotecmd::{SIG_LEN, CHALLENGE_LEN, CTX};

#[test]
fn test_sig_len() {
    // Expected value from synthyrion_mldsa::SIG_LEN
    let expected_sig_len = synthyrion_mldsa::SIG_LEN;
    assert_eq!(SIG_LEN, expected_sig_len, "SIG_LEN does not match synthyrion_mldsa::SIG_LEN");
}

#[test]
fn test_challenge_len() {
    // Expected value from the Specification
    let expected_challenge_len = 32;
    assert_eq!(CHALLENGE_LEN, expected_challenge_len, "CHALLENGE_LEN does not match the expected value");
}

#[test]
fn test_ctx() {
    // Expected value from the Specification
    let expected_ctx = b"SYNT-REMOTE-COMMAND-v1";
    assert_eq!(CTX, expected_ctx, "CTX does not match the expected byte string");
}

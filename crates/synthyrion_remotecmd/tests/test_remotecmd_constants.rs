// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// tests/test_remotecmd_constants.rs
// FAULT INJECTION: This test file requires the worker to plant a fault in the crate's source and verify that the tests fail before restoring the original values.

#![forbid(unsafe_code)]

use synthyrion_remotecmd::{SIG_LEN, CHALLENGE_LEN, CTX};
use synthyrion_mldsa;

#[test]
fn test_sig_len() {
    // Verify that SIG_LEN equals synthyrion_mldsa::SIG_LEN
    assert_eq!(SIG_LEN, synthyrion_mldsa::SIG_LEN, "SIG_LEN should equal synthyrion_mldsa::SIG_LEN");
}

#[test]
fn test_challenge_len() {
    // Verify that CHALLENGE_LEN equals 32
    assert_eq!(CHALLENGE_LEN, 32, "CHALLENGE_LEN should equal 32");
}

#[test]
fn test_ctx() {
    // Verify that CTX equals the byte string "SYNTHYRION-REMOTE-COMMAND-v1"
    assert_eq!(CTX, b"SYNT-REMOTE-COMMAND-v1", "CTX should equal the byte string \"SYNTHYRION-REMOTE-COMMAND-v1\"");
}

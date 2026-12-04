// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// Fault injection: If SIG_LEN, CHALLENGE_LEN, or CTX in synthyrion_remotecmd are mutated,
// these tests will fail because the exact specifications and cross-crate invariant assertions will break.

#![forbid(unsafe_code)]

use synthyrion_mldsa::SIG_LEN as MLD_SIG_LEN;
use synthyrion_remotecmd::{CHALLENGE_LEN, CTX, SIG_LEN};

#[test]
fn sig_len_matches_mldsa() {
    assert_eq!(
        SIG_LEN, MLD_SIG_LEN,
        "SIG_LEN should equal synthyrion_mldsa::SIG_LEN"
    );
}

#[test]
fn challenge_len_is_32() {
    assert_eq!(CHALLENGE_LEN, 32, "CHALLENGE_LEN must be exactly 32 bytes");
}

#[test]
fn ctx_is_correct_literal() {
    const EXPECTED: &[u8] = b"SYNT-REMOTE-COMMAND-v1";
    assert_eq!(CTX, EXPECTED, "CTX must match the exact protocol identifier");
    assert_eq!(
        CTX.len(),
        EXPECTED.len(),
        "CTX length must be {}",
        EXPECTED.len()
    );
}

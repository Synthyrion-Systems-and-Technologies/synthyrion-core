// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use synthyrion_observe::spine::{LOG, CTX, digest};
use synthyrion_observe::ProbeId;
use synthyrion_seqspine::LogId;

#[test]
fn test_log_is_kernel() {
    assert_eq!(LOG, LogId::KERNEL);
}

#[test]
fn test_ctx_exact_bytes() {
    assert_eq!(CTX, b"synt-observe/spine/v1");
}

#[test]
fn test_digest_deterministic_and_domain_separated() {
    let h1 = digest(1u32, 100u64, true);
    let h2 = digest(1u32, 100u64, true);
    assert_eq!(h1, h2);
    let h3 = digest(1u32, 101u64, true);
    assert_ne!(h1, h3);
    let h4 = digest(2u32, 100u64, true);
    assert_ne!(h1, h4);
    let h5 = digest(1u32, 100u64, false);
    assert_ne!(h1, h5);
    assert_eq!(h1.len(), 64);
}

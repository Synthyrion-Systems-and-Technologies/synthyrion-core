// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// Negative control:
// The worker plants a fault in Session or Verdict (e.g. mutating return values of challenge,
// spent, sig_coverage, attempts, rechallenge, or reason) and requires these tests to fail.
// Expectations use exact specification values to ensure any planted fault triggers a failure.

#![forbid(unsafe_code)]

use synthyrion_remotecmd::{Session, Verdict};

#[test]
fn test_session_state_and_rechallenge() {
    let initial_challenge = [0x01u8; 32];
    let mut session = Session::new(initial_challenge);

    assert_eq!(session.challenge(), &[0x01u8; 32]);
    assert_eq!(session.spent(), false);
    assert_eq!(session.sig_coverage(), 0);
    assert_eq!(session.attempts(), 0);

    let next_challenge = [0x02u8; 32];
    session.rechallenge(next_challenge);

    assert_eq!(session.challenge(), &[0x02u8; 32]);
    assert_eq!(session.spent(), false);
    assert_eq!(session.sig_coverage(), 0);
    assert_eq!(session.attempts(), 0);
}

#[test]
fn test_verdict_reason_all_variants() {
    let variants = [
        (
            Verdict::NoAnchor,
            "NO TRUST ANCHOR in this image -- REFUSED (cannot authenticate anything)",
        ),
        (
            Verdict::NoCommand,
            "no command staged -- REFUSED",
        ),
        (
            Verdict::NotUtf8,
            "command is not UTF-8 -- REFUSED",
        ),
        (
            Verdict::NoSignature,
            "NO/INCOMPLETE ML-DSA-87 SIGNATURE -- REFUSED (never a downgrade)",
        ),
        (
            Verdict::BadSignature,
            "ML-DSA-87 SIGNATURE DID NOT VERIFY -- REFUSED (wrong key, tampered, or stale challenge)",
        ),
        (
            Verdict::ChallengeSpent,
            "CHALLENGE ALREADY SPENT -- REFUSED (replay)",
        ),
        (
            Verdict::AttemptsExhausted,
            "verification budget spent -- REFUSED (re-serve to reset)",
        ),
    ];

    for (verdict, expected_reason) in variants {
        let reason_str = verdict.reason();
        assert!(!reason_str.is_empty());
        assert_eq!(reason_str, expected_reason);
    }
}

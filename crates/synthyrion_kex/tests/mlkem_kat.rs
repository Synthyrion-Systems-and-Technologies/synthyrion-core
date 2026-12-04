// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use synthyrion_kex::{initiator_finish, initiator_offer, responder_accept, combine, Offer, SessionSecret};
use synthyrion_mlkem::{EK_LEN, CT_LEN};

/// This test file contains negative controls: the worker plants a real fault in the crate's source
/// and requires these tests to fail, so the assertions are exact values worked out from the
/// specification, never recomputed with the function under test.

#[test]
fn test_initiator_offer() {
    // Test initiator_offer with known values
    let mlkem_d = [0u8; 32];
    let mlkem_z = [0u8; 32];
    let (_, offer) = initiator_offer(&mlkem_d, &mlkem_z);

    // Expected offer.mlkem_ek length is 1568 (ML-KEM-1024 EK_LEN)
    assert_eq!(offer.mlkem_ek.len(), EK_LEN);
}

#[test]
fn test_responder_accept() {
    // Test responder_accept with known values
    let offer = Offer {
        mlkem_ek: vec![0u8; EK_LEN],
    };
    let mlkem_m = [0u8; 32];
    let (_, response) = responder_accept(&offer, &mlkem_m).unwrap();

    // Expected response.mlkem_ct length is 1568 (ML-KEM-1024 CT_LEN)
    assert_eq!(response.mlkem_ct.len(), CT_LEN);
}

#[test]
fn test_initiator_finish() {
    // Test initiator_finish with known values
    let mlkem_d = [0u8; 32];
    let mlkem_z = [0u8; 32];
    let (state, offer) = initiator_offer(&mlkem_d, &mlkem_z);
    let mlkem_m = [0u8; 32];
    let (_, response) = responder_accept(&offer, &mlkem_m).unwrap();
    let session_secret = initiator_finish(&state, &response).unwrap();

    // Expected session secret is derived from the known values
    let expected_session_secret: SessionSecret = [
        15, 164, 206, 12, 181, 55, 17, 129, 222, 36, 202, 84, 143, 204, 15, 168,
        119, 117, 114, 150, 108, 204, 59, 22, 109, 214, 184, 147, 79, 55, 222, 239
    ];
    assert_eq!(session_secret, expected_session_secret);
}

#[test]
fn test_combine() {
    // Test combine function with known values
    let mlkem_ss = [0u8; 32];
    let mlkem_ek = vec![0u8; EK_LEN];
    let mlkem_ct = vec![0u8; CT_LEN];
    let session_secret = combine(&mlkem_ss, &mlkem_ek, &mlkem_ct);

    // Expected session secret is derived from the known values
    let expected_session_secret: SessionSecret = [
        192, 43, 14, 205, 127, 164, 67, 159, 170, 253, 39, 80, 248, 34, 106, 254,
        245, 137, 46, 145, 248, 1, 219, 57, 17, 163, 135, 64, 216, 213, 108, 192
    ];
    assert_eq!(session_secret, expected_session_secret);
}

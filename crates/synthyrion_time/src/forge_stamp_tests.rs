// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Proofs for [`super`] — a genuine stamp verifies and becomes a bounded reading; every alteration an
//! attacker can make (the time, the nonce, the signature, the key, the context) is refused by name.

use super::*;

const T: u64 = 1_789_516_800_000;

fn forge_key() -> (Vec<u8>, Vec<u8>) {
    synthyrion_mldsa::keygen_internal(&[0x46; 32])
}

fn stamp(sk: &[u8], nonce: &[u8; NONCE_LEN]) -> Vec<u8> {
    sign_response(sk, nonce, T, 3, &[0u8; 32]).expect("sign")
}

#[test]
fn a_genuine_stamp_verifies_and_is_bounded_by_the_round_trip() {
    let (pk, sk) = forge_key();
    let nonce = [7u8; NONCE_LEN];
    let q = request(nonce);
    assert_eq!(parse_request(&q), Ok(nonce), "the server reads back the nonce it was sent");
    let resp = stamp(&sk, &nonce);
    assert_eq!(resp.len(), RESPONSE_LEN);
    let r = verify_response(&resp, &pk, &nonce, 100, 160, 1).expect("CONTROL: genuine");
    assert_eq!(r.source, Source::ForgeSigned);
    assert_eq!(r.unix_ms, T + 30);
    assert_eq!(r.uncertainty_ms, 30 + 3 + 1 + 1);
    assert_eq!(r.mono_ms, 160);
}

/// THE REPLAY. A captured response, presented to a station that sent a different nonce.
#[test]
fn a_replayed_response_answers_a_different_nonce_and_is_refused() {
    let (pk, sk) = forge_key();
    let resp = stamp(&sk, &[1u8; NONCE_LEN]);
    assert_eq!(verify_response(&resp, &pk, &[2u8; NONCE_LEN], 0, 1, 1), Err(StampError::NonceMismatch));
}

/// The attacker rewrites the time (every byte of it, one at a time), the uncertainty, and the signature.
#[test]
fn every_altered_byte_of_the_time_or_the_signature_is_refused() {
    let (pk, sk) = forge_key();
    let nonce = [9u8; NONCE_LEN];
    let resp = stamp(&sk, &nonce);
    for i in (40..BODY_LEN).chain([BODY_LEN, BODY_LEN + 1000, RESPONSE_LEN - 1]) {
        let mut bad = resp.clone();
        bad[i] ^= 0x01;
        assert_eq!(verify_response(&bad, &pk, &nonce, 0, 1, 1), Err(StampError::BadSignature), "byte {i}");
    }
}

#[test]
fn another_key_and_another_context_do_not_verify() {
    let (_, sk) = forge_key();
    let (other_pk, _) = synthyrion_mldsa::keygen_internal(&[0x47; 32]);
    let nonce = [3u8; NONCE_LEN];
    let resp = stamp(&sk, &nonce);
    assert_eq!(verify_response(&resp, &other_pk, &nonce, 0, 1, 1), Err(StampError::BadSignature));

    // The same key signing the same body under ANOTHER context is not a time stamp.
    let (pk, sk) = forge_key();
    let mut wrong_ctx = resp[..BODY_LEN].to_vec();
    wrong_ctx.extend_from_slice(&synthyrion_mldsa::sign(&sk, &resp[..BODY_LEN], b"synt-release-v1", &[0u8; 32]).unwrap());
    assert_eq!(verify_response(&wrong_ctx, &pk, &nonce, 0, 1, 1), Err(StampError::BadSignature));
}

#[test]
fn malformed_frames_and_keys_are_refused_before_any_verification() {
    let (pk, sk) = forge_key();
    let nonce = [5u8; NONCE_LEN];
    let resp = stamp(&sk, &nonce);
    assert_eq!(
        verify_response(&resp[..RESPONSE_LEN - 1], &pk, &nonce, 0, 1, 1),
        Err(StampError::Length { got: RESPONSE_LEN - 1, want: RESPONSE_LEN })
    );
    let mut magic = resp.clone();
    magic[0] = b'X';
    assert_eq!(verify_response(&magic, &pk, &nonce, 0, 1, 1), Err(StampError::BadMagic));
    assert_eq!(verify_response(&resp, &pk[1..], &nonce, 0, 1, 1), Err(StampError::BadPublicKey(pk.len() - 1)));
    assert_eq!(verify_response(&resp, &pk, &nonce, 5, 4, 1), Err(StampError::MonotonicWentBackwards));
    assert_eq!(sign_response(&sk[1..], &nonce, T, 0, &[0; 32]), Err(StampError::BadSecretKey(sk.len() - 1)));
    assert_eq!(parse_request(&[0u8; 39]), Err(StampError::Length { got: 39, want: REQUEST_LEN }));
    let mut q = request(nonce);
    q[7] = 0;
    assert_eq!(parse_request(&q), Err(StampError::BadMagic));
}

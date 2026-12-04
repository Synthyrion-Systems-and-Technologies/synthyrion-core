// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! CRYPTO-ROOT-CAP-512-1: a format-1 sealed record (ChaCha20, 256-bit key, 32-byte device root) is READ-ONLY. The legacy record is built here from the primitives, exactly as the old
//! sealer did (HMAC-SHA-512 narrowed to 32 bytes for the key, a 32-byte SIV), so the legacy reader is proven against bytes the new code could never have produced.
use synthyrion_crypto::{aead_seal, hmac_sha512};
use measured_boot::*;

const SECRET: &[u8] = b"a persisted credential sealed before the widening";

fn pcr() -> Pcr {
    measure_chain(&[Stage { name: "bl", image: b"bl-v1".to_vec() }, Stage { name: "k", image: b"k-v1".to_vec() }])
}

/// The OLD sealer, byte for byte.
fn legacy_frame(root: &[u8; 32], pcr: &Pcr, nonce: [u8; 12], secret: &[u8]) -> Vec<u8> {
    let mut m = b"synt-measured-boot/seal-aead-v1".to_vec();
    m.extend_from_slice(&pcr.0);
    m.extend_from_slice(&nonce);
    m.extend_from_slice(&(secret.len() as u64).to_le_bytes());
    m.extend_from_slice(secret);
    let siv_full = hmac_sha512(root, &m);
    let siv: [u8; 32] = siv_full[..32].try_into().unwrap();
    let mut k = pcr.0.to_vec();
    k.extend_from_slice(b"synt-measured-boot/seal-aead-v1");
    k.extend_from_slice(&siv);
    let kfull = hmac_sha512(root, &k);
    let key: [u8; 32] = kfull[..32].try_into().unwrap();
    let blob = aead_seal(&key, &nonce, secret);
    let mut out = Vec::new();
    out.extend_from_slice(&nonce);
    out.extend_from_slice(&siv);
    out.extend_from_slice(&(blob.len() as u32).to_le_bytes());
    out.extend_from_slice(&blob);
    out
}

#[test]
fn a_format_1_record_opens_read_only_under_the_old_root_and_the_right_chain() {
    let root = [0x42u8; 32];
    let frame = legacy_frame(&root, &pcr(), [7u8; 12], SECRET);
    let rec = SealedAead::from_bytes_legacy_v1(&frame).expect("a v1 frame parses");
    assert_eq!(unseal_aead_legacy(&LegacySealRoot32(root), &rec, &pcr()).as_deref(), Some(SECRET));
    assert!(unseal_aead_legacy(&LegacySealRoot32([0x43u8; 32]), &rec, &pcr()).is_none(), "wrong root");
    let other = measure_chain(&[Stage { name: "bl", image: b"EVIL".to_vec() }]);
    assert!(unseal_aead_legacy(&LegacySealRoot32(root), &rec, &other).is_none(), "wrong boot chain");
}

#[test]
fn every_single_byte_edit_of_a_format_1_record_is_refused() {
    let root = [0x42u8; 32];
    let frame = legacy_frame(&root, &pcr(), [7u8; 12], SECRET);
    for i in 0..frame.len() {
        let mut t = frame.clone();
        t[i] ^= 0x01;
        let opened = SealedAead::from_bytes_legacy_v1(&t).and_then(|r| unseal_aead_legacy(&LegacySealRoot32(root), &r, &pcr()));
        // bytes 12..16.. of the nonce / len field may make the frame unparsable or the blob unopenable; none may OPEN to the secret or to anything
        assert!(opened.is_none(), "byte {i} edited and the legacy record still opened");
    }
}

#[test]
fn the_two_framings_are_never_mistaken_for_each_other() {
    let legacy = legacy_frame(&[0x42u8; 32], &pcr(), [7u8; 12], SECRET);
    assert!(SealedAead::from_bytes(&legacy).is_none(), "the format-2 parser refuses a format-1 frame");
    let root = SealRoot([0x5A; 64]);
    let v2 = seal_aead(&root, SECRET, &pcr(), [7u8; 12]).to_bytes();
    assert_eq!(&v2[..8], &FRAME_MAGIC);
    assert!(SealedAead::from_bytes_legacy_v1(&v2).is_none(), "the legacy parser refuses a format-2 frame");
    assert_eq!(unseal_aead(&root, &SealedAead::from_bytes(&v2).unwrap(), &pcr()).as_deref(), Some(SECRET));
}

#[test]
fn a_512_bit_root_is_what_seals_now_and_a_legacy_root_cannot_seal() {
    // the keys are a function of all 64 root bytes: flipping ONE bit in each half changes the outcome
    let base = SealRoot([0x5A; 64]);
    let sealed = seal_aead(&base, SECRET, &pcr(), [1u8; 12]);
    for half in [0usize, 63] {
        let mut r = [0x5Au8; 64];
        r[half] ^= 1;
        assert!(unseal_aead(&SealRoot(r), &sealed, &pcr()).is_none(), "a root differing at byte {half} opened the record");
    }
    assert_eq!(unseal_aead(&base, &sealed, &pcr()).as_deref(), Some(SECRET));
}

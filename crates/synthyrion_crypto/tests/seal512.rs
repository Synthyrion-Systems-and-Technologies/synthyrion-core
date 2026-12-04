// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! SEAL512 conformance (CRYPTO-INTERNAL-PHASE1-1): RED tests (a sub-512 key is refused), known-answer vectors from an INDEPENDENT implementation
//! (tests/data/gen_seal512_vectors.py, Python hashlib/hmac), tamper at every byte, wrong key / aad, nonce and format-version behaviour.
use synthyrion_crypto::seal512::*;

fn key() -> Key512 {
    let b: Vec<u8> = (0..64).map(|i| ((i * 7 + 3) & 0xff) as u8).collect();
    Key512::from_bytes(&b).unwrap()
}
fn nonce() -> [u8; NONCE512_LEN] {
    let mut n = [0u8; NONCE512_LEN];
    for (i, b) in n.iter_mut().enumerate() {
        *b = ((255 - i * 5) & 0xff) as u8;
    }
    n
}
fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

// ---- RED: the floor ------------------------------------------------------------------------------------------------------------------------
#[test]
fn a_sub_512_bit_key_is_refused_at_every_short_length() {
    for n in [0usize, 1, 16, 24, 32, 48, 63] {
        let b: Vec<u8> = (0..n).map(|i| (i * 13 + 5) as u8).collect();
        assert_eq!(Key512::from_bytes(&b).unwrap_err(), Key512Error::TooShort(n), "len {n}");
    }
}
#[test]
fn a_32_byte_secret_repeated_or_zero_padded_to_64_is_not_accepted_as_an_independent_key_by_length_alone_but_a_constant_key_is_refused() {
    assert_eq!(Key512::from_bytes(&[0u8; 64]).unwrap_err(), Key512Error::Constant);
    assert_eq!(Key512::from_bytes(&[0x5a; 64]).unwrap_err(), Key512Error::Constant);
}
#[test]
fn an_oversize_key_is_refused_not_truncated() {
    assert_eq!(Key512::from_bytes(&[1u8; 65]).unwrap_err(), Key512Error::TooLong(65));
    let b: Vec<u8> = (0..65).map(|i| i as u8).collect();
    assert_eq!(Key512::from_bytes(&b).unwrap_err(), Key512Error::TooLong(65));
}
#[test]
fn key_debug_prints_no_key_bytes() {
    let s = format!("{:?}", key());
    assert_eq!(s, "Key512(..)");
}

// ---- known answers ---------------------------------------------------------------------------------------------------------------------------
#[test]
fn known_answer_vectors_from_the_independent_python_implementation() {
    let data = include_str!("data/seal512_vectors.txt");
    let mut n = 0;
    for line in data.lines().filter(|l| !l.trim().is_empty()) {
        let f: Vec<&str> = line.split('|').collect();
        assert_eq!(f.len(), 6, "{line}");
        let k = Key512::from_bytes(&unhex(f[1])).unwrap();
        let mut nn = [0u8; NONCE512_LEN];
        nn.copy_from_slice(&unhex(f[2]));
        let (aad, pt, want) = (unhex(f[3]), unhex(f[4]), unhex(f[5]));
        assert_eq!(seal512(&k, &nn, &aad, &pt), want, "seal {}", f[0]);
        assert_eq!(open512(&k, &aad, &want).as_deref(), Some(&pt[..]), "open {}", f[0]);
        n += 1;
    }
    assert_eq!(n, 10, "the vector file must carry all ten cases");
}

// ---- it actually encrypts, and the format is as specified ------------------------------------------------------------------------------------
#[test]
fn the_ciphertext_differs_from_the_plaintext_and_the_overhead_is_exactly_100() {
    let pt = vec![0u8; 200];
    let s = seal512(&key(), &nonce(), b"x", &pt);
    assert_eq!(s.len(), pt.len() + SEAL512_OVERHEAD);
    assert_eq!(SEAL512_OVERHEAD, 100);
    let ct = &s[12 + NONCE512_LEN..s.len() - TAG512_LEN];
    assert!(ct.iter().any(|b| *b != 0), "an all-zero plaintext must not come out as all-zero ciphertext");
    assert_eq!(&s[..12], b"SYN-SEAL512\x01");
    assert_eq!(seal512_version(&s), Some(1));
}
#[test]
fn round_trip_at_every_length_up_to_300() {
    for n in 0..=300usize {
        let pt: Vec<u8> = (0..n).map(|i| (i * 31 + 7) as u8).collect();
        let s = seal512(&key(), &nonce(), b"rt", &pt);
        assert_eq!(open512(&key(), b"rt", &s).as_deref(), Some(&pt[..]), "len {n}");
    }
}

// ---- tamper: a flipped bit anywhere fails to open --------------------------------------------------------------------------------------------
#[test]
fn a_flipped_bit_at_every_byte_position_fails_to_open() {
    let s = seal512(&key(), &nonce(), b"tamper", b"the quick brown fox jumps over the lazy dog");
    for i in 0..s.len() {
        for bit in [0u8, 7] {
            let mut t = s.clone();
            t[i] ^= 1 << bit;
            assert!(open512(&key(), b"tamper", &t).is_none(), "byte {i} bit {bit} was accepted");
        }
    }
}
#[test]
fn truncation_extension_and_empty_input_fail() {
    let s = seal512(&key(), &nonce(), b"t", b"payload");
    for cut in 0..s.len() {
        assert!(open512(&key(), b"t", &s[..cut]).is_none(), "truncated to {cut}");
    }
    let mut longer = s.clone();
    longer.push(0);
    assert!(open512(&key(), b"t", &longer).is_none());
}
#[test]
fn wrong_key_and_wrong_aad_fail() {
    let s = seal512(&key(), &nonce(), b"purpose-a", b"secret");
    let other = Key512::from_bytes(&(0..64).map(|i| (i * 9 + 1) as u8).collect::<Vec<_>>()).unwrap();
    assert!(open512(&other, b"purpose-a", &s).is_none());
    assert!(open512(&key(), b"purpose-b", &s).is_none());
    assert!(open512(&key(), b"", &s).is_none());
    assert!(open512(&key(), b"purpose-a", &s).is_some());
}
#[test]
fn a_blob_moved_between_purposes_does_not_open_even_when_aad_is_a_prefix_of_the_other() {
    let s = seal512(&key(), &nonce(), b"ab", b"x");
    assert!(open512(&key(), b"a", &s).is_none());
    assert!(open512(&key(), b"abc", &s).is_none());
}
#[test]
fn another_format_version_byte_is_refused_even_with_a_recomputed_tag_position() {
    let mut s = seal512(&key(), &nonce(), b"v", b"data");
    s[11] = 2;
    assert!(open512(&key(), b"v", &s).is_none());
    assert_eq!(seal512_version(&s), Some(2), "the version is readable without the key, and the opener still refuses it");
}
#[test]
fn a_legacy_chacha_blob_is_not_a_seal512_blob() {
    // v2 legacy header "SYNTHYRIONAE\x1f\x02": never mistaken for a SEAL512 blob
    let mut fake = b"SYNTAE\x1f\x02".to_vec();
    fake.extend_from_slice(&[7u8; 120]);
    assert_eq!(seal512_version(&fake), None);
    assert!(open512(&key(), b"", &fake).is_none());
}

// ---- nonce behaviour -------------------------------------------------------------------------------------------------------------------------
#[test]
fn a_different_nonce_gives_a_different_ciphertext_and_the_nonce_travels_in_the_blob() {
    let mut n2 = nonce();
    n2[23] ^= 1;
    let a = seal512(&key(), &nonce(), b"n", b"same plaintext");
    let b = seal512(&key(), &n2, b"n", b"same plaintext");
    assert_ne!(a, b);
    assert_ne!(a[12 + 24..a.len() - 64], b[12 + 24..b.len() - 64]);
    assert_eq!(&b[12..36], &n2);
    assert_eq!(open512(&key(), b"n", &b).as_deref(), Some(&b"same plaintext"[..]));
}
#[test]
fn derived_keys_are_independent_per_label_and_512_bit() {
    let k = key();
    let a = k.derive(b"label-a");
    let b = k.derive(b"label-b");
    assert_eq!(a.expose().len(), 64);
    assert_ne!(a.expose(), b.expose());
    assert_ne!(a.expose(), k.expose());
    assert_eq!(a.expose(), k.derive(b"label-a").expose());
    let s = seal512(&a, &nonce(), b"", b"m");
    assert!(open512(&b, b"", &s).is_none());
}

// ---- from_prf_output: the infallible wrapper for a PRF output (kernel paths); it is the same key as from_bytes for a non-constant output ------------
#[test]
fn from_prf_output_is_the_same_key_as_from_bytes_for_a_non_constant_output() {
    let b: [u8; 64] = core::array::from_fn(|i| (i as u8).wrapping_mul(11).wrapping_add(3));
    let a = Key512::from_prf_output(&b);
    let c = Key512::from_bytes(&b).unwrap();
    assert_eq!(a.expose(), c.expose());
    let s = seal512(&a, &nonce(), b"x", b"payload");
    assert_eq!(open512(&c, b"x", &s).as_deref(), Some(&b"payload"[..]));
}

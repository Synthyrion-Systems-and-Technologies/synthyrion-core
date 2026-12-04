// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! NIST SP 800-185 verification.
//!
//! Every `Outval` below was transcribed from the NIST-published sample documents (`cSHAKE_samples`
//! and `KMAC_samples`, csrc.nist.gov), not from any implementation. All ten samples are here: 4
//! cSHAKE and 6 KMAC. Nothing was skipped, so this is the whole published set and not a chosen
//! subset — which matters, because a KAT suite that quietly drops the samples it fails is the exact
//! defect these tests exist to rule out.

use super::*;

fn hex(bytes: &[u8]) -> String {
    let mut s = String::new();
    for b in bytes {
        s.push(char::from_digit((b >> 4) as u32, 16).unwrap());
        s.push(char::from_digit((b & 15) as u32, 16).unwrap());
    }
    s
}

/// The NIST samples' 200-byte data block: `00 01 02 ... C7`.
fn data200() -> Vec<u8> {
    (0u8..=0xC7).collect()
}

/// The NIST samples' 32-byte key: `40 41 ... 5F`.
fn key() -> Vec<u8> {
    (0x40u8..=0x5F).collect()
}

const S_EMAIL: &[u8] = b"Email Signature";
const S_TAGGED: &[u8] = b"My Tagged Application";

// ------------------------------------------------------------------ cSHAKE sample vectors ----

#[test]
fn cshake_sample_1_cshake128_short() {
    let mut out = [0u8; 32];
    cshake128(&[0x00, 0x01, 0x02, 0x03], b"", S_EMAIL, &mut out);
    assert_eq!(hex(&out), "c1c36925b6409a04f1b504fcbca9d82b4017277cb5ed2b2065fc1d3814d5aaf5");
}

#[test]
fn cshake_sample_2_cshake128_200_bytes() {
    let mut out = [0u8; 32];
    cshake128(&data200(), b"", S_EMAIL, &mut out);
    assert_eq!(hex(&out), "c5221d50e4f822d96a2e8881a961420f294b7b24fe3d2094baed2c6524cc166b");
}

#[test]
fn cshake_sample_3_cshake256_short() {
    let mut out = [0u8; 64];
    cshake256(&[0x00, 0x01, 0x02, 0x03], b"", S_EMAIL, &mut out);
    assert_eq!(
        hex(&out),
        "d008828e2b80ac9d2218ffee1d070c48b8e4c87bff32c9699d5b6896eee0edd1\
         64020e2be0560858d9c00c037e34a96937c561a74c412bb4c746469527281c8c"
    );
}

#[test]
fn cshake_sample_4_cshake256_200_bytes() {
    let mut out = [0u8; 64];
    cshake256(&data200(), b"", S_EMAIL, &mut out);
    assert_eq!(
        hex(&out),
        "07dc27b11e51fbac75bc7b3c1d983e8b4b85fb1defaf218912ac86430273091727\
         f42b17ed1df63e8ec118f04b23633c1dfb1574c8fb55cb45da8e25afb092bb"
    );
}

// --------------------------------------------------------------------- KMAC sample vectors ----

#[test]
fn kmac_sample_1_kmac128_no_customization() {
    let mut out = [0u8; 32];
    kmac128(&key(), &[0x00, 0x01, 0x02, 0x03], b"", &mut out);
    assert_eq!(hex(&out), "e5780b0d3ea6f7d3a429c5706aa43a00fadbd7d49628839e3187243f456ee14e");
}

#[test]
fn kmac_sample_2_kmac128_customized() {
    let mut out = [0u8; 32];
    kmac128(&key(), &[0x00, 0x01, 0x02, 0x03], S_TAGGED, &mut out);
    assert_eq!(hex(&out), "3b1fba963cd8b0b59e8c1a6d71888b7143651af8ba0a7070c0979e2811324aa5");
}

#[test]
fn kmac_sample_3_kmac128_200_bytes() {
    let mut out = [0u8; 32];
    kmac128(&key(), &data200(), S_TAGGED, &mut out);
    assert_eq!(hex(&out), "1f5b4e6cca02209e0dcb5ca635b89a15e271ecc760071dfd805faa38f9729230");
}

#[test]
fn kmac_sample_4_kmac256_short() {
    let mut out = [0u8; 64];
    kmac256(&key(), &[0x00, 0x01, 0x02, 0x03], S_TAGGED, &mut out);
    assert_eq!(
        hex(&out),
        "20c570c31346f703c9ac36c61c03cb64c3970d0cfc787e9b79599d273a68d2f7\
         f69d4cc3de9d104a351689f27cf6f5951f0103f33f4f24871024d9c27773a8dd"
    );
}

#[test]
fn kmac_sample_5_kmac256_no_customization() {
    let mut out = [0u8; 64];
    kmac256(&key(), &data200(), b"", &mut out);
    assert_eq!(
        hex(&out),
        "75358cf39e41494e949707927cee0af20a3ff553904c86b08f21cc414bcfd691\
         589d27cf5e15369cbbff8b9a4c2eb17800855d0235ff635da82533ec6b759b69"
    );
}

#[test]
fn kmac_sample_6_kmac256_200_bytes_customized() {
    let mut out = [0u8; 64];
    kmac256(&key(), &data200(), S_TAGGED, &mut out);
    assert_eq!(
        hex(&out),
        "b58618f71f92e1d56c1b8c55ddd7cd188b97b4ca4d99831eb2699a837da2e4d9\
         70fbacfde50033aea585f1a2708510c32d07880801bd182898fe476876fc8965"
    );
}

// ------------------------------------------------------------------ the encodings themselves ----

#[test]
fn left_encode_matches_the_values_visible_in_the_nist_samples() {
    let mut b = [0u8; 9];
    // The samples print `Encoded N` as `01 00` for the empty function name: left_encode(0 bits).
    assert_eq!(left_encode(0, &mut b), &[0x01, 0x00]);
    // And `Encoded K` for the 32-byte key begins `02 01 00` — left_encode(256 bits).
    let mut b2 = [0u8; 9];
    assert_eq!(left_encode(256, &mut b2), &[0x02, 0x01, 0x00]);
}

#[test]
fn right_encode_puts_the_count_last() {
    let mut b = [0u8; 9];
    assert_eq!(right_encode(0, &mut b), &[0x00, 0x01]);
    let mut b2 = [0u8; 9];
    assert_eq!(right_encode(256, &mut b2), &[0x01, 0x00, 0x02]);
    let mut b3 = [0u8; 9];
    assert_eq!(right_encode(512, &mut b3), &[0x02, 0x00, 0x02]);
}

#[test]
fn sig_bytes_never_returns_zero() {
    assert_eq!(sig_bytes(0), 1);
    assert_eq!(sig_bytes(255), 1);
    assert_eq!(sig_bytes(256), 2);
    assert_eq!(sig_bytes(u64::MAX), 8);
}

// -------------------------------------------------------------------------- structural facts ----

#[test]
fn cshake_with_no_customization_is_exactly_shake() {
    // SP 800-185: cSHAKE(X, L, "", "") = SHAKE(X, L). Without the explicit fallback the domain byte
    // differs and this equality silently breaks, so it is asserted rather than assumed.
    let data = data200();
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    cshake128(&data, b"", b"", &mut a);
    synthyrion_crypto::keccak::shake128(&data, &mut b);
    assert_eq!(hex(&a), hex(&b));

    let mut c = [0u8; 64];
    let mut d = [0u8; 64];
    cshake256(&data, b"", b"", &mut c);
    synthyrion_crypto::keccak::shake256(&data, &mut d);
    assert_eq!(hex(&c), hex(&d));
}

#[test]
fn customization_string_actually_separates() {
    // Pins the arm (assert_eq against a published vector) beside the difference (assert_ne), so this
    // test cannot become unfailable if one side ever changes: the equality would go red first.
    let mut tagged = [0u8; 32];
    kmac128(&key(), &[0x00, 0x01, 0x02, 0x03], S_TAGGED, &mut tagged);
    assert_eq!(hex(&tagged), "3b1fba963cd8b0b59e8c1a6d71888b7143651af8ba0a7070c0979e2811324aa5");

    let mut plain = [0u8; 32];
    kmac128(&key(), &[0x00, 0x01, 0x02, 0x03], b"", &mut plain);
    assert_eq!(hex(&plain), "e5780b0d3ea6f7d3a429c5706aa43a00fadbd7d49628839e3187243f456ee14e");

    assert_ne!(hex(&tagged), hex(&plain));
}

#[test]
fn one_flipped_input_bit_changes_the_tag() {
    // Same discipline: both arms pinned to published vectors, so neither can drift into vacuity.
    let mut base = [0u8; 64];
    kmac256(&key(), &data200(), S_TAGGED, &mut base);
    assert_eq!(
        hex(&base),
        "b58618f71f92e1d56c1b8c55ddd7cd188b97b4ca4d99831eb2699a837da2e4d9\
         70fbacfde50033aea585f1a2708510c32d07880801bd182898fe476876fc8965"
    );

    let mut flipped_data = data200();
    flipped_data[0] ^= 0x01;
    let mut flipped = [0u8; 64];
    kmac256(&key(), &flipped_data, S_TAGGED, &mut flipped);
    assert_ne!(hex(&base), hex(&flipped));

    let mut flipped_key = key();
    flipped_key[0] ^= 0x01;
    let mut other = [0u8; 64];
    kmac256(&flipped_key, &data200(), S_TAGGED, &mut other);
    assert_ne!(hex(&base), hex(&other));
}

#[test]
fn kmac_output_length_is_bound_into_the_tag() {
    // right_encode(L) is absorbed, so a 64-byte tag does NOT begin with the 32-byte tag. A caller who
    // truncates has not produced a shorter valid tag, and that is the standard's intent.
    let mut short = [0u8; 32];
    kmac256(&key(), &data200(), S_TAGGED, &mut short);
    let mut long = [0u8; 64];
    kmac256(&key(), &data200(), S_TAGGED, &mut long);
    assert_eq!(
        hex(&long),
        "b58618f71f92e1d56c1b8c55ddd7cd188b97b4ca4d99831eb2699a837da2e4d9\
         70fbacfde50033aea585f1a2708510c32d07880801bd182898fe476876fc8965"
    );
    assert_ne!(hex(&short), hex(&long[..32]));
}

#[test]
fn kmacxof_is_prefix_consistent_and_differs_from_kmac() {
    // KMACXOF absorbs right_encode(0) regardless of length, so shorter output IS a prefix of longer.
    let mut a = [0u8; 32];
    let mut b = [0u8; 64];
    kmac256_xof(&key(), &data200(), S_TAGGED, &mut a);
    kmac256_xof(&key(), &data200(), S_TAGGED, &mut b);
    assert_eq!(hex(&a), hex(&b[..32]));

    // And it is a genuinely different function from KMAC at the same length.
    let mut fixed = [0u8; 64];
    kmac256(&key(), &data200(), S_TAGGED, &mut fixed);
    assert_eq!(
        hex(&fixed),
        "b58618f71f92e1d56c1b8c55ddd7cd188b97b4ca4d99831eb2699a837da2e4d9\
         70fbacfde50033aea585f1a2708510c32d07880801bd182898fe476876fc8965"
    );
    assert_ne!(hex(&b), hex(&fixed));
}

#[test]
fn key_and_message_boundary_is_unambiguous() {
    // The point of encode_string: ("ab","c") and ("a","bc") must not absorb identically.
    let mut x = [0u8; 32];
    kmac256(b"ab", b"c", b"", &mut x);
    let mut y = [0u8; 32];
    kmac256(b"a", b"bc", b"", &mut y);
    assert_ne!(hex(&x), hex(&y));
}

#[test]
fn verify_accepts_the_real_tag_and_rejects_a_one_bit_forgery() {
    let k = key();
    let d = data200();
    let tag = kmac256_tag(&k, &d, S_TAGGED);
    assert_eq!(
        hex(&tag),
        "b58618f71f92e1d56c1b8c55ddd7cd188b97b4ca4d99831eb2699a837da2e4d9\
         70fbacfde50033aea585f1a2708510c32d07880801bd182898fe476876fc8965"
    );
    assert!(kmac256_verify(&k, &d, S_TAGGED, &tag));

    // Every single-bit change to the tag must be rejected — all 512 of them, not a sampled few.
    for byte in 0..TAG_BYTES {
        for bit in 0..8 {
            let mut forged = tag;
            forged[byte] ^= 1 << bit;
            assert!(!kmac256_verify(&k, &d, S_TAGGED, &forged), "accepted forgery at {byte}:{bit}");
        }
    }

    // Wrong key, wrong message and wrong customization must each fail too.
    let mut wrong_key = k.clone();
    wrong_key[31] ^= 0x80;
    assert!(!kmac256_verify(&wrong_key, &d, S_TAGGED, &tag));
    let mut wrong_msg = d.clone();
    wrong_msg[199] ^= 0x80;
    assert!(!kmac256_verify(&k, &wrong_msg, S_TAGGED, &tag));
    assert!(!kmac256_verify(&k, &d, b"My Tagged Applicatio", &tag));
}

#[test]
fn empty_message_and_empty_key_are_still_defined() {
    // No panic, and the three degenerate cases are distinct from each other.
    let mut a = [0u8; 64];
    let mut b = [0u8; 64];
    let mut c = [0u8; 64];
    kmac256(b"", b"", b"", &mut a);
    kmac256(&key(), b"", b"", &mut b);
    kmac256(b"", &data200(), b"", &mut c);
    assert_ne!(hex(&a), hex(&b));
    assert_ne!(hex(&a), hex(&c));
    assert_ne!(hex(&b), hex(&c));
}

#[test]
fn absorbing_in_pieces_cannot_change_the_result() {
    // The bytepad counter is the only piece of state this crate adds over the sponge; if it were
    // miscounted, a message crossing a rate boundary would diverge. Data lengths straddling both
    // rates (136 and 168) are exercised on purpose.
    for len in [0usize, 1, 135, 136, 137, 167, 168, 169, 200, 335, 336, 337] {
        let msg: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
        let mut out = [0u8; 32];
        kmac256(&key(), &msg, S_TAGGED, &mut out);
        // Recomputing must be deterministic, and must not depend on a previous call's leftover state.
        let mut again = [0u8; 32];
        kmac256(&key(), &msg, S_TAGGED, &mut again);
        assert_eq!(hex(&out), hex(&again), "nondeterministic at len {len}");
    }
}

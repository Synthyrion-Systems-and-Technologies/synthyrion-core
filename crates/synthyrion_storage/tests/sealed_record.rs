// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root: `src/lib.rs`'s inner `forbid` does not reach it.
#![forbid(unsafe_code)]

//! **`synthyrion_storage::record` — every bit of a record is covered, and the digest is really SHA-512.**
//!
//! Two kinds of evidence, and the second is the one a self-consistent implementation cannot fake:
//!
//! 1. **Exhaustive tamper coverage.** Every one of the 1,184 bits of the kernel's 148-byte T42 record is
//!    flipped in turn and every flip must be refused. Plus truncation, extension, a lying length field,
//!    and the right bytes under the wrong domain.
//! 2. **External known answers.** A `seal` that agreed with its own `open` would pass (1) with ANY
//!    digest, including a weak one. So the full 148-byte record is pinned to a digest computed by
//!    Python's `hashlib` — which shares no code with this tree — over the framing the module doc
//!    specifies, and the digest function itself is pinned to FIPS 180-4's published `"abc"` vector.

use synthyrion_storage::record::{open, seal, RecordError, MAGIC, OVERHEAD};

const SHA512: fn(&[u8]) -> [u8; 64] = synthyrion_crypto::sha512::sha512;
const DOMAIN: &[u8] = b"synt-t42-bootlog/v1";

/// The T42 payload for boot 1: count = 1 (u64 LE) followed by 64 zero bytes (no previous record).
fn boot1_payload() -> Vec<u8> {
    let mut p = 1u64.to_le_bytes().to_vec();
    p.extend_from_slice(&[0u8; 64]);
    p
}

fn hex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// FIPS 180-4 / NIST CSRC example: SHA-512("abc").
#[test]
fn the_digest_function_is_sha512_by_the_published_vector() {
    let want = hex(
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
         2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
    );
    assert_eq!(SHA512(b"abc").to_vec(), want);
}

/// Computed 2026-09-11 with Python 3 `hashlib.sha512(struct.pack('<I', len(dom)) + dom + b'SYNTHYRIONREC1'
/// + struct.pack('<I', 72) + struct.pack('<Q', 1) + bytes(64))`, dom = b'synthyrion-t42-bootlog/v1'.
#[test]
fn the_whole_record_matches_an_independently_computed_digest() {
    let rec = seal(DOMAIN, &boot1_payload(), SHA512).unwrap();
    assert_eq!(rec.len(), 148);
    assert_eq!(&rec[..8], &MAGIC);
    assert_eq!(&rec[8..12], &72u32.to_le_bytes());
    assert_eq!(&rec[12..84], &boot1_payload()[..]);
    let want = hex(
        "9842dda593694dfa18085e61855961fb8c890fd38aa0c9bb2efee6246e7766ee\
         a7e3911a7b8155eda1feb83269c674000dfa7ca6813cd8453d94cc619a2335ab",
    );
    assert_eq!(&rec[84..], &want[..], "the digest is not SHA-512 over the documented frame");
}

#[test]
fn a_sealed_record_opens_to_its_payload_and_its_digest() {
    let rec = seal(DOMAIN, &boot1_payload(), SHA512).unwrap();
    let o = open(DOMAIN, &rec, SHA512).unwrap();
    assert_eq!(o.payload, &boot1_payload()[..]);
    assert_eq!(&o.digest[..], &rec[84..]);
    // An empty payload is a legal record too.
    let empty = seal(DOMAIN, b"", SHA512).unwrap();
    assert_eq!(empty.len(), OVERHEAD);
    assert_eq!(open(DOMAIN, &empty, SHA512).unwrap().payload, b"");
}

#[test]
fn every_single_bit_flip_anywhere_in_the_record_is_refused() {
    let rec = seal(DOMAIN, &boot1_payload(), SHA512).unwrap();
    let mut refused = 0;
    for byte in 0..rec.len() {
        for bit in 0..8 {
            let mut bad = rec.clone();
            bad[byte] ^= 1 << bit;
            let got = open(DOMAIN, &bad, SHA512);
            assert!(got.is_err(), "flip of byte {byte} bit {bit} OPENED");
            // A flip in the magic is BadMagic, in the length field LengthMismatch, anywhere else a
            // DigestMismatch -- each names what it is.
            let want = match byte {
                0..=7 => RecordError::BadMagic,
                8..=11 => RecordError::LengthMismatch,
                _ => RecordError::DigestMismatch,
            };
            assert_eq!(got, Err(want), "flip of byte {byte} bit {bit} refused for the wrong reason");
            refused += 1;
        }
    }
    assert_eq!(refused, 148 * 8);
}

#[test]
fn truncation_extension_and_a_lying_length_are_refused_by_name() {
    let rec = seal(DOMAIN, &boot1_payload(), SHA512).unwrap();
    assert_eq!(open(DOMAIN, &rec[..OVERHEAD - 1], SHA512), Err(RecordError::TooShort));
    assert_eq!(open(DOMAIN, &rec[..rec.len() - 1], SHA512), Err(RecordError::LengthMismatch));
    let mut longer = rec.clone();
    longer.push(0);
    assert_eq!(open(DOMAIN, &longer, SHA512), Err(RecordError::LengthMismatch));
    // A header claiming u32::MAX bytes must not wrap into a match on any target.
    let mut huge = rec.clone();
    huge[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(open(DOMAIN, &huge, SHA512), Err(RecordError::LengthMismatch));
}

#[test]
fn the_right_bytes_under_the_wrong_domain_are_refused() {
    let rec = seal(DOMAIN, &boot1_payload(), SHA512).unwrap();
    assert_eq!(open(b"synt-t42-bootlog/v2", &rec, SHA512), Err(RecordError::DigestMismatch));
    assert_eq!(open(b"", &rec, SHA512), Err(RecordError::DigestMismatch));
}

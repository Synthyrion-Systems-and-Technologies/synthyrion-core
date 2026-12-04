// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS -- the KERNEL's cryptography: AUTHENTICATION AND INTEGRITY ONLY (B0-5, EXPORT-FILING-2).
//!
//! SHA-512 (FIPS 180-4), HMAC-SHA512 (RFC 2104 / 4231) and a constant-time compare: exactly what capability sealing needs, and nothing that provides
//! CONFIDENTIALITY. There is no cipher, no AEAD and no key agreement here, and the kernel's dependency closure must keep it that way (the
//! `kernel_crypto_is_authentication_only` test in `microkernel` convicts a confidentiality primitive that enters the closure).
//!
//! These items MOVED here from `synthyrion_crypto`, which re-exports them unchanged: no other crate's code changed.
//! `#![forbid(unsafe_code)]`, `no_std`, no dependency.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

pub mod sha512;

/// Constant-time byte-slice equality (no early-exit on the first differing byte).
pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for i in 0..a.len() {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// The width of a capability MAC (and of every other 32-byte tag compared in constant time by the kernel).
pub const MAC_LEN: usize = 32;

/// Constant-time equality of two 32-byte tags: the fixed-width form of [`ct_eq`], with a loop whose trip count is the type's own constant (so the WCET analyser can bound it
/// from the source: there is no length to be wrong about).
pub fn ct_eq_mac(a: &[u8; MAC_LEN], b: &[u8; MAC_LEN]) -> bool {
    let mut diff = 0u8;
    for i in 0..MAC_LEN {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// HMAC-SHA512(key, msg) → 64-byte tag (RFC 2104). Block size **128**, not 64.
///
/// # Why this exists alongside `hmac_sha256` (in `synthyrion_crypto`)
///
/// The project's crypto floor is "never weaker than SHA-512", and `hmac_sha256` was the only keyed
/// derivation in this crate — so anything needing a subkey had to go below the floor to get one.
/// `synthyrion_memvault` needs exactly that: a per-vault sealing key derived from a shared master key.
///
/// The block size is the part that is easy to get wrong. SHA-512 has a **128-byte** block, twice
/// SHA-256's, and reusing 64 here would pad the key into half a block — producing a tag that is
/// self-consistent, passes every round-trip test, and is not HMAC-SHA512. It would interoperate with
/// nothing and no test that only checks "same input, same output" would notice.
pub fn hmac_sha512(key: &[u8], msg: &[u8]) -> [u8; 64] {
    const B: usize = 128; // SHA-512's block, NOT SHA-256's 64
    let mut k = [0u8; B];
    if key.len() > B {
        let kh = sha512::sha512(key);
        k[..64].copy_from_slice(&kh);
    } else {
        k[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; B];
    let mut opad = [0x5cu8; B];
    for i in 0..B {
        ipad[i] ^= k[i];
        opad[i] ^= k[i];
    }
    // NO ALLOCATION (F29 / WCET): the two hashes stream through the incremental hasher, so the whole MAC runs on the stack. (It was two `Vec`s of `B + msg.len()` and
    // `B + 64` bytes; a heap allocation has no worst-case time the analyser can state, and the kernel verifies a capability on every checked operation.)
    let mut inner = sha512::Sha512Hasher::new();
    inner.update(&ipad);
    inner.update(msg);
    let inner_hash = inner.finalize();
    let mut outer = sha512::Sha512Hasher::new();
    outer.update(&opad);
    outer.update(&inner_hash);
    outer.finalize()
}

#[cfg(test)]
mod ct_eq_mac_tests {
    use super::*;

    /// The fixed-width compare agrees with the slice compare on equal, every single-byte difference, and the all-different case.
    #[test]
    fn ct_eq_mac_agrees_with_ct_eq() {
        let a = [0x5au8; MAC_LEN];
        assert!(ct_eq_mac(&a, &a) && ct_eq(&a, &a));
        for i in 0..MAC_LEN {
            let mut b = a;
            b[i] ^= 1;
            assert!(!ct_eq_mac(&a, &b), "a difference at byte {i} must be seen");
            assert_eq!(ct_eq_mac(&a, &b), ct_eq(&a, &b));
        }
        assert!(!ct_eq_mac(&a, &[0u8; MAC_LEN]));
    }
}

#[cfg(test)]
mod hmac512_vectors {
    use super::*;
    use alloc::vec;

    /// RFC 4231 test case 1 — the only thing that proves this is HMAC-SHA512 and not merely
    /// deterministic.
    ///
    /// A round-trip test ("same input, same output") passes for any self-consistent function,
    /// including one built on the wrong block size. Only an externally-published vector can tell the
    /// two apart, which is why the vector is here rather than a property test.
    #[test]
    fn rfc4231_case_1() {
        let key = [0x0bu8; 20];
        let got = hmac_sha512(&key, b"Hi There");
        let want: [u8; 64] = [
            0x87, 0xaa, 0x7c, 0xde, 0xa5, 0xef, 0x61, 0x9d, 0x4f, 0xf0, 0xb4, 0x24, 0x1a, 0x1d, 0x6c, 0xb0,
            0x23, 0x79, 0xf4, 0xe2, 0xce, 0x4e, 0xc2, 0x78, 0x7a, 0xd0, 0xb3, 0x05, 0x45, 0xe1, 0x7c, 0xde,
            0xda, 0xa8, 0x33, 0xb7, 0xd6, 0xb8, 0xa7, 0x02, 0x03, 0x8b, 0x27, 0x4e, 0xae, 0xa3, 0xf4, 0xe4,
            0xbe, 0x9d, 0x91, 0x4e, 0xeb, 0x61, 0xf1, 0x70, 0x2e, 0x69, 0x6c, 0x20, 0x3a, 0x12, 0x68, 0x54,
        ];
        assert_eq!(got, want, "not HMAC-SHA512 — check the 128-byte block size");
    }

    /// RFC 4231 test case 2 — a short key and a different message, so case 1 cannot pass by accident.
    #[test]
    fn rfc4231_case_2() {
        let got = hmac_sha512(b"Jefe", b"what do ya want for nothing?");
        let want: [u8; 64] = [
            0x16, 0x4b, 0x7a, 0x7b, 0xfc, 0xf8, 0x19, 0xe2, 0xe3, 0x95, 0xfb, 0xe7, 0x3b, 0x56, 0xe0, 0xa3,
            0x87, 0xbd, 0x64, 0x22, 0x2e, 0x83, 0x1f, 0xd6, 0x10, 0x27, 0x0c, 0xd7, 0xea, 0x25, 0x05, 0x54,
            0x97, 0x58, 0xbf, 0x75, 0xc0, 0x5a, 0x99, 0x4a, 0x6d, 0x03, 0x4f, 0x65, 0xf8, 0xf0, 0xe6, 0xfd,
            0xca, 0xea, 0xb1, 0xa3, 0x4d, 0x4a, 0x6b, 0x4b, 0x63, 0x6e, 0x07, 0x0a, 0x38, 0xbc, 0xe7, 0x37,
        ];
        assert_eq!(got, want, "not HMAC-SHA512 — check the 128-byte block size");
    }

    /// A key LONGER than the 128-byte block takes the hash-first path, which is separate code.
    #[test]
    fn a_key_longer_than_the_block_is_hashed_first() {
        let long = vec![0xaau8; 200];
        let a = hmac_sha512(&long, b"x");
        let b = hmac_sha512(&long, b"y");
        assert_ne!(a, b, "the long-key path must still depend on the message");
    }
}

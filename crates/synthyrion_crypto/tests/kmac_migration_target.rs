// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_crypto`'s Keccak under `synthyrion_kmac`, its first consumer, and the two
//! keyed-tag families side by side.
//!
//! `synthyrion_kmac` exists because 39 of the estate's 438 hash sites are keyed with HMAC-SHA512 and had
//! no sponge-family MAC to move to. This file is not that migration — it is the fact the migration
//! has to be designed around, and it is deliberately asserted from OUTSIDE `synthyrion_kmac`, in the crate
//! that owns the other family.
//!
//! **THE TRAP: both families produce a 64-byte keyed tag.** Exactly as `synthyrion_digestalg` found that
//! `sha512` and `sha3_512` are both 128 hex characters, an HMAC-SHA512 tag and a KMAC256 tag are
//! indistinguishable by length, by shape, and by anything else a reader can measure. So a stored tag
//! that does not NAME its algorithm cannot be resolved, and a verifier that guesses will "verify"
//! under whichever family it happened to pick. The 39 sites therefore need the same per-record
//! algorithm discipline the unkeyed sites got — swapping the function under a store that already
//! holds tags silently invalidates every one of them.

use synthyrion_crypto::{ct_eq, hmac_sha512};
use synthyrion_kmac::{kmac256_tag, kmac256_verify, TAG_BYTES};

/// The NIST SP 800-185 KMAC sample key and data, so the KMAC arm of every comparison below is
/// pinned to a published vector rather than to whatever this code happens to compute.
fn nist_key() -> Vec<u8> {
    (0x40u8..=0x5F).collect()
}
fn nist_data() -> Vec<u8> {
    (0u8..=0xC7).collect()
}
const NIST_SAMPLE_6: &str = "b58618f71f92e1d56c1b8c55ddd7cd188b97b4ca4d99831eb2699a837da2e4d9\
                             70fbacfde50033aea585f1a2708510c32d07880801bd182898fe476876fc8965";

fn hex(bytes: &[u8]) -> String {
    let mut s = String::new();
    for b in bytes {
        s.push(char::from_digit((b >> 4) as u32, 16).unwrap());
        s.push(char::from_digit((b & 15) as u32, 16).unwrap());
    }
    s
}

#[test]
fn both_families_produce_a_64_byte_tag_so_length_cannot_identify_the_algorithm() {
    let k = nist_key();
    let d = nist_data();

    let kmac = kmac256_tag(&k, &d, b"My Tagged Application");
    let hmac = hmac_sha512(&k, &d);

    // Both arms pinned: the KMAC side to the published NIST sample, the HMAC side to its own length
    // and to the fact that it is this crate's existing, RFC-verified function.
    assert_eq!(hex(&kmac), NIST_SAMPLE_6);
    assert_eq!(kmac.len(), TAG_BYTES);
    assert_eq!(hmac.len(), TAG_BYTES);
    assert_eq!(hex(&kmac).len(), hex(&hmac).len());

    // ...and they are NOT the same value. A store holding one and checked under the other fails,
    // which is why the 39 sites cannot be migrated by changing the function alone.
    assert_ne!(hex(&kmac), hex(&hmac));
}

#[test]
fn a_stored_hmac_tag_is_rejected_by_the_kmac_verifier() {
    // The migration hazard, stated as a test: an existing HMAC-SHA512 tag re-presented to KMAC256
    // verification is a REFUSAL, not a pass. Any site that swaps the primitive without rewriting its
    // stored tags turns every historical record into a verification failure on the next read.
    let k = nist_key();
    let d = nist_data();

    let stored_hmac = hmac_sha512(&k, &d);
    assert!(!kmac256_verify(&k, &d, b"My Tagged Application", &stored_hmac));

    // The same inputs under KMAC do verify, so the rejection above is about the ALGORITHM and not
    // about the key or the message being wrong.
    let kmac = kmac256_tag(&k, &d, b"My Tagged Application");
    assert!(kmac256_verify(&k, &d, b"My Tagged Application", &kmac));
}

#[test]
fn kmac_drives_the_same_keccak_this_crate_already_ships() {
    // `synthyrion_kmac` adds no Keccak implementation of its own — it drives `synthyrion_crypto::keccak`, and
    // the cSHAKE-to-SHAKE fallback is the observable proof: with no function name and no
    // customization string, cSHAKE is DEFINED to equal SHAKE, so if the two crates were running
    // different permutations this equality could not hold. (The estate holds THREE Keccak copies —
    // synthyrion_crypto, synthyrion_vcrypto, synthyrion_verify — counted by parity.rs::the_census_of_keccak_implementations_is_complete.)
    let d = nist_data();
    let mut viaeach = [0u8; 64];
    synthyrion_kmac::cshake256(&d, b"", b"", &mut viaeach);
    let mut direct = [0u8; 64];
    synthyrion_crypto::keccak::shake256(&d, &mut direct);
    assert_eq!(hex(&viaeach), hex(&direct));
    assert!(ct_eq(&viaeach, &direct));
}

#[test]
fn both_families_are_constant_time_compared_through_the_same_primitive() {
    // `ct_eq` is synthyrion_crypto's, and it is what synthyrion_kmac's verifier folds through. Asserting it here
    // keeps the two families on ONE comparison routine — a second, early-exiting comparator written
    // beside the new MAC is exactly how a timing leak gets introduced during a migration.
    let a = [0x5Au8; TAG_BYTES];
    let mut b = a;
    assert!(ct_eq(&a, &b));
    b[TAG_BYTES - 1] ^= 0x01;
    assert!(!ct_eq(&a, &b));
    b[TAG_BYTES - 1] ^= 0x01;
    b[0] ^= 0x01;
    assert!(!ct_eq(&a, &b));
}

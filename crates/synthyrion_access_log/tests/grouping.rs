// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: a NOTARIZED audit log — `synthyrion_access_log` (crypto hash-chain) + `synthyrion_crypto` +
//! `synthyrion_mldsa`. The ledger commits to its history in an anchor (length + head); an ML-DSA notary signs that
//! anchor, so an external verifier can confirm BOTH that the chain is internally consistent AND that the
//! head was attested by the notary — defeating wholesale rewrite. Composes ledger + hashing + signatures.

use synthyrion_access_log::{Access, ChainHash, Ledger};
use synthyrion_crypto::sha512::sha512;

/// A 32-byte ledger subject/object id, derived as **SHA-512 truncated to 32 bytes, not SHA-256** —
/// the same discipline `keyvault::key_object_id` uses for this exact field. The id field is 32 bytes
/// wide, which is a width, not a licence to choose a sub-floor primitive.
fn id32(b: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&sha512(b)[..32]);
    out
}
use synthyrion_mldsa::{keygen_internal, sign, verify};

fn anchor_bytes(length: u64, head: &ChainHash) -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(&length.to_be_bytes());
    b.extend_from_slice(head);
    b
}

#[test]
fn the_ledger_anchor_is_signed_and_independently_verifiable() {
    let mut led = Ledger::new();
    led.append(id32(b"kv"), id32(b"secret-A"), Access::Unseal, 1);
    led.append(id32(b"kv"), id32(b"secret-B"), Access::Denied, 2);
    assert!(led.verify().is_ok(), "chain internally consistent");

    // Notary signs the anchor.
    let (pk, sk) = keygen_internal(&id32(b"notary-identity"));
    let anchor = led.anchor();
    let msg = anchor_bytes(anchor.length, &anchor.head);
    let sig = sign(&sk, &msg, b"audit-anchor", &[0x55u8; 32]).expect("notary signs the anchor");

    // Independent verifier: signature valid AND the ledger still matches its anchor.
    assert!(verify(&pk, &msg, b"audit-anchor", &sig), "anchor signature verifies");
    assert!(led.verify_anchor(&anchor).is_ok(), "ledger matches the signed anchor");
    assert_eq!(anchor.length, 2);
}

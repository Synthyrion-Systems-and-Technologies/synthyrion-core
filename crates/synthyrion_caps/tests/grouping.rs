// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_caps` in the capability-enforcement subsystem with `synthyrion_capauth` + `synthyrion_crypto`.
//! Models a real delegation chain: a manager mints a broad cap, hands an attenuated (read-only) subset to a
//! worker, and the authority (whose seal is a crypto HMAC) still verifies the narrowed cap — while the
//! worker cannot re-expand it. Composes rights, sealing, and the keyed hash under them.

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::CapAuthority;
use synthyrion_crypto::sha512::sha512;

/// A deterministic 32-byte test secret, from SHA-512 truncated — never SHA-256.
///
/// The hash here is only a byte generator; no property under test depends on it. But a test is the
/// most-copied code in a crate, so a SHA-256 fixture lowers the crypto floor by EXAMPLE long before
/// anyone lowers it by decision. Truncating SHA-512 to 32 bytes is a stronger construction than
/// SHA-256 at the same output width, and it keeps `crypto-floor` able to fire on a real choice.
fn seed32(label: &[u8]) -> [u8; 32] {
    let h = sha512(label);
    let mut out = [0u8; 32];
    out.copy_from_slice(&h[..32]);
    out
}

#[test]
fn a_delegated_attenuated_capability_stays_valid_and_bounded() {
    let auth = CapAuthority::new(seed32(b"service-manager-secret"));

    // Manager holds a broad cap over an endpoint.
    let manager = auth.mint(ObjKind::Endpoint, 100, Rights::READ.union(Rights::WRITE).union(Rights::GRANT));
    assert!(auth.verify(&manager));

    // It delegates a read-only view to a worker (attenuation needs no secret).
    let worker = manager.attenuate(Rights::READ);
    assert!(auth.verify(&worker), "the delegated cap is still authentic");
    assert!(worker.allows(Rights::READ));
    assert!(!worker.allows(Rights::WRITE) && !worker.allows(Rights::GRANT), "worker cannot write or re-delegate");

    // The worker's cap points at the same object — narrowed authority, same resource.
    assert_eq!(worker.object(), 100);
    assert_eq!(worker.kind(), ObjKind::Endpoint);
}

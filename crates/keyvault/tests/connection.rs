// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `keyvault` wired to `synthyrion_caps`. The enclave never exports keys; every operation is
//! gated by a capability naming the key and the right. Proves the gate — a READ capability cannot sign, a
//! SIGN capability can, and a capability for a DIFFERENT key is refused.

use synthyrion_caps::Rights;
use keyvault::{Vault, VaultError};

#[test]
fn key_operations_are_capability_gated() {
    let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
    let h = v.seal(keyvault::selftest_material(0x11), 0, Vec::new()); // quorum 0: the capability alone authorizes

    // A read-only capability cannot sign.
    let ro = v.cap_for(h, Rights::READ);
    assert_eq!(v.sign(&ro, h, b"message", &[]), Err(VaultError::Denied));

    // A signing capability can.
    let signer = v.cap_for(h, Rights::SIGN);
    let _tag = v.sign(&signer, h, b"message", &[]).expect("sign with a SIGN cap");

    // A capability minted for a different key handle does not work on this one.
    let other = v.seal(keyvault::selftest_material(0x22), 0, Vec::new());
    let other_cap = v.cap_for(other, Rights::SIGN);
    assert_eq!(v.sign(&other_cap, h, b"message", &[]), Err(VaultError::Denied), "cap is bound to its key");
}

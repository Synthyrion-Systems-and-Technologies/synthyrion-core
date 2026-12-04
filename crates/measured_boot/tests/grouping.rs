// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `measured_boot` binding the enclave — `synthyrion_crypto` (measure) + `keyvault` (the vault).
//! The Key Vault's master material is sealed to the platform's boot measurement: under the genuine boot it
//! unseals and the vault operates; under a tampered boot it stays sealed and the vault never receives its
//! key. Measured boot gating the enclave, composed.

use synthyrion_caps::Rights;
use synthyrion_crypto::sha512::sha512;
use keyvault::Vault;
use measured_boot::{measure_chain, seal, unseal, SealRoot, Stage};

/// A 32-byte device root at the project crypto floor.
///
/// **Was `synthyrion_crypto::sha256(b"root")`.** SHA-256 fits `SealRoot`'s 32 bytes exactly, which is how
/// it survived here unnoticed while the PCR beside it was widened to SHA-512 — the width was right,
/// so nothing complained. The floor is *never weaker than SHA-512*; truncating a SHA-512 digest to
/// 32 bytes is not the same operation as computing a SHA-256 one, and only the former is at it.
fn root32(seed: &[u8]) -> [u8; 64] {
    // the FULL SHA-512 digest is the 512-bit root (CRYPTO-ROOT-CAP-512-1); the name is historical
    sha512(seed)
}

fn stage(name: &'static str, image: &[u8]) -> Stage {
    Stage { name, image: image.to_vec() }
}

#[test]
fn the_vault_key_is_sealed_to_the_boot_state() {
    let genuine = [stage("bl", b"bl-v1"), stage("kernel", b"k-v3")];
    let pcr = measure_chain(&genuine);
    let root = SealRoot(root32(b"root"));
    // 64 bytes: the vault's symmetric key is a 512-bit `Key512` (CRYPTO-INTERNAL-PHASE1-1); measured_boot seals a secret of any length
    let material: [u8; 64] = core::array::from_fn(|i| (i as u8).wrapping_mul(7).wrapping_add(0x44));
    let sealed = seal(&root, &material, &pcr, b"t");

    // Genuine boot: unseal the material and load it into the vault, which then operates.
    let unsealed = unseal(&root, &sealed, &pcr, b"t").expect("genuine boot unseals");
    let mut m = [0u8; 64];
    m.copy_from_slice(&unsealed);
    let mut cap_secret = [0u8; 64];
    cap_secret.copy_from_slice(&m);
    // `Vault::new()` is deprecated because it uses a COMPILED-IN capability secret — the same defect
    // class this whole grouping exists to demonstrate, sitting inside the demonstration. The vault's
    // secret is now derived from the material that measured boot just unsealed, so it exists only on
    // a machine that booted the genuine chain: the grouping's own claim, actually enforced.
    let mut v = Vault::with_secret(cap_secret);
    let h = v.seal(keyvault::Key512::from_bytes(&m).expect("64 non-constant bytes"), 0, Vec::new());
    let cap = v.cap_for(h, Rights::SIGN);
    assert!(v.sign(&cap, h, b"op", &[]).is_ok(), "vault operational under the genuine boot");

    // Tampered boot: the material never unseals, so the vault never gets its key.
    let wrong_pcr = measure_chain(&[stage("bl", b"bl-EVIL"), stage("kernel", b"k-v3")]);
    assert!(unseal(&root, &sealed, &wrong_pcr, b"t").is_none(), "tampered boot -> vault stays locked");
}

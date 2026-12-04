// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER-4 — THE VAULT'S CAPABILITY GATE IS UNFORGEABLE AND REVOCABLE.
//!
//! Before this suite existed, `Vault::check` read the *fields* of an `synthyrion_caps::Cap` and trusted them.
//! `Cap::new` is a public `const fn`, so an attacker who knew only a `KeyHandle` could mint
//! `Cap::new(ObjKind::Vault, h, SIGN|DECRYPT)` and drive the key. That is proven below to be impossible
//! now, in the only way that counts: **the forged path is exercised and must FAIL**, and the legitimate
//! path is exercised alongside it and must PASS. A suite proving only the second would demonstrate that
//! nothing broke, not that anything was fixed.

use synthyrion_capauth::CapAuthority;
use synthyrion_caps::{ObjKind, Rights};
use keyvault::*;

const VAULT_SECRET: [u8; 64] = *b"test.vault.capability.secret.001test.vault.capability.secret.001";

fn vault() -> (Vault, KeyHandle) {
    let mut v = Vault::with_secret(VAULT_SECRET);
    let h = v.seal(keyvault::selftest_material(0x5A), 0, Vec::new()); // quorum 0: the CAPABILITY is the only barrier
    (v, h)
}

// ── 1. FORGERY IS REJECTED — the property that was missing ─────────────────────────────────────────

#[test]
fn a_cap_minted_by_a_foreign_authority_cannot_drive_a_key() {
    let (v, h) = vault();
    // The attacker runs its own CapAuthority. It knows the handle, the ObjKind and the rights the gate
    // wants — everything except the vault's secret.
    let attacker = CapAuthority::new([0xEE; 32]);
    let forged = attacker.mint(ObjKind::Vault, h.0, Rights::SIGN.union(Rights::DECRYPT));

    assert_eq!(v.sign(&forged, h, b"attacker-message", &[]), Err(VaultError::Denied),
               "a cap this vault did not mint must not sign");
    assert_eq!(v.encrypt(&forged, h, &[1; 24], b"x", &[]), Err(VaultError::Denied),
               "nor encrypt");
    assert!(v.decrypt(&forged, h, &[0u8; 64], &[]).is_err(), "nor decrypt");
}

#[test]
fn the_legitimate_cap_still_works_side_by_side_with_the_forgery() {
    let (v, h) = vault();
    let attacker = CapAuthority::new([0xEE; 32]);
    let forged = attacker.mint(ObjKind::Vault, h.0, Rights::SIGN);
    let genuine = v.cap_for(h, Rights::SIGN);

    // Same vault, same key, same rights, same call — the ONLY difference is who minted the cap.
    assert_eq!(v.sign(&forged, h, b"m", &[]), Err(VaultError::Denied));
    assert!(v.sign(&genuine, h, b"m", &[]).is_ok(),
            "the genuine cap must still pass — a gate that refuses everyone is not a fix");
}

#[test]
fn a_cap_from_another_vault_is_refused_even_with_identical_fields() {
    let (v_a, h_a) = vault();
    let mut v_b = Vault::with_secret(*b"a.DIFFERENT.vault.secret.0000001a.DIFFERENT.vault.secret.0000001");
    let h_b = v_b.seal(keyvault::selftest_material(0x5A), 0, Vec::new());
    assert_eq!(h_a.0, h_b.0, "same handle value — only the authority differs");

    let cap_b = v_b.cap_for(h_b, Rights::SIGN);
    assert_eq!(v_a.sign(&cap_b, h_a, b"m", &[]), Err(VaultError::Denied),
               "one vault must not honour another vault's caps");
    assert!(v_b.sign(&cap_b, h_b, b"m", &[]).is_ok(), "but its own vault must");
}

#[test]
fn rights_amplification_is_refused() {
    let (v, h) = vault();
    let read_only = v.cap_for(h, Rights::READ);
    assert_eq!(v.sign(&read_only, h, b"m", &[]), Err(VaultError::Denied),
               "a READ cap must not sign");
    // Attenuation downward is still legal and still verifies.
    let signer = v.cap_for(h, Rights::SIGN.union(Rights::READ));
    assert!(v.sign(&signer.attenuate(Rights::SIGN), h, b"m", &[]).is_ok(),
            "narrowing rights must not break the MAC");
}

#[test]
fn a_cap_for_one_key_cannot_drive_another() {
    let mut v = Vault::with_secret(VAULT_SECRET);
    let a = v.seal(keyvault::selftest_material(1), 0, Vec::new());
    let b = v.seal(keyvault::selftest_material(2), 0, Vec::new());
    let cap_a = v.cap_for(a, Rights::SIGN);
    assert_eq!(v.sign(&cap_a, b, b"m", &[]), Err(VaultError::Denied), "bound to its key");
    assert!(v.sign(&cap_a, a, b"m", &[]).is_ok());
}

// ── 2. REVOCATION — the property these four gates were entirely blind to ───────────────────────────

#[test]
fn revoking_a_key_kills_caps_already_handed_out() {
    let (mut v, h) = vault();
    let cap = v.cap_for(h, Rights::SIGN);
    assert!(v.sign(&cap, h, b"before", &[]).is_ok(), "valid before revocation");

    let epoch = v.revoke_key(h);
    assert!(epoch > 0, "revoking must actually bump the epoch");

    // The SAME cap value — a Copy that the holder still physically possesses — now fails.
    assert_eq!(v.sign(&cap, h, b"after", &[]), Err(VaultError::Denied),
               "a revoked cap must stop working even though the holder still has it");
}

#[test]
fn revoking_one_key_does_not_disturb_another() {
    let mut v = Vault::with_secret(VAULT_SECRET);
    let a = v.seal(keyvault::selftest_material(1), 0, Vec::new());
    let b = v.seal(keyvault::selftest_material(2), 0, Vec::new());
    let cap_a = v.cap_for(a, Rights::SIGN);
    let cap_b = v.cap_for(b, Rights::SIGN);

    v.revoke_key(a);
    assert_eq!(v.sign(&cap_a, a, b"m", &[]), Err(VaultError::Denied), "a is revoked");
    assert!(v.sign(&cap_b, b, b"m", &[]).is_ok(),
            "b must be untouched — over-revoking is as much a defect as under-revoking");
}

#[test]
fn revoke_all_caps_kills_every_key_at_once() {
    let mut v = Vault::with_secret(VAULT_SECRET);
    let a = v.seal(keyvault::selftest_material(1), 0, Vec::new());
    let b = v.seal(keyvault::selftest_material(2), 0, Vec::new());
    let (cap_a, cap_b) = (v.cap_for(a, Rights::SIGN), v.cap_for(b, Rights::SIGN));
    assert_eq!(v.cap_generation(), 0);

    let g = v.revoke_all_caps();
    assert_eq!(g, 1);
    assert_eq!(v.sign(&cap_a, a, b"m", &[]), Err(VaultError::Denied));
    assert_eq!(v.sign(&cap_b, b, b"m", &[]), Err(VaultError::Denied));

    // And a cap minted AFTER the revocation is valid — revocation must not be a permanent shutdown.
    assert!(v.sign(&v.cap_for(a, Rights::SIGN), a, b"m", &[]).is_ok());
}

#[test]
fn a_revoked_cap_cannot_be_refreshed_by_its_holder() {
    // The holder cannot edit the epoch back: both epochs are inside the MAC message. There is no public
    // setter, so this is proven structurally — the only way to obtain a cap with the current epoch is to
    // ask the vault, which is exactly the authority that just revoked it. Assert the observable half:
    // re-presenting the stale value is refused however many times it is tried.
    let (mut v, h) = vault();
    let stale = v.cap_for(h, Rights::SIGN);
    v.revoke_key(h);
    for _ in 0..8 {
        assert_eq!(v.sign(&stale, h, b"m", &[]), Err(VaultError::Denied));
    }
}

// ── 3. THE CHECK CAN FAIL IN BOTH DIRECTIONS ───────────────────────────────────────────────────────

#[test]
fn the_gate_is_not_a_blanket_refusal() {
    // Guards the failure mode where a "fix" is a hard-coded `return Denied`: every legitimate operation
    // in the crate's surface must still succeed under a genuine cap.
    let mut v = Vault::with_secret(VAULT_SECRET);
    let h = v.seal(keyvault::selftest_material(0x5A), 0, Vec::new());
    let sc = v.cap_for(h, Rights::SIGN);
    let dc = v.cap_for(h, Rights::DECRYPT);
    let tag = v.sign(&sc, h, b"payload", &[]).expect("sign");
    assert_eq!(v.verify(&sc, h, b"payload", &tag), Ok(true), "verify");
    let sealed = v.encrypt(&dc, h, &[9; 24], b"secret-bytes", &[]).expect("encrypt");
    assert_eq!(v.decrypt(&dc, h, &sealed, &[]).expect("decrypt"), b"secret-bytes");

    let seed = v.seal_signing([0x11; 32], 0, Vec::new());
    let pc = v.cap_for(seed, Rights::SIGN);
    let pk = v.public_key(&pc, seed).expect("public key");
    let sig = v.sign_pq(&pc, seed, b"attest", &[], &[0; 32]).expect("pq sign");
    assert!(verify_pq(&pk, b"attest", &sig), "the PQ signature must verify");
}

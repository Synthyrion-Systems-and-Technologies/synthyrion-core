// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **TEST-ONLY: genuine admission grants over committed self-test artifacts.**
//!
//! Compiled only with `feature = "test_fixture"`, which only `[dev-dependencies]` enable.
//!
//! # Why this is not the forgery it replaces
//!
//! Tests across the tree need an `synthyrion_appreg::Admitted`, and the only way to one is an
//! [`AdmissionGrant`] from this crate's gate. Nothing here constructs a grant: every function runs
//! [`crate::image::admit_image_granting`] or [`crate::admit_granting`] — the real measurement, the real
//! ML-DSA-87 verification, the real anchor registry ([`crate::pin`]) — over files committed under
//! `boot_legacy/kernel_legacy/anchors/`. Any code holding those files can obtain the same grants through the
//! public gate; this module only saves each test from re-reading them.
//!
//! # TWO TEST KEYS, because privilege now follows the anchor (lane KERNEL8)
//!
//! * [`ANCHOR`] — the APP self-test key ([`crate::Anchor::AppSelfTest`]). May mint only SANDBOXED grants.
//!   Its seed is committed at `anchors/app_selftest_seed.txt` ([`APP_SEED_HEX`]).
//! * [`BOOT_ANCHOR`] — the BOOT self-test key ([`crate::Anchor::BootSelfTest`]), the DICE key
//!   `crates/kernel` derives from the fixed UDS `[0x7D; 32]`. May mint FIRST-PARTY grants. Its CDI is
//!   committed at `anchors/boot_selftest_seed.txt` ([`BOOT_SEED_HEX`]) so tests can sign without a new
//!   dependency edge; `crates/kernel/tests/boot_anchor.rs` proves the DICE derivation equals both files.
//!
//! Until 2026-09-13 [`first_party`] signed with the APP key and claimed first-party origin — exactly the
//! escalation the registry now refuses. It uses the boot key and the committed signature
//! `anchors/app_selftest_image_boot_sig.bin`, so the common fixtures still cost one verification each.
//!
//! Every function panics when the gate refuses, because a test holding no token cannot test anything — and
//! the panic names the disposition, so a broken fixture says why.

use crate::image::admit_image_granting;
use crate::{AdmissionGrant, ContentName, Disposition, Origin, TrustStore, Verdict, ADMIT_CTX};
use alloc::vec::Vec;

/// The app id the self-test signatures commit to (`kernel_legacy::ahci::APP_ID`).
pub const APP_ID: u64 = 1;
/// The segment id the self-test signatures commit to (`kernel_legacy::ahci::APP_SEG`).
pub const SEG: u64 = 0;
/// The self-test image: `mov eax,42; int 0x80; mov eax,0; int 0x80`.
pub const IMAGE: &[u8] = include_bytes!("../../../fixtures/app_selftest_image.bin");
/// The detached ML-DSA-87 signature over `content_name(APP_ID, [(SEG, IMAGE)])` under `ADMIT_CTX`, by the
/// APP self-test key.
pub const SIGNATURE: &[u8] = include_bytes!("../../../fixtures/app_selftest_sig.bin");
/// The APP self-test trust anchor (an ML-DSA-87 public key whose seed is committed: a TEST key).
pub const ANCHOR: &[u8] = include_bytes!("../../../fixtures/app_selftest_anchor.bin");
/// The APP self-test key's 32-byte seed, as the committed hex line.
pub const APP_SEED_HEX: &str = include_str!("../../../fixtures/app_selftest_seed.txt");
/// The BOOT self-test trust anchor: the public half of `crates/kernel`'s DICE-derived admission key.
pub const BOOT_ANCHOR: &[u8] = include_bytes!("../../../fixtures/boot_selftest_anchor.bin");
/// The detached ML-DSA-87 signature over the same name as [`SIGNATURE`], by the BOOT self-test key
/// (deterministic signing, rnd = zero, exactly as `BootManifest::default` signs).
pub const BOOT_SIGNATURE: &[u8] =
    include_bytes!("../../../fixtures/app_selftest_image_boot_sig.bin");
/// The BOOT self-test key's 32-byte CDI, as a committed hex line.
pub const BOOT_SEED_HEX: &str = include_str!("../../../fixtures/boot_selftest_seed.txt");

/// Decode a committed 64-hex-digit seed line (a trailing newline is allowed). Panics, naming the defect,
/// on anything else — a malformed seed file must stop the test, not become a different key.
pub fn seed(hex: &str) -> [u8; 32] {
    let digits = hex.trim_end_matches(['\n', '\r']);
    assert_eq!(digits.len(), 64, "synthyrion_admit::fixture: a seed line must be 64 hex digits, got {}", digits.len());
    let mut out = [0u8; 32];
    for (i, pair) in digits.as_bytes().chunks(2).enumerate() {
        let hi = (pair[0] as char).to_digit(16).expect("synthyrion_admit::fixture: seed line holds a non-hex digit");
        let lo = (pair[1] as char).to_digit(16).expect("synthyrion_admit::fixture: seed line holds a non-hex digit");
        out[i] = (hi * 16 + lo) as u8;
    }
    out
}

/// The APP self-test keypair `(public, secret)`, from the committed seed.
pub fn app_keypair() -> (Vec<u8>, Vec<u8>) {
    synthyrion_mldsa::keygen_internal(&seed(APP_SEED_HEX))
}

/// The BOOT self-test keypair `(public, secret)`, from the committed CDI.
pub fn boot_keypair() -> (Vec<u8>, Vec<u8>) {
    synthyrion_mldsa::keygen_internal(&seed(BOOT_SEED_HEX))
}

/// The committed anchor and signature that can carry `origin`: the boot key for first-party, the app key
/// for third-party.
fn committed_for(origin: Origin) -> (&'static [u8], &'static [u8]) {
    match origin {
        Origin::SynthyrionFirstParty => (BOOT_ANCHOR, BOOT_SIGNATURE),
        Origin::ThirdParty => (ANCHOR, SIGNATURE),
    }
}

/// Put the self-test artifact to the real gate under `origin`, with `image` in place of the committed bytes
/// (pass [`IMAGE`] for the admitted case, anything else for a refusal), signed by the committed key that
/// can carry that origin.
pub fn decide_image(origin: Origin, image: &[u8]) -> (Disposition, Option<AdmissionGrant>) {
    let (anchor, signature) = committed_for(origin);
    admit_image_granting(origin, APP_ID, SEG, image, Some(signature), &TrustStore { synthyrion: anchor, external: &[] }, 0)
}

fn expect_grant(origin: Origin) -> AdmissionGrant {
    match decide_image(origin, IMAGE) {
        (_, Some(g)) => g,
        (d, None) => panic!("synthyrion_admit::fixture: the committed self-test artifact was REFUSED by the gate ({d:?}) -- the image, signature or anchor under boot_legacy/kernel_legacy/anchors/ no longer agree, or the anchor registry no longer names them"),
    }
}

/// A genuine FIRST-PARTY grant: the self-test artifact, origin `SynthyrionFirstParty`, verified under the BOOT
/// self-test anchor.
pub fn first_party() -> AdmissionGrant {
    expect_grant(Origin::SynthyrionFirstParty)
}

/// A genuine SANDBOXED grant: the self-test artifact, origin `ThirdParty`, verified under the APP self-test
/// anchor.
pub fn sandboxed() -> AdmissionGrant {
    expect_grant(Origin::ThirdParty)
}

/// The same artifact with its last byte flipped, put to the same gate: refused, so no grant.
pub fn tampered(origin: Origin) -> (Disposition, Option<AdmissionGrant>) {
    let mut bytes = IMAGE.to_vec();
    if let Some(last) = bytes.last_mut() {
        *last ^= 0x01;
    }
    decide_image(origin, &bytes)
}

/// **THE ATTACK THE REGISTRY CLOSES.** A GENUINE signature over the self-test image under a key the CALLER
/// generated (`keygen_internal(&[0x66; 32])`) and put in its own `TrustStore`. Returns what the gate did —
/// since 2026-09-13 a refusal with no grant; before, a grant every consumer accepted.
pub fn unregistered(origin: Origin) -> (Disposition, Option<AdmissionGrant>) {
    let (pk, sk) = synthyrion_mldsa::keygen_internal(&[0x66u8; 32]);
    let name = crate::content_name(APP_ID, &[(SEG, IMAGE)]);
    let signature = synthyrion_mldsa::sign(&sk, &name, ADMIT_CTX, &[0u8; 32]);
    admit_image_granting(origin, APP_ID, SEG, IMAGE, signature.as_deref(), &TrustStore { synthyrion: &pk, external: &[] }, 0)
}

/// **THE ESCALATION THE REGISTRY CLOSES.** The committed APP self-test signature, under its own registered
/// anchor, presented with a FIRST-PARTY origin claim. A third-party signer claiming our provenance.
pub fn app_key_claiming_first_party() -> (Disposition, Option<AdmissionGrant>) {
    admit_image_granting(Origin::SynthyrionFirstParty, APP_ID, SEG, IMAGE, Some(SIGNATURE), &TrustStore { synthyrion: ANCHOR, external: &[] }, 0)
}

/// Sign `bytes` as the single segment `seg` of app `app_id` with `keys` and put it to the gate as `origin`.
/// For a test that needs a token naming bytes of its own. Pass [`boot_keypair`] for a first-party grant and
/// [`app_keypair`] for a sandboxed one (derive once and reuse: keygen is the slow part).
pub fn grant_image_under(keys: &(Vec<u8>, Vec<u8>), origin: Origin, app_id: u64, seg: u64, bytes: &[u8]) -> AdmissionGrant {
    let name = crate::content_name(app_id, &[(seg, bytes)]);
    let Some(signature) = synthyrion_mldsa::sign(&keys.1, &name, ADMIT_CTX, &[0u8; 32]) else {
        panic!("synthyrion_admit::fixture: ML-DSA-87 signing failed for app {app_id} segment {seg}");
    };
    match admit_image_granting(origin, app_id, seg, bytes, Some(&signature), &TrustStore { synthyrion: &keys.0, external: &[] }, 0) {
        (_, Some(g)) => g,
        (d, None) => panic!("synthyrion_admit::fixture: the gate REFUSED a freshly signed image for app {app_id} ({d:?})"),
    }
}

/// [`grant_image_under`] with the test key that can carry `origin`.
pub fn grant_image(origin: Origin, app_id: u64, seg: u64, bytes: &[u8]) -> AdmissionGrant {
    let keys = match origin {
        Origin::SynthyrionFirstParty => boot_keypair(),
        Origin::ThirdParty => app_keypair(),
    };
    grant_image_under(&keys, origin, app_id, seg, bytes)
}

/// A grant for a bare content NAME (no app/segment ids recorded), signed by the test key that can carry
/// `origin`. For consumers that bind a name rather than bytes (`synthyrion_appblob`).
pub fn grant_name(origin: Origin, name: ContentName) -> AdmissionGrant {
    let (pk, sk) = match origin {
        Origin::SynthyrionFirstParty => boot_keypair(),
        Origin::ThirdParty => app_keypair(),
    };
    let Some(signature) = synthyrion_mldsa::sign(&sk, &name, ADMIT_CTX, &[0u8; 32]) else {
        panic!("synthyrion_admit::fixture: ML-DSA-87 signing failed for a content name");
    };
    let verdict = Verdict { name, public_key: &pk, signature: &signature, clean: true, not_after: None };
    match crate::admit_granting(origin, name, Some(&verdict), &TrustStore { synthyrion: &pk, external: &[] }, 0) {
        (_, Some(g)) => g,
        (d, None) => panic!("synthyrion_admit::fixture: the gate REFUSED a freshly signed name ({d:?})"),
    }
}

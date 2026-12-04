// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION. **The seam: `synthyrion_admit` <-> `synthyrion_mldsa`.**
//!
//! What crosses it: `synthyrion_admit` never hashes, never signs, and never verifies. It hands
//! `synthyrion_mldsa::verify` three things — a public key, the 64-byte `ContentName` as the message, and a
//! **domain-separation context string** (`ADMIT_CTX` for SYNTHYRION's own key, `EXTERNAL_CTX` for a third-party
//! attestor) — and turns the returned `bool` into an [`Admission`]. That `bool` is the entire authority
//! of the gate. **Everything else in `synthyrion_admit` is a refusal.**
//!
//! The round trip proved here: a signature is MANUFACTURED on the `synthyrion_mldsa` side over bytes chosen on
//! the `synthyrion_admit` side, carried across into `decide`, and the `Admission` that comes back is asserted
//! to name the exact evidence that went in. The value goes out as `(sk, name, ctx)` and comes back as an
//! `Admission` variant carrying that same `name`.
//!
//! **The property this seam alone can establish: CONTEXT SEPARATION IS LOAD-BEARING.**
//! `synthyrion_mldsa` knows that `ctx` is mixed into the message; it does not know that SYNTHYRION's authority and an
//! external attestor's warning are two different powers. `synthyrion_admit` knows the two powers are different;
//! it cannot enforce the separation itself, because the enforcement lives inside ML-DSA's message
//! encoding. Only a test that signs under one context and presents under the other can show that the
//! privilege escalation is refused. That is `an_external_attestors_signature_cannot_be_replayed_as_synthyrions`
//! below, and it is the assertion that matters most in this file.
//!
//! Crypto floor: ML-DSA-87 (FIPS 204), post-quantum. No ECDSA/Ed25519/RSA anywhere on this path.
//!
//! **Why these tests can fail.** Every one asserts on a value produced by real ML-DSA over real bytes.
//! Break the seam and they go red:
//!   * sign under `EXTERNAL_CTX` and present as SYNTHYRION -> the escalation test's `SynthyrionVerified` never
//!     appears (this break was RUN; see the reproving log);
//!   * flip one byte of the signature before handing it over -> `BadSignature`;
//!   * sign over a DIFFERENT name than the one measured -> `NameMismatch`, refused before any crypto.
//!
//! None of these are observable from inside either crate: `synthyrion_mldsa` has no notion of admission, and
//! `synthyrion_admit` with a stubbed verifier would pass its own unit tests unchanged.

use synthyrion_admit::*;

/// A deterministic ML-DSA-87 keypair. `keygen_internal` takes the seed directly so the test needs no
/// entropy source and the same key is produced on every machine.
fn keypair(seed: u8) -> (Vec<u8>, Vec<u8>) {
    synthyrion_mldsa::keygen_internal(&[seed; 32])
}

/// Sign `name` under `ctx` with real ML-DSA-87. This is the crate on the far side of the seam doing the
/// only work `synthyrion_admit` cannot do for itself.
fn sign(sk: &[u8], name: &ContentName, ctx: &[u8]) -> Vec<u8> {
    synthyrion_mldsa::sign(sk, name, ctx, &[0x5A; 32]).expect("ML-DSA-87 signing must succeed")
}

const ARTIFACT: ContentName = [0x3C; 64];
const OTHER_ARTIFACT: ContentName = [0xC3; 64];

/// **The round trip, in the admitting direction.** Bytes are chosen here, signed by `synthyrion_mldsa`, and
/// the `Admission` that returns must carry the SAME name back out — not merely "something was admitted".
#[test]
fn a_real_ml_dsa_signature_crosses_the_seam_and_the_admission_names_what_went_in() {
    let (pk, sk) = keypair(11);
    let sig = sign(&sk, &ARTIFACT, ADMIT_CTX);

    // The far side agrees with itself before we ask the gate — so a failure below is attributable to
    // the SEAM rather than to a broken signer.
    assert!(synthyrion_mldsa::verify(&pk, &ARTIFACT, ADMIT_CTX, &sig),
        "precondition: synthyrion_mldsa must verify its own signature, else this test cannot attribute");

    let trust = TrustStore { synthyrion: &pk, external: &[] };
    let v = Verdict { name: ARTIFACT, public_key: &pk, signature: &sig, clean: true, not_after: Some(500) };

    match decide(ARTIFACT, Some(&v), &trust, 100) {
        Admission::SynthyrionVerified(s) => assert_eq!(s.name(), ARTIFACT,
            "the admission must carry back the exact name that was signed, not a name of its own"),
        other => panic!("a valid SYNTHYRION signature over the measured name must admit: {other:?}"),
    }
}

/// **THE ASSERTION THAT MATTERS.** An external attestor holds a real key and can produce real ML-DSA
/// signatures. It must not be able to spend one as SYNTHYRION's.
///
/// `synthyrion_mldsa` cannot know this is forbidden — to it, both are valid signatures under valid keys. The
/// separation exists only because `synthyrion_admit` passes a DIFFERENT `ctx`, and ML-DSA binds `ctx` into the
/// signed message. This test is the only place in the tree where that binding is exercised as an
/// authority boundary rather than as a crypto property.
#[test]
fn an_external_attestors_signature_cannot_be_replayed_as_synthyrions() {
    let (synthyrion_pk, _synthyrion_sk) = keypair(11);
    let (ext_pk, ext_sk) = keypair(22);

    // The external validator signs the SAME artifact, honestly, under its own context.
    let ext_sig = sign(&ext_sk, &ARTIFACT, EXTERNAL_CTX);

    // Presented normally, it is exactly what it is: a WARNED external attestation.
    let trust = TrustStore { synthyrion: &synthyrion_pk, external: &[(b"validator-x", &ext_pk)] };
    let honest = Verdict { name: ARTIFACT, public_key: &ext_pk, signature: &ext_sig, clean: true, not_after: None };
    match decide(ARTIFACT, Some(&honest), &trust, 0) {
        Admission::ExternallyAttested(w) => {
            assert_eq!(w.name(), ARTIFACT);
            assert_eq!(w.attestor(), b"validator-x",
                "a warning that names nobody is not a warning");
        }
        other => panic!("an honest external attestation must be ATTESTED, not {other:?}"),
    }

    // Now the escalation: the SAME signature bytes, presented while claiming SYNTHYRION's key. This is what an
    // attacker who compromised a validator would try.
    let escalation = Verdict { name: ARTIFACT, public_key: &synthyrion_pk, signature: &ext_sig, clean: true, not_after: None };
    let got = decide(ARTIFACT, Some(&escalation), &trust, 0);
    assert!(
        !matches!(got, Admission::SynthyrionVerified(_)),
        "CONTEXT SEPARATION FAILED: an EXTERNAL_CTX signature was spent as SYNTHYRION authority. \
         This is the whole reason synthyrion_admit passes two different context strings to synthyrion_mldsa. Got: {got:?}"
    );
    // **What it degrades to, and an OBSERVATION recorded rather than asserted away.** The escalation
    // does not reach SYNTHYRION authority — that is the security property and it holds. It lands instead on
    // `ExternallyAttested`, because `decide` sweeps the external list on the SIGNATURE and does not
    // require `Verdict::public_key` to be the key that verified. So `public_key` is a HINT, not an
    // authenticated claim: it only steers the terminal `BadSignature`/`UnknownAttestor` distinction.
    //
    // Measured here rather than assumed, and it is defensible — an attacker gains nothing by lying
    // about `public_key`, since the outcome is the one their real signature already earned, and the
    // WARNED path is strictly weaker than the SYNTHYRION path. It is written down because a future reader
    // will otherwise assume `public_key` was authenticated. See the reproving log for the decision.
    assert!(
        matches!(got, Admission::ExternallyAttested(ref w) if w.name() == ARTIFACT),
        "the escalation must degrade to the WARNED path it actually earned, carrying the same name: {got:?}"
    );

    // **The clean case, with the external validator NOT trusted.** Now nothing can rescue the
    // signature, and the context separation is the only thing standing between the attacker and SYNTHYRION
    // authority. This is the assertion with no fallback path to hide behind.
    let empty_trust = TrustStore { synthyrion: &synthyrion_pk, external: &[] };
    assert_eq!(
        decide(ARTIFACT, Some(&escalation), &empty_trust, 0),
        Admission::Refused(Refusal::BadSignature),
        "with no external validator trusted, an EXTERNAL_CTX signature presented under SYNTHYRION's key must \
         REFUSE. If this ever admits, ADMIT_CTX/EXTERNAL_CTX are not separating anything."
    );

    // And the reverse direction, so the separation is proved BOTH ways rather than in one.
    let (_, synthyrion_sk) = keypair(11);
    let synthyrion_sig = sign(&synthyrion_sk, &ARTIFACT, ADMIT_CTX);
    let downgrade = Verdict { name: ARTIFACT, public_key: &ext_pk, signature: &synthyrion_sig, clean: true, not_after: None };
    assert!(
        !matches!(decide(ARTIFACT, Some(&downgrade), &trust, 0), Admission::ExternallyAttested(_)),
        "an ADMIT_CTX signature must not verify under EXTERNAL_CTX either; separation must hold in \
         both directions or it is a one-way filter, not a domain"
    );
}

/// A signature that is REAL but over a different artifact. Refused before any cryptography runs, so the
/// investigation reads `NameMismatch` rather than a confusing crypto failure.
///
/// Without this the test file would pass against a `decide` that verified signatures but never checked
/// what they were about — the substitution attack the content name exists to stop.
#[test]
fn a_valid_signature_over_a_different_artifact_is_a_name_mismatch_not_an_admission() {
    let (pk, sk) = keypair(11);
    let sig = sign(&sk, &OTHER_ARTIFACT, ADMIT_CTX);
    assert!(synthyrion_mldsa::verify(&pk, &OTHER_ARTIFACT, ADMIT_CTX, &sig),
        "precondition: the signature is genuinely valid — over the WRONG artifact");

    let trust = TrustStore { synthyrion: &pk, external: &[] };
    let v = Verdict { name: OTHER_ARTIFACT, public_key: &pk, signature: &sig, clean: true, not_after: None };

    assert_eq!(decide(ARTIFACT, Some(&v), &trust, 0), Admission::Refused(Refusal::NameMismatch),
        "a cryptographically perfect verdict ABOUT SOMETHING ELSE must not admit this artifact");
}

/// One flipped bit in the signature, and the seam must report it. This is the direct falsifiability
/// check on the `bool` that carries the gate's entire authority: if `synthyrion_mldsa::verify` were stubbed to
/// `true`, this test — and only this test — turns red.
#[test]
fn a_tampered_signature_is_refused_which_proves_verify_is_actually_consulted() {
    let (pk, sk) = keypair(11);
    let mut sig = sign(&sk, &ARTIFACT, ADMIT_CTX);
    let last = sig.len() - 1;
    sig[last] ^= 0x01;

    assert!(!synthyrion_mldsa::verify(&pk, &ARTIFACT, ADMIT_CTX, &sig),
        "precondition: the far side must reject the tampered signature");

    let trust = TrustStore { synthyrion: &pk, external: &[] };
    let v = Verdict { name: ARTIFACT, public_key: &pk, signature: &sig, clean: true, not_after: None };
    assert_eq!(decide(ARTIFACT, Some(&v), &trust, 0), Admission::Refused(Refusal::BadSignature),
        "if this passes, synthyrion_admit is not consulting synthyrion_mldsa at all");
}

/// The lengths `synthyrion_admit` checks are `synthyrion_mldsa`'s OWN constants, not literals it keeps in step by
/// hand. A hard-coded length is a silent dependency — this project has already been bitten by one — so
/// the seam is asserted to be reading the far side's numbers.
#[test]
fn the_structural_lengths_the_gate_enforces_are_the_signers_own_constants() {
    let (pk, sk) = keypair(11);
    let sig = sign(&sk, &ARTIFACT, ADMIT_CTX);
    assert_eq!(pk.len(), synthyrion_mldsa::PK_LEN, "the key the signer produced must be the length it declares");
    assert_eq!(sig.len(), synthyrion_mldsa::SIG_LEN, "the signature the signer produced must be the length it declares");

    // A key one byte short of the declared length is Malformed — refused before any verification, so a
    // verifier is never handed input whose behaviour we would be guessing at.
    let short = &pk[..pk.len() - 1];
    let trust = TrustStore { synthyrion: &pk, external: &[] };
    let v = Verdict { name: ARTIFACT, public_key: short, signature: &sig, clean: true, not_after: None };
    assert_eq!(decide(ARTIFACT, Some(&v), &trust, 0), Admission::Refused(Refusal::Malformed));
}

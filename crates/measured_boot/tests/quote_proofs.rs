// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **Can this verifier ever say no?** — the measured-boot half of the 2026-08-07 root-of-trust work.
//!
//! `measured_boot` already refuses in two places and both are tested: [`unseal`] on
//! `current.0 != sealed.to_pcr`, and [`unseal_aead`] on the AEAD tag. Those are real refusals and
//! they are not what this file is about.
//!
//! What nothing checked is the **provenance of the measurement being compared**. `Pcr` is
//! `pub struct Pcr(pub Digest)`: the field is public, so a PCR need never have been measured at all.
//! A compromised stage does not have to defeat SHA-512 — it writes `Pcr(golden)` and skips the
//! measurement. Every existing test hands `measure_chain`'s honest output to the comparison, so
//! every existing test is blind to a quote that was simply asserted.
//!
//! [`verify_quote`] is the refusal, and these proofs require it to fire in the case that matters:
//! a software-measured quote whose digest is **byte-for-byte golden**. If that returns anything but
//! `NoHardwareRoot`, the verifier is admitting a value an attacker can write.
//!
//! [`unseal`]: measured_boot::unseal
//! [`unseal_aead`]: measured_boot::unseal_aead

use measured_boot::{
    measure_chain, verify_quote, Digest, Pcr, PcrSource, Quote, QuoteVerdict, Stage, DIGEST_LEN,
};

fn chain() -> Vec<Stage> {
    vec![
        Stage { name: "bootloader", image: b"uefi-rust-bootloader-v1".to_vec() },
        Stage { name: "kernel", image: b"synt-microkernel".to_vec() },
    ]
}

/// **THE REFUSAL, and the case the rest of the suite cannot see.** The digest is exactly golden.
/// The only thing wrong with it is that software produced it — which is precisely the situation of
/// a machine whose boot chain has been tampered with, since tampered software computes digests just
/// as competently as clean software does.
#[test]
fn a_software_measured_quote_is_refused_even_when_the_digest_is_exactly_golden() {
    let golden = measure_chain(&chain());
    let quote = Quote::software_measured(golden); // identical bytes, no hardware behind them

    assert_eq!(quote.pcr(), golden, "premise: the digest really does match golden");
    assert_eq!(
        verify_quote(&golden, &quote),
        QuoteVerdict::NoHardwareRoot,
        "a matching digest from an untrusted measurer is NOT weak evidence, it is no evidence"
    );
    assert!(!verify_quote(&golden, &quote).is_admitted());
}

/// The forged-quote case stated in the attacker's own terms: never measure anything, just write the
/// value in. `Pcr`'s public field makes this a one-liner, which is why the source has to be checked.
#[test]
fn a_pcr_written_directly_rather_than_measured_is_refused() {
    let golden = measure_chain(&chain());
    // the attacker never ran the chain; they copied the published golden bytes into the register
    let forged = Pcr(golden.0);
    assert_eq!(forged, golden, "premise: struct construction reproduces golden exactly");
    assert_eq!(verify_quote(&golden, &Quote::software_measured(forged)), QuoteVerdict::NoHardwareRoot);
}

/// The verifier is not simply "refuse everything": a hardware-rooted quote over the genuine chain is
/// admitted. Without this arm every assertion above is satisfied by a function returning
/// `NoHardwareRoot` unconditionally.
#[test]
fn a_hardware_rooted_quote_over_the_genuine_chain_is_admitted() {
    let golden = measure_chain(&chain());
    let verdict = verify_quote(&golden, &Quote::from_tpm(golden, "SHA-512"));
    assert_eq!(verdict, QuoteVerdict::Match);
    assert!(verdict.is_admitted());
}

/// …and a hardware-rooted quote over a TAMPERED chain is refused, distinctly from the no-anchor
/// case. Collapsing the two would leave an operator unable to tell a rootkit from a missing TPM.
#[test]
fn a_hardware_rooted_quote_over_a_tampered_chain_is_refused_distinctly() {
    let golden = measure_chain(&chain());
    let mut bad = chain();
    bad[1].image = b"synt-microkernel-BACKDOORED".to_vec();
    let tampered = measure_chain(&bad);
    assert_ne!(tampered, golden, "premise: the tamper moved the measurement");

    let verdict = verify_quote(&golden, &Quote::from_tpm(tampered, "SHA-512"));
    assert_eq!(verdict, QuoteVerdict::WrongMeasurement);
    assert!(!verdict.is_admitted());
    assert_ne!(
        verdict,
        QuoteVerdict::NoHardwareRoot,
        "tamper and no-anchor are different facts and must not collapse into one refusal"
    );
}

/// A single flipped bit anywhere in the register must be refused — the comparison must cover the
/// FULL 64-byte width, not a prefix. `synthyrion_ota`'s tier-4 proof once looped `0..31` over a 32-byte
/// digest and silently checked half of it while reporting success.
#[test]
fn every_single_bit_of_the_register_is_covered_by_the_comparison() {
    let golden = measure_chain(&chain());
    assert_eq!(DIGEST_LEN, 64, "the register is 64 bytes — SHA-512, at the project floor");

    let mut checked = 0usize;
    for i in 0..DIGEST_LEN {
        for bit in [0x01u8, 0x80] {
            let mut d: Digest = golden.0;
            d[i] ^= bit;
            assert_eq!(
                verify_quote(&golden, &Quote::from_tpm(Pcr(d), "SHA-512")),
                QuoteVerdict::WrongMeasurement,
                "a flipped bit at byte {i} was not noticed — the comparison does not cover it"
            );
            checked += 1;
        }
    }
    assert_eq!(checked, DIGEST_LEN * 2, "the sweep must cover every byte, twice");
}

/// Exactly one `PcrSource` is hardware-rooted and exactly one `QuoteVerdict` admits. A second of
/// either, added later, would widen the gate without a single assertion changing.
#[test]
fn exactly_one_source_is_evidence_and_exactly_one_verdict_admits() {
    let sources = [PcrSource::Tpm2Bank { bank: "SHA-512" }, PcrSource::SoftwareMeasured];
    assert_eq!(sources.iter().filter(|s| s.is_hardware_rooted()).count(), 1);

    let verdicts =
        [QuoteVerdict::Match, QuoteVerdict::WrongMeasurement, QuoteVerdict::NoHardwareRoot];
    assert_eq!(verdicts.iter().filter(|v| v.is_admitted()).count(), 1);

    // and the labels distinguish them, because an operator reads the label, not the discriminant
    assert_ne!(
        PcrSource::Tpm2Bank { bank: "SHA-512" }.label(),
        PcrSource::SoftwareMeasured.label()
    );
}

/// **KAT for the chain composition.** `measured_boot::hash` is already pinned to FIPS 180-4 in
/// `proofs.rs`, but the *composition* — `PCR <- H(PCR || m)` folded over the stages from an all-zero
/// genesis — is not. A same-width weakening of the fold, or an off-by-one in the concatenation
/// order, would leave every behavioural property intact: the chain would still link, still be
/// order-sensitive, still detect tampering. Only a vector distinguishes them.
///
/// Generated by an INDEPENDENT implementation (OpenSSL via Python), not by this crate. The same
/// generator reproduced the published FIPS 180-4 SHA-512 digests byte-for-byte.
#[test]
fn kat_measure_chain_matches_an_independently_generated_vector() {
    const EXPECTED: Digest = [
        0x12, 0x23, 0xF8, 0xE8, 0x22, 0x8A, 0x6B, 0xA6, 0x7F, 0x26, 0xB6, 0x9D, 0x09, 0x4D, 0x4D,
        0xCD, 0x51, 0x60, 0xCC, 0xAA, 0xA7, 0x1A, 0xAF, 0x28, 0xFE, 0xD9, 0xCD, 0x39, 0x4A, 0xC0,
        0x8A, 0x3A, 0xF3, 0xF5, 0x90, 0xAB, 0xC7, 0x75, 0xAC, 0xA6, 0x80, 0xC3, 0x10, 0x0E, 0x99,
        0xDC, 0x7A, 0x4A, 0xA9, 0x5C, 0x96, 0xE2, 0x52, 0x14, 0xAD, 0x3C, 0x38, 0x96, 0x07, 0xFC,
        0x7E, 0xE5, 0x13, 0x9A,
    ];
    let pcr = measure_chain(&[
        Stage { name: "one", image: b"stage-one-image".to_vec() },
        Stage { name: "two", image: b"stage-two-image".to_vec() },
    ]);
    assert_eq!(
        pcr.0, EXPECTED,
        "measure_chain no longer computes H(H(0||H(s1))||H(s2)) with SHA-512"
    );
}

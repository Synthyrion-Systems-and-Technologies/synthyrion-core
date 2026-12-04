// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_admit` **on the ordering authority** — validator plan stage 4.
//!
//! # The admission gate is the one log whose ORDER is the evidence
//!
//! This crate is *"the only place evidence becomes permission"*. What an investigation needs from it is
//! never a single verdict in isolation — it is the sequence: **was this blob refused, and then admitted
//! a moment later, and what happened in between, in some other log.** A per-log counter cannot answer
//! that. [`synthyrion_seqspine`] can, and this module is the edge.
//!
//! # Every refusal takes a position, and refusals are the majority
//!
//! [`decide`](crate::decide) returns [`Admission::Refused`] for seven distinct reasons and the
//! [`Default`] is refusal. A gate that only recorded its *admissions* would produce a stream in which a
//! thousand rejected forgeries and a quiet afternoon look the same. Both arms take a sequence here.
//!
//! # What is NOT digested, and why
//!
//! The content name **is** digested — it is a public, key-free measurement of the artifact, which is the
//! whole basis on which admission is possible. The attestor id and the signature are **not**: those are
//! the sink's content, and the spine carries order, not content. Rulings §12 — *publish the ROOT, keep
//! every LEAF private*.

use alloc::vec::Vec;

use synthyrion_seqspine::{ChainHash, Commitment, Entry, LogId, SeqSpine, Withheld};

use crate::{Admission, ContentName, Disposition, Origin, Refusal, TrustStore, Verdict};

/// The log this crate's records are filed under. Admission is a security decision.
pub const LOG: LogId = LogId::SECURITY;

/// Domain tag — see `synthyrion_diag::spine::CTX`.
pub const CTX: &[u8] = b"synt-admit/spine/v1";

/// The on-wire tag for a refusal reason. Exhaustive with no wildcard.
pub fn refusal_tag(r: Refusal) -> u8 {
    match r {
        Refusal::NoEvidence => 1,
        Refusal::BadSignature => 2,
        Refusal::NameMismatch => 3,
        Refusal::Malformed => 4,
        Refusal::UnknownAttestor => 5,
        Refusal::Expired => 6,
        Refusal::VerdictFailed => 7,
    }
}

/// The on-wire tag for an admission. The three arms are one byte apart and the refusal reason follows,
/// so *"refused, expired"* and *"refused, bad signature"* are different records rather than one.
pub fn admission_tag(a: &Admission) -> (u8, u8) {
    match a {
        Admission::SynthyrionVerified(_) => (1, 0),
        Admission::ExternallyAttested(_) => (2, 0),
        Admission::Refused(r) => (3, refusal_tag(*r)),
    }
}

/// The on-wire tag for what the loader was actually told to do. Exhaustive with no wildcard, because a
/// disposition this encoding did not know about would digest as `0` — and `0` next to `RunFirstParty`
/// is the difference between a record and a lie.
pub fn disposition_tag(d: &Disposition) -> u8 {
    match d {
        Disposition::RunFirstParty => 1,
        Disposition::BlockAndAnalyse(_) => 2,
        Disposition::RunSandboxed => 3,
        Disposition::RunSandboxedWarned(_) => 4,
        Disposition::Refuse(_) => 5,
    }
}

/// The on-wire tag for the provenance the caller asserted.
pub fn origin_tag(o: Origin) -> u8 {
    match o {
        Origin::SynthyrionFirstParty => 1,
        Origin::ThirdParty => 2,
    }
}

/// SHA-512 over a fixed-width, domain-separated encoding of one admission decision.
pub fn digest(observed: &ContentName, a: &Admission) -> ChainHash {
    let (arm, reason) = admission_tag(a);
    let mut b = Vec::with_capacity(CTX.len() + 66);
    b.extend_from_slice(CTX);
    b.extend_from_slice(observed);
    b.push(arm);
    b.push(reason);
    synthyrion_seqspine::chain_hash(&b)
}

/// SHA-512 over the full gate outcome: provenance, name, and the disposition the loader received.
pub fn disposition_digest(origin: Origin, observed: &ContentName, d: &Disposition) -> ChainHash {
    let mut b = Vec::with_capacity(CTX.len() + 67);
    b.extend_from_slice(CTX);
    b.push(origin_tag(origin));
    b.extend_from_slice(observed);
    b.push(disposition_tag(d));
    synthyrion_seqspine::chain_hash(&b)
}

/// Decide an admission **and take its position in the global order**, in one call.
///
/// `withhold` is the content lane only. **The sequence is taken either way**, so an admission gate
/// running with content retention off still produces a stream on which the order of its decisions —
/// including every refusal — is provable.
pub fn decide_sequenced(
    spine: &mut SeqSpine,
    withhold: Option<Withheld>,
    observed: ContentName,
    verdict: Option<&Verdict<'_>>,
    trust: &TrustStore<'_>,
    now: u64,
) -> (Admission, Option<Entry>) {
    let a = crate::decide(observed, verdict, trust, now);
    let c = Commitment::for_record(digest(&observed, &a), withhold);
    (a, spine.issue(LOG, c))
}

/// The whole gate — measure, decide, disposition — **and its position**, in one call.
///
/// Takes ONE position rather than two. [`crate::admit`] exists so a caller cannot obtain an admission
/// for one artifact and a disposition for another; issuing a separate sequence for each half would
/// reintroduce exactly that separation inside the ledger, where a reader could pair them wrongly.
pub fn admit_sequenced(
    spine: &mut SeqSpine,
    withhold: Option<Withheld>,
    origin: Origin,
    observed: ContentName,
    verdict: Option<&Verdict<'_>>,
    trust: &TrustStore<'_>,
    now: u64,
) -> (Disposition, Option<Entry>) {
    let d = crate::admit(origin, observed, verdict, trust, now);
    let c = Commitment::for_record(disposition_digest(origin, &observed, &d), withhold);
    (d, spine.issue(LOG, c))
}

#[cfg(test)]
mod tests {
    use super::*;
    use synthyrion_seqspine::{verify_order, Origin as SpineOrigin};
    // Needed only by the two anchored tests at the foot of this module, which must build an
    // admission on EVERY arm — a differential over the arm cannot be written with one variant.
    use crate::{SynthyrionSignature, ExternalWitness};

    fn empty_trust() -> TrustStore<'static> {
        TrustStore { synthyrion: &[], external: &[] }
    }

    #[test]
    fn a_refusal_takes_a_position_and_names_its_reason_in_the_digest() {
        let mut spine = SeqSpine::new(1);
        let name: ContentName = [7u8; 64];
        let (a, e) = decide_sequenced(&mut spine, None, name, None, &empty_trust(), 0);
        assert_eq!(a, Admission::Refused(Refusal::NoEvidence));
        let e = e.expect("sequence space");
        assert_eq!(e.log, LOG);
        // Two refusals of the same artifact for DIFFERENT reasons must not be the same record.
        assert_ne!(
            digest(&name, &Admission::Refused(Refusal::NoEvidence)),
            digest(&name, &Admission::Refused(Refusal::Expired))
        );
    }

    #[test]
    fn the_disposition_digest_separates_provenance() {
        let name: ContentName = [3u8; 64];
        let d = Disposition::Refuse(Refusal::NoEvidence);
        assert_ne!(
            disposition_digest(Origin::SynthyrionFirstParty, &name, &d),
            disposition_digest(Origin::ThirdParty, &name, &d)
        );
    }

    #[test]
    fn the_content_free_lane_still_orders() {
        let mut spine = SeqSpine::new(2);
        let trust = empty_trust();
        let mut out = Vec::new();
        for i in 0..7u8 {
            let (_, e) = decide_sequenced(
                &mut spine,
                Some(Withheld::SealedToOther),
                [i; 64],
                None,
                &trust,
                0,
            );
            out.push(e.expect("sequence space"));
        }
        let r = verify_order(SpineOrigin::Genesis { spine: 2 }, &out);
        assert!(r.ok(), "{:?}", r.faults);
        assert_eq!(r.retained, 0, "not one byte of admission content was kept");
        assert_eq!(r.withheld_permille(), 1000);
    }

    // ────────────────────────────────────────────────────────────────────────────────────────────
    // WHAT THE TWO TESTS ABOVE ACTUALLY BIND. Measured 2026-08-22, not theorised.
    //
    // Each line of both preimages was deleted in turn and the whole `synthyrion_admit` suite re-run with
    // `--no-fail-fast`. The result:
    //
    //     digest              CTX  BLIND | observed BLIND | arm      BLIND | reason      caught
    //     disposition_digest  CTX  BLIND | origin caught  | observed BLIND | disposition BLIND
    //
    // Six of eight fields green with the field deleted from the hash. `digest` could stop committing
    // to WHICH ARTIFACT and to whether the verdict was `SynthyrionVerified`, `ExternallyAttested` or
    // `Refused`; `disposition_digest` could stop committing to the artifact and to whether the
    // loader was told `RunFirstParty` or `Refuse` — and every test here would still pass.
    //
    // The cause is exact and it is not carelessness. A DIFFERENTIAL test proves a digest is
    // sensitive to PRECISELY the field it varies and says nothing whatever about the others:
    // `a_refusal_takes_a_position_and_names_its_reason_in_the_digest` varies only `Refusal`, and
    // `the_disposition_digest_separates_provenance` varies only `Origin`. Both names are accurate.
    // Neither is what a reader takes from them, because the digest is only ever compared against
    // ANOTHER CALL TO ITSELF — and a comparison whose two sides come from one source is satisfied by
    // any deterministic function of any SUBSET of the fields. Delete a field and both sides move
    // together.
    //
    // Both tests are kept exactly as they were: each is a true statement and each is the only thing
    // in the crate that pins its own field. The two below add what neither could — an anchor OUTSIDE
    // the structure, and the remaining differentials.
    // ────────────────────────────────────────────────────────────────────────────────────────────

    /// SHA-512("abc"), FIPS 180-4's published example value, **as bytes**.
    ///
    /// Deliberately a byte array and not a hex string: there is then no `hex`, no `format!` and no
    /// `.replace` standing between the standard's value and the assertion. The estate has already
    /// shipped one anchor polluted with 32 spaces from a `\`-continued literal across a CRLF line
    /// ending, which passed only because an incidental `.replace(' ', "")` sat beside it. Strip
    /// every helper from around this constant — there are none to strip.
    const FIPS_180_4_SHA512_ABC: [u8; 64] = [
        0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba, 0xcc, 0x41, 0x73, 0x49, 0xae, 0x20, 0x41,
        0x31, 0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2, 0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55,
        0xd3, 0x9a, 0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8, 0x36, 0xba, 0x3c, 0x23, 0xa3,
        0xfe, 0xeb, 0xbd, 0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e, 0x2a, 0x9a, 0xc9, 0x4f,
        0xa5, 0x4c, 0xa4, 0x9f,
    ];

    /// **Every field of `digest` is bound, and the layout is anchored outside this crate.**
    ///
    /// * **(a) EXTERNAL ANCHOR.** `chain_hash` is FIPS 180-4 SHA-512. Nothing in this tree produced
    ///   the constant, so a wrong implementation cannot be quietly corrected into agreement with it.
    /// * **(b) STRUCTURAL, over a preimage assembled HERE.** The domain tag is spelled out rather
    ///   than read from `CTX`, so this pins the tag string too. This clause — and only this clause —
    ///   can see the domain tag disappear, because every differential in the crate varies a field
    ///   *inside* the tag's scope.
    /// * **(c) THE REMAINING DIFFERENTIALS.** `observed` and the admission ARM, which nothing
    ///   asserted. The arm matters most: `SynthyrionVerified` and `Refused` are the two ends of this
    ///   gate's whole vocabulary, and until now the spine could have recorded them identically.
    #[test]
    fn every_field_of_the_admission_digest_is_bound_by_an_externally_anchored_layout() {
        // (a)
        assert_eq!(
            synthyrion_seqspine::chain_hash(b"abc"),
            FIPS_180_4_SHA512_ABC,
            "`synthyrion_seqspine::chain_hash` is not FIPS 180-4 SHA-512"
        );

        // (b)
        let name: ContentName = [0x5A; 64];
        let a = Admission::Refused(Refusal::Expired);
        let mut m = Vec::new();
        m.extend_from_slice(b"synt-admit/spine/v1"); // CTX, spelled out deliberately
        m.extend_from_slice(&name);
        m.push(3); // arm: Refused
        m.push(6); // reason: Expired
        assert_eq!(
            digest(&name, &a),
            synthyrion_seqspine::chain_hash(&m),
            "the admission digest is NOT SHA-512 over CTX-observed-arm-reason"
        );

        // (c) the differentials nothing had: the ARTIFACT, and the ARM.
        let other: ContentName = [0xA5; 64];
        assert_ne!(
            digest(&name, &a),
            digest(&other, &a),
            "the same verdict about two DIFFERENT artifacts is one record — `observed` is unbound"
        );
        let verified = Admission::SynthyrionVerified(SynthyrionSignature { name });
        let attested = Admission::ExternallyAttested(ExternalWitness {
            name,
            attestor: alloc::vec![0xEE],
        });
        assert_ne!(
            digest(&name, &verified),
            digest(&name, &a),
            "`SynthyrionVerified` and `Refused` digest alike — the admission ARM is unbound"
        );
        assert_ne!(
            digest(&name, &verified),
            digest(&name, &attested),
            "`SynthyrionVerified` and `ExternallyAttested` digest alike — the admission ARM is unbound"
        );
    }

    /// **Every field of `disposition_digest` is bound, and the layout is anchored outside this
    /// crate.** Same three clauses as its sibling above; the field that had nothing at all is the
    /// DISPOSITION — what the loader was actually told to do.
    #[test]
    fn every_field_of_the_disposition_digest_is_bound_by_an_externally_anchored_layout() {
        // (a) is asserted in the sibling test and is not repeated: one FIPS clause per crate is the
        // anchor; repeating it would inflate the count without adding a proposition.

        // (b)
        let name: ContentName = [0x11; 64];
        let d = Disposition::RunFirstParty;
        let mut m = Vec::new();
        m.extend_from_slice(b"synt-admit/spine/v1"); // CTX, spelled out deliberately
        m.push(1); // origin: SynthyrionFirstParty
        m.extend_from_slice(&name);
        m.push(1); // disposition: RunFirstParty
        assert_eq!(
            disposition_digest(Origin::SynthyrionFirstParty, &name, &d),
            synthyrion_seqspine::chain_hash(&m),
            "the disposition digest is NOT SHA-512 over CTX-origin-observed-disposition"
        );

        // (c) the differentials nothing had.
        let other: ContentName = [0x22; 64];
        assert_ne!(
            disposition_digest(Origin::SynthyrionFirstParty, &name, &d),
            disposition_digest(Origin::SynthyrionFirstParty, &other, &d),
            "the same disposition over two DIFFERENT artifacts is one record — `observed` is unbound"
        );
        // RUN and REFUSE must not be the same record. This is the pair the gate exists to separate.
        assert_ne!(
            disposition_digest(Origin::SynthyrionFirstParty, &name, &Disposition::RunFirstParty),
            disposition_digest(
                Origin::SynthyrionFirstParty,
                &name,
                &Disposition::Refuse(Refusal::NoEvidence)
            ),
            "`RunFirstParty` and `Refuse` digest alike — the DISPOSITION is unbound"
        );
        assert_ne!(
            disposition_digest(Origin::ThirdParty, &name, &Disposition::RunSandboxed),
            disposition_digest(Origin::ThirdParty, &name, &Disposition::RunFirstParty),
            "`RunSandboxed` and `RunFirstParty` digest alike — the DISPOSITION is unbound"
        );
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Admission for an image the caller did not name** — the half of the gate a bare [`decide`] cannot
//! provide, and the one a program loader needs.
//!
//! # The gap this closes, stated as a defect rather than as a feature
//!
//! [`crate::decide`] and [`crate::admit`] both take `observed: ContentName` **as a parameter**. That is
//! correct for what they are — they decide about a name — but it means the artifact's identity arrives
//! from the caller, and a caller holding bytes off a disk has to compute that name itself before it can
//! ask. Every loader that does so is a second implementation of the naming rule, and two
//! implementations of a naming rule is precisely the substitution hazard [`crate::Refusal::NameMismatch`]
//! exists to stop: a loader that measured the wrong thing would present a self-consistent
//! `(observed, Verdict.name)` pair and the gate would agree with it.
//!
//! Worse, and this is the shape actually found in this tree on 2026-09-08: the only production caller
//! that ever produced an [`synthyrion_appreg::Admitted`] for a ring-3 process minted it from two booleans
//! typed at the call site (`Admitted::from_disposition(true, true)`), because no function existed that
//! turned BYTES into a disposition. The token was real; what it recorded was a decision nobody made.
//!
//! # What this module adds
//!
//! [`admit_image`] takes the artifact's BYTES and measures them itself, with
//! `synthyrion_appblob::content_name` — the unkeyed, length-prefixed, domain-separated SHA-512 that
//! [`crate::ContentName`]'s own doc names as its definition. The caller cannot state a name, so it
//! cannot state a wrong one. Everything after the measurement is the existing gate, unchanged and
//! called rather than re-implemented.
//!
//! # What it deliberately does NOT do
//!
//! * It does not choose an [`crate::Origin`]. Origin is provenance and comes from the channel the bytes
//!   arrived on; a function handed only the bytes has no business deciding it (crate docs, ruling 2).
//! * It does not execute anything, and it does not construct an [`synthyrion_appreg::Admitted`]. The caller
//!   does that from [`ImageAdmission::disposition`], because the loader is the thing that has to be
//!   able to ignore a refusal for us to notice that it did.
//! * It does not accept a `clean: false` verdict path, a `not_after`, or an external attestor by
//!   convenience default: those are all still expressed through [`crate::Verdict`] and
//!   [`crate::TrustStore`] by the caller. See [`admit_image_verdict`], which takes a full verdict; the
//!   plain [`admit_image`] is the common case written on top of it.

use crate::{admit, decide, Admission, ContentName, Disposition, Origin, TrustStore, Verdict};

/// The result of measuring an image and putting it to the gate.
///
/// Carries the measured name so the caller can log it, compare it against a manifest, or refuse for a
/// reason of its own — **without being able to substitute it**, because the admission and the
/// disposition inside were both computed from this same value before the caller ever saw it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImageAdmission {
    /// The name this gate MEASURED from the bytes. Not a name anybody claimed.
    pub name: ContentName,
    /// The reasoning.
    pub admission: Admission,
    /// What the loader must do. This is the value with teeth.
    pub disposition: Disposition,
}

impl ImageAdmission {
    /// Whether the loader may execute the image at all. Delegates to [`Disposition::runs`] rather than
    /// re-deciding, so a new disposition variant breaks in one place.
    pub fn runs(&self) -> bool {
        self.disposition.runs()
    }

    /// Whether execution must be confined.
    pub fn requires_sandbox(&self) -> bool {
        self.disposition.requires_sandbox()
    }
}

/// Measure `image` as the single segment `segment_id` of application `app_id`, then decide.
///
/// `signature` is the DETACHED ML-DSA-87 signature over the measured content name under
/// [`crate::ADMIT_CTX`] (SYNTHYRION's own) or [`crate::EXTERNAL_CTX`] (an attestor's). `None` — no signature
/// present at all — is the [`crate::Refusal::NoEvidence`] path, and it is spelled as an `Option` rather
/// than an empty slice so "the file was missing" cannot be silently re-read as "the file was empty",
/// which `decide` would report as `Malformed`. Both refuse; they are different operational stories.
///
/// The presented `public_key` is `trust.synthyrion`: this entry point is for artifacts SYNTHYRION itself signed.
/// A caller admitting an externally-attested artifact must build the [`Verdict`] itself and use
/// [`admit_image_verdict`], because the attestor's key is *the thing being presented* and defaulting it
/// would be this function choosing whom to trust.
///
/// # The single-segment shape is stated, not assumed
///
/// `synthyrion_appblob::content_name` commits to the segment COUNT and to each segment's id and LENGTH before
/// its bytes, so a one-segment name and a two-segment name of the same concatenated bytes are different
/// names. A loader that later grows to multi-segment images must therefore name them with
/// [`admit_image_verdict`] and its own `content_name` call — it cannot reach the same value through
/// here, which is the correct outcome and not a limitation to work around.
pub fn admit_image(
    origin: Origin,
    app_id: u64,
    segment_id: u64,
    image: &[u8],
    signature: Option<&[u8]>,
    trust: &TrustStore<'_>,
    now: u64,
) -> ImageAdmission {
    let name = measure(app_id, segment_id, image);
    let Some(sig) = signature else {
        // No evidence — put it to the gate as such rather than short-circuiting, so first-party
        // origin still yields BlockAndAnalyse (a tamper question) and not a bare refusal.
        let admission = decide(name, None, trust, now);
        let disposition = admission.disposition(origin, name);
        return ImageAdmission { name, admission, disposition };
    };
    let verdict = Verdict {
        name,
        public_key: trust.synthyrion,
        signature: sig,
        clean: true,
        not_after: None,
    };
    let admission = decide(name, Some(&verdict), trust, now);
    let disposition = admission.disposition(origin, name);
    ImageAdmission { name, admission, disposition }
}

/// The general form: measure the image, then decide against a [`Verdict`] the caller supplies.
///
/// The verdict is passed to [`decide`] **exactly as given** - including its `name` field, which must
/// therefore EQUAL the measurement or the artifact is refused [`crate::Refusal::NameMismatch`]. The
/// caller supplies the evidence; this function supplies the subject.
///
/// # This paragraph is here because the first version of this function was wrong, and a planted probe is what said so
///
/// It originally rebound the verdict's name to the measurement (`Verdict { name, ..verdict.clone() }`)
/// and its doc claimed that was what stopped a verdict about another artifact. **It was not**, and the
/// test that was supposed to prove it passed under a probe that removed the rebinding entirely - the
/// refusal was coming from [`decide`]'s own `v.name != observed` check the whole time, which this
/// function had not removed and could not improve on.
///
/// Worse, the rebinding was a WIDENING, not a narrowing: it made a verdict whose `name` field was
/// arbitrary acceptable so long as the signature happened to be over the measured name. It is removed
/// rather than re-documented. What this function actually contributes is the half [`decide`] cannot do
/// for itself - **`observed` is MEASURED from the bytes here, so the caller cannot choose the subject
/// of the decision** - and that is now the only claim it makes.
pub fn admit_image_verdict(
    origin: Origin,
    app_id: u64,
    segment_id: u64,
    image: &[u8],
    verdict: &Verdict<'_>,
    trust: &TrustStore<'_>,
    now: u64,
) -> ImageAdmission {
    let name = measure(app_id, segment_id, image);
    let admission = decide(name, Some(verdict), trust, now);
    let disposition = admission.disposition(origin, name);
    ImageAdmission { name, admission, disposition }
}

/// The naming rule, in ONE place in this crate.
///
/// Both entry points above route through here so they cannot drift, and so a reader looking for "what
/// does SYNTHYRION consider this image to be called" finds exactly one answer.
pub fn measure(app_id: u64, segment_id: u64, image: &[u8]) -> ContentName {
    crate::content_name(app_id, &[(segment_id, image)])
}

/// **Measure, decide, and MINT** — the only way, from bytes, to the value an `synthyrion_appreg::Admitted` is
/// made of.
///
/// Identical to [`admit_image_disposition`] in what it decides (it calls [`crate::admit_granting`] over
/// the same measured name and the same verdict shape), and additionally returns the
/// [`crate::AdmissionGrant`] that exists only when the disposition RUNS. The disposition and the grant
/// are computed from ONE [`crate::decide`] call, so a caller cannot hold a grant for one decision and a
/// disposition from another.
///
/// Added 2026-09-13 (lane KERNEL7) to replace the kernel's and `synthyrion_griddisco`'s
/// `Admitted::from_disposition(d.runs(), d.requires_sandbox())`, whose two booleans any crate could
/// type without deciding anything.
pub fn admit_image_granting(
    origin: Origin,
    app_id: u64,
    segment_id: u64,
    image: &[u8],
    signature: Option<&[u8]>,
    trust: &TrustStore<'_>,
    now: u64,
) -> (Disposition, Option<crate::AdmissionGrant>) {
    let name = measure(app_id, segment_id, image);
    // KERNEL8: the grant records the (app id, segment id) the name was MEASURED from, so a consumer holding
    // bytes can recompute the name and refuse bytes that are not the ones admitted.
    let subject = Some((app_id, segment_id));
    match signature {
        None => crate::grant_subject(origin, name, None, trust, now, subject),
        Some(sig) => {
            let verdict = Verdict {
                name,
                public_key: trust.synthyrion,
                signature: sig,
                clean: true,
                not_after: None,
            };
            crate::grant_subject(origin, name, Some(&verdict), trust, now, subject)
        }
    }
}

/// [`admit_image_granting`] against a [`Verdict`] the caller supplies (a presented key, an external
/// attestor, a `clean` flag, a window) — the minting form of [`admit_image_verdict`]. The subject is still
/// MEASURED here, so the grant names bytes and the ids they were measured under, never a caller's claim.
/// `verdict: None` is the `NoEvidence` path. Added 2026-09-13 (KERNEL8) so `crates/kernel`'s boot manifest,
/// which carries per-component keys and flags, mints subject-bound grants too.
pub fn admit_image_verdict_granting(
    origin: Origin,
    app_id: u64,
    segment_id: u64,
    image: &[u8],
    verdict: Option<&Verdict<'_>>,
    trust: &TrustStore<'_>,
    now: u64,
) -> (Disposition, Option<crate::AdmissionGrant>) {
    let name = measure(app_id, segment_id, image);
    crate::grant_subject(origin, name, verdict, trust, now, Some((app_id, segment_id)))
}

/// The one-line convenience the loader in a kernel actually wants: measure, decide, and return the
/// disposition only.
///
/// Named `..._disposition` rather than `admit_bytes` because the value it returns is the one with
/// teeth, and a caller reading the call site should see which of the two halves it is getting.
pub fn admit_image_disposition(
    origin: Origin,
    app_id: u64,
    segment_id: u64,
    image: &[u8],
    signature: Option<&[u8]>,
    trust: &TrustStore<'_>,
    now: u64,
) -> Disposition {
    // Deliberately expressed via the crate's existing `admit` (measure -> decide -> disposition in one
    // call) rather than by reaching into `admit_image`'s struct, so there is one composition order in
    // this crate and not two.
    let name = measure(app_id, segment_id, image);
    match signature {
        None => admit(origin, name, None, trust, now),
        Some(sig) => {
            let verdict = Verdict {
                name,
                public_key: trust.synthyrion,
                signature: sig,
                clean: true,
                not_after: None,
            };
            admit(origin, name, Some(&verdict), trust, now)
        }
    }
}

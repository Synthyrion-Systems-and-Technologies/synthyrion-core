// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A RELEASE SET** — one ML-DSA-87 signature by SYNTHYRION over an ordered list of content names, admitted
//! one member at a time (lane KERN8, 2026-09-23; owner decision #20a, option **A1**).
//!
//! # Why this exists — measured, not argued
//!
//! The boot manifest carried FOUR ML-DSA-87 signatures, one per boot component, each 4,627 B. The
//! disk-slot kernel image has a hardware ceiling (the RTL8168 TX descriptor at `0x85000`), and two of its
//! five configurations (`(none)`, `psk_legacy`) sit **3,232 B** past it (`SLOT_BUDGET_BASELINE.tsv`,
//! re-measured by KERN7 2026-09-22). One signature over all four names instead of four signatures frees
//! 3 × 4,627 = **13,881 B**. the owner, 2026-09-17: *"do a2 and then a1"* — A1 done properly, with its own
//! proof campaign, because it touches this gate.
//!
//! # The security property, stated so it can be checked
//!
//! A per-name verdict is SYNTHYRION saying *"this name"*. A set verdict is SYNTHYRION saying *"exactly these names"*.
//! For a member `observed` the two carry the SAME evidence: a valid set signature means SYNTHYRION's key signed
//! a statement that includes `observed`, under a context used for nothing else. What the set form must
//! NOT do, and each is a test in `tests/release_set.rs`:
//!
//!   * **admit a non-member** — membership is checked against the SIGNED list, so a name SYNTHYRION never
//!     listed is [`Refusal::NameMismatch`], exactly as a per-name verdict about another artifact is;
//!   * **be replayable across forms** — the set is signed under [`ADMIT_SET_CTX`], never [`ADMIT_CTX`], so a
//!     set signature does not verify as a single-name verdict (not even over a one-member set whose digest
//!     a forger might hope collides in shape with a name) and a single-name signature does not verify as a
//!     set;
//!   * **let the list be edited** — the digest commits to the label, the COUNT and every name in ORDER, so
//!     adding, dropping, duplicating or re-ordering a member changes what must have been signed;
//!   * **accept an outside attestor** — a release set is SYNTHYRION's own release statement. There is NO external
//!     arm: an attestor's key is refused ([`Refusal::UnknownAttestor`], or [`Refusal::BadSignature`] when
//!     the presented key is one the store knows). External validators keep the per-name
//!     [`crate::EXTERNAL_CTX`] path, unchanged.
//!
//! Everything else — `clean`, the validity window, the structural refusals, the origin table, the anchor
//! registry and the privilege rule — is the gate's existing behaviour, and the grant is minted by the SAME
//! [`crate::grant_decided`] the per-name path uses, so there is one mint and not two.
//!
//! # What changed in the gate's contract, and what did not
//!
//! ADDITIVE. [`crate::decide`], [`crate::admit`], [`crate::admit_granting`] and every function in
//! [`crate::image`] are unchanged in signature and behaviour; the only edit to `lib.rs` moved the mint's
//! tail into [`crate::grant_decided`] verbatim. What is NEW is that an [`Admission::SynthyrionVerified`] can now
//! be earned by set membership. Its [`crate::SynthyrionSignature::name`] is then the MEMBER admitted (the name the
//! admission is about), not the set digest the signature bytes were computed over — recorded here so a
//! reader of that field knows which it holds.

use alloc::vec::Vec;

use crate::{Admission, AdmissionGrant, SynthyrionSignature, ContentName, Disposition, Origin, Refusal, TrustStore};

/// Domain separator for a release-set signature. **Distinct from [`crate::ADMIT_CTX`] and
/// [`crate::EXTERNAL_CTX`]**: that disjointness is what stops a set signature being presented as a
/// single-name verdict, or the reverse. Proven both ways in `tests/release_set.rs`.
pub const ADMIT_SET_CTX: &[u8] = b"synt-admit/release-set-v1";

/// Domain label hashed ahead of the list, so a set digest can never equal a SHA-512 computed over the same
/// bytes for another purpose in this OS — in particular never a [`crate::content_name`], which is
/// labelled [`crate::CONTENT_NAME_LABEL`].
pub const SET_DIGEST_LABEL: &[u8] = b"synt-admit/release-set-digest-v1";

/// The most names one set may carry. The boot manifest needs 4. A bound exists so a hostile list cannot
/// make the membership and duplicate scans below arbitrarily long; anything larger is [`Refusal::Malformed`].
pub const MAX_SET_NAMES: usize = 64;

/// **The message a release set's signature is over**: SHA-512 of the label, the member COUNT
/// (little-endian `u64`), then every name in order. Names are fixed-width, so with the count committed
/// the encoding is injective over lists: no two different lists share an input.
pub fn set_digest(names: &[ContentName]) -> [u8; 64] {
    let mut m: Vec<u8> = Vec::with_capacity(SET_DIGEST_LABEL.len() + 8 + names.len() * 64);
    m.extend_from_slice(SET_DIGEST_LABEL);
    m.extend_from_slice(&(names.len() as u64).to_le_bytes());
    for n in names {
        m.extend_from_slice(n);
    }
    synthyrion_crypto::sha512::sha512(&m)
}

/// SYNTHYRION's signed statement about a whole release: the evidence a caller presents to [`decide_set`].
/// Like [`crate::Verdict`], every field is data the caller obtained elsewhere — **an input, not an
/// authority**; only [`decide_set`] verifying the signature turns it into an admission.
#[derive(Clone, Debug)]
pub struct SetVerdict<'a> {
    /// The ordered list of content names the signature covers. The observed name must be ONE OF THEM.
    pub names: &'a [ContentName],
    /// The signer's ML-DSA-87 public key.
    pub public_key: &'a [u8],
    /// ONE ML-DSA-87 signature over [`set_digest`]`(names)` under [`ADMIT_SET_CTX`].
    pub signature: &'a [u8],
    /// Whether the suite's verdict on the RELEASE was clean. A signed failing release admits nothing.
    pub clean: bool,
    /// Validity window end (inclusive), as [`crate::Verdict::not_after`].
    pub not_after: Option<u64>,
}

/// **THE GATE, over a release set.** Decide whether `observed` may run because SYNTHYRION signed a set that
/// lists it. Shaped exactly as [`crate::decide`]: a refusal with one carve-out, and no trailing admit.
pub fn decide_set(observed: ContentName, verdict: Option<&SetVerdict<'_>>, trust: &TrustStore<'_>, now: u64) -> Admission {
    decide_set_keyed(observed, verdict, trust, now).0
}

/// [`decide_set`]'s body, additionally returning the TRUSTED key the signature verified under — `Some`
/// exactly when the admission is not a refusal, and always `trust.synthyrion`, never the presented key.
fn decide_set_keyed<'t>(
    observed: ContentName,
    verdict: Option<&SetVerdict<'_>>,
    trust: &TrustStore<'t>,
    now: u64,
) -> (Admission, Option<&'t [u8]>) {
    // ── The default. ─────────────────────────────────────────────────────────────────────────────
    let Some(v) = verdict else {
        return (Admission::Refused(Refusal::NoEvidence), None);
    };

    // Structural sanity BEFORE any cryptography — the same lengths `decide` refuses, plus the list's own
    // shape. An empty set vouches for nothing; an oversized one is a scan a hostile input chose; a
    // DUPLICATED member is a non-canonical list, refused rather than "deduplicated", because a parser that
    // repairs its input decides what the input meant.
    if v.public_key.len() != synthyrion_mldsa::PK_LEN || v.signature.len() != synthyrion_mldsa::SIG_LEN {
        return (Admission::Refused(Refusal::Malformed), None);
    }
    if v.names.is_empty() || v.names.len() > MAX_SET_NAMES {
        return (Admission::Refused(Refusal::Malformed), None);
    }
    for (i, a) in v.names.iter().enumerate() {
        if v.names[..i].contains(a) {
            return (Admission::Refused(Refusal::Malformed), None);
        }
    }

    // MEMBERSHIP — the set form of the substitution check, done before the signature for the same reason
    // `decide` compares names first: a valid release that does not list this artifact is reported as
    // NameMismatch, never allowed to reach the crypto and confuse the investigation.
    if !v.names.contains(&observed) {
        return (Admission::Refused(Refusal::NameMismatch), None);
    }

    if !v.clean {
        return (Admission::Refused(Refusal::VerdictFailed), None);
    }
    if let Some(deadline) = v.not_after {
        if now > deadline {
            return (Admission::Refused(Refusal::Expired), None);
        }
    }

    // ── The one carve-out: SYNTHYRION's own key, over the digest of the WHOLE list, under the SET context. ─
    if trust.synthyrion.len() == synthyrion_mldsa::PK_LEN
        && synthyrion_mldsa::verify(trust.synthyrion, &set_digest(v.names), ADMIT_SET_CTX, v.signature)
    {
        return (Admission::SynthyrionVerified(SynthyrionSignature { name: observed }), Some(trust.synthyrion));
    }

    // ── Terminal. No external arm: a release set is SYNTHYRION's statement alone (module docs). ─────────────
    let known = trust.synthyrion == v.public_key || trust.external.iter().any(|(_, pk)| *pk == v.public_key);
    (Admission::Refused(if known { Refusal::BadSignature } else { Refusal::UnknownAttestor }), None)
}

/// The whole gate over a release set in one call: decide → disposition. The set form of [`crate::admit`].
pub fn admit_set(
    origin: Origin,
    observed: ContentName,
    verdict: Option<&SetVerdict<'_>>,
    trust: &TrustStore<'_>,
    now: u64,
) -> Disposition {
    decide_set(observed, verdict, trust, now).disposition(origin, observed)
}

/// **Measure, decide over a release set, and MINT** — the set form of
/// [`crate::image::admit_image_verdict_granting`]. `image` is measured HERE as the single segment
/// `segment_id` of `app_id`, so the caller cannot state the member it wants admitted; the grant records
/// that subject. Minted by [`crate::grant_decided`], the one mint the per-name path also uses: a grant
/// exists IFF the disposition runs, under a registered anchor entitled to the privilege.
pub fn admit_image_set_granting(
    origin: Origin,
    app_id: u64,
    segment_id: u64,
    image: &[u8],
    verdict: Option<&SetVerdict<'_>>,
    trust: &TrustStore<'_>,
    now: u64,
) -> (Disposition, Option<AdmissionGrant>) {
    let name = crate::image::measure(app_id, segment_id, image);
    let (admission, key) = decide_set_keyed(name, verdict, trust, now);
    crate::grant_decided(origin, name, admission, key, Some((app_id, segment_id)))
}

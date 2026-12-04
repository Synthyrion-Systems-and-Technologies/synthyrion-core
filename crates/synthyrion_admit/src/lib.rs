// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — **the admission gate** (`synthyrion_admit`).
//!
//! The one question this crate answers: **may this artifact run on SYNTHYRION OS, and under what
//! confinement?** Everything else in the verification suite produces evidence; this is the only place
//! that turns evidence into a permission, and the only place a refusal is issued.
//!
//! # The requirement
//!
//! > *"The one app that assures Synthyrion OS is ALWAYS safe and secure and clean and provable and nothing
//! > anyone makes that will be implemented on Synthyrion OS can ever cause it harm."* — the owner, 2026-07-31
//!
//! Restated so it is achievable and still the highest bar, and accepted as the bar:
//!
//! > **Nothing is admitted that we cannot prove safe, and we refuse everything we cannot decide.**
//!
//! The second clause is the load-bearing one. *"Never causes harm"* is not achievable by any
//! verification system — proof establishes the properties you wrote down, and harm arrives through the
//! ones you did not. The refusal clause converts every unknown into a denial instead of a silent pass.
//!
//! # the owner's rulings, 2026-08-02 — binding, and the design follows from them
//!
//! **1. EVERYTHING IS SANDBOXED, INCLUDING SYNTHYRION OS.**
//!
//! > *"absolutely everything is in sandboxes including synthyrion os and such, but synthyrion os runs all the other
//! > sandboxes. The whole point was to isolate synthyrion as much as everything else... That was the reason
//! > the kernel has two copies waiting to replace the third live one."*
//!
//! **There is no trusted centre.** SYNTHYRION OS is not the thing everything else is isolated *from* — it is
//! isolated too, and it happens also to be the host that runs the other sandboxes.
//!
//! **2. Tiered by ORIGIN, not by what the artifact claims about itself.** An artifact's own manifest is
//! an input to the decision, never the authority for it. See [`Origin`], and note that origin is
//! supplied by the caller from provenance the artifact cannot write.
//!
//! **3. SYNTHYRION ALONE SIGNS.**
//!
//! > *"This should always be approved by SYNTHYRION alone as the signature but a warning should show if the
//! > user wants to continue without the SYNTHYRION tests because of other validators and such. **Under no
//! > circumstance should this run without one of those two.**"*
//!
//! # The three states, and why a fourth cannot be added by accident
//!
//! [`Admission`] has exactly three variants — [`Admission::SynthyrionVerified`],
//! [`Admission::ExternallyAttested`], [`Admission::Refused`] — and this is enforced structurally, not
//! by convention:
//!
//!   * **The non-refused variants carry a private witness.** [`SynthyrionSignature`] and [`ExternalWitness`]
//!     have private fields and no public constructor. Outside this module nothing can build an
//!     `Admission::SynthyrionVerified`; the only way one comes into existence is [`decide`] having verified
//!     an ML-DSA-87 signature over the artifact's content name. A caller in another crate that writes
//!     `Admission::SynthyrionVerified { .. }` does not compile.
//!   * **`Refused` is the `Default`.** [`Admission::default()`] is a refusal carrying
//!     [`Refusal::NoEvidence`]. A partially-initialised, forgotten, or error-path `Admission` is a
//!     denial, never a permission.
//!   * **Every state maps into exactly one [`Disposition`]**, and [`Disposition`] is what the loader
//!     consumes. A fourth admission state added later without a disposition arm is a compile error in
//!     [`Admission::disposition`] — the match is exhaustive and there is no wildcard arm anywhere in
//!     this crate. *A wildcard arm is how a fourth state gets a default behaviour nobody chose.*
//!   * **There is no `Unconfined` disposition for third-party code.** [`Disposition::RunSandboxed`] and
//!     [`Disposition::RunSandboxedWarned`] are the only third-party run outcomes. *"Run it anyway,
//!     unsandboxed" does not exist* — it is not a policy this crate declines to offer, it is a value
//!     the type cannot hold.
//!
//! # The default is REFUSE, and the happy paths are exceptions carved out of it
//!
//! [`decide`] is written as a refusal that a small number of specific, evidenced conditions can
//! override. It has a single `Ok`-shaped exit per carve-out and a terminal refusal; there is no
//! trailing `else { admit }`. **A gate whose default is allow is the fail-open defect at architecture
//! scale**, and two fail-opens were already found in this tree (`server.py:2340`, `synthyrion_secscan`).
//!
//! Consequently, on **every** internal failure — malformed evidence, wrong-length key, wrong-length
//! signature, absent verdict, name mismatch, expired attestation, unknown attestor — the answer is
//! `Refused`. There is no error path that returns a permission, and [`decide`] cannot panic.
//!
//! # SYNTHYRION's own code is a TAMPER question, not a quality one
//!
//! For [`Origin::SynthyrionFirstParty`] a failed verification does not mean *"this might be risky"*. Our own
//! code is *known*: a first-party artifact whose content name does not carry a valid SYNTHYRION signature is
//! **not what we shipped**. The question is not *"is it safe"* but *"why did it change without
//! authorization"*, so the disposition is [`Disposition::BlockAndAnalyse`], which carries a
//! [`TamperReport`] naming the expected and observed identity for the investigation.
//!
//! Note what this does **not** do: it does not fall back to sandboxing our own code. A tampered kernel
//! component is not made acceptable by confining it — it is fenced, and the shadow attestors
//! (`synthyrion_selfheal` + `synthyrion_dice` + `synthyrion_raft`) elect a replacement. That path is continuous
//! attestation, not this gate; what this gate contributes is the refusal to load the suspect at all.
//!
//! # What this crate deliberately does NOT do
//!
//!   * **It does not verify the artifact.** The 27 suite crates produce verdicts; this consumes a
//!     verdict that has been signed over a specific content name. A verdict not bound to the name of
//!     the artifact in front of you is worthless, which is why [`decide`] recomputes nothing it was
//!     told and compares the signed name against the caller's measured name.
//!   * **It does not enforce the sandbox.** `synthyrion_sandbox` / `synthyrion_confine` / `synthyrion_ext_sandbox` do.
//!     This crate decides *that* confinement is required; it cannot make it happen, and a caller that
//!     ignores the [`Disposition`] is outside what any type here can prevent. That is the disconnection
//!     class and it is stated rather than papered over.
//!   * **It does not decide policy about users.** The choice a user is offered on a sandboxed run
//!     (proceed, or block) is a UI concern; the gate's contribution is that *neither choice is
//!     "unconfined"*.
//!
//! `no_std` + `alloc`, `#![forbid(unsafe_code)]`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

/// This crate's binding to the global ordering authority (`synthyrion_seqspine`) — stage 4.
pub mod spine;

/// **Admission for an image the caller did not name.** `decide`/`admit` above take the content name as
/// a PARAMETER; this module takes the BYTES and measures them, so a loader cannot present a name it
/// chose. Added 2026-09-08 because the estate's only production path to an `synthyrion_appreg::Admitted`
/// minted one from two booleans at the call site — there was no function that turned bytes into a
/// disposition, so there was nothing else it could do.
pub mod image;

/// **The closed registry of trust anchors** (lane KERNEL8, 2026-09-13): the only keys whose signatures
/// [`admit_granting`] turns into a grant, and the pin a consumer applies to the anchor a token names.
pub mod pin;
pub use pin::{Anchor, PinRefusal};

/// **ONE signature over a whole RELEASE SET of content names** (lane KERN8, 2026-09-23, owner decision
/// #20a A1) — SYNTHYRION's own statement "exactly these N artifacts", verified once per member under its own
/// context [`set::ADMIT_SET_CTX`], so it can never stand in for a single-name verdict or vice versa.
pub mod set;

/// **TEST-ONLY** genuine grants over the committed self-test artifact. See `Cargo.toml`'s
/// `test_fixture` feature for why this is not a forgery path and how production builds are kept off it.
#[cfg(feature = "test_fixture")]
pub mod fixture;

/// Domain separator for SYNTHYRION's own admission signatures. A signature issued for admission can never be
/// replayed as a signature issued for anything else in this OS, and vice versa.
pub const ADMIT_CTX: &[u8] = b"synt-admit/verdict-v1";

/// Domain separator for an external validator's attestation. Deliberately **different** from
/// [`ADMIT_CTX`]: an external attestation must never be presentable as an SYNTHYRION verdict, even if the
/// external validator somehow held an SYNTHYRION key.
pub const EXTERNAL_CTX: &[u8] = b"synt-admit/external-attestation-v1";

/// The public content name of an artifact — unkeyed SHA-512 over its plaintext segments, as produced by
/// [`content_name`] (which `synthyrion_appblob::content_name` delegates to; the rule lived in `synthyrion_appblob`
/// until 2026-09-13 and moved here, unchanged byte for byte, to break the dependency cycle described
/// on [`AdmissionGrant`]).
///
/// This is the whole reason admission is possible at all: a third party holding the same bytes derives
/// the same name with no key and no cooperation from us. *You cannot admit what you cannot name.*
pub type ContentName = [u8; 64];

/// Domain label for the public content name, so a content-name digest can never collide with a SHA-512
/// computed over the same bytes for some other purpose in this OS.
///
/// The VALUE still says `synthyrion-appblob`: it is part of every name every signature in this tree was made
/// over, so moving the rule between crates must not move a single byte of it.
pub const CONTENT_NAME_LABEL: &[u8] = b"synt-appblob/content-name-v1";

/// **THE NAMING RULE** — an artifact's public content name from its plaintext segments. No key, no
/// packager, no blob: a third party holding the same bytes derives the same name.
///
/// Length-prefixed and count-committing so it is injective over segment lists: the label, the app id,
/// the segment COUNT, then for each segment its id, its LENGTH and its bytes, all integers
/// little-endian, hashed once with SHA-512. Moved here from `synthyrion_appblob` on 2026-09-13 byte for byte;
/// `synthyrion_appblob::content_name` is now a one-line delegate, and
/// `tests/image_admission.rs::the_measurement_is_synthyrion_appblobs_unkeyed_content_name` pins the two.
pub fn content_name(app_id: u64, segments: &[(u64, &[u8])]) -> ContentName {
    let mut named: Vec<u8> = Vec::new();
    named.extend_from_slice(CONTENT_NAME_LABEL);
    named.extend_from_slice(&app_id.to_le_bytes());
    named.extend_from_slice(&(segments.len() as u64).to_le_bytes());
    for (id, bytes) in segments {
        named.extend_from_slice(&id.to_le_bytes());
        named.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        named.extend_from_slice(bytes);
    }
    synthyrion_crypto::sha512::sha512(&named)
}

/// The identity of a trust anchor as carried in an [`AdmissionGrant`]: SHA-512 over the ML-DSA-87 public
/// key bytes exactly as presented. One definition, so a consumer pinning an anchor and the gate recording
/// one cannot disagree about what "the same key" means.
pub fn anchor_fingerprint(public_key: &[u8]) -> [u8; 64] {
    synthyrion_crypto::sha512::sha512(public_key)
}

/// Where an artifact came from — supplied by the caller from **provenance**, never read out of the
/// artifact.
///
/// the owner's ruling is that tiering is by origin, *not by what the artifact claims about itself*. A field
/// inside a blob saying "I am first-party" is an assertion by the author, and an author who would ship
/// malware would also ship that field. So `Origin` is a parameter to [`decide`] that the caller derives
/// from the channel the artifact arrived on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// SYNTHYRION's own: the kernel, the OS crates, first-party services. Known code. A verification failure
    /// here is a tamper question.
    SynthyrionFirstParty,
    /// Everything else. **Always sandboxed**, whatever the verdict says.
    ThirdParty,
}

/// Why an artifact was refused. Every variant is a statement that something specific could not be
/// decided or did not hold — never a bare "no".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// No verdict of any kind was presented. The default refusal, and the [`Default`] for
    /// [`Admission`].
    NoEvidence,
    /// A verdict was presented but its signature did not verify under the presented key.
    BadSignature,
    /// The signature verified, but over a **different artifact's name** than the one measured. A valid
    /// verdict about some other program is not a verdict about this one, and this is the substitution
    /// attack the content name exists to stop.
    NameMismatch,
    /// A structurally malformed input: wrong-length key, wrong-length signature, empty attestor id.
    /// Refused rather than "best-effort parsed", because a parser that repairs its input decides what
    /// the input meant.
    Malformed,
    /// The attesting party is not one this system recognises. An attestation from an unknown validator
    /// is not weak evidence — it is no evidence, because anyone can generate a key.
    UnknownAttestor,
    /// The verdict named a validity window and `now` is outside it. A verdict that never expires
    /// certifies code against a threat model that has moved on.
    Expired,
    /// The suite reached a verdict and the verdict was **not clean**. This is the honest failure, as
    /// distinct from the ones above which are all "could not decide".
    VerdictFailed,
}

/// A verified SYNTHYRION signature. **Private fields, no public constructor** — the only way a value of this
/// type exists is [`decide`] having verified an ML-DSA-87 signature over a content name under
/// [`ADMIT_CTX`]. This is what makes [`Admission::SynthyrionVerified`] unforgeable by construction outside
/// this module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SynthyrionSignature {
    /// The name the signature was actually over — retained so a consumer can re-check the binding.
    name: ContentName,
}

impl SynthyrionSignature {
    /// The content name this signature was verified against.
    pub fn name(&self) -> ContentName {
        self.name
    }
}

/// A verified external validator's attestation. Same construction discipline as [`SynthyrionSignature`]: no
/// public constructor, so an `Admission::ExternallyAttested` cannot be fabricated outside this module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternalWitness {
    name: ContentName,
    attestor: Vec<u8>,
}

impl ExternalWitness {
    pub fn name(&self) -> ContentName {
        self.name
    }
    /// The identity of the validator that attested. A warning that does not say **who** attested is not
    /// a warning the user can act on.
    pub fn attestor(&self) -> &[u8] {
        &self.attestor
    }
}

/// What an investigation into a first-party verification failure starts from.
///
/// A tamper verdict is useless without the two names: what we shipped, and what is on disk. This is
/// carried by [`Disposition::BlockAndAnalyse`] so the block and the evidence are the same value — a
/// block that discards the evidence turns a tamper event into a mystery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TamperReport {
    /// The name SYNTHYRION signed — what we shipped. `None` when no signature verified at all, which is
    /// itself the finding: a first-party artifact with no valid SYNTHYRION signature.
    pub expected: Option<ContentName>,
    /// The name measured from the artifact actually present.
    pub observed: ContentName,
    /// Which failure produced this report.
    pub because: Refusal,
}

/// **Exactly three states. No fourth, no bypass.**
///
/// See the module docs for why a fourth cannot be added by accident: the two non-refused variants carry
/// witnesses with private fields, `Refused` is the `Default`, and [`Admission::disposition`] matches
/// exhaustively with no wildcard.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Admission {
    /// **SYNTHYRION's own ML-DSA-87 signature over this exact content name.** The only signature SYNTHYRION issues.
    SynthyrionVerified(SynthyrionSignature),
    /// **Another validator's attestation.** A WARNED path, shown explicitly, never a silent fallback.
    ExternallyAttested(ExternalWitness),
    /// **Neither. It does not run.**
    Refused(Refusal),
}

impl Default for Admission {
    /// **The default is refusal.** A value that was never decided is a denial.
    fn default() -> Self {
        Admission::Refused(Refusal::NoEvidence)
    }
}

/// What the loader must actually do. This is the value with teeth; [`Admission`] is the reasoning.
///
/// **There is no unconfined variant for third-party code.** Note also that there is no `Unknown` or
/// `Ask` variant: a disposition the loader does not know how to execute is a place where a caller
/// invents a default, and the default a caller invents under time pressure is "run it".
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Disposition {
    /// First-party, SYNTHYRION-verified: run as the OS component it is. Note this is still not "unconfined"
    /// in the system sense — SYNTHYRION OS itself is sandboxed and continuously attested by the shadow
    /// kernels. This gate's contribution is only that the artifact is what we shipped.
    RunFirstParty,
    /// First-party, and verification FAILED. **Block, then analyse** — *"why did it change without
    /// authorization?"* Carries the evidence the investigation needs.
    BlockAndAnalyse(TamperReport),
    /// Third-party with an SYNTHYRION verdict: the user may run it **in the sandbox**. Passing raised
    /// confidence; it did not buy escape from confinement.
    RunSandboxed,
    /// Third-party attested only by someone else: the user may run it **in the sandbox**, and **must be
    /// warned**, naming the attestor. Carries the witness so the warning can name who vouched.
    RunSandboxedWarned(ExternalWitness),
    /// Refused. It does not run, in a sandbox or otherwise.
    Refuse(Refusal),
}

impl Disposition {
    /// Whether this disposition permits execution at all. Written as an explicit exhaustive match
    /// rather than `!matches!(self, Refuse(_) | BlockAndAnalyse(_))`, so adding a variant breaks the
    /// build instead of silently defaulting to "runnable".
    pub fn runs(&self) -> bool {
        match self {
            Disposition::RunFirstParty => true,
            Disposition::RunSandboxed => true,
            Disposition::RunSandboxedWarned(_) => true,
            Disposition::BlockAndAnalyse(_) => false,
            Disposition::Refuse(_) => false,
        }
    }

    /// Whether execution requires confinement by `synthyrion_sandbox` / `synthyrion_confine`.
    ///
    /// **Every third-party disposition that runs, requires it.** A `false` here for anything that is
    /// not first-party would be the escape hatch the ruling forbids.
    pub fn requires_sandbox(&self) -> bool {
        match self {
            Disposition::RunSandboxed => true,
            Disposition::RunSandboxedWarned(_) => true,
            Disposition::RunFirstParty => false,
            Disposition::BlockAndAnalyse(_) => false,
            Disposition::Refuse(_) => false,
        }
    }

    /// Whether the user must be shown an explicit warning before proceeding. True exactly for the
    /// externally-attested path — *"a warning should show if the user wants to continue without the
    /// SYNTHYRION tests because of other validators."*
    pub fn warns(&self) -> bool {
        match self {
            Disposition::RunSandboxedWarned(_) => true,
            Disposition::RunFirstParty => false,
            Disposition::RunSandboxed => false,
            Disposition::BlockAndAnalyse(_) => false,
            Disposition::Refuse(_) => false,
        }
    }
}

impl Admission {
    /// Map an admission state onto what the loader does, given the artifact's origin.
    ///
    /// **The exhaustive match is the structural guarantee.** There is no `_ =>` arm here or anywhere in
    /// this crate; a fourth `Admission` variant added later fails to compile until someone writes down
    /// what it means, which is exactly the moment the decision should be made consciously.
    pub fn disposition(&self, origin: Origin, observed: ContentName) -> Disposition {
        match (origin, self) {
            // First-party, verified by us: it is what we shipped.
            (Origin::SynthyrionFirstParty, Admission::SynthyrionVerified(_)) => Disposition::RunFirstParty,

            // First-party, and it is NOT what we shipped. A tamper question, not a quality one.
            // An external validator's opinion about OUR code is not admissible: someone else vouching
            // for a kernel image we did not sign is precisely the substitution we are defending
            // against, so it takes the same block-and-analyse path as no evidence at all.
            (Origin::SynthyrionFirstParty, Admission::ExternallyAttested(w)) => {
                Disposition::BlockAndAnalyse(TamperReport {
                    expected: None,
                    observed,
                    because: if w.name() == observed { Refusal::UnknownAttestor } else { Refusal::NameMismatch },
                })
            }
            (Origin::SynthyrionFirstParty, Admission::Refused(r)) => Disposition::BlockAndAnalyse(TamperReport {
                expected: None,
                observed,
                because: *r,
            }),

            // Third-party: sandboxed in every runnable case.
            (Origin::ThirdParty, Admission::SynthyrionVerified(_)) => Disposition::RunSandboxed,
            (Origin::ThirdParty, Admission::ExternallyAttested(w)) => {
                Disposition::RunSandboxedWarned(w.clone())
            }
            (Origin::ThirdParty, Admission::Refused(r)) => Disposition::Refuse(*r),
        }
    }

    /// The refusal reason, if this is a refusal.
    pub fn refusal(&self) -> Option<Refusal> {
        match self {
            Admission::Refused(r) => Some(*r),
            Admission::SynthyrionVerified(_) => None,
            Admission::ExternallyAttested(_) => None,
        }
    }
}

/// A signed statement by some party that a specific artifact — named by its content name — passed
/// verification.
///
/// The evidence a caller presents to [`decide`]. Note every field is data the caller obtained from
/// elsewhere: **this struct is an input, not an authority.** Constructing one asserts nothing; only
/// [`decide`] verifying the signature turns it into an admission.
#[derive(Clone, Debug)]
pub struct Verdict<'a> {
    /// The content name the signer claims to have verified. Compared against the caller's independently
    /// measured name — a verdict about a different artifact is a [`Refusal::NameMismatch`].
    pub name: ContentName,
    /// The signer's ML-DSA-87 public key.
    pub public_key: &'a [u8],
    /// The ML-DSA-87 signature over `name` under the appropriate context.
    pub signature: &'a [u8],
    /// Whether the suite's verdict on the artifact was clean. **A signature proves who said it, not
    /// what they said** — a validator signing "this failed" must not admit anything, and without this
    /// field a signed failing verdict would be indistinguishable from a signed passing one.
    pub clean: bool,
    /// Validity window end (inclusive), in the caller's time base. `None` means the caller has chosen
    /// not to bound it; see [`decide`] for why that is accepted here and flagged rather than refused.
    pub not_after: Option<u64>,
}

/// The set of keys this system trusts, and for what.
///
/// **SYNTHYRION's own key is a distinct field, not an entry in a list.** If the SYNTHYRION key were one entry in a
/// set of trusted validators, then adding a validator would be one edit away from granting it the power
/// to issue *SYNTHYRION's* signature — and the owner's ruling is that SYNTHYRION alone signs. Separating them makes that
/// confusion inexpressible rather than merely discouraged.
pub struct TrustStore<'a> {
    /// SYNTHYRION's own ML-DSA-87 public key. The only key whose signature yields
    /// [`Admission::SynthyrionVerified`].
    pub synthyrion: &'a [u8],
    /// External validators: `(attestor id, public key)`. A signature under one of these yields at most
    /// [`Admission::ExternallyAttested`] — the WARNED path.
    pub external: &'a [(&'a [u8], &'a [u8])],
}

/// **THE GATE.** Decide whether `observed` may run, from the evidence presented.
///
/// # Read this as a refusal with carve-outs
///
/// The body is deliberately shaped as: *refuse, unless one of these specific evidenced conditions
/// holds*. There is no trailing admit. Every early return is a refusal; the two admissions are the only
/// two `return`s that are not, and each is guarded by a verified signature over the exact `observed`
/// name.
///
/// # Order matters, and here is why this order
///
/// SYNTHYRION's key is tried **first**. If an artifact carries a valid SYNTHYRION signature it is SYNTHYRION-verified,
/// full stop — checking external attestors first would let an artifact that SYNTHYRION verified be reported
/// as merely externally attested, which understates the evidence and would train users to click through
/// warnings.
///
/// # `not_after` and the honest residue
///
/// A verdict with `not_after: None` is accepted. That is a real weakening and it is written down rather
/// than hidden: an unbounded verdict certifies code against a threat model that may have moved on.
/// Refusing it here would be a policy this crate is not the right place to set (the caller knows
/// whether its clock is trustworthy — and a gate that refuses everything when the clock is broken is a
/// denial-of-service on a system with no RTC). What this function guarantees is that a verdict which
/// **does** name a window is enforced against it, and that a caller can require bounded verdicts by
/// simply not presenting unbounded ones. `now` is only consulted when a window exists, so a wrong clock
/// cannot turn a bounded verdict into an unbounded one.
///
/// # THE REFUSAL IS UNFORGEABLE — proven by the compiler, not by a branch staying correct
///
/// Register row **V-223**, phase 5, capability 11. The row was written against a
/// `kernel::admit::refuse_unsigned_artifact` that does not exist and never did; the property it
/// asked for lives here, and the kernel consumes it (`crates/kernel/src/lib.rs`, the boot loop that
/// calls [`admit`] once per measured component). What follows is that row's proof — *"attempt to
/// construct an `Admitted` for an unsigned artifact outside the crate and require it not to
/// compile"* — with the target corrected to the type that actually carries the guarantee.
///
/// **The control, which MUST compile.** It is not decoration: a `compile_fail` test passes when the
/// code fails to build FOR ANY REASON, including a typo in a path, so without a positive twin using
/// the same names the negative below would be a measurement that cannot fail.
///
/// ```
/// // An artifact nobody signed. The gate refuses it, and says why.
/// let unsigned = synthyrion_admit::decide(
///     [0xA1u8; 64],
///     None,
///     &synthyrion_admit::TrustStore { synthyrion: &[], external: &[] },
///     0,
/// );
/// assert_eq!(unsigned.refusal(), Some(synthyrion_admit::Refusal::NoEvidence));
/// // And it does not run, whichever origin it came from.
/// assert!(!unsigned.disposition(synthyrion_admit::Origin::ThirdParty, [0xA1u8; 64]).runs());
/// assert!(!unsigned.disposition(synthyrion_admit::Origin::SynthyrionFirstParty, [0xA1u8; 64]).runs());
/// ```
///
/// **THE PROOF.** The same refusal, forged. A caller outside this crate cannot write the admission
/// down, because [`SynthyrionSignature`]'s only field is private and there is no constructor, no `From`,
/// no `TryFrom`, no `from_bytes`. This is a TYPE ERROR — E0451, *field `name` of struct
/// `SynthyrionSignature` is private* — which is why no branch has to stay correct for it to hold.
///
/// ```compile_fail,E0451
/// // "This artifact is fine, I checked." — the daemon that rewrites binaries at 3 a.m.
/// let forged = synthyrion_admit::Admission::SynthyrionVerified(synthyrion_admit::SynthyrionSignature {
///     name: [0xA1u8; 64],
/// });
/// ```
///
/// # What this does NOT prove, said out loud
///
/// [`Disposition::RunFirstParty`] and [`Disposition::RunSandboxed`] are unit variants and a caller
/// CAN write those down. That is the disconnection class this crate's header already declines to
/// paper over: a loader that ignores the [`Disposition`] it was handed, or invents one, is outside
/// what any type here can prevent. What is proven above is narrower and is the part that matters —
/// **no code outside this crate can produce the EVIDENCE that an artifact was SYNTHYRION-verified.** A
/// loader that fabricates a disposition is lying to itself; it cannot make the gate lie for it.
pub fn decide(observed: ContentName, verdict: Option<&Verdict<'_>>, trust: &TrustStore<'_>, now: u64) -> Admission {
    decide_keyed(observed, verdict, trust, now).0
}

/// [`decide`]'s body, additionally returning the TRUSTED key the signature verified under — `Some`
/// exactly when the admission is not a refusal, and always a key out of `trust`, never the key the
/// verdict presented. [`admit_granting`] records its fingerprint in the grant. Private: a caller that
/// wants the key wants a grant.
fn decide_keyed<'t>(
    observed: ContentName,
    verdict: Option<&Verdict<'_>>,
    trust: &TrustStore<'t>,
    now: u64,
) -> (Admission, Option<&'t [u8]>) {
    // ── The default. Everything below is an exception carved out of this line. ────────────────────
    let Some(v) = verdict else {
        return (Admission::Refused(Refusal::NoEvidence), None);
    };

    // Structural sanity BEFORE any cryptography. A verifier handed a wrong-length key is a verifier
    // whose behaviour we are guessing at; refuse instead of guessing.
    if v.public_key.len() != synthyrion_mldsa::PK_LEN || v.signature.len() != synthyrion_mldsa::SIG_LEN {
        return (Admission::Refused(Refusal::Malformed), None);
    }

    // The verdict must be ABOUT the artifact in front of us. This is the substitution check, and it is
    // done before signature verification so that a valid signature over someone else's name is
    // reported as NameMismatch rather than silently passing the crypto and confusing the investigation.
    if v.name != observed {
        return (Admission::Refused(Refusal::NameMismatch), None);
    }

    // A signature proves WHO said it, not WHAT they said. A signed failing verdict admits nothing.
    if !v.clean {
        return (Admission::Refused(Refusal::VerdictFailed), None);
    }

    // A window, if one was named, is enforced. `now` is not consulted otherwise.
    if let Some(deadline) = v.not_after {
        if now > deadline {
            return (Admission::Refused(Refusal::Expired), None);
        }
    }

    // ── Carve-out 1: SYNTHYRION's own signature. Tried first; see the doc comment. ──────────────────────
    if trust.synthyrion.len() == synthyrion_mldsa::PK_LEN
        && synthyrion_mldsa::verify(trust.synthyrion, &v.name, ADMIT_CTX, v.signature)
    {
        return (Admission::SynthyrionVerified(SynthyrionSignature { name: v.name }), Some(trust.synthyrion));
    }

    // ── Carve-out 2: a recognised external validator. The WARNED path. ────────────────────────────
    for (id, pk) in trust.external.iter() {
        // An empty attestor id is malformed: a warning that names nobody is not a warning.
        if id.is_empty() || pk.len() != synthyrion_mldsa::PK_LEN {
            continue;
        }
        if synthyrion_mldsa::verify(pk, &v.name, EXTERNAL_CTX, v.signature) {
            return (
                Admission::ExternallyAttested(ExternalWitness {
                    name: v.name,
                    attestor: id.to_vec(),
                }),
                Some(*pk),
            );
        }
    }

    // ── Terminal. A signature that verified under no trusted key. ─────────────────────────────────
    //
    // Distinguishing "signature is cryptographically broken" from "signer is not one we trust" is not
    // possible from here without leaking which keys we hold, and both answers lead to the same place.
    // `BadSignature` is reported when the presented key is one we know and the signature failed under
    // it; `UnknownAttestor` when we do not know the presented key at all.
    let known = trust.synthyrion == v.public_key || trust.external.iter().any(|(_, pk)| *pk == v.public_key);
    (Admission::Refused(if known { Refusal::BadSignature } else { Refusal::UnknownAttestor }), None)
}

/// The whole gate in one call: measure → decide → disposition.
///
/// This exists so the common path cannot be written with the pieces in the wrong order — in particular
/// so a caller cannot obtain an [`Admission`] for one artifact and a [`Disposition`] for another, which
/// would reintroduce the substitution the content name exists to prevent. The `observed` name is
/// threaded through both halves from a single parameter.
pub fn admit(
    origin: Origin,
    observed: ContentName,
    verdict: Option<&Verdict<'_>>,
    trust: &TrustStore<'_>,
    now: u64,
) -> Disposition {
    decide(observed, verdict, trust, now).disposition(origin, observed)
}

/// **PROOF THAT THIS GATE ADMITTED AN ARTIFACT** — the only input from which an
/// `synthyrion_appreg::Admitted` can be built (`Admitted::from_grant`).
///
/// # The forgery this closes — measured, not argued
///
/// Until 2026-09-13 `synthyrion_appreg::Admitted` was obtainable from
/// `pub fn from_disposition(runs: bool, requires_sandbox: bool) -> Option<Admitted>`, and the two
/// booleans were the caller's own: `from_disposition(true, false).unwrap()` minted a FIRST-PARTY
/// admission in any crate in the tree with no signature, no artifact and no gate
/// (`crates/synthyrion_appreg/tests/the_token_is_forgeable_from_outside.rs` ran exactly that). Every type
/// gate built on the token — `kernel_legacy`'s ring-3 entry, `synthyrion_griddisco::spawn_donor`,
/// `run_process`, `spawn_admitted` — was a gate on typing two literals.
///
/// # Why the grant lives HERE and the token in `synthyrion_appreg`
///
/// Rust has no friend crates: a private field can only be set inside the crate that declares it. So
/// the value that proves a verification must be declared in the crate that performs the verification —
/// this one — with private fields and no public constructor, no `Default`, no `Clone`/`Copy`, no
/// `From`. The ONLY expression that creates one is inside [`admit_granting`], on the branch where
/// [`decide`] verified an ML-DSA-87 signature over the measured name under a key out of the caller's
/// [`TrustStore`] AND the resulting [`Disposition`] runs. `synthyrion_appreg::Admitted` stays declared where
/// every consumer names it (`&synthyrion_appreg::Admitted`), and its only constructor CONSUMES a grant.
///
/// Consumed, not borrowed: one verification yields one token. `synthyrion_appreg` depends on this crate for
/// that; the old `synthyrion_admit -> synthyrion_appblob -> synthyrion_appreg` edge would have closed a cycle, so the
/// naming rule moved here ([`content_name`]).
///
/// # What it carries, and what that does NOT prove
///
/// ⚠ SUPERSEDED 2026-09-13 (lane KERNEL8). The paragraph that stood here said a grant "does NOT prove the
/// key deserved trust: [`TrustStore`] is supplied by the caller, so code that generates its own ML-DSA key
/// and trusts it obtains a grant naming THAT key … Nor does it prove origin". Both were true, and a paired
/// probe showed every consumer accepting such a grant — first-party ones included. Since KERNEL8:
///
/// * **A grant exists only under a REGISTERED anchor.** [`admit_granting`] mints nothing unless the
///   verifying key's [`anchor_fingerprint`] is one of the closed [`pin::Anchor`] set; a key the caller
///   generated is refused as [`Refusal::UnknownAttestor`]. The grant records which anchor ([`Self::role`]).
/// * **Privilege follows the anchor.** A first-party grant additionally needs an anchor that
///   [`pin::Anchor::may_grant_first_party`]; a third-party signer claiming [`Origin::SynthyrionFirstParty`] gets
///   `BlockAndAnalyse` and no grant. [`Origin`] remains the caller's declaration for the REFUSAL flavour.
/// * **The subject is recorded** when the grant came from bytes ([`image::admit_image_granting`]): the app
///   id and segment id the name was measured under ([`Self::subject`]), so a consumer holding bytes can
///   recompute the name and refuse different bytes.
///
/// What a grant still does NOT prove: that a registered TEST anchor's secret is secret (both provisioned
/// anchors are test keys — see [`pin`]), or that a consumer applied a pin narrower than the registry.
#[derive(Debug, PartialEq, Eq)]
pub struct AdmissionGrant {
    first_party: bool,
    name: ContentName,
    anchor: [u8; 64],
    role: pin::Anchor,
    subject: Option<(u64, u64)>,
}

impl AdmissionGrant {
    /// Whether the disposition this grant came from was `RunFirstParty` (runs unconfined as an OS
    /// component). `false` = a sandboxed disposition.
    pub fn is_first_party(&self) -> bool {
        self.first_party
    }

    /// The measured content name the gate admitted.
    pub fn name(&self) -> ContentName {
        self.name
    }

    /// [`anchor_fingerprint`] of the trusted key the signature verified under.
    pub fn anchor(&self) -> [u8; 64] {
        self.anchor
    }

    /// The registered anchor that key is ([`pin::role_of`] of [`Self::anchor`]). Always a provisioned one.
    pub fn role(&self) -> pin::Anchor {
        self.role
    }

    /// `(app id, segment id)` the name was measured under, when the grant came from bytes; `None` for a
    /// grant minted from a bare name by [`admit_granting`].
    pub fn subject(&self) -> Option<(u64, u64)> {
        self.subject
    }
}

/// **The gate, minting.** The same [`decide`] over the same `observed` name, mapped through the same
/// [`Admission::disposition`], plus the [`AdmissionGrant`] — and, since 2026-09-13 (KERNEL8), the
/// anchor registry: see [`AdmissionGrant`]'s docs and [`pin`].
///
/// **Invariant: the grant is `Some` IFF the returned disposition runs.** Where [`admit`] would run an
/// artifact under an unregistered key, or grant first-party privilege under an anchor that may not, this
/// returns the REFUSING disposition ([`Refusal::UnknownAttestor`]) instead — never a running disposition
/// with no grant, which a caller reporting "why" would print as runnable. So this can disagree with
/// [`admit`] exactly there, and only in the refusing direction. The grant has no subject; use
/// [`image::admit_image_granting`] to mint one a byte-holding consumer can bind.
pub fn admit_granting(
    origin: Origin,
    observed: ContentName,
    verdict: Option<&Verdict<'_>>,
    trust: &TrustStore<'_>,
    now: u64,
) -> (Disposition, Option<AdmissionGrant>) {
    grant_subject(origin, observed, verdict, trust, now, None)
}

/// [`admit_granting`]'s body, recording `subject` in the grant. Crate-private: only [`image`], which
/// MEASURED `observed` from bytes under those ids, may state one.
pub(crate) fn grant_subject(
    origin: Origin,
    observed: ContentName,
    verdict: Option<&Verdict<'_>>,
    trust: &TrustStore<'_>,
    now: u64,
    subject: Option<(u64, u64)>,
) -> (Disposition, Option<AdmissionGrant>) {
    let (admission, key) = decide_keyed(observed, verdict, trust, now);
    grant_decided(origin, observed, admission, key, subject)
}

/// The MINT, given a decision already taken: map `admission` through [`Admission::disposition`] and issue a
/// grant exactly when that runs under a REGISTERED anchor entitled to the privilege. Split out of
/// [`grant_subject`] on 2026-09-23 (lane KERN8, owner decision #20a A1) so the release-set decision in
/// [`set`] mints through the SAME registry and privilege rule, not a second copy of them. Crate-private:
/// `key` must be the TRUSTED key the decision verified under (never a presented one), which only the two
/// `decide_*_keyed` functions in this crate can vouch for.
pub(crate) fn grant_decided(
    origin: Origin,
    observed: ContentName,
    admission: Admission,
    key: Option<&[u8]>,
    subject: Option<(u64, u64)>,
) -> (Disposition, Option<AdmissionGrant>) {
    let disposition = admission.disposition(origin, observed);
    match (disposition.runs(), key) {
        (true, Some(pk)) => {
            let anchor = anchor_fingerprint(pk);
            let first_party = !disposition.requires_sandbox();
            match pin::role_of(&anchor) {
                // A registered anchor, entitled to the privilege the disposition chose.
                Some(role) if !first_party || role.may_grant_first_party() => {
                    (disposition, Some(AdmissionGrant { first_party, name: observed, anchor, role, subject }))
                }
                // A registered anchor that may NOT grant first-party privilege, under a first-party claim. A
                // signature DID verify over `observed`, so the report says what it was over.
                Some(_) => (unrecognised(origin, observed, Some(observed)), None),
                // A key outside the registry: generated by the caller, or an unprovisioned slot.
                None => (unrecognised(origin, observed, None), None),
            }
        }
        // Unreachable: only a verified admission runs, and a verified admission returns its key. Fail closed.
        (true, None) => (unrecognised(origin, observed, None), None),
        (false, Some(_)) => (disposition, None),
        (false, None) => (disposition, None),
    }
}

/// The refusing disposition for a signer this OS does not recognise for the privilege requested: a tamper
/// block for a first-party claim (never sandboxed — ruling 2), a refusal otherwise.
fn unrecognised(origin: Origin, observed: ContentName, expected: Option<ContentName>) -> Disposition {
    match origin {
        Origin::SynthyrionFirstParty => {
            Disposition::BlockAndAnalyse(TamperReport { expected, observed, because: Refusal::UnknownAttestor })
        }
        Origin::ThirdParty => Disposition::Refuse(Refusal::UnknownAttestor),
    }
}



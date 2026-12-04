// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TRUST ANCHORS THIS OS KNOWS BY NAME — and the only keys whose signatures can become a token.**
//!
//! # The weakness this closes, measured before it was closed (lane KERNEL8, 2026-09-13)
//!
//! [`crate::TrustStore`] is supplied by the CALLER. Until this module existed, [`crate::admit_granting`]
//! minted an [`crate::AdmissionGrant`] under whatever key the caller chose to trust, and every consumer of
//! the `synthyrion_appreg::Admitted` built from it accepted that grant. A paired probe run against the tree
//! before this change (`kernel8_probe`, recorded in the KERNEL8 commit) printed, for a key the caller
//! generated itself with `keygen_internal(&[0x66; 32])`:
//!
//! ```text
//! S1-selfkey-firstparty gate disposition=RunFirstParty grant=MINTED
//! S1-selfkey-firstparty synthyrion_task::spawn_admitted -> task_exists=true requires_sandbox=Some(false)
//! S1-selfkey-firstparty synthyrion_proc::exec_admitted -> ACCEPTED
//! S1-selfkey-firstparty wasm_host::run_admitted(fuel=u64::MAX) -> Ok([42])
//! S4-appkey-claims-firstparty gate disposition=RunFirstParty grant=MINTED
//! ```
//!
//! — a FIRST-PARTY token (unconfined, unbounded fuel) from a key nobody provisioned, and a first-party token
//! from the APP self-test key merely by the caller claiming `Origin::SynthyrionFirstParty`.
//!
//! # What closes it — a CLOSED registry, consulted where the grant is minted
//!
//! [`Anchor`] is a closed enum. Each variant names one key this OS may be asked to trust and carries that
//! key's SHA-512 fingerprint as a compiled constant ([`Anchor::fingerprint`]). There is no constructor
//! from caller bytes, so no caller can add a key to it. [`crate::admit_granting`] mints a grant ONLY when
//! the verifying key's fingerprint is one of these ([`role_of`]), and the grant records WHICH one
//! ([`crate::AdmissionGrant::role`]). Consequently every `synthyrion_appreg::Admitted` in existence names a
//! registered anchor, and a consumer that forgets to pin still cannot be handed a token under a key the
//! caller made up — the refusal is at the one place every token comes from, not at N places that must each
//! remember it.
//!
//! # PRIVILEGE COMES FROM THE ANCHOR, NOT FROM THE CALLER'S CLAIM
//!
//! [`crate::Origin`] is the caller's statement of provenance (ruling 2) and it still decides the REFUSAL
//! flavour (a first-party failure is a tamper question). But it no longer decides PRIVILEGE on its own: a
//! grant is first-party only if the disposition is `RunFirstParty` AND the verifying anchor
//! [`Anchor::may_grant_first_party`]. The app-store key and the app self-test key can never mint a
//! first-party token, whatever origin the caller claims.
//!
//! # ALL-ZERO NEVER MEANS "TRUST EVERYTHING"
//!
//! ✅ **PROVISIONED 2026-09-17 by the owner's key ceremony** (`90_support/key_ceremony/public_keys/
//! manifest_20260917_025824.tsv`): [`Anchor::SynthyrionRelease`] (`boot_legacy/kernel_legacy/anchors/
//! synthyrion_release_anchor.bin`, EXISTED-VERIFIED — the vault at `<local>\keys\release.vault` predates this
//! ceremony, which only exported and installed its public half), [`Anchor::AppStore`]
//! (`boot_legacy/kernel_legacy/anchors/app_anchor_primary.bin`, EXISTED-VERIFIED) and [`Anchor::GridDonor`]
//! (`tools/synthyrion_griddisco/anchors/donor_anchor.bin`, MINTED fresh by this ceremony) all now carry real
//! ML-DSA-87 public keys, and [`Anchor::fingerprint`] carries the matching SHA-512 for each. The mechanism
//! that made an all-zero file inert stays exactly as it was, stated here so it is not mistaken for
//! removed: a fingerprint constant equal to the SHA-512 of an all-zero key is treated as unprovisioned
//! ([`provisioned`]) regardless of what the table says, [`role_of`] can never match `None`, and [`require`]
//! refuses a requirement made only of unprovisioned anchors with [`PinRefusal::RequiredAnchorUnprovisioned`]
//! rather than skipping the check — none of that changed; what changed is that these three files are no
//! longer all zero, so they now clear it. **The private halves are NOT in this tree** — the ceremony signs
//! from `<local>\keys\*.vault`, passphrase-gated (`SYNTHYRION_VAULT_PASS_*` in the canonical `.env`, piped via
//! `--pass-stdin`, never printed) — only the public keys this module pins are committed here.
//!
//! # THE KEY SITUATION, SAID PLAINLY
//!
//! Two anchors remain TEST keys whose secrets ARE derivable from this repository:
//! [`Anchor::AppSelfTest`] (seed committed at `anchors/app_selftest_seed.txt`) and [`Anchor::BootSelfTest`]
//! (the DICE key `crates/kernel` derives from the fixed UDS `[0x7D; 32]`; its CDI is committed at
//! `anchors/boot_selftest_seed.txt` so tests can sign without a new dependency edge). Anyone holding this
//! source can sign under both — [`Anchor::is_test_key`] names them so a consumer that requires a
//! production anchor refuses them. The three production anchors above are DIFFERENT IN KIND: their
//! private keys live only in the passphrase-gated vaults, never in this tree, so holding this source
//! does not let anyone sign under them.
//!
//! # PROVISIONING AN ANCHOR
//!
//! Write the public key into its file AND its SHA-512 into [`Anchor::fingerprint`]'s table. The drift test
//! `tests/anchor_pinning.rs::the_compiled_fingerprints_are_the_committed_key_files` fails until both agree,
//! so a key file cannot be swapped without this table (and therefore a reviewed source change) moving too.

/// A trust anchor this OS knows by name. **Closed**: the variants are the whole set, and nothing outside
/// this crate can add one or construct one from bytes.
///
/// `repr(u8)` because `synthyrion_appreg::Admitted` is `repr(C)` (it crosses `kernel_legacy`'s `extern "C"` ring-3
/// entry declaration) and carries one of these.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Anchor {
    /// SYNTHYRION's release key: signs SYNTHYRION's own OS components for production. **PROVISIONED 2026-09-17** —
    /// `boot_legacy/kernel_legacy/anchors/synthyrion_release_anchor.bin` (private half: `<local>\keys\release.vault`).
    SynthyrionRelease = 1,
    /// The app-store key: signs third-party applications the interactive `run` command executes.
    /// **PROVISIONED 2026-09-17** — `boot_legacy/kernel_legacy/anchors/app_anchor_primary.bin` (private half:
    /// `<local>\keys\app_store.vault`).
    AppStore = 2,
    /// The grid-donor key `synthyrion_griddisco` pins for the donor binary it spawns. **PROVISIONED
    /// (MINTED) 2026-09-17** — `tools/synthyrion_griddisco/anchors/donor_anchor.bin` (private half:
    /// `<local>\keys\grid_donor.vault`).
    GridDonor = 3,
    /// The application SELF-TEST key (TEST KEY: seed committed). Signs the committed self-test
    /// applications T32/T35 install and run under QEMU.
    AppSelfTest = 4,
    /// The boot-manifest SELF-TEST key (TEST KEY: derived from a UDS constant in `crates/kernel`). Signs
    /// the bring-up boot components, first-party ones included.
    BootSelfTest = 5,
}

/// SHA-512 of a 2,592-byte all-zero ML-DSA-87 public key — the placeholder every unprovisioned anchor file
/// in this tree holds. Measured with `head -c 2592 /dev/zero | sha512sum` and re-derived by
/// `tests/anchor_pinning.rs`.
const ZERO_KEY_FINGERPRINT: [u8; 64] = unhex(
    b"f9b1f033582ec460376127fd21f9fd5513e93ea4b4047bad0497c801a19cf899470422c68f73d69e21e53cd93825840593aedbaa2c9d48e18e79794508ac1637",
);

/// `sha512sum boot_legacy/kernel_legacy/anchors/synthyrion_release_anchor.bin` — PROVISIONED 2026-09-17 by the
/// owner's key ceremony (`synthyrion.release.seed.v1`, `<local>\keys\release.vault`;
/// `90_support/key_ceremony/public_keys/manifest_20260917_025824.tsv` row `SynthyrionRelease`).
const SYNTHYRION_RELEASE_FINGERPRINT: [u8; 64] = unhex(
    b"8f953d3e91caf5d8e316134dfa5f1d1e7cad744a4b02afaa22e0f0f084fcdcd81e445c646982f1f6fa9d1cad635f9c5a67c2187fde66129122c1a9ee0f1ec5b1",
);

/// `sha512sum boot_legacy/kernel_legacy/anchors/app_anchor_primary.bin` — PROVISIONED 2026-09-17 by the
/// owner's key ceremony (`synthyrion.appstore.seed.v1`, `<local>\keys\app_store.vault`; same manifest, row
/// `AppStore`).
const APP_STORE_FINGERPRINT: [u8; 64] = unhex(
    b"502be87560d293fc9f0a61399f0c80525bf1926e6760c8ea5f6bda6709d5efbeb9b50bc81d1f2e7e1e950937c27e147f08fdff5d790a28a86ddc4e87021db246",
);

/// `sha512sum tools/synthyrion_griddisco/anchors/donor_anchor.bin` — PROVISIONED (MINTED) 2026-09-17 by the
/// owner's key ceremony (`synthyrion.griddonor.seed.v1`, `<local>\keys\grid_donor.vault`; same manifest, row
/// `GridDonor`).
const GRID_DONOR_FINGERPRINT: [u8; 64] = unhex(
    b"c6f4dcf4638af3fd3f6b40e5ff3135f9d2dd7ee5c72f923aad2b0058aeaa76481df15085131a682b7d273f4aeecbd1c6cb73fcfa80cc7e3de5706737c4e52717",
);

/// `sha512sum boot_legacy/kernel_legacy/anchors/app_selftest_anchor.bin`.
const APP_SELFTEST_FINGERPRINT: [u8; 64] = unhex(
    b"03b892f1503bd74678e32599bce2f5575ce4ae02d4690ff7912a3be6edbaad79194b1a316e9d30ec20d78645726623b35a561439215b925d94c3a566ddfe4402",
);

/// `sha512sum boot_legacy/kernel_legacy/anchors/boot_selftest_anchor.bin` — the public half of the DICE key
/// `crates/kernel`'s `BootManifest` derives (proven equal by that crate's `tests/boot_anchor.rs`).
const BOOT_SELFTEST_FINGERPRINT: [u8; 64] = unhex(
    b"c44cd72dc1a0d3d6b8e20d54a2da0ae7462580d7b434d75c198cb1fdb116da90e1c74d7551a45c8f4a4b5a627b97dc64d01fa1fed8fe1f702388e7317e617c9c",
);

/// Decode 128 lowercase hex digits at compile time. A bad digit is a COMPILE error (const panic), so a
/// mistyped fingerprint cannot build into a key that matches nothing silently.
const fn unhex(s: &[u8; 128]) -> [u8; 64] {
    const fn nibble(c: u8) -> u8 {
        match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            _ => panic!("anchor fingerprint: not a lowercase hex digit"),
        }
    }
    let mut out = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        out[i] = (nibble(s[2 * i]) << 4) | nibble(s[2 * i + 1]);
        i += 1;
    }
    out
}

/// A compiled fingerprint, unless it is absent or is the all-zero placeholder's. Split out of
/// [`Anchor::fingerprint`] so the placeholder rule is testable on a value the table does not hold.
pub fn provisioned(raw: Option<[u8; 64]>) -> Option<[u8; 64]> {
    match raw {
        Some(fp) if fp != ZERO_KEY_FINGERPRINT => Some(fp),
        Some(_) => None,
        None => None,
    }
}

impl Anchor {
    /// Every anchor, in declaration order. [`role_of`] searches exactly this list.
    pub const ALL: [Anchor; 5] =
        [Anchor::SynthyrionRelease, Anchor::AppStore, Anchor::GridDonor, Anchor::AppSelfTest, Anchor::BootSelfTest];

    /// The compiled table, BEFORE the placeholder rule. Private: callers get [`Anchor::fingerprint`].
    fn compiled(self) -> Option<[u8; 64]> {
        match self {
            Anchor::SynthyrionRelease => Some(SYNTHYRION_RELEASE_FINGERPRINT),
            Anchor::AppStore => Some(APP_STORE_FINGERPRINT),
            Anchor::GridDonor => Some(GRID_DONOR_FINGERPRINT),
            Anchor::AppSelfTest => Some(APP_SELFTEST_FINGERPRINT),
            Anchor::BootSelfTest => Some(BOOT_SELFTEST_FINGERPRINT),
        }
    }

    /// SHA-512 of this anchor's ML-DSA-87 public key (`crate::anchor_fingerprint`), or `None` when it is
    /// unprovisioned. `None` matches no grant, ever.
    pub fn fingerprint(self) -> Option<[u8; 64]> {
        provisioned(self.compiled())
    }

    /// Whether a key is in place. `false` for the three production anchors today.
    pub fn is_provisioned(self) -> bool {
        self.fingerprint().is_some()
    }

    /// Whether this is a TEST key whose secret is derivable from this repository. A consumer that
    /// requires production trust must not name one.
    pub fn is_test_key(self) -> bool {
        match self {
            Anchor::SynthyrionRelease => false,
            Anchor::AppStore => false,
            Anchor::GridDonor => false,
            Anchor::AppSelfTest => true,
            Anchor::BootSelfTest => true,
        }
    }

    /// Whether a signature under this anchor may yield a FIRST-PARTY grant. Only the keys that sign SYNTHYRION's
    /// own components: the release key, the donor key (`synthyrion_griddisco` runs its donor as our own code) and
    /// the boot self-test key. Never the app-store or app self-test keys — third-party signers cannot mint
    /// unconfined privilege by claiming first-party origin.
    pub fn may_grant_first_party(self) -> bool {
        match self {
            Anchor::SynthyrionRelease => true,
            Anchor::AppStore => false,
            Anchor::GridDonor => true,
            Anchor::AppSelfTest => false,
            Anchor::BootSelfTest => true,
        }
    }

    /// A stable lowercase name for logs and refusal messages.
    pub fn name(self) -> &'static str {
        match self {
            Anchor::SynthyrionRelease => "synt-release",
            Anchor::AppStore => "app-store",
            Anchor::GridDonor => "grid-donor",
            Anchor::AppSelfTest => "app-selftest",
            Anchor::BootSelfTest => "boot-selftest",
        }
    }
}

/// The registered anchor whose fingerprint is `fingerprint`, or `None` — for an unregistered key AND for
/// every unprovisioned anchor, since those have no fingerprint to match.
pub fn role_of(fingerprint: &[u8; 64]) -> Option<Anchor> {
    Anchor::ALL.iter().copied().find(|a| a.fingerprint().as_ref() == Some(fingerprint))
}

/// Why a consumer refused a token it was handed. Every variant names what did not hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PinRefusal {
    /// The consumer's requirement was EMPTY. Refused rather than read as "no restriction": an empty set
    /// that admitted everything would be the fail-open default in one missing constant.
    NothingRequired,
    /// Every anchor the consumer requires ships unprovisioned, so nothing can satisfy it. Carries the
    /// first such anchor so the message names the ceremony that is missing.
    RequiredAnchorUnprovisioned(Anchor),
    /// The token was verified under a registered anchor this consumer does not accept.
    AnchorNotRequired { held: Anchor },
    /// The bytes presented are not the bytes the gate admitted: their content name differs from the
    /// token's. The substitution between admission and execution.
    NotTheAdmittedBytes,
    /// The token was minted from a bare content name (`crate::admit_granting`), with no app id and segment
    /// id recorded, so the consumer cannot recompute a name from the bytes it holds.
    NoBoundSubject,
}

impl PinRefusal {
    /// A stable lowercase name for logs.
    pub fn name(&self) -> &'static str {
        match self {
            PinRefusal::NothingRequired => "nothing-required",
            PinRefusal::RequiredAnchorUnprovisioned(_) => "required-anchor-unprovisioned",
            PinRefusal::AnchorNotRequired { .. } => "anchor-not-required",
            PinRefusal::NotTheAdmittedBytes => "not-the-admitted-bytes",
            PinRefusal::NoBoundSubject => "no-bound-subject",
        }
    }
}

/// **THE PIN.** Accept `held` only if it is one of `required` and `required` is satisfiable at all.
///
/// Order, each step a named refusal: an empty requirement; a requirement made only of unprovisioned
/// anchors (reported before membership, because no token could ever pass it and the operator needs to
/// know that rather than read "wrong key"); then membership. `held` is always a provisioned, registered
/// anchor — a grant carries one only after [`role_of`] matched it — so membership is the whole question
/// once the requirement is satisfiable.
pub fn require(held: Anchor, required: &[Anchor]) -> Result<Anchor, PinRefusal> {
    let Some(first) = required.first() else {
        return Err(PinRefusal::NothingRequired);
    };
    if !required.iter().any(|a| a.is_provisioned()) {
        return Err(PinRefusal::RequiredAnchorUnprovisioned(*first));
    }
    if required.iter().any(|a| *a == held && a.is_provisioned()) {
        Ok(held)
    } else {
        Err(PinRefusal::AnchorNotRequired { held })
    }
}

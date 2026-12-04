// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — measured boot.
//!
//! The build plan pins the whole trust story on a hardware anchor: *"UEFI + Rust bootloader; measured boot
//! into TPM — the boot chain is hashed → attestable,"* and the Key Vault's keys are *"TPM-sealed to the
//! enclave measurement (unlock only inside the genuine enclave)."* This crate models that: each boot stage is
//! **measured** into a PCR by the TPM-style extend operation `PCR ← H(PCR ‖ stage_hash)`, so the final PCR is
//! a tamper-evident fingerprint of the *exact* chain that ran. Secrets can then be **sealed** to a PCR value
//! and will **unseal only when the same chain boots** — a single changed byte anywhere upstream yields a
//! different PCR and the secret stays locked.
//!
//! The hash is **real SHA-512** (`synthyrion_crypto::sha512`) and the PCR is **64 bytes** — see [`hash`] and
//! [`Digest`]. It was SHA-256, defended in [`hash`]'s own doc as "exactly what a TPM's PCR bank uses";
//! true of a TPM, and below this project's floor of *never weaker than SHA-512*. Since the PCR is the one
//! value the entire boot chain reduces to, every refusal below — [`unseal`]'s `current.0 != sealed.to_pcr`
//! and [`unseal_aead`]'s tag check over a key derived from `pcr.0` — was only as strong as that hash.
//! Note the widening was invisible to this crate's own tests: not one of them asserted a width, so all of
//! them passed identically before and after. Earlier this doc described the hash as "a documented
//! placeholder (a small mixing sponge)" long after that stopped being true.
//!
//! # Two sealing paths, and only one of them is safe for storage
//!
//! * [`seal_aead`] / [`unseal_aead`] — ChaCha20+HMAC under `HMAC(root, PCR ‖ domain)` with a caller-supplied
//!   nonce. **This is the path for anything persisted.** Confidential *and* tamper-evident.
//! * [`seal`] / [`unseal`] — a **ChaCha20 keystream** under a key derived per `(root, PCR, domain)`.
//!   Confidentiality-only and unauthenticated, so a blob is still **malleable** and the PCR proves the
//!   *chain* rather than the *bytes*.
//!
//!   This entry previously described a raw XOR against a single 32-byte block repeated as `key[i % 32]`,
//!   with no per-secret input — which meant a secret longer than 32 bytes was a repeating-key XOR, and
//!   any two secrets under one `(root, PCR)` shared a keystream so that XORing the blobs cancelled the
//!   key and leaked `p1 ⊕ p2`. Both are fixed: `domain` is now a mandatory parameter and the pad is a
//!   real keystream. **The doc was accurate about the hole the whole time** — it was found by a
//!   documentation audit, not a proof, and describing a hole is not closing it.
//!
//!   For anything persisted, or anything whose integrity matters, still use [`seal_aead`].
//!
//! `#![forbid(unsafe_code)]`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

/// A 512-bit measurement register value.
///
/// **This was `[u8; 32]` — SHA-256 — and it is the PCR itself.** A TPM's SHA-256 PCR bank is the
/// hardware precedent, and the doc on [`hash`] cited it as justification; but this project's crypto
/// floor is *"never weaker than SHA-512"*, and a PCR is the single value the whole measured-boot
/// chain reduces to. [`unseal`] refuses on `current.0 != sealed.to_pcr` and [`unseal_aead`]'s key is
/// derived from `pcr.0`, so the strength of every refusal in this crate is exactly the collision
/// resistance of the hash that produced the PCR. Widening it is what puts the boot-chain guarantee
/// at the floor rather than one bank below it.
///
/// `Digest` is a type ALIAS, so this width is not enforced by the type system at call sites that
/// spell `[u8; 32]` literally. Anything that stores, copies or iterates a PCR must derive its bound
/// from `DIGEST_LEN` (or from `.len()`), never from a hardcoded 32 — see [`DIGEST_LEN`].
pub type Digest = [u8; 64];

/// The measurement width in bytes, so callers and proofs derive their bounds from the type rather
/// than restating it.
///
/// A loop or slice written as a literal `32` does not move when `Digest` does: it keeps compiling and
/// silently covers **half a digest** while still reporting success. That exact defect was found in
/// `synthyrion_ota`'s tier-4 proof (`for i in 0..31`). Bounds belong here.
pub const DIGEST_LEN: usize = core::mem::size_of::<Digest>();

/// One measured boot stage (bootloader, kernel, initrd, enclave image, …).
#[derive(Clone, Debug)]
pub struct Stage {
    pub name: &'static str,
    pub image: Vec<u8>,
}

/// A Platform Configuration Register: starts at all-zero and is only ever *extended*, never set — so its
/// value is a one-way function of everything measured into it, in order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Pcr(pub Digest);

/// The genesis PCR: all-zero, the value before anything is measured.
///
/// Written by hand because `#[derive(Default)]` stops working at `[u8; 64]` — std only implements
/// `Default` for arrays up to 32 elements. That derive failing is what caught this; had `Digest` been a
/// newtype with its own `Default`, the widening would have compiled silently here.
impl Default for Pcr {
    fn default() -> Self {
        Pcr([0u8; DIGEST_LEN])
    }
}

impl Pcr {
    /// TPM extend: `PCR ← H(PCR ‖ measurement)`. Order-sensitive and irreversible.
    pub fn extend(&mut self, measurement: &Digest) {
        // Capacity derived from the digest width, not a literal — this said 64 when a digest was 32.
        let mut buf = Vec::with_capacity(2 * DIGEST_LEN);
        buf.extend_from_slice(&self.0);
        buf.extend_from_slice(measurement);
        self.0 = hash(&buf);
    }
}

/// Measure a full boot chain into a fresh PCR and return the resulting quote (the final PCR value).
pub fn measure_chain(stages: &[Stage]) -> Pcr {
    let mut pcr = Pcr::default();
    for s in stages {
        let m = hash(&s.image);
        pcr.extend(&m);
    }
    pcr
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// WHERE THE PCR CAME FROM — the question `measure_chain` cannot answer about its own output.
//
// [`Pcr`] is `pub struct Pcr(pub Digest)`. The field is public, so a PCR does not have to have been
// *measured*: any code that can name the type can write the golden value straight in. On real
// silicon that is impossible — a PCR lives inside the TPM and the only operation exposed is extend,
// which is why the construction is trustworthy there. In this tree the register is a Rust struct in
// the address space of the very stack whose integrity it is supposed to establish.
//
// So `measure_chain(...) == golden` is a true statement about a value, and says nothing about how
// that value arose. A compromised stage does not need to defeat SHA-512; it constructs `Pcr(golden)`
// and skips the measurement entirely. That is the *"bypass the copy, never the check"* shape: the
// check is sound and the quantity it checks is forgeable, so the check is bypassed rather than beaten.
//
// [`Quote`] is the fix at the level this crate can reach. It pairs a measurement with a stated
// [`PcrSource`], keeps both fields private so the pairing cannot be assembled by struct literal from
// outside, and [`verify_quote`] REFUSES a software-measured quote **even when the digest matches**.
// A digest computed by possibly-tampered software is self-attestation, which is exactly what
// `synthyrion_boot::Break::NoAnchor` is a finding for.
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// How a [`Quote`]'s measurement was obtained.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PcrSource {
    /// Read out of a **TPM 2.0 PCR bank** — a register this machine's software cannot assign to,
    /// only extend. `bank` names which one (e.g. `"SHA-512"`), because a quote from a weaker bank is
    /// a weaker quote and the distinction must not be lost in transit.
    Tpm2Bank { bank: &'static str },
    /// Computed by [`measure_chain`] in software, in the address space of the stack it describes.
    /// Useful for testing a chain's shape; **worthless as evidence to a remote verifier**, because
    /// anything able to produce it was also able to produce any other value.
    SoftwareMeasured,
}

impl PcrSource {
    /// Can a remote verifier conclude anything from a quote of this source? Only the TPM bank.
    pub fn is_hardware_rooted(self) -> bool {
        matches!(self, PcrSource::Tpm2Bank { .. })
    }

    pub fn label(self) -> &'static str {
        match self {
            PcrSource::Tpm2Bank { .. } => "TPM 2.0 PCR bank (hardware-rooted)",
            PcrSource::SoftwareMeasured => "SOFTWARE-MEASURED — SELF-ATTESTATION, NOT EVIDENCE",
        }
    }
}

/// A measurement **together with the story of where it came from**, which is the only form in which
/// a measurement is evidence. Both fields are private: a `Quote` cannot be assembled by struct
/// literal outside this crate, so a software measurement cannot be relabelled as a TPM read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Quote {
    pcr: Pcr,
    source: PcrSource,
}

impl Quote {
    /// A quote read from a TPM PCR bank. **This is the only constructor that yields evidence**, and
    /// it is the single greppable site in the tree where that claim is made.
    ///
    /// No code in this repository calls it yet, and that is the honest state of the machine rather
    /// than an oversight: nothing here talks to a TPM. See the module docs and
    /// `SYNTHYRION_SECURITY_ARCHITECTURE_RULINGS_2026-08-07.md` §2, which records the boot audit measuring
    /// `chain 0/3 — legacy firmware, no TPM`.
    pub fn from_tpm(pcr: Pcr, bank: &'static str) -> Self {
        Quote { pcr, source: PcrSource::Tpm2Bank { bank } }
    }

    /// A quote computed in software by [`measure_chain`]. Stamped [`PcrSource::SoftwareMeasured`],
    /// and [`verify_quote`] refuses it — it cannot pretend otherwise, because the field is private.
    pub fn software_measured(pcr: Pcr) -> Self {
        Quote { pcr, source: PcrSource::SoftwareMeasured }
    }

    pub fn pcr(&self) -> Pcr {
        self.pcr
    }
    pub fn source(&self) -> PcrSource {
        self.source
    }
}

/// The outcome of checking a quote against a provisioned golden measurement.
///
/// Three outcomes rather than a `bool`, because *"the digest was wrong"* and *"the digest was right
/// and proves nothing"* are different facts and an operator needs to be told which one happened. A
/// boolean would collapse them into a refusal nobody could diagnose.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QuoteVerdict {
    /// Hardware-rooted **and** equal to golden. The only verdict that admits anything.
    Match,
    /// Hardware-rooted, but a different chain booted. Tamper, or a legitimate rebuild.
    WrongMeasurement,
    /// The measurement was produced in software. **Refused regardless of the digest** — including
    /// when it matches golden exactly, which is the case this variant exists for.
    NoHardwareRoot,
}

impl QuoteVerdict {
    /// Whether this verdict admits the machine. Exactly one variant does.
    pub fn is_admitted(self) -> bool {
        matches!(self, QuoteVerdict::Match)
    }
}

/// Check a `quote` against the provisioned `golden` measurement.
///
/// **The source is checked BEFORE the digest, and that order is the point.** A software-measured
/// quote is refused with [`QuoteVerdict::NoHardwareRoot`] even when it equals golden byte for byte,
/// because the code that produced it could equally have produced any other value — a matching digest
/// from an untrusted measurer is not weak evidence, it is no evidence. Comparing first and reporting
/// the source second would produce `Match` for a forged quote, which is the whole defect.
///
/// The digest comparison is constant-time: a verifier that leaks how many leading bytes matched lets
/// an attacker construct a golden-looking measurement a byte at a time.
pub fn verify_quote(golden: &Pcr, quote: &Quote) -> QuoteVerdict {
    if !quote.source.is_hardware_rooted() {
        return QuoteVerdict::NoHardwareRoot;
    }
    if synthyrion_crypto::ct_eq(&golden.0, &quote.pcr.0) {
        QuoteVerdict::Match
    } else {
        QuoteVerdict::WrongMeasurement
    }
}

/// The device's **root sealing secret** — the hardware anchor. In production this is a TPM-held / fuse-burned
/// value that is released *only* to the genuine enclave and **never leaves it or a sealed blob**. It is what
/// makes sealing a real secret rather than a public function of the boot images: a PCR is only a hash of
/// *public* boot code, so binding to the PCR alone lets anyone who knows the expected measurement unseal.
/// Every seal key is derived as `HMAC(root, PCR ‖ domain)`, so unsealing needs BOTH the genuine boot chain
/// (right PCR) AND the genuine device (the root secret).
///
/// **512 bits (CRYPTO-ROOT-CAP-512-1, 2026-11-17).** The type is 64 bytes wide: every key derived from it is a FULL HMAC-SHA-512 output and nothing is narrowed. **What this does NOT claim:
/// there is no hardware root today.** The roots in the tree are IMAGE CONSTANTS (the keystore scene's root is a SHA-512 of a literal, the UEFI loader's `DEVICE_ROOT` is compiled in, DICE is
/// a TODO), so nothing sealed under them is confidential against anyone holding the image or the disk. A root is only as strong as the entropy it came from; a TPM- or DICE-held 512-bit seed from
/// the hardware CSPRNG is the production source this type is sized for, and where a hardware sealing primitive is itself capped at 256 bits that is an OUTSIDE-HARDWARE limit, stated as such.
#[derive(Clone, Copy)]
pub struct SealRoot(pub [u8; 64]);

/// The LEGACY 32-byte device root: read-only, for opening records sealed before 2026-11-17 (the persisted keystore record and credential store). It cannot seal anything.
#[derive(Clone, Copy)]
pub struct LegacySealRoot32(pub [u8; 32]);

impl core::fmt::Debug for LegacySealRoot32 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("LegacySealRoot32(<secret redacted>)")
    }
}

// Redacted Debug — the root secret must never be printed.
impl core::fmt::Debug for SealRoot {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SealRoot(<secret redacted>)")
    }
}

use synthyrion_crypto::seal512::Key512;

const SEAL_XOR_DOMAIN: &[u8] = b"synt-measured-boot/seal-xor-v1";

/// A secret sealed to a specific PCR value — unlockable only under that measurement AND with the device root.
/// `to_pcr` is the *public* measurement (used for the chain check); it no longer yields the key, because the
/// key now requires the [`SealRoot`] secret.
#[derive(Clone, Debug)]
pub struct Sealed {
    to_pcr: Digest,
    blob: Vec<u8>, // secret XORed with HMAC(root, pcr) — confidentiality-only (in-RAM handoff)
}

/// The per-secret sealing key.
///
/// Length-prefixed on `domain`, so ("ab", ...) and ("a", "b"...) cannot collide into one key. Domains
/// are caller-supplied; an ambiguous concatenation would hand back the very collision this exists to
/// prevent, by a side door.
/// Return type is [`CipherKey`], NOT `Digest`. ChaCha20 takes a 256-bit key by definition, so this stays
/// 32 bytes while the PCR widens to 64 — they were the same alias before and that was a coincidence of
/// SHA-256's width, not a shared requirement. Keeping the alias would have made the digest widening
/// silently change the cipher key size.
///
/// The full 64-byte `pcr.0` is fed into the HMAC, so all 512 measurement bits bind the key; only the
/// HMAC's own output is truncated to ChaCha20's key length.
fn stream_key(root: &SealRoot, pcr: &Pcr, domain: &[u8]) -> Key512 {
    let mut buf = Vec::with_capacity(DIGEST_LEN + 8 + domain.len() + SEAL_XOR_DOMAIN.len());
    buf.extend_from_slice(&pcr.0);
    buf.extend_from_slice(SEAL_XOR_DOMAIN);
    buf.extend_from_slice(&(domain.len() as u64).to_le_bytes());
    buf.extend_from_slice(domain);
    // ALL 64 bytes of the HMAC-SHA-512 are the key (CRYPTO-ROOT-CAP-512-1): nothing is narrowed to a 256-bit cipher key any more.
    let mut full = synthyrion_crypto::hmac_sha512(&root.0, &buf);
    let k = Key512::from_prf_output(&full);
    synthyrion_crypto::zeroize::zeroize(&mut full);
    k
}

/// A SHAKE256 keystream under a 512-bit key, XORed over `data`. Confidentiality only (the in-RAM handoff; see [`seal`]); the key is unique per `(root, pcr, domain)`, which is what makes a
/// fixed stream label safe. It replaces a ChaCha20 keystream with a 256-bit key.
fn stream(data: &[u8], key: &Key512) -> Vec<u8> {
    let mut input = Vec::with_capacity(64 + 32);
    input.extend_from_slice(key.expose());
    input.extend_from_slice(b"synt-measured-boot/stream-v2");
    let mut ks = alloc::vec![0u8; data.len()];
    synthyrion_crypto::keccak::shake256(&input, &mut ks);
    synthyrion_crypto::zeroize::zeroize(&mut input);
    let out = data.iter().zip(ks.iter()).map(|(a, b)| a ^ b).collect();
    synthyrion_crypto::zeroize::zeroize(&mut ks);
    out
}

/// Seal `secret` under `pcr` (the genuine boot chain) and `root` (the genuine device), separated from
/// every other secret by `domain`.
///
/// # The two defects this used to have, and why `domain` is now a parameter
///
/// The key was `HMAC(root, PCR ‖ domain_const)` — 32 bytes, deterministic, no per-secret input — and it
/// was repeated over the plaintext as `key[i % 32]`. Both halves of that were wrong:
///
/// * **A secret longer than 32 bytes was a repeating-key XOR.** Any structure in the plaintext — a
///   header, a key format, padding — was recoverable without the root at all. Classical, and solvable
///   by hand.
/// * **Two secrets under the same `(root, pcr)` shared one keystream.** `blob1 ⊕ blob2 == p1 ⊕ p2`: the
///   root cancels and one known plaintext exposes the other. **This is precisely the failure
///   [`synthyrion_memvault`] was fixed for**, sitting one crate away, and nothing here prevented it because
///   there was no per-secret input to derive against.
///
/// Found by a documentation audit rather than a proof — the module doc described the limits accurately
/// and truthfully, and describing a hole is not closing it.
///
/// Both are fixed the same way `synthyrion_memvault` was:
///
/// * **`domain` is a mandatory parameter, not a convention.** Two secrets under one measurement now
///   derive different keys, and the code does not compile without the caller saying which secret this
///   is. A doc comment asking callers to be careful is not an enforcement mechanism.
/// * **The pad is a real ChaCha20 keystream, not a repeated 32-byte block**, so length is no longer a
///   weakness. The key is unique per `(root, pcr, domain)`, which is what makes the all-zero nonce safe.
/// * Key derivation is **HMAC-SHA512** truncated to 32, honouring the project floor of "never weaker
///   than SHA-512". The previous `hmac_sha256` put it below.
///
/// # What is still true and still a limit
///
/// **The blob remains malleable.** Flipping a bit in `blob` flips the same bit in the recovered secret
/// and [`unseal`] returns it happily — the PCR proves the *chain*, never the *bytes*. That is inherent
/// to a stream cipher with no tag and is not fixed here. For anything stored on disk, or anything whose
/// integrity matters, use [`seal_aead`], which is the sound path and the one `synthyrion_authn` already uses.
pub fn seal(root: &SealRoot, secret: &[u8], pcr: &Pcr, domain: &[u8]) -> Sealed {
    Sealed { to_pcr: pcr.0, blob: stream(secret, &stream_key(root, pcr, domain)) }
}

/// Unseal — returns the secret ONLY when `current` matches the sealed PCR; the key additionally requires the
/// device `root`, so a party holding only the blob and the public PCR cannot recover it.
pub fn unseal(root: &SealRoot, sealed: &Sealed, current: &Pcr, domain: &[u8]) -> Option<Vec<u8>> {
    if current.0 != sealed.to_pcr {
        return None; // wrong boot chain → stays locked (this is the whole point)
    }
    Some(stream(&sealed.blob, &stream_key(root, current, domain)))
}

/// The PCR hash — **real SHA-512** (`synthyrion_crypto::sha512`). Forging a boot chain that reproduces a given
/// PCR means finding a SHA-512 (pre)image/collision.
///
/// **This was `synthyrion_crypto::sha256`**, and its own doc defended the choice as *"exactly what a TPM's PCR
/// bank uses"*. That is true of a TPM and irrelevant here: this is not a TPM bank, it is the project's own
/// measurement register, and the project floor is *never weaker than SHA-512*. Matching the weaker of two
/// available primitives because some other system uses it is how a floor gets crossed while every test
/// stays green — nothing in this crate ever asserted the width.
///
/// This function IS the PCR. [`Pcr::extend`] chains it, [`measure_chain`] folds the whole boot into it, and
/// both seal paths derive their keys from the result — so every "wrong chain stays locked" guarantee in this
/// crate is worth exactly the collision resistance of this line.
pub fn hash(data: &[u8]) -> Digest {
    synthyrion_crypto::sha512::sha512(data)
}

// ── tamper-evident sealing — for secrets that live ON DISK ───────────────────────────────────────
//
// [`seal`] is confidentiality-only (XOR stream): fine for an in-RAM handoff, but MALLEABLE — an
// attacker who can edit the stored bytes flips plaintext bits without detection. A persisted
// credential store needs authenticated encryption: [`seal_aead`] wraps the secret in
// ChaCha20+HMAC (`synthyrion_crypto::aead_seal`) under a key derived from the PCR, so a wrong boot
// chain AND a tampered blob both fail the tag check and yield nothing.

/// Domain separator: the AEAD key must differ from the XOR seal's `H(PCR)` even for the same PCR.
const SEAL_AEAD_DOMAIN: &[u8] = b"synt-measured-boot/seal-aead-v2";
/// The version-1 domain (ChaCha20, 256-bit key): used ONLY by the read-only legacy opener.
const SEAL_AEAD_DOMAIN_V1: &[u8] = b"synt-measured-boot/seal-aead-v1";

/// ChaCha20 nonce length — fixed by the cipher, independent of [`DIGEST_LEN`].
const NONCE_LEN: usize = 12;
/// Synthetic-IV length: a FULL HMAC-SHA-512 output (64; it was 32 in format 1). A public per-seal salt, not a measurement, so it does not move with the PCR.
const SIV_LEN: usize = 64;
/// The format-2 frame starts with this magic (8 bytes: `MBSEAL2` and the version). A version-1 frame has no magic and is read ONLY by [`SealedAead::from_bytes_legacy_v1`].
pub const FRAME_MAGIC: [u8; 8] = *b"MBSEAL2\x01";
const LEGACY_SIV_LEN: usize = 32;
const LEGACY_HEADER_LEN: usize = NONCE_LEN + LEGACY_SIV_LEN;
const LEGACY_FRAME_LEN: usize = LEGACY_HEADER_LEN + 4;
/// Byte offset of the `blob_len` field in the on-disk framing: magic ‖ nonce ‖ siv ‖ len ‖ blob.
const HEADER_LEN: usize = FRAME_MAGIC.len() + NONCE_LEN + SIV_LEN;
/// Total framing header: magic ‖ nonce ‖ siv ‖ blob_len(u32 LE).
///
/// Published because a proof has to find the sealed blob inside [`SealedAead::to_bytes`], and a
/// hand-written offset in a test is a silent dependency on this framing — the failure mode that
/// left P4's two-time-pad window measuring HMAC tag bytes.
pub const FRAME_LEN: usize = HEADER_LEN + 4;

/// A secret sealed with authenticated encryption to a boot measurement. Which PCR it is bound to
/// is deliberately NOT stored: unsealing simply tries the current measurement's key, and anything
/// other than the genuine chain fails the tag check — refusal is indistinguishable ciphertext.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedAead {
    nonce: [u8; NONCE_LEN],
    /// Synthetic per-seal salt (SIV). Public, stored with the record, and the reason a caller who
    /// repeats a nonce cannot produce a two-time pad — see [`seal_aead`].
    siv: [u8; SIV_LEN],
    blob: Vec<u8>,
}

/// The per-seal encryption key. `siv` is what separates two seals made under one `(root, pcr)`.
///
/// **This used to be `hmac_sha256(root, pcr ‖ domain)` alone**, with the nonce as the only thing
/// distinguishing two seals — and the nonce came from the CALLER, its freshness asserted only by a doc
/// comment (`"nonce must not repeat for the same (root, PCR)"`, and in `synthyrion_devbind::enroll`,
/// `"nonce must be fresh per enrolment"`). Nothing enforced either. A proof ran the attack from the two
/// public on-disk blobs with no key and recovered a sealed secret verbatim. Same class as the
/// `synthyrion_connect` onion two-time pad and the `synthyrion_memvault`/`synthyrion_secrets` keystream reuse: a comment
/// was the only enforcement.
/// **Was `hmac_sha256`** — below the project floor of "never weaker than SHA-512", exactly as the PCR hash
/// was. Now HMAC-SHA512 truncated to ChaCha20's 256-bit key length, which is the same construction
/// `stream_key` and `synth_iv` already used; truncating a SHA-512 HMAC to 32 bytes is not the same as
/// computing a SHA-256 HMAC, and only the former is at the floor.
fn aead_key(root: &SealRoot, pcr: &Pcr, siv: &[u8; SIV_LEN]) -> Key512 {
    let mut buf = Vec::with_capacity(DIGEST_LEN + SIV_LEN + SEAL_AEAD_DOMAIN.len());
    buf.extend_from_slice(&pcr.0);
    buf.extend_from_slice(SEAL_AEAD_DOMAIN);
    buf.extend_from_slice(siv);
    // HMAC under the device root secret — NOT a bare hash of the public PCR, so knowing the expected measurement is no longer enough to derive the key. ALL 64 bytes are the key.
    let mut full = synthyrion_crypto::hmac_sha512(&root.0, &buf);
    let k = Key512::from_prf_output(&full);
    synthyrion_crypto::zeroize::zeroize(&mut full);
    k
}

/// The SEAL512 nonce: the caller's 12-byte nonce, then the first 12 bytes of the SIV (the key is already unique per SIV, so this only has to be a fixed function of the record).
fn seal_nonce(nonce: &[u8; NONCE_LEN], siv: &[u8; SIV_LEN]) -> [u8; synthyrion_crypto::seal512::NONCE512_LEN] {
    let mut n = [0u8; synthyrion_crypto::seal512::NONCE512_LEN];
    n[..NONCE_LEN].copy_from_slice(nonce);
    n[NONCE_LEN..].copy_from_slice(&siv[..NONCE_LEN]);
    n
}

/// Derive the synthetic IV from the PLAINTEXT under the device root (SIV construction). Two different
/// secrets therefore get different keys even when the caller passes the same nonce, and the same secret
/// sealed twice is deterministic — which is a property, not a leak: it is exactly the `(root, pcr)`-keyed
/// equality an attacker already learns from a deterministic seal, and it removes the RNG this crate has
/// no access to (no_std, no entropy source, no new dependencies) from the security argument entirely.
fn synth_iv(root: &SealRoot, pcr: &Pcr, nonce: &[u8; NONCE_LEN], secret: &[u8]) -> [u8; SIV_LEN] {
    // Capacity from the named widths; the literal `44` here meant "32-byte PCR + 12-byte nonce" and would
    // have silently under-reserved once the PCR became 64 bytes.
    let mut buf = Vec::with_capacity(DIGEST_LEN + NONCE_LEN + 8 + secret.len() + SEAL_AEAD_DOMAIN.len());
    buf.extend_from_slice(SEAL_AEAD_DOMAIN);
    buf.extend_from_slice(&pcr.0);
    buf.extend_from_slice(nonce);
    buf.extend_from_slice(&(secret.len() as u64).to_le_bytes());
    buf.extend_from_slice(secret);
    synthyrion_crypto::hmac_sha512(&root.0, &buf)
}

/// Seal `secret` so it unseals only under `pcr` (genuine boot) AND `root` (genuine device), with integrity.
///
/// **Nonce reuse is not a caller obligation here.** The encryption key is derived from a synthetic IV over
/// the plaintext (SIV), so two seals of different secrets never share a keystream even if the caller passes
/// the same nonce — including the all-zero one. The `nonce` parameter still contributes to the derivation
/// (a fresh one is strictly better) but no longer carries the whole property on its own.
pub fn seal_aead(root: &SealRoot, secret: &[u8], pcr: &Pcr, nonce: [u8; NONCE_LEN]) -> SealedAead {
    let siv = synth_iv(root, pcr, &nonce, secret);
    SealedAead { nonce, siv, blob: synthyrion_crypto::seal512::seal512(&aead_key(root, pcr, &siv), &seal_nonce(&nonce, &siv), SEAL_AEAD_DOMAIN, secret) }
}

/// Unseal under the CURRENT measurement + device root. `None` when the chain differs, the root differs, OR
/// the blob was altered.
///
/// The stored `siv` is re-derived from the RECOVERED plaintext and compared in constant time: a record whose
/// salt was swapped for another record's fails here even though its own tag is intact, so the SIV cannot be
/// used to graft one seal's key onto another's ciphertext.
pub fn unseal_aead(root: &SealRoot, sealed: &SealedAead, current: &Pcr) -> Option<Vec<u8>> {
    let plain = synthyrion_crypto::seal512::open512(&aead_key(root, current, &sealed.siv), SEAL_AEAD_DOMAIN, &sealed.blob)?;
    let expect = synth_iv(root, current, &sealed.nonce, &plain);
    if !synthyrion_crypto::ct_eq(&expect, &sealed.siv) {
        return None; // the salt does not belong to this plaintext — reject rather than return it
    }
    Some(plain)
}

impl SealedAead {
    /// On-disk framing: nonce(12) ‖ siv(32) ‖ blob_len(u32 LE) ‖ blob. Explicit length so a rewritten
    /// file's stale tail past the record is ignored rather than fed to the tag check.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(FRAME_LEN + self.blob.len());
        out.extend_from_slice(&FRAME_MAGIC);
        out.extend_from_slice(&self.nonce);
        out.extend_from_slice(&self.siv);
        out.extend_from_slice(&(self.blob.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.blob);
        out
    }

    /// Parse the format-2 framing above. `None` on truncation or on anything that does not start with [`FRAME_MAGIC`] (a format-1 frame is read ONLY by
    /// [`SealedAead::from_bytes_legacy_v1`]); trailing bytes are tolerated.
    ///
    /// Offsets are derived from the named field widths rather than restated as literals, so a field that changes width moves every offset with it.
    pub fn from_bytes(bytes: &[u8]) -> Option<SealedAead> {
        if bytes.get(..FRAME_MAGIC.len())? != FRAME_MAGIC {
            return None;
        }
        let m = FRAME_MAGIC.len();
        let nonce: [u8; NONCE_LEN] = bytes.get(m..m + NONCE_LEN)?.try_into().ok()?;
        let siv: [u8; SIV_LEN] = bytes.get(m + NONCE_LEN..HEADER_LEN)?.try_into().ok()?;
        let len = u32::from_le_bytes(bytes.get(HEADER_LEN..FRAME_LEN)?.try_into().ok()?) as usize;
        Some(SealedAead { nonce, siv, blob: bytes.get(FRAME_LEN..FRAME_LEN.checked_add(len)?)?.to_vec() })
    }

    /// **LEGACY READ (format 1: nonce(12) ‖ siv(32) ‖ len ‖ ChaCha20 blob), for migration only.** `None` on truncation, and on a frame that starts with [`FRAME_MAGIC`].
    pub fn from_bytes_legacy_v1(bytes: &[u8]) -> Option<LegacySealedAead> {
        if bytes.get(..FRAME_MAGIC.len()).is_some_and(|h| h == FRAME_MAGIC) {
            return None;
        }
        let nonce: [u8; NONCE_LEN] = bytes.get(..NONCE_LEN)?.try_into().ok()?;
        let siv: [u8; LEGACY_SIV_LEN] = bytes.get(NONCE_LEN..LEGACY_HEADER_LEN)?.try_into().ok()?;
        let len = u32::from_le_bytes(bytes.get(LEGACY_HEADER_LEN..LEGACY_FRAME_LEN)?.try_into().ok()?) as usize;
        Some(LegacySealedAead { nonce, siv, blob: bytes.get(LEGACY_FRAME_LEN..LEGACY_FRAME_LEN.checked_add(len)?)?.to_vec() })
    }

    /// Byte range of the SIV inside [`to_bytes`] output. Exposed so proofs that graft or corrupt the salt
    /// address it by name instead of hardcoding `12..44` — a literal range in a test is exactly the thing
    /// that keeps passing while silently pointing at the wrong field.
    pub const fn siv_range() -> core::ops::Range<usize> {
        (FRAME_MAGIC.len() + NONCE_LEN)..HEADER_LEN
    }
}

/// A format-1 sealed record (ChaCha20 under a 256-bit key): read-only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LegacySealedAead {
    nonce: [u8; NONCE_LEN],
    siv: [u8; LEGACY_SIV_LEN],
    blob: Vec<u8>,
}

/// **LEGACY READ.** Unseal a format-1 record under the OLD 32-byte device root, with the old derivations (HMAC-SHA-512 narrowed to 32 bytes; 32-byte SIV), so a migration can re-seal it as format 2
/// under a 512-bit root. Read-only: there is no legacy sealer. `None` for a different chain or root, or a tampered blob.
pub fn unseal_aead_legacy(root: &LegacySealRoot32, sealed: &LegacySealedAead, current: &Pcr) -> Option<Vec<u8>> {
    let derive = |label: &[u8], tail: &[u8]| -> [u8; 64] {
        let mut buf = Vec::new();
        buf.extend_from_slice(&current.0);
        buf.extend_from_slice(label);
        buf.extend_from_slice(tail);
        synthyrion_crypto::hmac_sha512(&root.0, &buf)
    };
    let wide = derive(SEAL_AEAD_DOMAIN_V1, &sealed.siv);
    let mut legacy_key = [0u8; 32];
    legacy_key.copy_from_slice(&wide[..32]);
    let plain = synthyrion_crypto::open_legacy_256_v2(&legacy_key, &sealed.nonce, &sealed.blob)?;
    // the stored SIV must be the one this plaintext derives (the v1 construction)
    let mut buf = Vec::new();
    buf.extend_from_slice(SEAL_AEAD_DOMAIN_V1);
    buf.extend_from_slice(&current.0);
    buf.extend_from_slice(&sealed.nonce);
    buf.extend_from_slice(&(plain.len() as u64).to_le_bytes());
    buf.extend_from_slice(&plain);
    let expect = synthyrion_crypto::hmac_sha512(&root.0, &buf);
    if !synthyrion_crypto::ct_eq(&expect[..LEGACY_SIV_LEN], &sealed.siv) {
        return None;
    }
    Some(plain)
}

/// The historical repeated-block XOR, kept only as a reader for the fixed defect. `key` is a
/// [`CipherKey`], not a `Digest` — and the modulus comes from `key.len()`, not a literal `32`, so it
/// cannot drift from the array it indexes.
#[allow(dead_code)] // kept for the seal_aead path's reader; the stream path no longer uses it
fn xor(data: &[u8], legacy_key: &[u8; 32]) -> Vec<u8> {
    data.iter().enumerate().map(|(i, &b)| b ^ legacy_key[i % legacy_key.len()]).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    // A stand-in device root secret (production: TPM/fuse-held).
    const ROOT: SealRoot = SealRoot([0x42; 64]);
    use alloc::{vec, vec::Vec};

    fn chain() -> Vec<Stage> {
        vec![
            Stage { name: "bootloader", image: b"uefi-rust-bootloader-v1".to_vec() },
            Stage { name: "kernel", image: b"synt-microkernel".to_vec() },
            Stage { name: "enclave", image: b"key-vault-enclave".to_vec() },
        ]
    }

    #[test]
    fn same_chain_yields_same_quote() {
        assert_eq!(measure_chain(&chain()), measure_chain(&chain()));
    }

    #[test]
    fn a_tampered_stage_changes_the_quote() {
        let good = measure_chain(&chain());
        let mut bad = chain();
        bad[1].image = b"synt-microkernel-BACKDOORED".to_vec();
        assert_ne!(good, measure_chain(&bad), "any change upstream must change the PCR");
    }

    #[test]
    fn extend_is_order_sensitive() {
        let a = hash(b"A");
        let b = hash(b"B");
        let mut p1 = Pcr::default();
        p1.extend(&a);
        p1.extend(&b);
        let mut p2 = Pcr::default();
        p2.extend(&b);
        p2.extend(&a);
        assert_ne!(p1, p2, "extend order must matter (it's a chain, not a set)");
    }

    #[test]
    fn secret_unseals_only_under_the_genuine_boot() {
        let good = measure_chain(&chain());
        let secret = b"SYNT_GRID_SECRET_material";
        let sealed = seal(&ROOT, secret, &good, b"t");
        // genuine chain AND the matching domain → unlocks
        assert_eq!(unseal(&ROOT, &sealed, &measure_chain(&chain()), b"t").as_deref(), Some(&secret[..]));
        // a tampered chain → stays locked
        let mut bad = chain();
        bad[0].image = b"evil-bootkit".to_vec();
        assert_eq!(unseal(&ROOT, &sealed, &measure_chain(&bad), b"t"), None);
        // the RIGHT chain under the WRONG domain does not unlock either — which is the whole point of
        // the new parameter, and is the assertion that would have failed before this fix.
        assert_ne!(unseal(&ROOT, &sealed, &good, b"other").as_deref(), Some(&secret[..]));
    }

    #[test]
    fn empty_chain_is_the_zero_extended_baseline() {
        assert_eq!(measure_chain(&[]), Pcr::default());
    }

    // ── tamper-evident sealing (seal_aead) — the on-disk credential-store variant ────────────────

    #[test]
    fn aead_seal_roundtrips_under_the_genuine_boot() {
        let good = measure_chain(&chain());
        let sealed = seal_aead(&ROOT, b"persisted credential", &good, [7u8; 12]);
        assert_eq!(unseal_aead(&ROOT, &sealed, &good).as_deref(), Some(&b"persisted credential"[..]));
    }

    #[test]
    fn aead_seal_refuses_a_different_boot_chain() {
        let good = measure_chain(&chain());
        let sealed = seal_aead(&ROOT, b"persisted credential", &good, [7u8; 12]);
        let mut bad = chain();
        bad[0].image = b"evil-bootkit".to_vec();
        assert_eq!(unseal_aead(&ROOT, &sealed, &measure_chain(&bad)), None);
    }

    #[test]
    fn aead_seal_detects_a_tampered_blob() {
        // The XOR seal is malleable: a flipped ciphertext bit silently flips a plaintext bit. The
        // AEAD seal must REFUSE, because an on-disk record an attacker can edit needs integrity.
        let good = measure_chain(&chain());
        let sealed = seal_aead(&ROOT, b"persisted credential", &good, [7u8; 12]);
        let mut bytes = sealed.to_bytes();
        let last = bytes.len() - 1;
        bytes[last] ^= 0x01;
        let reloaded = SealedAead::from_bytes(&bytes).expect("length framing still intact");
        assert_eq!(unseal_aead(&ROOT, &reloaded, &good), None, "bit-flip must be detected, not decrypted");
    }

    #[test]
    fn aead_seal_serialization_roundtrips_and_tolerates_a_stale_tail() {
        // A rewritten store file can leave stale bytes past the record; decode must ignore them.
        let good = measure_chain(&chain());
        let sealed = seal_aead(&ROOT, b"persisted credential", &good, [9u8; 12]);
        let mut bytes = sealed.to_bytes();
        bytes.extend_from_slice(b"stale tail from a previous longer record");
        let reloaded = SealedAead::from_bytes(&bytes).expect("trailing garbage is not corruption");
        assert_eq!(unseal_aead(&ROOT, &reloaded, &good).as_deref(), Some(&b"persisted credential"[..]));
    }

    #[test]
    fn knowing_the_public_pcr_without_the_root_secret_cannot_unseal() {
        // RED-TEAM (audit fix): a PCR is a hash of PUBLIC boot images. An attacker who holds the sealed blob
        // and knows the exact expected measurement must STILL fail without the device root secret.
        let good = measure_chain(&chain());
        let sealed = seal_aead(&ROOT, b"crown-jewel", &good, [7u8; 12]);
        // attacker reproduces the genuine PCR (public info) but guesses a different root -> refused
        let attacker_root = SealRoot([0xEE; 64]);
        assert_eq!(unseal_aead(&attacker_root, &sealed, &good), None, "root secret is required");
        // the XOR seal is likewise root-bound: right PCR, wrong root -> not the secret
        let xs = seal(&ROOT, b"crown-jewel", &good, b"t");
        assert_ne!(unseal(&attacker_root, &xs, &good, b"t").as_deref(), Some(&b"crown-jewel"[..]));
        // and the genuine device recovers it
        assert_eq!(unseal_aead(&ROOT, &sealed, &good).as_deref(), Some(&b"crown-jewel"[..]));
    }

    #[test]
    fn aead_from_bytes_rejects_truncation() {
        let good = measure_chain(&chain());
        let bytes = seal_aead(&ROOT, b"persisted credential", &good, [9u8; 12]).to_bytes();
        for cut in [0usize, 1, bytes.len() / 2, bytes.len() - 1] {
            assert!(SealedAead::from_bytes(&bytes[..cut]).is_none(), "truncated at {} must fail", cut);
        }
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — the NETWORK-KEXEC ADMISSION DECISION (`synthyrion_netboot`).
//!
//! One question, one place: **may the box jump to the kernel image sitting in its staging window?**
//! The receiver (`boot_legacy/kernel_legacy/src/main.rs`) does the DMA, the staging writes and the `jmp`;
//! this crate owns the decision, and it is the only thing that may say yes.
//!
//! # The defect this closes
//!
//! `netboot` shipped as an INTEGRITY check standing in for an AUTHENTICITY check. The box compared a
//! SHA digest of the staged image against 32 bytes that arrived **in the sender's own packet**, so an
//! attacker who could put a UDP datagram on the LAN supplied both the image *and* the value it was
//! checked against, and the check passed by construction. A hash proves the bytes did not rot in
//! transit. It says nothing whatsoever about who sent them. That is why the `netboot` feature has
//! been default-off since it was written, and it is recorded verbatim in
//! `proofs/synthyrion_netboot_send.ps1`'s header and in `kernel_legacy/Cargo.toml` as **M-1**.
//!
//! The fix is an **ML-DSA-87 signature (FIPS 204, CNSA 2.0 Category 5)** over the image, verified
//! against a public key the running kernel already holds.
//!
//! # The load-bearing property: the verifying key never travels with the payload
//!
//! A public key that arrives alongside the thing it authenticates authenticates nothing — the
//! attacker simply ships their own key with their own image. So **there is no way to put a public
//! key into this decision from the wire.** [`Receiver::decide`] takes its anchors as a caller-supplied
//! `&[[u8; PK_LEN]]`, and the only caller in the tree passes a `static` filled by `include_bytes!`
//! from the source tree at build time, i.e. a `.rodata` constant inside the running image. The wire
//! format defined here has **no public-key packet type at all**; [`classify`] can produce
//! [`Packet::Data`], [`Packet::SigChunk`], [`Packet::Done`] or [`Packet::Malformed`], and none of
//! those carries a key. Search this crate for `PK_LEN` and every occurrence is either a length
//! constant or the anchors *parameter*.
//!
//! ## Why an anchor compiled into the image, and how it survives a kernel replacement
//!
//! The whole point of netboot is that the kernel gets replaced. An anchor is only useful if the
//! REPLACEMENT can still verify the update after it. The anchor therefore lives in the **source
//! tree**, so it is compiled into *every* image built from that tree — including the one that gets
//! netbooted in. A netbooted kernel comes up holding the same anchors and can authenticate the next
//! update. Nothing has to be carried across the jump in RAM, and nothing has to be persisted.
//!
//! The rejected alternatives, and why:
//!
//! * **In RAM at a fixed address, handed across the jump** — erased by a power cycle, which is
//!   exactly when you need it. It also makes the trust root WRITABLE by anything with a stray
//!   pointer; the value in `.rodata` cannot be changed without replacing the image, and replacing
//!   the image needs a signature. That is the loop closing.
//! * **On disk / in NVRAM** — the firmware boot path has no key store yet, and the floor case for this
//!   OS is one machine with one disk and no network. A writable anchor is a weaker anchor.
//! * **In the packet** — the defect being fixed.
//!
//! **Consequence, stated because it is an operational cost and not a detail: rotating the signing
//! key requires a signed update.** Build a kernel carrying the NEW anchor, sign that kernel with the
//! OLD key, push it. From then on the box trusts the new key. That is the standard secure-boot
//! rotation ladder and it is the price of a non-writable trust root.
//!
//! [`ANCHOR_SLOTS`] is 2 for that reason: a PRIMARY and a RECOVERY anchor, intended to be held in
//! different custody. A signature verifying under EITHER is accepted. Losing one key does not end
//! the box's ability to be updated over the air; losing both means USB reflash forever.
//!
//! # The digest is SHA3-512 (2026-08-22). It was not replaced by the signature, it was joined by it
//!
//! The 32-byte wire digest is still there and is still a TRUNCATION, never a native 32-byte hash —
//! the field is a WIDTH constraint, not a strength budget. It keeps doing the job it was always
//! right for: telling a dropped packet apart from an attack, cheaply, so `resend` still means
//! `resend`. It is also the cheap pre-filter in front of the expensive lattice verify.
//!
//! What is SIGNED is `u32be(len) ‖ SHA3-512(image)` — the **full 64-byte** digest, not the truncated
//! wire field, because the signed preimage has no 32-byte width constraint and there is no reason to
//! hand a forger 128-bit collision resistance when 256-bit is free. The length is in the preimage so
//! a truncated or extended image is a different message and cannot reuse the signature.
//!
//! ## Why it moved off SHA-512, and why the day it moved is the whole story
//!
//! the owner's ruling, 2026-08-22: *"sha3-512 as everything should be the same."* The path already
//! depends on Keccak — ML-DSA-87 is DEFINED over SHAKE-256 — so SHA-512 was the only SHA-2 left in
//! a chain that is otherwise FIPS 202 end to end, and it was pulling a second hash construction
//! into a kernel that is 1 KB from its own NIC's DMA rings.
//!
//! **This change is a signature-invalidating migration and it was made on the ONE day it was free.**
//! Every signature ever produced under the old digest verifies against nothing after it. On
//! 2026-08-22 the count of such signatures was ZERO, because both anchor slots were still 2,592
//! bytes of zeros and no key had been minted. The order was DIGEST FIRST, KEYGEN SECOND, and the
//! reverse order would have cost a signed rotation ladder on every provisioned box. Anyone reading
//! this while contemplating a further hash change: the window is closed, and the price is now a
//! kernel built with the new digest, signed with the OLD key, pushed to every box first.
//!
//! # Refusal is the default and it is never a downgrade
//!
//! [`Verdict`] is a closed enum with exactly one accepting variant, and [`Verdict::Accept`] is
//! produced at exactly one place in this crate. A **missing** signature is [`Verdict::NoSignature`],
//! a refusal — there is no "the sender did not send one, so fall back to digest-only" path, because
//! that path is the whole attack. An anchorless build is [`Verdict::NoAnchor`], also a refusal, so a
//! kernel built before anyone provisioned a key refuses everything instead of trusting anything.
//!
//! # The denial-of-service this introduces, and the bound on it
//!
//! ML-DSA-87 verification allocates (the `A` matrix alone is `K·L = 56` polynomials). The receiver's
//! heap is a BUMP allocator that never frees, and the attacker controls the staged bytes, so they can
//! always make the cheap digest check pass and drive an unbounded number of verifications until the
//! heap is exhausted. [`Receiver`] therefore counts attempts and refuses past
//! [`MAX_VERIFY_ATTEMPTS`] with [`Verdict::AttemptsExhausted`]. That is a denial of *updates*, which
//! is a refusal; unbounded allocation is a denial of *the box*, which is a crash. The measured cost
//! of one verification is asserted in `tests/allocation_bound.rs` so the constant is MEASURED, not a
//! guess.
//!
//! `#![forbid(unsafe_code)]`, `no_std`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

pub mod abslot;
pub mod update;
pub mod updclient;
use alloc::vec;
use alloc::vec::Vec;

/// ML-DSA-87 public key length (FIPS 204): 2592 bytes. Re-exported so the receiver never has to
/// name `synthyrion_mldsa` to size its anchors.
pub const PK_LEN: usize = synthyrion_mldsa::PK_LEN;
/// ML-DSA-87 signature length (FIPS 204): 4627 bytes.
pub const SIG_LEN: usize = synthyrion_mldsa::SIG_LEN;
/// The 32-byte on-the-wire digest field. SHA3-512 truncated — see [`wire_digest`].
pub const DIGEST_LEN: usize = 32;
/// Largest image the staging window holds — 4 MiB. Mirrors `kernel_legacy`'s own bound; checked here
/// too so a caller that forgot cannot get an oversized slice past the decision.
///
/// IT WAS 0x30000 (196,608 bytes) UNTIL 2026-08-15, against a kernel measuring 449,232 bytes: 2.28x
/// too small, so every real update was refused on length before its signature was ever read. That the
/// two numbers could drift is the point — nothing tied this constant to the physical window it claims
/// to mirror. `kernel_legacy` now carries `assert!(synthyrion_netboot::MAX_IMAGE == SLOT_WINDOW)`, so the
/// mirror is checked by the compiler rather than by whoever remembers to look at both files.
///
/// Sizing this does not size any allocation on the deciding path: the kernel writes received bytes
/// straight into a fixed physical window and `decide` takes the staged bytes as a borrowed slice.
/// The reserved tag range (`TAG_SIG_BASE..=TAG_DONE`, 0xFFFF_FFF0 up) stays far above it, so a `DATA`
/// offset still cannot collide with a tag.
pub const MAX_IMAGE: usize = 0x40_0000;

/// How many trust anchors an image carries. PRIMARY + RECOVERY, meant for different custody; see the
/// crate doc on rotation.
pub const ANCHOR_SLOTS: usize = 2;

/// Bytes of signature per `SIG` packet. 1024 keeps a `SIG` datagram inside the 1500-byte Ethernet
/// MTU, which matters: the receiver reads ONE frame into a 1536-byte buffer and does no IP fragment
/// reassembly, so a 4667-byte DONE packet carrying the signature inline would arrive fragmented and
/// be silently unparseable. The signature is chunked for the same reason the image is.
pub const SIG_CHUNK: usize = 1024;
/// Number of `SIG` packets that make up one signature: `ceil(4627 / 1024)` = 5.
pub const SIG_CHUNKS: usize = SIG_LEN.div_ceil(SIG_CHUNK);

/// `DONE` — verify and (maybe) jump. Payload `[tag][u32be len][32-byte digest]`.
pub const TAG_DONE: u32 = 0xFFFF_FFFF;
/// `SIG` chunk `k` is `TAG_SIG_BASE + k`, `k < SIG_CHUNKS`. Payload `[tag][bytes]`.
///
/// The reserved tag range is `0xFFFF_FFF0..=0xFFFF_FFFF`. Every value in it is far above
/// [`MAX_IMAGE`], so it can never collide with a `DATA` offset — the wire format is extended without
/// a version byte and without invalidating any existing `DATA` packet.
pub const TAG_SIG_BASE: u32 = 0xFFFF_FFF0;

/// Length of a `DONE` payload: tag + length + digest.
pub const DONE_LEN: usize = 4 + 4 + DIGEST_LEN;

/// FIPS 204 signing context. Domain-separates a netboot signature from every other ML-DSA signature
/// this project makes, so a signature harvested from any other subsystem cannot be replayed as a
/// kernel authorisation and vice versa.
pub const CTX: &[u8] = b"SYNT-NETBOOT-KEXEC-v1";

/// Verifications one [`Receiver`] will perform before it stops. See the crate doc's DoS section;
/// the per-verification heap cost this is sized against is measured in `tests/heap.rs`.
pub const MAX_VERIFY_ATTEMPTS: u16 = 32;

/// What a datagram on the netboot port turned out to be. There is deliberately **no variant that
/// carries a public key**; see the crate doc.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Packet<'a> {
    /// Image bytes destined for `staging_base + off`.
    Data { off: usize, bytes: &'a [u8] },
    /// Signature bytes destined for `index * SIG_CHUNK`.
    SigChunk { index: usize, bytes: &'a [u8] },
    /// End of transfer: the declared length and the 32-byte truncated-SHA3-512 wire digest.
    Done { len: usize, digest: &'a [u8] },
    /// Too short, a reserved tag that is not a defined `SIG` index, or a `SIG` chunk of the wrong
    /// size. Never partially applied.
    Malformed,
}

/// Parse one netboot datagram payload. Pure; touches nothing.
pub fn classify(payload: &[u8]) -> Packet<'_> {
    if payload.len() < 4 {
        return Packet::Malformed;
    }
    let tag = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
    if tag == TAG_DONE {
        if payload.len() < DONE_LEN {
            return Packet::Malformed;
        }
        let len = u32::from_be_bytes([payload[4], payload[5], payload[6], payload[7]]) as usize;
        return Packet::Done { len, digest: &payload[8..8 + DIGEST_LEN] };
    }
    if tag >= TAG_SIG_BASE {
        let index = (tag - TAG_SIG_BASE) as usize;
        if index >= SIG_CHUNKS {
            return Packet::Malformed;
        }
        // Exact-length chunks. A short chunk would leave a hole that `have` could not see, and a
        // long one would silently overwrite the next chunk; both are refused rather than repaired.
        if payload.len() - 4 != chunk_len(index) {
            return Packet::Malformed;
        }
        return Packet::SigChunk { index, bytes: &payload[4..] };
    }
    // Anything below the reserved floor is a DATA offset. The caller still bounds-checks against
    // its own staging window before writing; this only says what the packet claims to be.
    Packet::Data { off: tag as usize, bytes: &payload[4..] }
}

/// Bytes carried by `SIG` chunk `index`. All full except the last.
pub const fn chunk_len(index: usize) -> usize {
    let start = index * SIG_CHUNK;
    if start >= SIG_LEN {
        return 0;
    }
    let rest = SIG_LEN - start;
    if rest < SIG_CHUNK {
        rest
    } else {
        SIG_CHUNK
    }
}

/// The outcome of an admission decision. Closed, with exactly one accepting variant.
///
/// Every refusal is a DISTINCT variant rather than a bool, because "it did not verify" and "nobody
/// ever provisioned a key" and "the sender never sent a signature" are three different operator
/// problems and the box has one line of screen to say which.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// The image is authentic, intact, and the caller may jump to it. Produced at exactly one place.
    Accept,
    /// No usable trust anchor is compiled into this image. Every anchor slot is all-zero. The box
    /// cannot authenticate anything and says so instead of trusting anything.
    NoAnchor,
    /// Declared length is zero or larger than the staging window.
    BadLength,
    /// The declared length and the received image do not agree.
    LengthMismatch,
    /// SHA3-512(image)[..32] does not match the wire digest — the classic dropped-packet case.
    /// Integrity, not authenticity: the honest answer is still "resend".
    DigestMismatch,
    /// The signature never arrived, or arrived incomplete. **A refusal, never a downgrade.**
    NoSignature,
    /// A complete signature was checked against every anchor and verified under none of them.
    BadSignature,
    /// This receiver has already spent its verification budget; see [`MAX_VERIFY_ATTEMPTS`].
    AttemptsExhausted,
}

impl Verdict {
    /// One-line reason, for the box's screen. `Accept` has no reason text.
    pub const fn reason(self) -> &'static str {
        match self {
            Verdict::Accept => "",
            Verdict::NoAnchor => "NO TRUST ANCHOR in this image -- REFUSED (cannot authenticate anything)",
            Verdict::BadLength => "declared length out of range -- REFUSED",
            Verdict::LengthMismatch => "declared length != staged length -- REFUSED",
            Verdict::DigestMismatch => "digest mismatch (lost packet?) -- REFUSED, resend",
            Verdict::NoSignature => "NO/INCOMPLETE ML-DSA-87 SIGNATURE -- REFUSED (never a downgrade)",
            Verdict::BadSignature => "ML-DSA-87 SIGNATURE DID NOT VERIFY -- REFUSED (wrong key or forgery)",
            Verdict::AttemptsExhausted => "verification budget spent -- REFUSED (power-cycle to reset)",
        }
    }
}

/// **THE ONE DEFINITION OF THE NETBOOT DIGEST.** SHA3-512 truncated to the protocol's 32-byte field.
///
/// Every other site in the estate that needs this number calls THIS function: `Receiver::decide`
/// (below), `synthyrion_netbootsign` (`sign`, `verify`, `digest`, `recv`) and `kernel_legacy`'s `digest32`.
/// It exists because the digest previously had FOUR independent implementations — the receiver, the
/// kernel's print path, the Rust signer and a PowerShell `[SHA512]::Create()` — and four copies of a
/// hash choice is four places a migration can half-land. A protocol whose two ends disagree about
/// the hash does not fail loudly; it says "resend" forever.
///
/// # Why the wire field is 32 bytes and that is not a weakness
///
/// The DONE packet's digest field is a WIDTH constraint, not a strength budget. 32 bytes of a
/// 64-byte SHA3-512 output is 32 bytes at full SHA3-512 preimage strength — strictly stronger than
/// a native 32-byte hash at the same width, with the wire format byte-for-byte unchanged.
pub fn wire_digest(image: &[u8]) -> [u8; DIGEST_LEN] {
    let mut out = [0u8; DIGEST_LEN];
    out.copy_from_slice(&synthyrion_crypto::keccak::sha3_512(image)[..DIGEST_LEN]);
    out
}

/// The bytes an authorisation signature is made over: `u32be(len) ‖ SHA3-512(image)`.
///
/// The full 64-byte digest, not the truncated wire field. The length is included so a truncated or
/// extended image is a different message; an attacker cannot take a signature over a 100 KiB kernel
/// and re-present it as authorising the first 50 KiB of it.
pub fn signed_preimage(image: &[u8]) -> [u8; 4 + 64] {
    let mut out = [0u8; 4 + 64];
    out[..4].copy_from_slice(&(image.len() as u32).to_be_bytes());
    out[4..].copy_from_slice(&synthyrion_crypto::keccak::sha3_512(image));
    out
}

/// True when a slot holds no key. An all-zero slot is the "not provisioned" placeholder that ships
/// in the tree; it is skipped rather than fed to the verifier, so an unprovisioned build gets
/// [`Verdict::NoAnchor`] instead of burning a verification budget on a key that cannot work.
fn slot_empty(pk: &[u8]) -> bool {
    pk.iter().all(|&b| b == 0)
}

/// Accumulates the chunked signature for ONE transfer.
///
/// Heap-backed rather than an inline `[u8; 4627]`. Exactly one allocation per [`Receiver`], made
/// once at construction and never in the packet path — the receiver's bump allocator never frees, so
/// an allocation per packet would be a remote memory-exhaustion primitive, and a buffer that lives
/// across a whole multi-datagram session does not want to sit in a stack frame the receive loop
/// re-enters.
pub struct SigStage {
    buf: Vec<u8>,
    /// Bit `k` set once chunk `k` has been stored at its exact length.
    have: u32,
}

impl Default for SigStage {
    fn default() -> Self {
        Self::new()
    }
}

impl SigStage {
    pub fn new() -> Self {
        Self { buf: vec![0u8; SIG_LEN], have: 0 }
    }

    /// Store one chunk. Returns false (and stores nothing) if the index or length is wrong.
    pub fn accept(&mut self, index: usize, bytes: &[u8]) -> bool {
        if index >= SIG_CHUNKS || bytes.len() != chunk_len(index) {
            return false;
        }
        let start = index * SIG_CHUNK;
        self.buf[start..start + bytes.len()].copy_from_slice(bytes);
        self.have |= 1 << index;
        true
    }

    /// Every chunk present.
    pub fn complete(&self) -> bool {
        self.have == (1u32 << SIG_CHUNKS) - 1
    }

    /// Bitmask of the chunks received so far — a DISCLOSURE for the operator, so "nothing arrived"
    /// and "one packet was dropped" are distinguishable on screen.
    pub const fn coverage(&self) -> u32 {
        self.have
    }

    /// Forget everything. Called after a refusal so a retransmission starts clean and cannot be
    /// stitched together from two different senders' chunks.
    pub fn reset(&mut self) {
        self.have = 0;
    }

    /// The assembled signature, whether or not it is complete.
    ///
    /// **Check [`SigStage::complete`] first.** Made `pub` (it was crate-private) so `synthyrion_remotecmd`
    /// can reuse this exact stager instead of writing a second one — it assembles the same object,
    /// one ML-DSA-87 signature arriving as MTU-sized UDP chunks, and a second copy would mean a
    /// chunk-handling fix could land in one and not the other. Reading an incomplete buffer yields
    /// zero bytes in the missing chunks, which no verifier accepts; that is why `Receiver::decide`
    /// and `synthyrion_remotecmd::Session::decide` both test `complete()` before they get here.
    pub fn bytes(&self) -> &[u8] {
        &self.buf
    }
}

/// **THE UNFORGEABLE WITNESS THAT ONE IMAGE WAS ADMITTED.** The type `kernel_legacy`'s jump demands.
///
/// # Why a type and not a `Verdict::Accept` check
///
/// [`Verdict`] is a closed enum with one accepting variant and that was the whole gate until
/// 2026-08-22. It is a good gate and it is not an ENFORCED one: nothing stops a caller writing
/// `if v != Verdict::BadSignature { jump() }`, or matching `_ =>` and falling into the jump, or
/// reordering the match so a refusal reaches it. Every one of those compiles, and the estate's
/// standing complaint about this path was exactly that the jump "still does not take an
/// `&Admitted`" -- the third of three named rules, the other two closed months earlier.
///
/// This closes it in the only way that survives someone editing the caller. `Admitted` has one
/// field, it is private, and it is produced at EXACTLY ONE place in this crate: the `Ok` arm of
/// [`Receiver::admit`], on the far side of the ML-DSA-87 verification. Outside this crate the
/// struct literal is a compile error, so a jump that takes `&Admitted` cannot be reached by a
/// caller that skipped, reordered or mis-matched the decision. That is a type error at build time
/// rather than a refusal at run time, on the one instruction in this system that transfers control
/// to bytes that arrived over a network.
///
/// # It is deliberately NOT `Copy`, NOT `Clone` and NOT `Default`
///
/// A witness that could be copied is a witness that could be KEPT: admit image A, hold the token,
/// jump to image B with it. Non-`Copy` and non-`Clone` mean the one that exists came out of the one
/// call that examined the one image, and `#[must_use]` means dropping it on the floor is a warning
/// rather than a silent skipped jump.
///
/// ```compile_fail
/// // A caller outside this crate cannot manufacture one. This doctest FAILS TO COMPILE, which is
/// // the assertion: if the field ever became public, this would start compiling and the test would
/// // go red -- a test that pins the property rather than describing it.
/// let forged = synthyrion_netboot::Admitted { _seal: () };
/// ```
#[must_use = "an Admitted is the authority to JUMP to a received kernel; dropping it silently               cancels an update that passed a lattice signature check"]
pub struct Admitted {
    /// Private. This is the entire mechanism.
    _seal: (),
}

/// One netboot session's state: the signature under assembly and the verification budget.
pub struct Receiver {
    stage: SigStage,
    attempts: u16,
}

impl Default for Receiver {
    fn default() -> Self {
        Self::new()
    }
}

impl Receiver {
    pub fn new() -> Self {
        Self { stage: SigStage::new(), attempts: 0 }
    }

    /// Feed a [`Packet::SigChunk`]. Returns whether it was stored.
    pub fn on_sig_chunk(&mut self, index: usize, bytes: &[u8]) -> bool {
        self.stage.accept(index, bytes)
    }

    /// Chunks received so far, as a bitmask.
    pub const fn sig_coverage(&self) -> u32 {
        self.stage.coverage()
    }

    /// Verifications performed so far.
    pub const fn attempts(&self) -> u16 {
        self.attempts
    }

    /// **THE ADMISSION.** Everything the box knows about this image goes in; an [`Admitted`] comes
    /// out, or the [`Verdict`] that refused it.
    ///
    /// This is the call the KERNEL makes. [`decide`](Self::decide) below returns the bare verdict
    /// and is for callers that want to REPORT rather than jump -- the host receiver, the offline
    /// `verify`, the tests. Both run the identical body, because this one IS the body; a second
    /// implementation of an admission decision is the defect this crate was extracted to end.
    ///
    /// # The signature is the enforcement
    ///
    /// `Result<Admitted, Verdict>` rather than `Verdict`, because a caller cannot get the `Ok` value
    /// without matching the `Ok` arm, and cannot construct one without this crate. A jump that
    /// demands `&Admitted` is therefore unreachable from any path that did not come through here
    /// and pass. That is the property; `Verdict::Accept` was only ever a description of it.
    pub fn admit(
        &mut self,
        anchors: &[[u8; PK_LEN]; ANCHOR_SLOTS],
        image: &[u8],
        declared_len: usize,
        wire_digest: &[u8],
    ) -> Result<Admitted, Verdict> {
        match self.decide(anchors, image, declared_len, wire_digest) {
            // THE ONE AND ONLY PLACE AN `Admitted` COMES INTO EXISTENCE.
            Verdict::Accept => Ok(Admitted { _seal: () }),
            refused => Err(refused),
        }
    }

    /// **THE DECISION.** Everything the box knows about this image goes in; a [`Verdict`] comes out.
    ///
    /// Use [`admit`](Self::admit) if the next thing you do is JUMP: this returns a value a caller can
    /// mishandle, and that is fine for a receiver that prints and a test that asserts.
    ///
    /// `anchors` is the caller's compiled-in trust root. It is a PARAMETER and there is no path from
    /// a received packet to this argument — see the crate doc.
    ///
    /// `image` is the staged bytes. `declared_len` is what the `DONE` packet claimed, checked
    /// against `image.len()` separately so a caller that sliced with the wrong length is refused
    /// rather than trusted. `wire_digest` is the 32-byte field from the `DONE` packet.
    ///
    /// Order matters and is deliberate: cheap and non-allocating checks first, the lattice
    /// verification last, and the attempt budget spent only when a verification actually happens.
    pub fn decide(
        &mut self,
        anchors: &[[u8; PK_LEN]],
        image: &[u8],
        declared_len: usize,
        wire_digest: &[u8],
    ) -> Verdict {
        if image.is_empty() || image.len() > MAX_IMAGE {
            return Verdict::BadLength;
        }
        if declared_len != image.len() {
            return Verdict::LengthMismatch;
        }
        if wire_digest.len() != DIGEST_LEN {
            return Verdict::DigestMismatch;
        }
        if anchors.iter().all(|a| slot_empty(a)) {
            // Checked BEFORE the digest so an unprovisioned box says the useful thing ("no key")
            // rather than the misleading thing ("resend") when someone tries to update it.
            return Verdict::NoAnchor;
        }

        // Integrity. One SHA3-512 pass serves both the 32-byte wire field and the 64-byte signed
        // preimage, so the digest is never computed twice and the two can never disagree.
        let wide = synthyrion_crypto::keccak::sha3_512(image);
        // Constant-time even though the digest is not secret: a short-circuiting `!=` leaks the
        // length of the matching prefix, which is enough to walk a forged digest to a match one byte
        // at a time when an attacker can retry. `synthyrion_ota` made the same call for the same reason.
        if !synthyrion_crypto::ct_eq(&wide[..DIGEST_LEN], wire_digest) {
            return Verdict::DigestMismatch;
        }

        // Authenticity. A missing signature stops here as a REFUSAL. There is no branch below this
        // that reaches Accept without a verification, and no branch anywhere that reaches Accept
        // because a signature was absent.
        if !self.stage.complete() {
            return Verdict::NoSignature;
        }
        if self.attempts >= MAX_VERIFY_ATTEMPTS {
            return Verdict::AttemptsExhausted;
        }
        self.attempts = self.attempts.saturating_add(1);

        let mut preimage = [0u8; 4 + 64];
        preimage[..4].copy_from_slice(&(image.len() as u32).to_be_bytes());
        preimage[4..].copy_from_slice(&wide);

        for pk in anchors.iter() {
            if slot_empty(pk) {
                continue;
            }
            if synthyrion_mldsa::verify(pk, &preimage, CTX, self.stage.bytes()) {
                // The one and only place Accept is produced.
                return Verdict::Accept;
            }
        }
        Verdict::BadSignature
    }

    /// Drop a failed transfer's signature state.
    pub fn reset_signature(&mut self) {
        self.stage.reset();
    }
}

/// Verify a whole image against a DETACHED signature file -- the 4,627-byte `.sig` that `synthyrion_netbootsign sign` writes
/// beside an image (ML-DSA-87 over `u32be(len) || SHA3-512(image)`, context [`CTX`]). The same [`Receiver::decide`] the
/// network path uses, with the signature staged chunk by chunk exactly as it would arrive; a signature of the wrong length
/// is [`Verdict::NoSignature`]. Used by the UEFI A/B loader (`abslot`) to judge a slot file before it may be started.
pub fn verify_detached(anchors: &[[u8; PK_LEN]], image: &[u8], sig: &[u8]) -> Verdict {
    if sig.len() != SIG_LEN {
        return Verdict::NoSignature;
    }
    let mut rx = Receiver::new();
    for k in 0..SIG_CHUNKS {
        let s = k * SIG_CHUNK;
        rx.on_sig_chunk(k, &sig[s..s + chunk_len(k)]);
    }
    rx.decide(anchors, image, image.len(), &wire_digest(image))
}

#[cfg(test)]
mod tests {
    use super::*;

    const IMG: &[u8] = b"a pretend kernel image, long enough to be interesting";

    fn keypair(seed_byte: u8) -> ([u8; PK_LEN], Vec<u8>) {
        let xi = [seed_byte; 32];
        let (pk, sk) = synthyrion_mldsa::keygen_internal(&xi);
        let mut pk_arr = [0u8; PK_LEN];
        pk_arr.copy_from_slice(&pk);
        (pk_arr, sk)
    }

    fn sign_image(sk: &[u8], image: &[u8]) -> Vec<u8> {
        synthyrion_mldsa::sign(sk, &signed_preimage(image), CTX, &[0u8; 32]).expect("sign")
    }

    #[test]
    fn verify_detached_accepts_only_the_signed_bytes_under_the_anchor() {
        let (pk, sk) = keypair(41);
        let (other_pk, _) = keypair(42);
        let sig = sign_image(&sk, IMG);
        assert_eq!(verify_detached(&[pk], IMG, &sig), Verdict::Accept);
        let mut tampered = IMG.to_vec();
        tampered[3] ^= 1;
        assert_eq!(verify_detached(&[pk], &tampered, &sig), Verdict::BadSignature);
        assert_eq!(verify_detached(&[other_pk], IMG, &sig), Verdict::BadSignature);
        assert_eq!(verify_detached(&[pk], IMG, &sig[..SIG_LEN - 1]), Verdict::NoSignature);
        assert_eq!(verify_detached(&[[0u8; PK_LEN]], IMG, &sig), Verdict::NoAnchor);
    }

    fn feed_sig(rx: &mut Receiver, sig: &[u8]) {
        for k in 0..SIG_CHUNKS {
            let s = k * SIG_CHUNK;
            assert!(rx.on_sig_chunk(k, &sig[s..s + chunk_len(k)]));
        }
    }

    fn digest_of(image: &[u8]) -> [u8; DIGEST_LEN] {
        // Deliberately the SHIPPING function, not a second copy of the construction. A test that
        // recomputes the digest its own way passes when the two implementations agree with each
        // other and disagree with the sender, which is exactly the bug that would matter.
        wire_digest(image)
    }

    #[test]
    fn genuine_image_is_accepted() {
        let (pk, sk) = keypair(1);
        let anchors = [pk, [0u8; PK_LEN]];
        let sig = sign_image(&sk, IMG);
        let mut rx = Receiver::new();
        feed_sig(&mut rx, &sig);
        assert_eq!(rx.decide(&anchors, IMG, IMG.len(), &digest_of(IMG)), Verdict::Accept);
    }

    #[test]
    fn recovery_anchor_also_accepts() {
        let (pk_primary, _) = keypair(1);
        let (pk_recovery, sk_recovery) = keypair(2);
        let anchors = [pk_primary, pk_recovery];
        let sig = sign_image(&sk_recovery, IMG);
        let mut rx = Receiver::new();
        feed_sig(&mut rx, &sig);
        assert_eq!(rx.decide(&anchors, IMG, IMG.len(), &digest_of(IMG)), Verdict::Accept);
    }

    // ---------------------------------------------------------------- the probes that must fail --

    /// THE DEFECT, REPRODUCED. A perfectly valid digest, computed over the attacker's own image, and
    /// no signature at all. This is EXACTLY what the old protocol accepted and jumped to.
    #[test]
    fn valid_digest_without_a_signature_is_refused() {
        let (pk, _) = keypair(1);
        let anchors = [pk, [0u8; PK_LEN]];
        let evil = b"attacker's kernel -- digest computed honestly over it".as_slice();
        let mut rx = Receiver::new();
        // No sig chunks fed at all.
        assert_eq!(rx.decide(&anchors, evil, evil.len(), &digest_of(evil)), Verdict::NoSignature);
    }

    #[test]
    fn partial_signature_is_refused_not_downgraded() {
        let (pk, sk) = keypair(1);
        let anchors = [pk, [0u8; PK_LEN]];
        let sig = sign_image(&sk, IMG);
        let mut rx = Receiver::new();
        for k in 0..SIG_CHUNKS - 1 {
            let s = k * SIG_CHUNK;
            rx.on_sig_chunk(k, &sig[s..s + chunk_len(k)]);
        }
        assert_eq!(rx.decide(&anchors, IMG, IMG.len(), &digest_of(IMG)), Verdict::NoSignature);
    }

    #[test]
    fn one_flipped_signature_bit_is_refused() {
        let (pk, sk) = keypair(1);
        let anchors = [pk, [0u8; PK_LEN]];
        let mut sig = sign_image(&sk, IMG);
        sig[100] ^= 0x01;
        let mut rx = Receiver::new();
        feed_sig(&mut rx, &sig);
        assert_eq!(rx.decide(&anchors, IMG, IMG.len(), &digest_of(IMG)), Verdict::BadSignature);
    }

    /// THE NEGATIVE THE WHOLE DESIGN RESTS ON. The attacker has a real ML-DSA-87 keypair, signs
    /// their image correctly with it, and the signature is internally perfect. It is refused because
    /// their key is not in the box, and there is no packet type that could put it there.
    #[test]
    fn attacker_supplied_key_cannot_authorise_anything() {
        let (pk_ours, _) = keypair(1);
        let (pk_theirs, sk_theirs) = keypair(9);
        let evil = b"attacker's kernel, correctly signed by the attacker".as_slice();
        let sig = sign_image(&sk_theirs, evil);

        // Their signature is genuinely valid -- under THEIR key.
        assert!(synthyrion_mldsa::verify(&pk_theirs, &signed_preimage(evil), CTX, &sig));

        // The box only ever consults its own anchors.
        let anchors = [pk_ours, [0u8; PK_LEN]];
        let mut rx = Receiver::new();
        feed_sig(&mut rx, &sig);
        assert_eq!(rx.decide(&anchors, evil, evil.len(), &digest_of(evil)), Verdict::BadSignature);
    }

    /// The wire format has no way to express "here is my public key". Every reserved tag is either a
    /// defined SIG chunk or Malformed; every unreserved tag is DATA, which lands in the staging
    /// window and is covered by the signature it cannot forge.
    #[test]
    fn no_wire_packet_can_carry_a_public_key() {
        // A 2592-byte payload under every reserved tag, and a few unreserved ones.
        let mut pkt = vec![0u8; 4 + PK_LEN];
        for tag in [TAG_SIG_BASE, TAG_SIG_BASE + 4, TAG_SIG_BASE + 5, TAG_SIG_BASE + 14, TAG_DONE] {
            pkt[..4].copy_from_slice(&tag.to_be_bytes());
            match classify(&pkt) {
                Packet::SigChunk { index, .. } => assert!(index < SIG_CHUNKS),
                Packet::Done { .. } | Packet::Malformed => {}
                Packet::Data { .. } => panic!("reserved tag classified as DATA"),
            }
        }
        pkt[..4].copy_from_slice(&0x1234u32.to_be_bytes());
        assert!(matches!(classify(&pkt), Packet::Data { off: 0x1234, .. }));
    }

    #[test]
    fn no_anchor_refuses_before_anything_else() {
        let anchors = [[0u8; PK_LEN], [0u8; PK_LEN]];
        let mut rx = Receiver::new();
        assert_eq!(rx.decide(&anchors, IMG, IMG.len(), &digest_of(IMG)), Verdict::NoAnchor);
        assert_eq!(rx.attempts(), 0, "an unprovisioned box must not spend budget");
    }

    #[test]
    fn digest_mismatch_still_says_resend() {
        let (pk, sk) = keypair(1);
        let anchors = [pk, [0u8; PK_LEN]];
        let sig = sign_image(&sk, IMG);
        let mut rx = Receiver::new();
        feed_sig(&mut rx, &sig);
        let mut bad = digest_of(IMG);
        bad[0] ^= 0xFF;
        assert_eq!(rx.decide(&anchors, IMG, IMG.len(), &bad), Verdict::DigestMismatch);
    }

    /// A signature is over `len ‖ hash`, so it does not transfer to a prefix of its own image.
    #[test]
    fn signature_does_not_transfer_to_a_truncated_image() {
        let (pk, sk) = keypair(1);
        let anchors = [pk, [0u8; PK_LEN]];
        let sig = sign_image(&sk, IMG);
        let short = &IMG[..IMG.len() - 1];
        let mut rx = Receiver::new();
        feed_sig(&mut rx, &sig);
        assert_eq!(rx.decide(&anchors, short, short.len(), &digest_of(short)), Verdict::BadSignature);
    }

    #[test]
    fn declared_length_must_match_the_staged_slice() {
        let (pk, sk) = keypair(1);
        let anchors = [pk, [0u8; PK_LEN]];
        let sig = sign_image(&sk, IMG);
        let mut rx = Receiver::new();
        feed_sig(&mut rx, &sig);
        assert_eq!(rx.decide(&anchors, IMG, IMG.len() - 1, &digest_of(IMG)), Verdict::LengthMismatch);
    }

    #[test]
    fn oversize_and_empty_are_refused() {
        let (pk, _) = keypair(1);
        let anchors = [pk, [0u8; PK_LEN]];
        let mut rx = Receiver::new();
        assert_eq!(rx.decide(&anchors, &[], 0, &digest_of(&[])), Verdict::BadLength);
        let big = vec![0u8; MAX_IMAGE + 1];
        assert_eq!(rx.decide(&anchors, &big, big.len(), &digest_of(&big)), Verdict::BadLength);
    }

    /// The DoS bound is real: a remote peer that can always satisfy the digest cannot drive
    /// unbounded allocation.
    #[test]
    fn verification_budget_is_enforced() {
        let (pk, sk) = keypair(1);
        let anchors = [pk, [0u8; PK_LEN]];
        let mut sig = sign_image(&sk, IMG);
        sig[10] ^= 0x01; // always fails, so the loop keeps going
        let mut rx = Receiver::new();
        feed_sig(&mut rx, &sig);
        for _ in 0..MAX_VERIFY_ATTEMPTS {
            assert_eq!(rx.decide(&anchors, IMG, IMG.len(), &digest_of(IMG)), Verdict::BadSignature);
        }
        assert_eq!(rx.decide(&anchors, IMG, IMG.len(), &digest_of(IMG)), Verdict::AttemptsExhausted);
        assert_eq!(rx.attempts(), MAX_VERIFY_ATTEMPTS);
    }

    #[test]
    fn chunk_lengths_tile_the_signature_exactly() {
        let total: usize = (0..SIG_CHUNKS).map(chunk_len).sum();
        assert_eq!(total, SIG_LEN);
        assert_eq!(SIG_CHUNKS, 5);
        assert_eq!(chunk_len(SIG_CHUNKS - 1), SIG_LEN - (SIG_CHUNKS - 1) * SIG_CHUNK);
    }

    #[test]
    fn wrong_length_sig_chunks_are_rejected_whole() {
        let mut st = SigStage::new();
        assert!(!st.accept(0, &[0u8; SIG_CHUNK - 1]));
        assert!(!st.accept(0, &[0u8; SIG_CHUNK + 1]));
        assert!(!st.accept(SIG_CHUNKS, &[0u8; 1]));
        assert_eq!(st.coverage(), 0);
    }

    #[test]
    fn a_done_packet_shorter_than_the_digest_is_malformed() {
        let mut pkt = vec![0u8; DONE_LEN - 1];
        pkt[..4].copy_from_slice(&TAG_DONE.to_be_bytes());
        assert_eq!(classify(&pkt), Packet::Malformed);
    }

    #[test]
    fn reset_clears_a_failed_transfer() {
        let (_, sk) = keypair(1);
        let sig = sign_image(&sk, IMG);
        let mut rx = Receiver::new();
        feed_sig(&mut rx, &sig);
        assert_eq!(rx.sig_coverage(), (1 << SIG_CHUNKS) - 1);
        rx.reset_signature();
        assert_eq!(rx.sig_coverage(), 0);
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! # The remote-command admission decision
//!
//! **May this datagram reach the box's command dispatcher?** One crate answers that, the way
//! [`synthyrion_netboot`] answers "may this box jump to that image": wire parsing here, the decision in a
//! closed enum with exactly one accepting variant, and the accepting variant produced at exactly one
//! place.
//!
//! ## What this closes
//!
//! `boot_legacy/kernel_legacy`'s `serve` loop routes UDP :9999 into `run_command` — the SAME dispatcher
//! the keyboard shell uses, which is correct and is the point (two command tables are how a remote
//! path comes to accept something the local one refuses). Until this crate existed, what stood
//! between the LAN and that dispatcher was a **pre-shared key compiled into the image**, whose
//! default value is a string in committed source. A box flashed from an unconfigured build answers
//! anyone who has read the repository. That is a remote shell for anyone on the LAN, which is the
//! thing the owner ruled against.
//!
//! ## The shape: UNFORGEABLE, not CHECKED
//!
//! [`Authorized`] has no public constructor and one of its fields is a type nobody outside this
//! crate can name. It is produced by [`Session::decide`] and by nothing else, and `decide` produces
//! it only after an ML-DSA-87 signature has verified. **Holding an `Authorized` IS the certificate
//! that a signature verified.** The kernel's remote entry point takes `&Authorized`, so an
//! unauthenticated command is not "refused at the dispatcher" — it cannot be *expressed*. The
//! compile-fail doctest on [`Authorized`] is the machine-checked half of that claim.
//!
//! This is the [`synthyrion_appreg::Admitted`]-shaped rule the tree already applies to app admission,
//! applied to the network's reach into the shell.
//!
//! ## Post-quantum, and only post-quantum
//!
//! Authenticity is ML-DSA-87 (FIPS 204, CNSA 2.0 Category 5) and nothing else. There is no classical
//! signature path, no hybrid, and no downgrade: a missing signature is [`Verdict::NoSignature`], a
//! refusal, never a fallback to "the digest matched". Integrity uses SHA-512 (via the signature's own
//! preimage); SHA-256 appears nowhere.
//!
//! ## Replay cannot work, by construction rather than by comparison
//!
//! The signed message covers a **32-byte challenge the BOX chose**, and the challenge is *spent* the
//! instant a decision accepts it ([`Verdict::ChallengeSpent`] thereafter). So a recorded valid
//! command re-sent byte-for-byte is refused, and it is refused without comparing anything against a
//! stored list of past commands — there is no list to grow, no window to tune, and no counter that
//! resets to zero when the box reboots.
//!
//! That last clause is the one that matters and is why this is not a monotonic counter. A counter
//! held in RAM starts at zero on every boot, so a command captured before a power-cycle replays
//! after it. A challenge the box picks fresh has no such starting value to rewind to.
//!
//! ## What this does NOT do
//!
//! * **No confidentiality.** Commands and their output travel in the clear. Authenticity was the
//!   ruling and authenticity is what this decides; encryption is a separate property and pretending
//!   one implies the other is how a channel ends up with neither. The post-quantum way to add it is
//!   ML-KEM-1024 (`synthyrion_mlkem`, already in tree): the client's encapsulation key would go INSIDE the
//!   signed preimage — mandatory, so there is no unencrypted mode to negotiate down to — and the box
//!   would seal its output under the encapsulated secret. That is deliberately not built here.
//! * **No authorisation.** An `Authorized` says *this command came from a holder of the anchor's
//!   private key*. It says nothing about whether that principal may run *that particular command*.
//!   The kernel decides that separately, in one place, and refuses `serve`/`net` over the wire.
//! * **No fragment reassembly.** Every packet type fits inside one Ethernet MTU by construction; see
//!   [`SIG_CHUNK`].

#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

/// One command's output capture, counted, and the reply that says when it is not the whole output: before 2026-09-13
/// the kernel dropped output past 8,192 bytes in silence. See the module doc.
pub mod capture;

/// ML-DSA-87 public key length (FIPS 204): 2592 bytes.
pub const PK_LEN: usize = synthyrion_mldsa::PK_LEN;
/// ML-DSA-87 signature length (FIPS 204): 4627 bytes.
pub const SIG_LEN: usize = synthyrion_mldsa::SIG_LEN;

/// How many trust anchors a build carries. PRIMARY + RECOVERY, meant for different custody — the
/// same two-slot arrangement [`synthyrion_netboot`] uses, and for the same reason: losing the primary
/// private key must not mean losing the box.
pub const ANCHOR_SLOTS: usize = 2;

/// Length of the box-chosen challenge. 32 bytes, so guessing one is not a strategy.
pub const CHALLENGE_LEN: usize = 32;

/// Longest command line this channel will carry.
///
/// Small on purpose. The dispatcher's whole vocabulary is short words (`ps`, `mem`, `lspci`,
/// `omni <text>`), the buffer is staged in one datagram, and a generous ceiling here would be a
/// remote way to make the box allocate. 192 bytes is over twice the longest command the shell has.
pub const MAX_CMD: usize = 192;

/// Bytes of signature per `SIG` datagram — the same 1024 [`synthyrion_netboot::SIG_CHUNK`] uses, and it is
/// that constant rather than a copy of its value, so the two can never drift.
pub const SIG_CHUNK: usize = synthyrion_netboot::SIG_CHUNK;
/// Number of `SIG` datagrams that make up one signature: `ceil(4627 / 1024)` = 5.
pub const SIG_CHUNKS: usize = synthyrion_netboot::SIG_CHUNKS;

/// FIPS 204 signing context. **Different from [`synthyrion_netboot::CTX`], deliberately.**
///
/// Domain separation is not decoration here: without it, a signature the owner made to authorise a
/// kernel image would also verify as a signature authorising a shell command, and vice versa. The
/// two authorities have different blast radii and must not be interchangeable even when they happen
/// to be held by the same person.
pub const CTX: &[u8] = b"SYNT-REMOTE-COMMAND-v1";

/// Verifications one [`Session`] will perform before it stops answering.
///
/// The lattice verify is the expensive operation on this path and it is remotely drivable: anyone
/// who can send UDP can ask for one. Capping the count turns "make the box verify forever" into a
/// bounded cost. Same reasoning, same shape, as [`synthyrion_netboot::MAX_VERIFY_ATTEMPTS`].
pub const MAX_VERIFY_ATTEMPTS: u16 = 32;

// ── wire tags ───────────────────────────────────────────────────────────────────────────────────
// One leading byte. Client→box tags are low, box→client tags have the high bit set, so a reflected
// packet (a box's own reply bounced back at it) can never be mistaken for a request.

/// Client → box: "give me a challenge". Carries nothing and is NOT authenticated — it cannot be:
/// authentication is over a challenge that does not exist yet. It reaches no dispatcher, allocates
/// nothing, and its only effect is to make the box choose fresh random bytes.
pub const TAG_HELLO: u8 = 0x01;
/// Client → box: the command line. `[tag][u16be len][bytes]`.
pub const TAG_CMD: u8 = 0x02;
/// Client → box: signature chunk `k`. `[tag][u8 k][bytes]`.
pub const TAG_SIG: u8 = 0x03;
/// Client → box: "decide now". Carries nothing; everything it decides over is already staged.
pub const TAG_EXEC: u8 = 0x04;

/// Box → client: `[tag][32-byte challenge]`.
pub const TAG_CHALLENGE: u8 = 0x81;
/// Box → client: one chunk of captured output. `[tag][u16be idx][u8 more][bytes]`.
pub const TAG_OUT: u8 = 0x82;
/// Box → client: `[tag][u8 verdict code][reason text]`.
pub const TAG_REFUSED: u8 = 0x83;

/// What a datagram on the command port turned out to be.
///
/// There is deliberately **no variant that carries a public key**. The anchors are compiled in; a
/// packet that could supply one would make the signature check a check against the attacker's own
/// key, which is the defect [`synthyrion_netboot`] was written to end and is not being re-introduced here.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Packet<'a> {
    /// Request a fresh challenge.
    Hello,
    /// The command line to be authorised.
    Cmd(&'a [u8]),
    /// Signature bytes destined for `index * SIG_CHUNK`.
    SigChunk { index: usize, bytes: &'a [u8] },
    /// Decide over whatever is staged.
    Exec,
    /// Empty, an unknown tag, a declared length that does not match, an out-of-range chunk index, or
    /// a chunk of the wrong size. **Never partially applied.**
    Malformed,
}

/// Parse one datagram payload. Pure; touches nothing, allocates nothing.
pub fn classify(payload: &[u8]) -> Packet<'_> {
    let Some((&tag, rest)) = payload.split_first() else {
        return Packet::Malformed;
    };
    match tag {
        TAG_HELLO => Packet::Hello,
        TAG_EXEC => Packet::Exec,
        TAG_CMD => {
            if rest.len() < 2 {
                return Packet::Malformed;
            }
            let len = u16::from_be_bytes([rest[0], rest[1]]) as usize;
            // The declared length must match what actually arrived. A short read would authorise a
            // PREFIX of the command the signer signed — `reboot` from `reboot-later` — and a long one
            // would leave trailing bytes outside the signed message.
            if rest.len() - 2 != len || len == 0 || len > MAX_CMD {
                return Packet::Malformed;
            }
            Packet::Cmd(&rest[2..])
        }
        TAG_SIG => {
            let Some((&idx, bytes)) = rest.split_first() else {
                return Packet::Malformed;
            };
            let index = idx as usize;
            if index >= SIG_CHUNKS {
                return Packet::Malformed;
            }
            // Exact-length chunks, for the reason `synthyrion_netboot::classify` gives: a short chunk
            // leaves a hole `have` cannot see, and a long one overruns into the next chunk.
            if bytes.len() != synthyrion_netboot::chunk_len(index) {
                return Packet::Malformed;
            }
            Packet::SigChunk { index, bytes }
        }
        _ => Packet::Malformed,
    }
}

/// The outcome of an admission decision. Closed, with exactly one accepting variant — and the
/// accepting variant carries no data, because what an acceptance produces is an [`Authorized`] and
/// that is returned separately so it cannot be conjured by writing down an enum value.
///
/// Every refusal is a DISTINCT variant rather than a bool. "Nobody ever provisioned a key", "the
/// signature never arrived" and "that exact command already ran" are three different operator
/// problems and the box has one line of screen to say which.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// No usable trust anchor is compiled into this image; every slot is all-zero. The box cannot
    /// authenticate anything and says so instead of trusting anything.
    NoAnchor,
    /// No command has been staged. Nothing to decide over.
    NoCommand,
    /// The staged command is not UTF-8. Refused here rather than lossily repaired, because the bytes
    /// that were SIGNED and the string that would RUN must be the same object.
    NotUtf8,
    /// The signature never arrived, or arrived incomplete. **A refusal, never a downgrade.**
    NoSignature,
    /// A complete signature was checked against every provisioned anchor and verified under none.
    /// Wrong key, tampered command, or a signature over a different (e.g. older) challenge.
    BadSignature,
    /// This challenge has already authorised a command. **The replay refusal.**
    ChallengeSpent,
    /// This session has spent its verification budget; see [`MAX_VERIFY_ATTEMPTS`].
    AttemptsExhausted,
}

impl Verdict {
    /// One-line reason, for the box's screen and for the `REFUSED` datagram.
    pub const fn reason(self) -> &'static str {
        match self {
            Verdict::NoAnchor => "NO TRUST ANCHOR in this image -- REFUSED (cannot authenticate anything)",
            Verdict::NoCommand => "no command staged -- REFUSED",
            Verdict::NotUtf8 => "command is not UTF-8 -- REFUSED",
            Verdict::NoSignature => "NO/INCOMPLETE ML-DSA-87 SIGNATURE -- REFUSED (never a downgrade)",
            Verdict::BadSignature => "ML-DSA-87 SIGNATURE DID NOT VERIFY -- REFUSED (wrong key, tampered, or stale challenge)",
            Verdict::ChallengeSpent => "CHALLENGE ALREADY SPENT -- REFUSED (replay)",
            Verdict::AttemptsExhausted => "verification budget spent -- REFUSED (re-serve to reset)",
        }
    }

    /// A stable byte for the `REFUSED` datagram, so a client can branch on the reason without
    /// parsing English. Numbered from 1; 0 is deliberately not a verdict, so a zero-filled buffer
    /// cannot read as one.
    pub const fn code(self) -> u8 {
        match self {
            Verdict::NoAnchor => 1,
            Verdict::NoCommand => 2,
            Verdict::NotUtf8 => 3,
            Verdict::NoSignature => 4,
            Verdict::BadSignature => 5,
            Verdict::ChallengeSpent => 6,
            Verdict::AttemptsExhausted => 7,
        }
    }
}

/// The witness that a signature verified.
///
/// Its own module so that the type is **unnameable outside this crate** (`E0603`) on top of the
/// field being private (`E0560`). Two locks rather than one, because "the field is private" is a
/// property a future refactor can relax without noticing, and "the type has no name out there" is
/// not.
mod witness {
    /// Zero-sized. It carries no information — its existence *is* the information.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Verified(());

    impl Verified {
        /// Visible to this crate's root only, and called from exactly one place: the branch of
        /// [`super::Session::decide`] that has just seen `synthyrion_mldsa::verify` return true.
        pub(super) const fn new() -> Self {
            Verified(())
        }
    }
}

/// **A command that a post-quantum signature authorised.**
///
/// There is no public constructor and no public field. It is produced by [`Session::decide`] and by
/// nothing else, so a function that takes `&Authorized` cannot be reached with a command that was
/// never verified — the unauthenticated case is not refused at runtime, it fails to compile.
///
/// The borrow is not incidental: the string points into the [`Session`]'s staged buffer, so an
/// `Authorized` cannot outlive the session that decided it, and a session cannot be re-armed with a
/// new command while one is outstanding.
///
/// # The forgery attempt does not compile
///
/// ```compile_fail,E0560
/// // Both fields are private, and `_proof`'s TYPE is not nameable outside the crate either.
/// let forged = synthyrion_remotecmd::Authorized { command: "reboot", _proof: () };
/// ```
///
/// # The real path does
///
/// ```
/// # use synthyrion_remotecmd::{Session, Verdict, CTX};
/// let (pk, sk) = synthyrion_mldsa::keygen_internal(&[7u8; 32]);
/// let mut anchors = [[0u8; synthyrion_remotecmd::PK_LEN]; synthyrion_remotecmd::ANCHOR_SLOTS];
/// anchors[0].copy_from_slice(&pk);
///
/// let mut s = Session::new([9u8; 32]);
/// s.stage_command(b"ps");
/// let sig = synthyrion_mldsa::sign(&sk, &s.signed_preimage().unwrap(), CTX, &[3u8; 32]).unwrap();
/// for k in 0..synthyrion_remotecmd::SIG_CHUNKS {
///     let lo = k * synthyrion_remotecmd::SIG_CHUNK;
///     let hi = lo + synthyrion_netboot::chunk_len(k);
///     assert!(s.stage_sig_chunk(k, &sig[lo..hi]));
/// }
/// let authorized = s.decide(&anchors).expect("a real signature verifies");
/// assert_eq!(authorized.command(), "ps");
/// ```
#[derive(Debug)]
pub struct Authorized<'a> {
    /// The exact command the signature covered. Private: reachable only through
    /// [`Authorized::command`].
    command: &'a str,
    /// Unnameable outside this crate. See [`witness`].
    _proof: witness::Verified,
}

impl<'a> Authorized<'a> {
    /// The authorised command line — byte-identical to what was signed.
    pub const fn command(&self) -> &'a str {
        self.command
    }
}

/// True when an anchor slot holds no key. An all-zero slot is the "not provisioned" placeholder that
/// ships in the tree; it is skipped rather than fed to the verifier, so an unprovisioned build gets
/// [`Verdict::NoAnchor`] instead of burning its budget on a key that cannot work.
fn slot_empty(pk: &[u8; PK_LEN]) -> bool {
    pk.iter().all(|&b| b == 0)
}

/// One `serve` loop's remote-command state: the challenge in force, the command and signature under
/// assembly, and the verification budget.
///
/// One allocation at construction (the signature stager's) and one per staged command. Nothing on
/// the `HELLO` path, which is the only path an unauthenticated peer can drive.
pub struct Session {
    challenge: [u8; CHALLENGE_LEN],
    /// Set when a decision accepted this challenge. **The anti-replay bit.**
    spent: bool,
    cmd: Vec<u8>,
    stage: synthyrion_netboot::SigStage,
    attempts: u16,
}

impl Session {
    /// Open a session around a challenge **the caller chose**.
    ///
    /// The challenge is a parameter and not generated here on purpose. This crate is `no_std` with no
    /// entropy source of its own, and a decision crate that invented its own randomness would be
    /// impossible to test against a fixed vector — the kernel passes real entropy, a test passes a
    /// constant, and neither has to reach for a mode switch that could be flipped in production.
    pub fn new(challenge: [u8; CHALLENGE_LEN]) -> Self {
        Session { challenge, spent: false, cmd: Vec::new(), stage: synthyrion_netboot::SigStage::new(), attempts: 0 }
    }

    /// Install a fresh challenge and drop everything staged under the old one.
    ///
    /// Called after every decision, accepting or refusing. After an ACCEPT it is what stops the next
    /// command re-using a challenge the LAN has now seen; after a REFUSAL it is what stops two
    /// senders' chunks being stitched into one signature.
    pub fn rechallenge(&mut self, challenge: [u8; CHALLENGE_LEN]) {
        self.challenge = challenge;
        self.spent = false;
        self.cmd.clear();
        self.stage.reset();
    }

    /// The challenge in force — what a `CHALLENGE` datagram carries.
    pub const fn challenge(&self) -> &[u8; CHALLENGE_LEN] {
        &self.challenge
    }

    /// Whether this challenge has already authorised a command.
    pub const fn spent(&self) -> bool {
        self.spent
    }

    /// Chunks of signature received so far, as a bitmask. A DISCLOSURE for the operator, so "nothing
    /// arrived" and "one packet was dropped" are distinguishable on screen.
    pub const fn sig_coverage(&self) -> u32 {
        self.stage.coverage()
    }

    /// Verifications performed so far.
    pub const fn attempts(&self) -> u16 {
        self.attempts
    }

    /// Stage the command line. Replaces any previous one; returns false (and stages nothing) if it is
    /// empty or longer than [`MAX_CMD`].
    pub fn stage_command(&mut self, bytes: &[u8]) -> bool {
        if bytes.is_empty() || bytes.len() > MAX_CMD {
            return false;
        }
        self.cmd.clear();
        self.cmd.extend_from_slice(bytes);
        true
    }

    /// Stage one signature chunk. Returns false (and stores nothing) on a wrong index or length.
    pub fn stage_sig_chunk(&mut self, index: usize, bytes: &[u8]) -> bool {
        self.stage.accept(index, bytes)
    }

    /// **The bytes a signature must be made over:** `challenge(32) ‖ u16be(cmd_len) ‖ cmd`.
    ///
    /// Returns `None` when no command is staged. The challenge comes first so a signer cannot be
    /// tricked into producing something that reads as a different message under a different split,
    /// and the length is included so a signature over `reboot-later` cannot be re-presented as
    /// authorising the `reboot` prefix of it — the same argument [`synthyrion_netboot::signed_preimage`]
    /// makes about a truncated kernel image.
    pub fn signed_preimage(&self) -> Option<Vec<u8>> {
        if self.cmd.is_empty() {
            return None;
        }
        let mut out = Vec::with_capacity(CHALLENGE_LEN + 2 + self.cmd.len());
        out.extend_from_slice(&self.challenge);
        out.extend_from_slice(&(self.cmd.len() as u16).to_be_bytes());
        out.extend_from_slice(&self.cmd);
        Some(out)
    }

    /// **THE DECISION.** Everything the box knows about this request goes in; either an
    /// [`Authorized`] comes out, or a [`Verdict`] saying why not.
    ///
    /// `anchors` is the caller's compiled-in trust root. It is a PARAMETER, and there is no path from
    /// a received packet to this argument: [`Packet`] has no variant that carries a key.
    ///
    /// Order is deliberate — the free checks first, the challenge-spent check before any lattice
    /// arithmetic (so replaying a valid packet is *cheap* to refuse, not a way to make the box work),
    /// and the budget spent only when a verification actually happens.
    pub fn decide(&mut self, anchors: &[[u8; PK_LEN]]) -> Result<Authorized<'_>, Verdict> {
        if self.cmd.is_empty() {
            return Err(Verdict::NoCommand);
        }
        if anchors.iter().all(slot_empty) {
            // Checked early so an unprovisioned box says the useful thing ("no key") rather than the
            // misleading thing ("bad signature") to an owner who has not run keygen yet.
            return Err(Verdict::NoAnchor);
        }
        if self.spent {
            return Err(Verdict::ChallengeSpent);
        }
        if !self.stage.complete() {
            return Err(Verdict::NoSignature);
        }
        // Decided before verifying, because the string that RUNS must be the one that was SIGNED. If
        // this ran after verification, a valid signature over non-UTF-8 bytes would burn a budget
        // slot and then be discarded anyway.
        let Ok(command) = core::str::from_utf8(&self.cmd) else {
            return Err(Verdict::NotUtf8);
        };
        if self.attempts >= MAX_VERIFY_ATTEMPTS {
            return Err(Verdict::AttemptsExhausted);
        }
        self.attempts = self.attempts.saturating_add(1);

        let mut preimage = Vec::with_capacity(CHALLENGE_LEN + 2 + self.cmd.len());
        preimage.extend_from_slice(&self.challenge);
        preimage.extend_from_slice(&(self.cmd.len() as u16).to_be_bytes());
        preimage.extend_from_slice(&self.cmd);

        let mut verified = false;
        for pk in anchors.iter() {
            if slot_empty(pk) {
                continue;
            }
            if synthyrion_mldsa::verify(pk, &preimage, CTX, self.stage.bytes()) {
                verified = true;
                break;
            }
        }
        if !verified {
            return Err(Verdict::BadSignature);
        }

        // SPEND FIRST, HAND OUT SECOND. The order is the anti-replay guarantee: there is no path
        // from a verified signature to an `Authorized` that does not pass through this store, so a
        // caller cannot obtain the token and then fail to mark the challenge used.
        self.spent = true;

        // A SUCCESSFUL verification gives its budget slot back (SALVAGE-KERN, 2026-10-01). The budget exists to bound the cost of
        // verifications an attacker can force by sending garbage; a verification that PASSED was made by the key holder, who is not
        // the attacker, and cannot be forged (ML-DSA-87). Before this, a box that answered 32 owner commands in one boot refused the
        // owner for the rest of that boot ("verification budget spent -- re-serve to reset", measured on the old desktop, which
        // runs for days): FAILED attempts are what the cap must count.
        self.attempts = self.attempts.saturating_sub(1);

        // The one and only place an `Authorized` is produced.
        Ok(Authorized { command, _proof: witness::Verified::new() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn anchored(seed: u8) -> ([[u8; PK_LEN]; ANCHOR_SLOTS], Vec<u8>) {
        let (pk, sk) = synthyrion_mldsa::keygen_internal(&[seed; 32]);
        let mut anchors = [[0u8; PK_LEN]; ANCHOR_SLOTS];
        anchors[0].copy_from_slice(&pk);
        (anchors, sk)
    }

    fn stage_signed(s: &mut Session, sk: &[u8], cmd: &[u8]) {
        assert!(s.stage_command(cmd));
        let sig = synthyrion_mldsa::sign(sk, &s.signed_preimage().unwrap(), CTX, &[3u8; 32]).unwrap();
        for k in 0..SIG_CHUNKS {
            let lo = k * SIG_CHUNK;
            assert!(s.stage_sig_chunk(k, &sig[lo..lo + synthyrion_netboot::chunk_len(k)]));
        }
    }

    #[test]
    fn a_signed_command_is_authorized() {
        let (anchors, sk) = anchored(1);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        stage_signed(&mut s, &sk, b"ps");
        assert_eq!(s.decide(&anchors).unwrap().command(), "ps");
    }

    #[test]
    fn an_unsigned_command_is_refused() {
        let (anchors, _) = anchored(1);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        assert!(s.stage_command(b"ps"));
        assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::NoSignature);
    }

    #[test]
    fn a_signature_from_the_wrong_key_is_refused() {
        let (anchors, _) = anchored(1);
        let (_, other_sk) = anchored(2);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        stage_signed(&mut s, &other_sk, b"ps");
        assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::BadSignature);
    }

    #[test]
    fn a_tampered_command_is_refused() {
        let (anchors, sk) = anchored(1);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        stage_signed(&mut s, &sk, b"ps");
        // Swap the command AFTER signing, leaving the signature in place — the man-in-the-middle.
        assert!(s.stage_command(b"reboot"));
        assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::BadSignature);
    }

    #[test]
    fn an_unprovisioned_build_refuses_everything() {
        let anchors = [[0u8; PK_LEN]; ANCHOR_SLOTS];
        let (_, sk) = anchored(1);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        stage_signed(&mut s, &sk, b"ps");
        assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::NoAnchor);
    }

    #[test]
    fn the_same_valid_request_decided_twice_is_refused_the_second_time() {
        let (anchors, sk) = anchored(1);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        stage_signed(&mut s, &sk, b"ps");
        assert!(s.decide(&anchors).is_ok());
        assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::ChallengeSpent);
    }

    #[test]
    fn a_recorded_request_replayed_against_a_fresh_challenge_is_refused() {
        // The other half of replay: the box rolled its challenge, so the captured signature is over
        // a message the box is no longer asking about.
        let (anchors, sk) = anchored(1);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        assert!(s.stage_command(b"ps"));
        let captured = synthyrion_mldsa::sign(&sk, &s.signed_preimage().unwrap(), CTX, &[3u8; 32]).unwrap();

        s.rechallenge([0xCD; CHALLENGE_LEN]);
        assert!(s.stage_command(b"ps"));
        for k in 0..SIG_CHUNKS {
            let lo = k * SIG_CHUNK;
            assert!(s.stage_sig_chunk(k, &captured[lo..lo + synthyrion_netboot::chunk_len(k)]));
        }
        assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::BadSignature);
    }

    #[test]
    fn rechallenge_clears_the_spent_bit_and_the_stage() {
        let (anchors, sk) = anchored(1);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        stage_signed(&mut s, &sk, b"ps");
        assert!(s.decide(&anchors).is_ok());
        s.rechallenge([0x11; CHALLENGE_LEN]);
        assert!(!s.spent());
        assert_eq!(s.sig_coverage(), 0);
        assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::NoCommand);
    }

    #[test]
    fn successful_commands_do_not_spend_the_budget_but_failures_still_do() {
        let (anchors, sk) = anchored(1);
        let (_, other_sk) = anchored(2);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        // far more than MAX_VERIFY_ATTEMPTS legitimate, signed commands in one session: every one must be accepted
        for i in 0..(MAX_VERIFY_ATTEMPTS as usize * 4) {
            s.rechallenge([i as u8; CHALLENGE_LEN]);
            stage_signed(&mut s, &sk, b"uptime");
            assert!(s.decide(&anchors).is_ok(), "command {i} of an honest owner was refused");
        }
        // ...while a flood of forged ones is still cut off at the cap
        let mut forged = 0u32;
        loop {
            s.rechallenge([0x77; CHALLENGE_LEN]);
            stage_signed(&mut s, &other_sk, b"ps");
            match s.decide(&anchors).unwrap_err() {
                Verdict::BadSignature => forged += 1,
                Verdict::AttemptsExhausted => break,
                v => panic!("unexpected {v:?}"),
            }
            assert!(forged <= MAX_VERIFY_ATTEMPTS as u32 + 1, "the cap never fired");
        }
        assert_eq!(forged, MAX_VERIFY_ATTEMPTS as u32);
        // and once exhausted by forgeries, even a good signature is refused (the cost bound is real)
        s.rechallenge([0x78; CHALLENGE_LEN]);
        stage_signed(&mut s, &sk, b"uptime");
        assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::AttemptsExhausted);
    }

    #[test]
    fn the_verification_budget_is_finite() {
        let (anchors, _) = anchored(1);
        let (_, other_sk) = anchored(2);
        let mut s = Session::new([0xAB; CHALLENGE_LEN]);
        for _ in 0..MAX_VERIFY_ATTEMPTS {
            stage_signed(&mut s, &other_sk, b"ps");
            assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::BadSignature);
        }
        assert_eq!(s.decide(&anchors).unwrap_err(), Verdict::AttemptsExhausted);
    }

    #[test]
    fn a_short_or_long_command_packet_is_malformed_not_truncated() {
        // declared 5, carried 2
        assert_eq!(classify(&[TAG_CMD, 0, 5, b'p', b's']), Packet::Malformed);
        // declared 2, carried 2 — the good case, so the assertion above is not passing for free
        assert_eq!(classify(&[TAG_CMD, 0, 2, b'p', b's']), Packet::Cmd(b"ps"));
        assert_eq!(classify(&[TAG_CMD, 0, 0]), Packet::Malformed);
    }

    #[test]
    fn a_sig_chunk_of_the_wrong_length_is_malformed() {
        let full = [0u8; SIG_CHUNK];
        let mut good = alloc::vec![TAG_SIG, 0];
        good.extend_from_slice(&full);
        assert!(matches!(classify(&good), Packet::SigChunk { index: 0, .. }));
        assert_eq!(classify(&[TAG_SIG, 0, 1, 2, 3]), Packet::Malformed);
        // index past the last chunk
        let mut oob = alloc::vec![TAG_SIG, SIG_CHUNKS as u8];
        oob.extend_from_slice(&full);
        assert_eq!(classify(&oob), Packet::Malformed);
    }

    #[test]
    fn no_wire_packet_can_carry_a_public_key() {
        // The property, asserted over the whole tag space rather than argued in a comment: for EVERY
        // leading byte and a payload of the exact size of an ML-DSA-87 public key, nothing classifies
        // as anything that could deliver one.
        let mut buf = alloc::vec![0u8; 1 + PK_LEN];
        for tag in 0u8..=255 {
            buf[0] = tag;
            match classify(&buf) {
                Packet::Hello | Packet::Exec | Packet::Malformed => {}
                Packet::Cmd(c) => assert!(c.len() <= MAX_CMD, "a Cmd cannot be key-sized"),
                Packet::SigChunk { index, bytes } => {
                    assert_eq!(bytes.len(), synthyrion_netboot::chunk_len(index));
                }
            }
        }
    }

    #[test]
    fn box_to_client_tags_never_parse_as_requests() {
        // A reflected reply must not drive the box. Every box→client tag has the high bit set and no
        // client→box tag does, so this is structural rather than a coincidence of the current values.
        for tag in [TAG_CHALLENGE, TAG_OUT, TAG_REFUSED] {
            assert!(tag & 0x80 != 0);
            assert_eq!(classify(&[tag, 1, 2, 3]), Packet::Malformed);
        }
        for tag in [TAG_HELLO, TAG_CMD, TAG_SIG, TAG_EXEC] {
            assert_eq!(tag & 0x80, 0);
        }
    }

    #[test]
    fn every_verdict_has_a_distinct_nonzero_code() {
        let all = [
            Verdict::NoAnchor,
            Verdict::NoCommand,
            Verdict::NotUtf8,
            Verdict::NoSignature,
            Verdict::BadSignature,
            Verdict::ChallengeSpent,
            Verdict::AttemptsExhausted,
        ];
        for (i, a) in all.iter().enumerate() {
            assert_ne!(a.code(), 0, "0 must not be a verdict code");
            assert!(!a.reason().is_empty());
            for b in &all[i + 1..] {
                assert_ne!(a.code(), b.code());
            }
        }
    }

    #[test]
    fn the_signing_context_is_not_the_netboot_context() {
        // If these were ever made equal, a signature authorising a KERNEL IMAGE would also authorise
        // a shell command. Asserted rather than commented.
        assert_ne!(CTX, synthyrion_netboot::CTX);
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — **the sequence spine** (`synthyrion_seqspine`): one monotonic ordering authority that every
//! log references.
//!
//! # The ruling this implements, verbatim
//!
//! From `SYNTHYRION_SECURITY_ARCHITECTURE_RULINGS_2026-08-07.md` §8:
//!
//! > **RULING: the spine carries ORDER, not CONTENT.** One monotonic sequence authority — tiny,
//! > cheap, hard to corrupt — that every log references. Storage stays independent; ordering is
//! > shared.
//!
//! and, in the same section:
//!
//! > **A monotonic sequence source that cannot regress is a prerequisite, not a refinement.**
//!
//! # What is genuinely new here, stated against what already existed
//!
//! This tree already had a monotonic counter and already had a tamper-evident chain, and neither is
//! this crate's job:
//!
//! | existing | what it is | why it is not a spine |
//! |---|---|---|
//! | [`synthyrion_ktrace`](../synthyrion_ktrace)`::KTrace::log` | a `u64` that climbs | **per-ring**. Two rings both start at 0. There is no order BETWEEN them, and multiple logs is the whole design |
//! | `synthyrion_ktrace_worm::WormLog` | SHA-512 chain over sealed records | it commits to **content**. Its `Sealed::Record` carries the message; a record whose content was never retained has nothing to seal |
//! | `synthyrion_access_log` | SHA-512 chain + ML-DSA head | same shape, one subject (key releases). Not shared |
//!
//! **The gap both leave open is the same one:** an entry whose content was *deliberately not kept* —
//! shed under load, redacted by policy, excluded because it is a keystroke — leaves a **hole**. A hole
//! is indistinguishable from a deletion, which hands an attacker a free erase: make enough noise, let
//! the shed policy fire, and the record that mattered is gone with no evidence it existed.
//!
//! **This crate closes it.** A [`Commitment`] is either [`Commitment::Retained`] (a SHA-512 digest of
//! the content some log kept) or [`Commitment::Withheld`] (a reason code, and nothing else). Both take
//! a sequence number and both link into the chain. So:
//!
//! > **The order of events remains provable on a stream that retained no content at all.**
//!
//! That is the property `tests/proofs.rs` P3 quantifies over, and the property
//! `synthyrion_suitectl evstream` re-derives on every suite run — because a detector nobody re-arms is a
//! detector that rots, and this project has measured that happening (the security smoke went 19 days
//! unrun while reading green).
//!
//! # The spine holds NO entries — and that is what makes "tiny" a measurement
//!
//! [`SeqSpine`] is `id + next_seq + head + a fixed counter array`. It never grows. The entries it
//! issues are handed **back to the caller**, and the logs store them; verification
//! ([`verify_order`]) is a free function over a slice the verifier does not own and must not trust.
//! `tests/proofs.rs` P8 pins [`core::mem::size_of`] so "tiny, cheap, hard to corrupt" cannot quietly
//! become a 40 MB in-memory vector.
//!
//! # WHAT THIS DETECTS, AND WHAT IT DOES NOT — the honest matrix
//!
//! Three independent detectors. The table says which fires for which tamper, and **the empty cells
//! are the point** — a claim of "tamper-evident" that does not name its blind spot is a claim, not a
//! property.
//!
//! | tamper | contiguity | link chain | attested head |
//! |---|---|---|---|
//! | an entry removed from the middle | [`OrderFault::SeqSkipped`] | [`OrderFault::LinkMismatch`] | mismatch |
//! | **an entry removed from the TAIL** | — | — | **mismatch — THE ONLY DETECTOR** |
//! | two entries transposed | [`OrderFault::SeqNotIncreasing`] | [`OrderFault::LinkMismatch`] | mismatch |
//! | an entry's commitment edited | — | [`OrderFault::LinkMismatch`] | mismatch |
//! | an entry's log-id edited | — | [`OrderFault::LinkMismatch`] | mismatch |
//! | an entry inserted | [`OrderFault::SeqNotIncreasing`] | [`OrderFault::LinkMismatch`] | mismatch |
//! | **the whole chain rebuilt cleanly** | — | — | **mismatch — THE ONLY DETECTOR** |
//! | a `Retained` commitment swapped for `Withheld` | — | [`OrderFault::LinkMismatch`] | mismatch |
//!
//! **Two rows have exactly one detector, and it is the ML-DSA-87 head signature.** Tail truncation and
//! wholesale rebuild are invisible to any check performed on the stream alone, because a shorter honest
//! stream and a truncated one are byte-identical. [`Entry`] has public fields — deliberately, since the
//! verifier's input arrives from disk and is untrusted by construction — so forging a clean chain is
//! trivial and is *supposed* to be. What is not forgeable is [`attest_head`] over a key the forger does
//! not hold.
//!
//! # Crypto floor
//!
//! SHA-512 ([`chain_hash`], pinned by a FIPS 180-4 known-answer test in `tests/proofs.rs` P7, which is
//! the only shape of test that can tell SHA-512 from any other function returning 64 bytes) and
//! ML-DSA-87 (FIPS 204). **Never SHA-256, never ECDSA/Ed25519/RSA.**
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`), `no_std` + `alloc`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

use alloc::vec::Vec;
use synthyrion_crypto::ct_eq;

/// One link of the spine: **SHA-512**, 64 bytes.
///
/// Named rather than spelled `[u8; 64]` at each site so the width lives in one place. `synthyrion_ktrace_worm`
/// records what happened when it did not: the chain was `[u8; 32]` with the literal written out at a
/// dozen sites, and widening it meant a truncating `copy_from_slice` at each — committing to *half* a
/// digest while `verify` still returned `Ok`.
pub type ChainHash = [u8; 64];

/// Width of a [`ChainHash`]. Derive every buffer capacity from this, never from a literal 32 or 64.
pub const DIGEST_LEN: usize = core::mem::size_of::<ChainHash>();

/// Domain tag for the genesis link. Distinct from [`LINK_CTX`] so a genesis value can never be
/// replayed as an ordinary link, and from [`HEAD_CTX`] so a link can never be replayed as a signature
/// message.
pub const GENESIS_CTX: &[u8] = b"synt-seqspine/genesis/v1";
/// Domain tag for an ordinary chain link.
pub const LINK_CTX: &[u8] = b"synt-seqspine/link/v1";
/// ML-DSA signing context for a head attestation.
pub const HEAD_CTX: &[u8] = b"synt-seqspine/head/v1";

/// The spine's hash function — **real SHA-512** ([`synthyrion_crypto::sha512`]).
///
/// Every refusal this crate can make is worth exactly the strength of this call and no more.
pub fn chain_hash(data: &[u8]) -> ChainHash {
    synthyrion_crypto::sha512::sha512(data)
}

/// Which log an entry belongs to.
///
/// A `u16`, and the **id is what lands in the chain** — never a name. `synthyrion_auditbus` documents the
/// defect that motivates the choice: it hashed a `name()` that returned `"other"` for 65,525 of the
/// 65,536 representable ids, so the sealed record could not attribute an event while the volatile
/// counters could.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LogId(pub u16);

impl LogId {
    /// The kernel trace ring (`synthyrion_ktrace`).
    pub const KERNEL: Self = Self(0);
    /// Security decisions (`synthyrion_secaudit`).
    pub const SECURITY: Self = Self(1);
    /// Process lifecycle.
    pub const PROCESS: Self = Self(2);
    /// Filesystem activity.
    pub const FILE: Self = Self(3);
    /// Network activity.
    pub const NETWORK: Self = Self(4);
    /// Authentication and authorisation.
    pub const AUTH: Self = Self(5);
    /// Cold-tier archive (`SYNTHYRION_SECURITY_ARCHITECTURE_RULINGS` §10 — tier by value, never delete).
    pub const COLD: Self = Self(6);
}

/// Why a log did **not** retain the content of an entry whose ORDER is nevertheless committed.
///
/// This enum is the reason the spine exists. Every variant is a case where a log legitimately holds
/// nothing, and in every one of them the sequence still advances — so a reader can prove the event
/// happened, and where in the order it happened, without the content ever having been stored.
///
/// **Closed, with no wildcard.** "Some other reason" is not representable, so a new way of losing
/// content forces a new variant and a new line in every match — which is how the reason stays
/// answerable instead of collapsing into `Other`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Withheld {
    /// Shed under load. **Log volume is a security property** (rulings §4): an unbounded monitor is a
    /// DoS vector, so shedding is legitimate — but a shed that left a hole would let an attacker erase
    /// a record by generating noise. The ticket is issued anyway; only the content is dropped.
    Shed = 1,
    /// Removed by a redaction policy after the fact.
    Redacted = 2,
    /// Never collected, by standing policy. **This is the keystroke case** (rulings §9, WD-L1): the
    /// event that a keystroke occurred is recordable; the keystroke is not.
    PolicyExcluded = 3,
    /// The sink was unreachable when the event arrived.
    SinkUnavailable = 4,
    /// Content longer than the sink's per-record bound; the bound is a hazard control, not a loss to
    /// hide (a decoder in this tree once reserved 17 GB from a 22-byte header).
    Oversize = 5,
    /// Content compacted into a dictionary elsewhere (rulings §10 — *compact rather than delete*).
    Compacted = 6,
    /// Sealed to a key this reader does not hold. The order is still public; the content is not.
    SealedToOther = 7,
}

impl Withheld {
    /// The on-wire tag. Written explicitly rather than via `as u8` at call sites so the chain layout
    /// does not depend on declaration order.
    pub fn tag(self) -> u8 {
        self as u8
    }
    /// Every variant, for exhaustive sweeps. A new variant that is not added here makes
    /// `tests/proofs.rs` P6 fail its own census, which is the point.
    pub const ALL: [Withheld; 7] = [
        Withheld::Shed,
        Withheld::Redacted,
        Withheld::PolicyExcluded,
        Withheld::SinkUnavailable,
        Withheld::Oversize,
        Withheld::Compacted,
        Withheld::SealedToOther,
    ];
}

/// What the spine commits to for one entry.
///
/// **The whole design is that both arms are first-class.** `Retained` binds the order to a specific
/// content; `Withheld` binds the order to nothing but its own reason code. Neither can be silently
/// converted into the other — the discriminant byte is inside the hash, so swapping a retained entry
/// for a withheld one at the same position breaks the chain (`tests/proofs.rs` P4b).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Commitment {
    /// SHA-512 of the content the log kept.
    Retained(ChainHash),
    /// The log kept nothing, for this stated reason.
    Withheld(Withheld),
}

impl Commitment {
    /// Whether content exists somewhere to be fetched.
    pub fn is_retained(&self) -> bool {
        matches!(self, Commitment::Retained(_))
    }

    /// The commitment for a record whose content digest is `d` — **unless the caller names a reason
    /// the content is not being kept**, in which case the order is committed and the content is not.
    ///
    /// # Why this is one definition and not thirteen
    ///
    /// Stage 4 puts every log producer in this tree on the spine, and each of them needs exactly this
    /// two-armed choice at its own emission point. Written out per crate it is three lines of
    /// `match`, which is small enough that nobody would notice one of them drifting — and the arm that
    /// would drift is `Withheld`, because it is the arm no ordinary run exercises. Stage 3 measured
    /// that asymmetry directly: of nine induced defects, one was visible **only** on the content-free
    /// half (9 of 9 detected with content, 8 of 9 without). **The half that keeps no data is where
    /// detection is hardest**, so it gets one implementation, shared, rather than a copy per caller.
    ///
    /// `withhold` is `Option<Withheld>` rather than a `bool` for the reason [`Withheld`] is a closed
    /// enum at all: "content absent" is never an answer on its own — *why* it is absent is the whole
    /// difference between a shed record and an erased one.
    pub fn for_record(d: ChainHash, withhold: Option<Withheld>) -> Commitment {
        match withhold {
            None => Commitment::Retained(d),
            Some(w) => Commitment::Withheld(w),
        }
    }
}

/// One position in the global order. **This is what a log stores; the spine does not keep it.**
///
/// Fields are public because this arrives from disk, from a peer, from anywhere — the verifier's input
/// is untrusted by construction. Making them private would be theatre: it would not stop a forger
/// (who writes the bytes) and would only stop the verifier's own test suite from staging a tamper.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// Global position. Issued by exactly one [`SeqSpine`] and never reused.
    pub seq: u64,
    /// Which log this entry belongs to.
    pub log: LogId,
    /// Content digest, or the reason there is none.
    pub commit: Commitment,
    /// Hash committing to this entry **and every entry before it**.
    pub link: ChainHash,
}

/// A published (seq, head) pair — the external witness. Publishing this is the whole of
/// `SYNTHYRION_SECURITY_ARCHITECTURE_RULINGS` §12: **publish the ROOT, keep every LEAF private.** One hash
/// reveals nothing and makes tail truncation and wholesale rebuild detectable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Anchor {
    /// The highest sequence the anchor witnesses.
    pub seq: u64,
    /// The chain head at that sequence.
    pub head: ChainHash,
}

/// Where a verification run starts.
///
/// Real logs are verified in **segments** — a reader holding the last week does not hold genesis. A
/// verifier that could only start at genesis would be a verifier nobody could run, and a verifier that
/// silently accepted any starting point would detect nothing. Both are named here so the caller states
/// which one they meant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// The stream begins at the spine's own genesis.
    Genesis {
        /// The spine identity the stream claims to come from.
        spine: u64,
    },
    /// The stream continues after a known, independently-trusted point.
    After(Anchor),
}

/// One thing wrong with a stream's ORDER.
///
/// The three variants are **disjoint by construction and each independently reachable**, which is not
/// a nicety: if `SeqSkipped` could only fire in cases where `LinkMismatch` also fires, one of the two
/// would be a measurement that cannot independently fail, and this project has found 24 of those.
/// `tests/proofs.rs` P5 exercises a tamper that fires each one *alone*.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderFault {
    /// The sequence went backwards or stood still. A transposition or a replay.
    SeqNotIncreasing {
        /// Index within the verified slice.
        at: usize,
        /// The previous entry's sequence.
        prev: u64,
        /// What this entry claimed.
        got: u64,
    },
    /// The sequence jumped. **Entries between `expected` and `got` are missing from this stream** —
    /// either lost, or removed.
    SeqSkipped {
        /// Index within the verified slice.
        at: usize,
        /// The sequence that should have come next.
        expected: u64,
        /// What this entry claimed.
        got: u64,
    },
    /// The entry's own link is not the hash of (running head, this entry). Its content, log-id,
    /// sequence or position was altered.
    LinkMismatch {
        /// Index within the verified slice.
        at: usize,
        /// The sequence the entry claimed.
        seq: u64,
    },
    /// The first entry does not follow from the stated [`Origin`] — the stream was spliced onto a
    /// history it did not come from.
    WrongOrigin,
}

/// The result of verifying a stream's order. A **census**, not a first-fault.
///
/// Returning after the first fault would hide every subsequent one, and a forensic reader needs the
/// whole picture. It also protects the detectors from each other: a first-fault verifier that checks
/// contiguity before links would make `LinkMismatch` unreachable for any tamper that also breaks
/// contiguity, and an unreachable detector is a detector that can be deleted without anything going
/// red.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderReport {
    /// Entries examined. **Zero is never a pass** — see [`OrderReport::conclusive`].
    pub checked: usize,
    /// Every fault found, in stream order.
    pub faults: Vec<OrderFault>,
    /// How many examined entries carried a content digest.
    pub retained: usize,
    /// How many examined entries carried no content at all. **The disclosed denominator**: a report
    /// saying "order verified" over a stream that was 100% withheld is exactly as strong as one over a
    /// stream that retained everything, and a reader is entitled to know which they are holding.
    pub withheld: usize,
    /// The head after the last entry, recomputed honestly. `None` when nothing was checked.
    pub head: Option<ChainHash>,
}

impl OrderReport {
    /// No faults **and** something was actually examined.
    ///
    /// The second half is load-bearing: `faults.is_empty()` alone is true of an empty slice, so a
    /// verifier handed nothing would report the strongest possible result from no evidence.
    pub fn ok(&self) -> bool {
        self.faults.is_empty() && self.conclusive()
    }
    /// Whether this report rests on any evidence at all.
    pub fn conclusive(&self) -> bool {
        self.checked > 0
    }
    /// Fraction of examined entries whose content was NOT retained, in per-mille.
    pub fn withheld_permille(&self) -> u64 {
        if self.checked == 0 {
            return 0;
        }
        (self.withheld as u64) * 1000 / (self.checked as u64)
    }
}

/// Why a [`SeqSpine::resume`] was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResumeError {
    /// The state offered is **behind** an anchor that has already been witnessed. This is the rollback
    /// attack, and it is the one form of regression a single process cannot prevent on its own: a
    /// fresh spine started from an old snapshot has a perfectly self-consistent history.
    WouldRegress {
        /// What the anchor witnesses.
        anchored: u64,
        /// What the offered state claims.
        offered: u64,
    },
    /// The state matches the anchor's sequence but not its head — a fork at the witnessed point.
    HeadDiverged,
    /// The sequence space is exhausted; there is no next sequence to issue.
    Exhausted,
}

/// **The ordering authority.** Tiny, O(1), and holding no entries.
///
/// One process owns one of these. Every log that wants a position calls [`SeqSpine::issue`] and stores
/// the [`Entry`] it gets back. The spine's own state never grows with the number of events, which is
/// what makes "hard to corrupt" tractable — there is almost nothing here to corrupt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeqSpine {
    id: u64,
    next_seq: u64,
    head: ChainHash,
    issued: u64,
    retained: u64,
    /// Indexed by [`Withheld::tag`] minus one. Fixed width — the counters cannot grow either.
    withheld: [u64; 7],
}

impl SeqSpine {
    /// A fresh spine with the given identity.
    ///
    /// The identity is inside the genesis hash, so two spines that issue the same sequence numbers
    /// produce different chains and a stream cannot be moved from one to the other undetected.
    pub fn new(id: u64) -> Self {
        SeqSpine { id, next_seq: 0, head: genesis(id), issued: 0, retained: 0, withheld: [0; 7] }
    }

    /// Resume from persisted state, refusing anything that would go **backwards** relative to an
    /// anchor.
    ///
    /// # What this can and cannot promise
    ///
    /// Within one live spine, regression is impossible: [`SeqSpine::issue`] is the only mutator and it
    /// only ever adds one. Across a restart the guarantee has to come from somewhere else, because a
    /// spine restored from a stale snapshot is internally perfect. **The anchor is that somewhere
    /// else**, and passing `None` is explicitly the weaker call — it is accepted so an initial boot
    /// with no witness yet is expressible, and it is the caller's statement that no witness existed.
    pub fn resume(id: u64, at: &Anchor, witness: Option<&Anchor>) -> Result<Self, ResumeError> {
        if let Some(w) = witness {
            if at.seq < w.seq {
                return Err(ResumeError::WouldRegress { anchored: w.seq, offered: at.seq });
            }
            if at.seq == w.seq && !ct_eq(&at.head, &w.head) {
                return Err(ResumeError::HeadDiverged);
            }
        }
        let next_seq = at.seq.checked_add(1).ok_or(ResumeError::Exhausted)?;
        Ok(SeqSpine { id, next_seq, head: at.head, issued: 0, retained: 0, withheld: [0; 7] })
    }

    /// Take the next position in the global order.
    ///
    /// Returns `None` only when the `u64` sequence space is exhausted. **`None` rather than a wrap**:
    /// a wrapping sequence is a regressing sequence, and the ruling says the source must not regress.
    /// At one billion events per second this arrives in 584 years.
    pub fn issue(&mut self, log: LogId, commit: Commitment) -> Option<Entry> {
        let seq = self.next_seq;
        let next = seq.checked_add(1)?;
        let link = link_hash(&self.head, seq, log, &commit);
        self.head = link;
        self.next_seq = next;
        self.issued += 1;
        match commit {
            Commitment::Retained(_) => self.retained += 1,
            Commitment::Withheld(w) => self.withheld[(w.tag() - 1) as usize] += 1,
        }
        Some(Entry { seq, log, commit, link })
    }

    /// This spine's identity.
    pub fn id(&self) -> u64 {
        self.id
    }
    /// The sequence the next [`SeqSpine::issue`] will take.
    pub fn next_seq(&self) -> u64 {
        self.next_seq
    }
    /// The current head — the value to attest ([`attest_head`]) and publish ([`SeqSpine::anchor`]).
    pub fn head(&self) -> ChainHash {
        self.head
    }
    /// A publishable witness of the current state.
    pub fn anchor(&self) -> Anchor {
        // `next_seq - 1` is the last issued sequence. Before the first issue there is none, and the
        // anchor then witnesses `seq = next_seq` with the genesis head, which `Origin::After` treats
        // as "nothing yet" — the same value `resume` round-trips.
        Anchor { seq: self.next_seq.saturating_sub(1), head: self.head }
    }
    /// Positions issued by **this instance** (not the same as [`SeqSpine::next_seq`] after a resume).
    pub fn issued(&self) -> u64 {
        self.issued
    }
    /// Positions issued by this instance that carried a content digest.
    pub fn retained(&self) -> u64 {
        self.retained
    }
    /// Positions issued by this instance whose content was withheld for `w`.
    ///
    /// **Reduced logging is visible, never silent.** A monitor that sheds under load and does not say
    /// so is a monitor an attacker can turn off with traffic.
    pub fn withheld(&self, w: Withheld) -> u64 {
        self.withheld[(w.tag() - 1) as usize]
    }
    /// Positions issued by this instance whose content was withheld for any reason.
    pub fn withheld_total(&self) -> u64 {
        self.withheld.iter().sum()
    }
}

/// The genesis link for a spine identity.
pub fn genesis(id: u64) -> ChainHash {
    let mut buf = Vec::with_capacity(GENESIS_CTX.len() + 8);
    buf.extend_from_slice(GENESIS_CTX);
    buf.extend_from_slice(&id.to_be_bytes());
    chain_hash(&buf)
}

/// The link hash for one entry. **The single definition of the chain layout.**
///
/// Layout, big-endian throughout so it does not depend on host byte order:
///
/// ```text
/// LINK_CTX || prev(64) || seq(8) || log_id(2) || kind(1) || body
///   kind = 1 -> body = content digest (64)
///   kind = 2 -> body = withheld reason tag (1)
/// ```
///
/// `kind` is inside the hash, so a `Retained` entry and a `Withheld` entry at the same position off
/// the same predecessor hash differently — swapping one for the other is a [`OrderFault::LinkMismatch`]
/// rather than a silent content deletion.
pub fn link_hash(prev: &ChainHash, seq: u64, log: LogId, commit: &Commitment) -> ChainHash {
    let mut buf = Vec::with_capacity(LINK_CTX.len() + DIGEST_LEN + 8 + 2 + 1 + DIGEST_LEN);
    buf.extend_from_slice(LINK_CTX);
    buf.extend_from_slice(prev);
    buf.extend_from_slice(&seq.to_be_bytes());
    buf.extend_from_slice(&log.0.to_be_bytes());
    match commit {
        Commitment::Retained(d) => {
            buf.push(1);
            buf.extend_from_slice(d);
        }
        Commitment::Withheld(w) => {
            buf.push(2);
            buf.push(w.tag());
        }
    }
    chain_hash(&buf)
}

/// **Verify a stream's ORDER.** The keystone entry point.
///
/// Works identically whether every entry carries a content digest or none of them do — the caller is
/// told which they were handed via [`OrderReport::withheld`], and the verdict does not depend on it.
///
/// # Fault attribution, and why the running head follows the DECLARED link
///
/// When entry *i*'s link does not match, the walk continues from the link the entry **declared**, not
/// from the one recomputed. The alternative cascades: one edited entry would mark every entry after it
/// as broken too, and a forensic reader would learn only "something, somewhere". Continuing from the
/// declared value localises the fault to the entry that carries it. The cost is that a *wholesale*
/// rewrite reports cleanly here — which is exactly the row the honest matrix in this module's docs
/// hands to the attested head, and never claims for this function.
pub fn verify_order(origin: Origin, entries: &[Entry]) -> OrderReport {
    let (mut prev_link, prev_seq_start) = match origin {
        Origin::Genesis { spine } => (genesis(spine), None),
        Origin::After(a) => (a.head, Some(a.seq)),
    };
    let mut faults = Vec::new();
    let mut retained = 0usize;
    let mut withheld = 0usize;
    let mut prev_seq: Option<u64> = prev_seq_start;

    for (i, e) in entries.iter().enumerate() {
        // ── detector 1: contiguity, computed from sequence numbers ALONE ──────────────────────
        match prev_seq {
            None => {
                // A genesis-rooted stream must begin at 0. Beginning anywhere else means entries
                // before it exist and are absent — the same erasure `SeqSkipped` names.
                if e.seq != 0 {
                    faults.push(OrderFault::SeqSkipped { at: i, expected: 0, got: e.seq });
                }
            }
            Some(p) => {
                if e.seq <= p {
                    faults.push(OrderFault::SeqNotIncreasing { at: i, prev: p, got: e.seq });
                } else if e.seq != p + 1 {
                    faults.push(OrderFault::SeqSkipped { at: i, expected: p + 1, got: e.seq });
                }
            }
        }

        // ── detector 2: the hash chain, computed from the entry's OWN fields ───────────────────
        let want = link_hash(&prev_link, e.seq, e.log, &e.commit);
        if !ct_eq(&want, &e.link) {
            // The first entry failing to chain from a stated origin is a splice, not an edit —
            // reported separately so "this stream is not from that history" is distinguishable from
            // "this entry was altered".
            if i == 0 {
                faults.push(OrderFault::WrongOrigin);
            }
            faults.push(OrderFault::LinkMismatch { at: i, seq: e.seq });
        }

        match e.commit {
            Commitment::Retained(_) => retained += 1,
            Commitment::Withheld(_) => withheld += 1,
        }
        prev_link = e.link;
        prev_seq = Some(e.seq);
    }

    OrderReport {
        checked: entries.len(),
        faults,
        retained,
        withheld,
        head: entries.last().map(|e| e.link),
    }
}

/// Whether a verified stream ends where an independent witness says it should.
///
/// **This is the only detector for tail truncation and for a wholesale clean rebuild.** Both produce a
/// stream that [`verify_order`] passes, because a shorter honest history and a truncated one are the
/// same bytes.
pub fn matches_anchor(report: &OrderReport, entries: &[Entry], witness: &Anchor) -> bool {
    match (report.head, entries.last()) {
        (Some(h), Some(last)) => last.seq == witness.seq && ct_eq(&h, &witness.head),
        _ => false,
    }
}

/// Every position belonging to one log, in order. The per-log subsequence of the global order.
///
/// A projection is itself strictly increasing whenever the stream is, which is the property that lets
/// **independent logs be compared**: given two projections a reader can say which event preceded which
/// across storage that shares nothing but this spine.
pub fn project(entries: &[Entry], log: LogId) -> Vec<Entry> {
    entries.iter().filter(|e| e.log == log).copied().collect()
}

/// The message an [`attest_head`] signature covers: the sequence **and** the full-width head.
///
/// The sequence is inside the message because a signature over the head alone would verify for a head
/// presented at the wrong length — the truncation this attestation exists to catch.
pub fn head_message(seq: u64, head: &ChainHash) -> Vec<u8> {
    let mut m = Vec::with_capacity(8 + DIGEST_LEN);
    m.extend_from_slice(&seq.to_be_bytes());
    m.extend_from_slice(head);
    m
}

/// Sign an anchor with **ML-DSA-87 (FIPS 204)**.
///
/// Post-quantum by requirement, not by preference: the crypto floor for this project forbids
/// ECDSA/Ed25519/RSA for authenticity outright. A log is the highest-value target on the system and
/// outlives the algorithms that protect it — a classical signature over a 2026 ledger is a signature
/// that stops meaning anything the day a cryptanalytically-relevant quantum computer exists, and the
/// ledger is still supposed to be evidence then.
pub fn attest_head(sk: &[u8], at: &Anchor, rnd: &[u8; 32]) -> Option<Vec<u8>> {
    synthyrion_mldsa::sign(sk, &head_message(at.seq, &at.head), HEAD_CTX, rnd)
}

/// Verify an ML-DSA-87 attestation over an anchor.
pub fn verify_attestation(pk: &[u8], at: &Anchor, sig: &[u8]) -> bool {
    synthyrion_mldsa::verify(pk, &head_message(at.seq, &at.head), HEAD_CTX, sig)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spine_with(n: u64) -> (SeqSpine, Vec<Entry>) {
        let mut s = SeqSpine::new(7);
        let mut out = Vec::new();
        for i in 0..n {
            let c = if i % 2 == 0 {
                Commitment::Retained(chain_hash(&[i as u8]))
            } else {
                Commitment::Withheld(Withheld::Shed)
            };
            out.push(s.issue(LogId(( i % 3) as u16), c).expect("sequence space"));
        }
        (s, out)
    }

    #[test]
    fn a_clean_stream_verifies_and_is_conclusive() {
        let (_, e) = spine_with(6);
        let r = verify_order(Origin::Genesis { spine: 7 }, &e);
        assert!(r.ok(), "{:?}", r.faults);
        assert_eq!(r.checked, 6);
        assert_eq!(r.retained + r.withheld, 6);
    }

    #[test]
    fn an_empty_stream_is_not_a_pass() {
        let r = verify_order(Origin::Genesis { spine: 7 }, &[]);
        assert!(r.faults.is_empty(), "nothing to find");
        assert!(!r.conclusive(), "and therefore nothing established");
        assert!(!r.ok(), "an empty verification must never read as a passing one");
    }

    #[test]
    fn order_survives_with_zero_content_retained() {
        let mut s = SeqSpine::new(9);
        let mut e = Vec::new();
        for _ in 0..8 {
            e.push(s.issue(LogId::AUTH, Commitment::Withheld(Withheld::PolicyExcluded)).unwrap());
        }
        let r = verify_order(Origin::Genesis { spine: 9 }, &e);
        assert!(r.ok());
        assert_eq!(r.retained, 0, "not one byte of content was kept");
        assert_eq!(r.withheld_permille(), 1000);

        // And the order is still tamper-evident: remove the middle entry.
        let mut cut = e.clone();
        cut.remove(4);
        let r2 = verify_order(Origin::Genesis { spine: 9 }, &cut);
        assert!(!r2.ok(), "a deletion in a content-free stream must still be caught");
    }

    #[test]
    fn the_spine_holds_no_entries() {
        let (s, e) = spine_with(1000);
        assert_eq!(e.len(), 1000);
        // 8 id + 8 next_seq + 64 head + 8 issued + 8 retained + 56 withheld
        assert_eq!(core::mem::size_of_val(&s), 152, "spine state must not grow with events");
    }

    #[test]
    fn resume_refuses_to_go_backwards_behind_a_witness() {
        let (s, _) = spine_with(10);
        let witness = s.anchor();
        let stale = Anchor { seq: 3, head: chain_hash(b"an older head") };
        assert_eq!(
            SeqSpine::resume(7, &stale, Some(&witness)),
            Err(ResumeError::WouldRegress { anchored: witness.seq, offered: 3 })
        );
        assert!(SeqSpine::resume(7, &witness, Some(&witness)).is_ok());
    }

    #[test]
    fn a_fork_at_the_witnessed_point_is_refused() {
        let (s, _) = spine_with(4);
        let witness = s.anchor();
        let fork = Anchor { seq: witness.seq, head: chain_hash(b"a different history") };
        assert_eq!(SeqSpine::resume(7, &fork, Some(&witness)), Err(ResumeError::HeadDiverged));
    }

    #[test]
    fn projection_of_one_log_is_itself_ordered() {
        let (_, e) = spine_with(12);
        let p = project(&e, LogId(1));
        assert!(!p.is_empty());
        assert!(p.windows(2).all(|w| w[0].seq < w[1].seq));
    }

    #[test]
    fn the_attested_head_is_post_quantum_and_refuses_a_truncated_stream() {
        let (s, e) = spine_with(5);
        let witness = s.anchor();
        let (pk, sk) = synthyrion_mldsa::keygen_internal(&[3u8; 32]);
        let sig = attest_head(&sk, &witness, &[0u8; 32]).expect("ML-DSA-87 sign");
        assert!(verify_attestation(&pk, &witness, &sig));

        // Truncate the tail. verify_order is CLEAN — this is the documented blind spot.
        let short = &e[..3];
        let r = verify_order(Origin::Genesis { spine: 7 }, short);
        assert!(r.ok(), "a truncated stream is internally perfect — that is the point");
        // The anchor is the detector, and the attestation is what stops the anchor being rewritten.
        assert!(!matches_anchor(&r, short, &witness));
        let forged = Anchor { seq: short.last().unwrap().seq, head: r.head.unwrap() };
        assert!(!verify_attestation(&pk, &forged, &sig), "a re-anchored truncation is unforgeable");
    }
}

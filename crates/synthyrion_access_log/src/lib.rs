// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — tamper-evident access ledger (`synthyrion_access_log`).
//!
//! The question (the owner, 2026-07-19): *can the blockchain/crypto log the view, if the viewing is
//! passive?*
//!
//! THE DIRECT ANSWER IS NO, and the reason matters. Passive viewing is someone copying bytes they can
//! already reach — off a wire, off a disk, out of a backup. They never interact with your system, so
//! there is no event to record. A ledger is not a sensor: a blockchain records what participants
//! SUBMIT, and an eavesdropper submits nothing. No ledger design changes this.
//!
//! THE USEFUL REFRAME. You cannot detect a passive read, but you can arrange that reading is not
//! passive. If the data is stored SEALED and the key is released only on request, then viewing
//! requires an interaction — and interactions are loggable. That converts an undetectable passive
//! read into a recorded active request. SYNTHYRION already has the enforcement point for this: `keyvault`
//! releases key operations without ever exporting the key, so "who unsealed what, when" is a
//! chokepoint rather than an honour system. This crate is the ledger behind that chokepoint.
//!
//! WHY A HASH CHAIN AND NOT A PLAIN TABLE. The realistic adversary for an access log is someone who
//! already has access — an insider, or an attacker who reached the host. Their first move after
//! reading something is to delete the line that says so. Every entry here commits to the hash of the
//! entry before it, so removing, editing, or reordering any entry breaks every hash after it. The log
//! cannot be quietly corrected.
//!
//! THE ATTACK A CHAIN ALONE DOES NOT STOP, stated plainly because it is the one people miss: an
//! attacker who controls the whole log can rebuild it from scratch — a shorter, clean chain that is
//! internally perfect. Chaining makes edits detectable; it does nothing against wholesale
//! replacement. The fix is an EXTERNAL ANCHOR: publish the head hash somewhere the attacker does not
//! control (a peer, a notary, a public chain) and later prove the current log still contains it. That
//! is the property people actually want from "put it on a blockchain" — not the coin, the
//! independently-witnessed checkpoint. [`Ledger::anchor`] and [`Ledger::verify_anchor`] are that.
//!
//! WHAT THIS STILL CANNOT DO. Once a viewer has legitimately unsealed data, they hold plaintext. They
//! can copy it, photograph it, or remember it, and no further viewing is observable. Access logging
//! records the FIRST authorised access, not subsequent use — it is an accountability tool, not a copy
//! control. Any claim beyond that is the same overreach DRM has always made.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

use alloc::vec::Vec;
use synthyrion_crypto::ct_eq;

/// ML-DSA signing-context for ledger-head signatures (domain separation — a head signature can never be
/// replayed as a signature over anything else).
///
/// **Bumped to `/v2` with the SHA-512 widening.** The context string is what stops a signature over one
/// kind of object being replayed as a signature over another. A `/v1` signature covers a 32-byte
/// SHA-256 head; a `/v2` signature covers a 64-byte SHA-512 head. Keeping one context across both
/// widths would let a v1 head signature be presented as a v2 head signature — so the version in the
/// domain separator is load-bearing, not decoration.
const LEDGER_CTX: &[u8] = b"synt-access-log/head/v2";

/// The chain-hash type — **SHA-512**, per the project crypto floor (never weaker than SHA-512).
///
/// # Why this is a type alias and a derived width, not a literal
///
/// [`synthyrion_ktrace_worm`] performed this identical migration first and recorded the trap in its own doc:
/// widening 32→64 with **literal** buffer capacities and slice bounds at a dozen sites produces a
/// truncating `copy_from_slice` — the chain then commits to **half a digest** while `verify` still
/// returns `Ok`. That is a measurement that cannot fail, which is this project's named recurring
/// defect class. Deriving [`DIGEST_LEN`] from `size_of::<ChainHash>()` makes the width move with the
/// type, so a future widening cannot silently truncate.
pub type ChainHash = [u8; 64];

/// Width of a [`ChainHash`] in bytes. Derive every buffer capacity and slice bound from this, **never
/// from a literal 32 or 64** — see [`ChainHash`] for why.
pub const DIGEST_LEN: usize = core::mem::size_of::<ChainHash>();

/// The chain hash function — **real SHA-512** ([`synthyrion_crypto::sha512`]).
///
/// Named rather than called inline so there is exactly ONE place the ledger's digest algorithm is
/// chosen, and so widening it again later is a one-line change with a compiler-checked blast radius.
pub fn chain_hash(data: &[u8]) -> ChainHash {
    synthyrion_crypto::sha512::sha512(data)
}

/// What kind of access is being recorded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// A key was released / data unsealed — the loggable stand-in for "someone viewed it".
    Unseal,
    /// A release was requested and refused.
    Denied,
    /// Sealed data was written or replaced.
    Seal,
}

impl Access {
    fn tag(self) -> u8 {
        match self {
            Access::Unseal => 1,
            Access::Denied => 2,
            Access::Seal => 3,
        }
    }
}

/// One recorded access.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// Position in the chain.
    pub index: u64,
    /// Who (a subject id — a capability holder, node, or account).
    pub subject: [u8; 32],
    /// What was accessed (object id / content hash).
    pub object: [u8; 32],
    pub access: Access,
    /// Caller-supplied monotonic tick. Not read from a clock, so the ledger stays pure and a
    /// backwards wall clock cannot be used to make entries look older than they are.
    pub at: u64,
    /// Hash committing to this entry AND every entry before it. **SHA-512** — see [`ChainHash`].
    pub hash: ChainHash,
}

/// The append-only ledger.
#[derive(Clone, Debug)]
pub struct Ledger {
    entries: Vec<Entry>,
    head: ChainHash,
}

impl Default for Ledger {
    fn default() -> Self {
        Self::new()
    }
}

impl Ledger {
    /// An empty ledger. The genesis head is all zeros, so an empty log is distinguishable from a
    /// log whose entries were removed (whose head would be some other value).
    pub fn new() -> Self {
        Self { entries: Vec::new(), head: [0u8; DIGEST_LEN] }
    }

    /// Hash of an entry, committing to the previous head.
    ///
    /// The index is included as well as the previous hash: without it, an attacker who truncates the
    /// log could re-append entries and produce a chain that is internally consistent at the same
    /// positions. With it, positions are pinned to content.
    /// Capacities are derived from [`DIGEST_LEN`] and `size_of`, never from literal 32/64 — they must
    /// move with the digest width. `subject`/`object` stay 32 bytes deliberately: they are
    /// caller-supplied *identifiers*, not chain hashes (see [`Entry::subject`]), and `keyvault`
    /// already mints its object id as **SHA-512 truncated to 32 bytes, not SHA-256** for exactly this
    /// field. Widening the chain does not change what an id means.
    fn hash_entry(prev: &ChainHash, index: u64, subject: &[u8; 32], object: &[u8; 32], access: Access, at: u64) -> ChainHash {
        let mut buf = Vec::with_capacity(
            DIGEST_LEN + 8 + subject.len() + object.len() + 1 + 8,
        );
        buf.extend_from_slice(prev);
        buf.extend_from_slice(&index.to_be_bytes());
        buf.extend_from_slice(subject);
        buf.extend_from_slice(object);
        buf.push(access.tag());
        buf.extend_from_slice(&at.to_be_bytes());
        chain_hash(&buf)
    }

    /// Record an access. Returns the new head hash.
    ///
    /// There is deliberately no `remove` or `edit`: an append-only type cannot be misused into
    /// silently rewriting history, and an API that offered deletion would make the chain pointless.
    pub fn append(&mut self, subject: [u8; 32], object: [u8; 32], access: Access, at: u64) -> ChainHash {
        let index = self.entries.len() as u64;
        let hash = Self::hash_entry(&self.head, index, &subject, &object, access, at);
        self.entries.push(Entry { index, subject, object, access, at, hash });
        self.head = hash;
        hash
    }

    /// The current head — the value to publish externally (see [`Self::anchor`]).
    pub fn head(&self) -> ChainHash {
        self.head
    }

    /// Post-quantum SIGNED head — the maximum-capability undeletability upgrade.
    ///
    /// The hash chain makes the log tamper-EVIDENT (any edit breaks every later hash) and [`Self::anchor`]
    /// makes a wholesale replacement detectable by an external witness. Signing the head with ML-DSA-87
    /// (FIPS 204) makes it also UNFORGEABLE: only the holder of `sk` can produce a valid signature over the
    /// current head, so an attacker cannot pass off a clean rebuilt chain as authentic even with an anchor of
    /// their own. The ledger stays key-agnostic — the signing key lives in the Key Vault; the caller passes it
    /// in, along with 32 bytes of randomness `rnd` (all-zero is a valid deterministic signature). Returns the
    /// signature, or `None` if `sk` is malformed.
    ///
    /// The chain hash is **SHA-512** ([`chain_hash`]), so the chain + this PQ signature give a fully
    /// post-quantum log.
    ///
    /// # The argument this doc used to make, and why it was superseded
    ///
    /// This comment previously justified a SHA-256 chain on the ground that *"Grover's algorithm only
    /// halves it to 128-bit security."* **That statement is true and it was never the question.** The
    /// project floor is a stated rule with one number in it — never weaker than SHA-512 — precisely so
    /// that the floor is not re-litigated per site by a local risk assessment. Two ledgers in one tree
    /// chaining at two different widths, one below the floor, is the drift the floor exists to prevent:
    /// [`synthyrion_ktrace_worm`] faced the identical question and widened. A per-site argument that ends
    /// "…so this one is fine" is how a floor becomes a suggestion.
    ///
    /// `rnd` stays **32 bytes** and deliberately does not track [`DIGEST_LEN`]: it is ML-DSA's signing
    /// randomness, fixed by FIPS 204, and has nothing to do with the chain's digest width.
    pub fn sign_head(&self, sk: &[u8], rnd: &[u8; 32]) -> Option<Vec<u8>> {
        synthyrion_mldsa::sign(sk, &self.head, LEDGER_CTX, rnd)
    }

    /// Verify a signature produced by [`Self::sign_head`] over `head` under public key `pk`.
    pub fn verify_signed_head(head: &ChainHash, pk: &[u8], sig: &[u8]) -> bool {
        synthyrion_mldsa::verify(pk, head, LEDGER_CTX, sig)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// Recompute the chain and report the first index that does not match, if any.
    ///
    /// Detects editing, reordering, and removal — each changes the input to every later hash.
    pub fn verify(&self) -> Result<(), u64> {
        let mut prev = [0u8; DIGEST_LEN];
        for (i, e) in self.entries.iter().enumerate() {
            let want = Self::hash_entry(&prev, i as u64, &e.subject, &e.object, e.access, e.at);
            if !ct_eq(&want, &e.hash) || e.index != i as u64 {
                return Err(i as u64);
            }
            prev = e.hash;
        }
        if !ct_eq(&prev, &self.head) {
            return Err(self.entries.len() as u64);
        }
        Ok(())
    }

    /// A checkpoint to publish somewhere the operator of this log does not control.
    ///
    /// This is the part that actually needs an external witness. Chaining stops edits; only an
    /// independently-held checkpoint stops the log being replaced wholesale by a shorter clean one.
    pub fn anchor(&self) -> Anchor {
        Anchor { length: self.entries.len() as u64, head: self.head }
    }

    /// Prove this log still extends a previously published anchor.
    ///
    /// Rebuilds the chain up to the anchor's length and checks the head matched at that point. A
    /// truncated or rewritten log fails here even though [`Self::verify`] would pass on it — which is
    /// exactly why the anchor has to live elsewhere.
    pub fn verify_anchor(&self, anchor: &Anchor) -> Result<(), AnchorError> {
        if (self.entries.len() as u64) < anchor.length {
            // Fewer entries than when the anchor was taken: history was discarded.
            return Err(AnchorError::Truncated {
                had: anchor.length,
                now: self.entries.len() as u64,
            });
        }
        let mut prev = [0u8; DIGEST_LEN];
        for i in 0..anchor.length as usize {
            let e = &self.entries[i];
            prev = Self::hash_entry(&prev, i as u64, &e.subject, &e.object, e.access, e.at);
            if !ct_eq(&prev, &e.hash) {
                // The log contradicts ITSELF here — nothing to do with the anchor. `verify` fails on
                // this log too. Reporting it as a divergence sent the reader to hunt for a witness
                // when the problem is in their own storage.
                return Err(AnchorError::Corrupt { at: i as u64 });
            }
        }
        if !ct_eq(&prev, &anchor.head) {
            return Err(AnchorError::Diverged { at: anchor.length.saturating_sub(1) });
        }
        Ok(())
    }

    /// Every recorded access to one object — "who opened this, and when".
    pub fn accesses_to(&self, object: &[u8; 32]) -> Vec<&Entry> {
        self.entries.iter().filter(|e| ct_eq(&e.object, object)).collect()
    }
}

/// A published checkpoint: the log's length and head at a moment in time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Anchor {
    pub length: u64,
    pub head: ChainHash,
}

/// How a log failed to match its anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnchorError {
    /// The log is shorter than when the anchor was taken — entries were destroyed.
    Truncated { had: u64, now: u64 },
    /// The log does not chain to the anchored head: this is not the history that was published.
    ///
    /// `at` is **the last index the anchor covers**, not the point where the two histories parted,
    /// and the difference matters to whoever reads it. An anchor is a single hash over a prefix. It
    /// cannot localise a divergence, because it does not carry the per-entry hashes that would be
    /// needed to compare position by position — one hash can only ever answer "same or not".
    ///
    /// This field used to be documented as "the index where the log disagrees", which was true only
    /// on a branch that cannot fire in practice: a log whose stored hashes do not match its own
    /// recomputation is *corrupt*, and is now reported as [`AnchorError::Corrupt`]. A tamperer who
    /// rebuilds the chain — which is the entire reason an external anchor exists — produces a log
    /// that is internally perfect, so the comparison always fell through to the end and reported
    /// `length - 1`. An operator following that number went looking at the wrong entry every time.
    Diverged { at: u64 },
    /// The log's own chain is broken at this index — a stored hash does not match its recomputation.
    ///
    /// Distinct from [`Diverged`](Self::Diverged) because the response is different: this log is
    /// damaged in local storage and [`Ledger::verify`] fails on it too, so there is nothing to compare
    /// against a witness until that is dealt with. `at` here IS a real position.
    Corrupt { at: u64 },
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALICE: [u8; 32] = [0xA1; 32];
    const MALLORY: [u8; 32] = [0x33; 32];
    const SECRET_DOC: [u8; 32] = [0xD0; 32];

    fn populated() -> Ledger {
        let mut l = Ledger::new();
        l.append(ALICE, SECRET_DOC, Access::Seal, 100);
        l.append(ALICE, SECRET_DOC, Access::Unseal, 200);
        l.append(MALLORY, SECRET_DOC, Access::Denied, 300);
        l.append(MALLORY, SECRET_DOC, Access::Unseal, 400);
        l
    }

    #[test]
    fn a_clean_log_verifies_and_answers_who_opened_it() {
        let l = populated();
        assert_eq!(l.verify(), Ok(()));
        let hits = l.accesses_to(&SECRET_DOC);
        assert_eq!(hits.len(), 4);
        // The question an access log exists to answer.
        let unseals: Vec<_> = hits.iter().filter(|e| e.access == Access::Unseal).collect();
        assert_eq!(unseals.len(), 2);
        assert_eq!(unseals[1].subject, MALLORY);
        assert_eq!(unseals[1].at, 400);
    }

    // ---------------------------------------------- the insider who edits the log ----

    #[test]
    fn deleting_the_incriminating_entry_is_detected() {
        // The realistic attack: Mallory reads the document, then removes the line saying so.
        let mut l = populated();
        l.entries.remove(3);
        assert!(l.verify().is_err(), "a removed entry must not go unnoticed");
    }

    #[test]
    fn deleting_a_middle_entry_breaks_every_hash_after_it() {
        let mut l = populated();
        l.entries.remove(1);
        // Index 1 is now the entry that was at 2, whose hash commits to a predecessor it no longer
        // has — so the break is reported at the seam, not silently absorbed.
        assert_eq!(l.verify(), Err(1));
    }

    #[test]
    fn editing_who_accessed_it_is_detected() {
        // Rewriting the subject to blame someone else.
        let mut l = populated();
        l.entries[3].subject = ALICE;
        assert_eq!(l.verify(), Err(3));
    }

    #[test]
    fn editing_the_timestamp_is_detected() {
        let mut l = populated();
        l.entries[3].at = 1;
        assert_eq!(l.verify(), Err(3));
    }

    #[test]
    fn downgrading_an_unseal_to_denied_is_detected() {
        // Making a successful read look like a refused one.
        let mut l = populated();
        l.entries[3].access = Access::Denied;
        assert_eq!(l.verify(), Err(3));
    }

    #[test]
    fn reordering_entries_is_detected() {
        let mut l = populated();
        l.entries.swap(1, 2);
        assert!(l.verify().is_err());
    }

    // ---------------------------------------------- the attack chaining alone misses ----

    #[test]
    fn a_wholly_rebuilt_log_passes_verify_but_fails_its_anchor() {
        // THE limitation, made explicit. Mallory does not edit the log — she rebuilds it from
        // scratch without her access. The new chain is internally perfect, so verify() is happy.
        let real = populated();
        let anchor = real.anchor(); // published earlier, somewhere she does not control

        let mut forged = Ledger::new();
        forged.append(ALICE, SECRET_DOC, Access::Seal, 100);
        forged.append(ALICE, SECRET_DOC, Access::Unseal, 200);
        assert_eq!(forged.verify(), Ok(()), "internally consistent — chaining alone is fooled");

        // Only the external anchor catches it.
        assert_eq!(
            forged.verify_anchor(&anchor),
            Err(AnchorError::Truncated { had: 4, now: 2 }),
            "the published checkpoint is what makes the rewrite visible"
        );
    }

    #[test]
    fn a_log_that_diverges_from_the_anchor_is_detected() {
        // Same length, different history — a swap rather than a truncation.
        let real = populated();
        let anchor = real.anchor();
        let mut forged = Ledger::new();
        forged.append(ALICE, SECRET_DOC, Access::Seal, 100);
        forged.append(ALICE, SECRET_DOC, Access::Unseal, 200);
        forged.append(MALLORY, SECRET_DOC, Access::Denied, 300);
        forged.append(ALICE, SECRET_DOC, Access::Unseal, 400); // Mallory swapped for Alice
        assert_eq!(forged.verify(), Ok(()));
        assert!(matches!(forged.verify_anchor(&anchor), Err(AnchorError::Diverged { .. })));
    }

    #[test]
    fn honest_growth_still_satisfies_an_older_anchor() {
        // An anchor must not be broken by legitimate new entries, or nobody would keep anchoring.
        let mut l = populated();
        let anchor = l.anchor();
        l.append(ALICE, SECRET_DOC, Access::Unseal, 500);
        l.append(ALICE, SECRET_DOC, Access::Seal, 600);
        assert_eq!(l.verify(), Ok(()));
        assert_eq!(l.verify_anchor(&anchor), Ok(()), "appending must not invalidate history");
    }

    #[test]
    fn an_empty_log_is_distinguishable_from_an_emptied_one() {
        // Genesis head is zero; any log that ever held entries has a non-zero head, so "wiped" does
        // not masquerade as "never used" against an anchor.
        let fresh = Ledger::new();
        assert_eq!(fresh.head(), [0u8; DIGEST_LEN]);
        let used = populated();
        assert_ne!(used.head(), [0u8; DIGEST_LEN]);
        assert!(fresh.verify_anchor(&used.anchor()).is_err());
    }

    #[test]
    fn pq_signed_head_is_unforgeable() {
        // The chain is tamper-evident; the ML-DSA signature over the head makes it also unforgeable.
        let (pk, sk) = synthyrion_mldsa::keygen_internal(&[7u8; 32]);
        let log = populated();
        let head = log.head();
        let sig = log.sign_head(&sk, &[0u8; 32]).expect("sign the head");
        assert!(Ledger::verify_signed_head(&head, &pk, &sig), "the genuine head verifies");
        // A rewritten log produces a different head; the old signature does not cover it.
        let mut forged = head;
        forged[0] ^= 1;
        assert!(!Ledger::verify_signed_head(&forged, &pk, &sig), "a tampered head fails signature check");
        // A different key cannot have produced it.
        let (other_pk, _) = synthyrion_mldsa::keygen_internal(&[9u8; 32]);
        assert!(!Ledger::verify_signed_head(&head, &other_pk, &sig), "wrong key fails");
    }
}

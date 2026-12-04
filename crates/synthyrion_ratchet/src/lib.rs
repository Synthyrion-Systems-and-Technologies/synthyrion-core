// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — ratcheting hash-chain transcript (`synthyrion_ratchet`).
//!
//! The question this answers (the owner, 2026-07-19): *can a message carry a hash that "rotates" if
//! someone intercepts it, so the intended recipient knows they did not receive it?*
//!
//! FIRST, THE PART THAT IS NOT POSSIBLE, because building on a false premise would be worse than
//! building nothing. **Passive interception cannot be detected.** If an attacker copies the bytes off
//! the wire, nothing about the message changes — there is no event for a hash to react to, and the
//! sender and receiver observe exactly what they would have anyway. No arrangement of hashes changes
//! this; it is a property of copying, not of cryptography. (The only technology that detects reading
//! is quantum key distribution, where measuring a photon disturbs it — that is physics and hardware,
//! not software.) Anything advertising "detects eavesdropping" in software is either wrong or is
//! actually detecting one of the cases below.
//!
//! WHAT IS DETECTABLE, and is exactly the intuition behind the question: an attacker who INTERFERES
//! rather than merely watches. Each message's tag is computed over a chain state that already
//! incorporates every message before it, and the state ratchets forward after each one. So the
//! recipient's chain only stays aligned if it has seen precisely the same messages, in the same
//! order, unmodified. Break any of that and the tag stops verifying:
//!
//!   * DROPPED / BLOCKED — the recipient's chain is behind, so the next message fails to verify.
//!     This is the case in the question: intercepting a message and not delivering it is loud.
//!   * MODIFIED — the tag covers the body.
//!   * REPLAYED — the chain has already moved past that state; an old message never verifies twice.
//!   * REORDERED — a later message cannot verify against an earlier state.
//!
//! FORWARD SECRECY falls out of the ratchet. The state advances through a one-way function, so an
//! attacker who compromises the chain state today cannot roll it backwards to forge or verify
//! yesterday's traffic. This is why the state is REPLACED rather than kept alongside a counter.
//!
//! WHAT THIS IS NOT. It authenticates a TRANSCRIPT between two parties who already share a root
//! secret; it does not establish that secret (see `synthyrion_crypto::x25519`) and does not prove who the
//! peer is (that needs signatures, which SYNTHYRION does not have yet). It also does not encrypt: a tag
//! proves integrity and continuity, not confidentiality. Pair it with AEAD to hide content.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

use synthyrion_crypto::ct_eq;
/// HMAC-SHA-512 truncated to 32 bytes — the project crypto floor is never weaker than SHA-512.
///
/// Was `hmac_sha256` until 2026-08-05. `synthyrion_sast`'s `crypto-floor` rule matches on WORD boundaries,
/// so `hmac_sha256` never matched its `sha256` entry and this site was invisible to the check that
/// exists to catch it. The rule was widened in the same change. Truncating to 32 bytes preserves the
/// existing tag width, so no stored or wire layout changes; it is the standard construction and
/// leaves a 256-bit tag. `keyvault`, `measured_boot` and `synthyrion_memvault` made this migration earlier.
fn mac32(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&synthyrion_crypto::hmac_sha512(key, msg)[..32]);
    out
}


/// How the chain reacted to a received message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Received {
    /// Verified, and it is the very next message — nothing was missed.
    InOrder,
    /// Verified, but `missing` earlier messages never arrived.
    ///
    /// This is the detection the whole design exists for. The chain could only be realigned by
    /// ratcheting forward that many steps, which proves messages were sent that this recipient never
    /// got — dropped, blocked, or withheld by whoever sits in the middle.
    Gap { missing: u64 },
}

/// Why a message was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RatchetError {
    /// The tag did not verify at this sequence number, nor at any within the skip window. The body
    /// was altered, the tag forged, or the sender is using a different root secret.
    Tampered,
    /// Sequence number already consumed. The chain has ratcheted past it, so this is a replay (or a
    /// duplicate delivery).
    Replay,
    /// Verified nowhere within `max_skip` messages. Either an enormous number were lost, or this is
    /// not a message from this chain at all. Refused rather than searched indefinitely, since an
    /// unbounded search is itself an attack surface.
    TooFarAhead,
}

/// One direction of a conversation.
///
/// Each direction needs its OWN chain. Sharing one between both parties would make each side's
/// sends advance the other's expected state, and every concurrent exchange would look like tampering.
#[derive(Clone, Debug)]
pub struct Chain {
    state: [u8; 32],
    seq: u64,
    max_skip: u64,
}

impl Chain {
    /// Start a chain from a root secret shared by both parties (e.g. an X25519 shared secret).
    ///
    /// Both sides must start from the same root and the same direction label, or nothing verifies.
    pub fn new(root: &[u8; 32]) -> Self {
        Self { state: *root, seq: 0, max_skip: 1000 }
    }

    /// Set how many missing messages the chain will search past before giving up.
    ///
    /// Bounded on purpose: an unbounded catch-up lets an attacker send a garbage tag with a huge
    /// sequence number and make the recipient burn effort searching for a match that cannot exist.
    pub fn with_max_skip(mut self, max_skip: u64) -> Self {
        self.max_skip = max_skip;
        self
    }

    /// The next sequence number this side will use or expect.
    pub fn seq(&self) -> u64 {
        self.seq
    }

    /// Tag for a message at a given state — covers the sequence number as well as the body, so a
    /// message cannot be lifted from one position in the transcript and replayed at another.
    fn tag_at(state: &[u8; 32], seq: u64, msg: &[u8]) -> [u8; 32] {
        let mut buf = [0u8; 8];
        buf.copy_from_slice(&seq.to_be_bytes());
        // Domain-separated: the tag and the ratchet step must never be derivable from each other,
        // or observing a tag would reveal the next chain state.
        let mut input = [0u8; 8];
        input.copy_from_slice(&buf);
        let per_msg = mac32(state, &input);
        mac32(&per_msg, msg)
    }

    /// Advance the chain one step. One-way, which is what gives forward secrecy.
    fn ratchet(state: &[u8; 32]) -> [u8; 32] {
        mac32(state, b"synt-ratchet-step")
    }

    /// Seal the next outgoing message: returns its sequence number and tag, and advances the chain.
    pub fn send(&mut self, msg: &[u8]) -> (u64, [u8; 32]) {
        let seq = self.seq;
        let tag = Self::tag_at(&self.state, seq, msg);
        self.state = Self::ratchet(&self.state);
        self.seq += 1;
        (seq, tag)
    }

    /// Verify an incoming message and advance the chain.
    ///
    /// A `Gap` result is a successful verification that also reports loss — the caller decides
    /// whether missing messages are tolerable. Returning it as an error would force callers to
    /// discard a message that is provably authentic.
    pub fn recv(&mut self, seq: u64, msg: &[u8], tag: &[u8; 32]) -> Result<Received, RatchetError> {
        if seq < self.seq {
            return Err(RatchetError::Replay);
        }
        let skipped = seq - self.seq;
        if skipped > self.max_skip {
            return Err(RatchetError::TooFarAhead);
        }

        // Walk the chain forward to where this message claims to sit. If the sender really did emit
        // `skipped` messages we never received, this lands on the matching state.
        let mut state = self.state;
        for _ in 0..skipped {
            state = Self::ratchet(&state);
        }
        let expect = Self::tag_at(&state, seq, msg);
        // Constant-time: a byte-wise compare would let an attacker discover a valid tag one byte at
        // a time by measuring how long rejection takes.
        if !ct_eq(&expect, tag) {
            return Err(RatchetError::Tampered);
        }

        self.state = Self::ratchet(&state);
        self.seq = seq + 1;
        if skipped == 0 {
            Ok(Received::InOrder)
        } else {
            Ok(Received::Gap { missing: skipped })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ROOT: [u8; 32] = [0x42; 32];

    fn pair() -> (Chain, Chain) {
        (Chain::new(&ROOT), Chain::new(&ROOT))
    }

    #[test]
    fn normal_conversation_verifies_in_order() {
        let (mut tx, mut rx) = pair();
        for m in [&b"hello"[..], b"world", b"again"] {
            let (seq, tag) = tx.send(m);
            assert_eq!(rx.recv(seq, m, &tag), Ok(Received::InOrder));
        }
        assert_eq!(rx.seq(), 3);
    }

    // ------------------------------------------------ the question: a blocked message is detected ----

    #[test]
    fn a_message_that_never_arrives_is_detected_by_the_next_one() {
        // THE case from the question. An interceptor swallows message 1. The recipient is not told
        // anything by the attacker — but message 2 arrives with a chain state one step ahead of
        // theirs, so the loss is provable rather than invisible.
        let (mut tx, mut rx) = pair();
        let (s0, t0) = tx.send(b"first");
        assert_eq!(rx.recv(s0, b"first", &t0), Ok(Received::InOrder));

        let (_s1, _t1) = tx.send(b"SECRET - intercepted, never delivered");

        let (s2, t2) = tx.send(b"third");
        assert_eq!(
            rx.recv(s2, b"third", &t2),
            Ok(Received::Gap { missing: 1 }),
            "the recipient learns a message was withheld"
        );
    }

    #[test]
    fn several_withheld_messages_are_counted() {
        let (mut tx, mut rx) = pair();
        for _ in 0..5 {
            tx.send(b"swallowed");
        }
        let (seq, tag) = tx.send(b"finally delivered");
        assert_eq!(rx.recv(seq, b"finally delivered", &tag), Ok(Received::Gap { missing: 5 }));
    }

    // ------------------------------------------------ interference of every other kind ----

    #[test]
    fn modifying_the_body_is_detected() {
        let (mut tx, mut rx) = pair();
        let (seq, tag) = tx.send(b"transfer $10");
        assert_eq!(rx.recv(seq, b"transfer $9000", &tag), Err(RatchetError::Tampered));
    }

    #[test]
    fn a_forged_tag_is_detected() {
        let (mut tx, mut rx) = pair();
        let (seq, _real) = tx.send(b"hello");
        assert_eq!(rx.recv(seq, b"hello", &[0xFF; 32]), Err(RatchetError::Tampered));
    }

    #[test]
    fn replaying_an_old_message_is_detected() {
        // The chain has moved past that state, so a captured message cannot be re-delivered later.
        let (mut tx, mut rx) = pair();
        let (s0, t0) = tx.send(b"pay once");
        rx.recv(s0, b"pay once", &t0).unwrap();
        assert_eq!(rx.recv(s0, b"pay once", &t0), Err(RatchetError::Replay));
    }

    #[test]
    fn reordering_is_detected() {
        // Deliver message 1 before message 0: the earlier one is then a replay of a consumed state.
        let (mut tx, mut rx) = pair();
        let (s0, t0) = tx.send(b"alpha");
        let (s1, t1) = tx.send(b"beta");
        assert_eq!(rx.recv(s1, b"beta", &t1), Ok(Received::Gap { missing: 1 }));
        assert_eq!(rx.recv(s0, b"alpha", &t0), Err(RatchetError::Replay));
    }

    #[test]
    fn a_message_cannot_be_moved_to_another_position() {
        // The tag covers the sequence number, so lifting a valid message to a different slot fails.
        let (mut tx, mut rx) = pair();
        let (_s0, t0) = tx.send(b"hello");
        tx.send(b"filler");
        assert_eq!(rx.recv(7, b"hello", &t0), Err(RatchetError::Tampered));
    }

    #[test]
    fn a_different_root_secret_verifies_nothing() {
        // An attacker who does not hold the shared root cannot produce a tag that verifies, which is
        // what stops them from simply re-tagging a modified message.
        let mut tx = Chain::new(&[0x01; 32]);
        let mut rx = Chain::new(&[0x02; 32]);
        let (seq, tag) = tx.send(b"hello");
        assert_eq!(rx.recv(seq, b"hello", &tag), Err(RatchetError::Tampered));
    }

    // ------------------------------------------------ bounds and secrecy ----

    #[test]
    fn an_absurd_sequence_number_is_refused_without_searching() {
        // Otherwise a single garbage message makes the recipient grind through a huge catch-up loop.
        let (_tx, mut rx) = pair();
        let rx2 = rx.clone().with_max_skip(10);
        let mut rx2 = rx2;
        assert_eq!(rx2.recv(1_000_000, b"junk", &[0; 32]), Err(RatchetError::TooFarAhead));
        assert_eq!(rx.recv(u64::MAX, b"junk", &[0; 32]), Err(RatchetError::TooFarAhead));
    }

    #[test]
    fn chain_state_moves_forward_only() {
        // Forward secrecy: the state after N messages must not equal any earlier state, and the step
        // is a one-way function, so compromising it today does not expose yesterday's transcript.
        let mut tx = Chain::new(&ROOT);
        let mut seen = [[0u8; 32]; 6];
        seen[0] = tx.state;
        for slot in seen.iter_mut().skip(1) {
            tx.send(b"msg");
            *slot = tx.state;
        }
        for i in 0..6 {
            for j in (i + 1)..6 {
                assert_ne!(seen[i], seen[j], "chain state must never repeat");
            }
        }
    }

    #[test]
    fn tag_does_not_reveal_the_next_chain_state() {
        // The tag and the ratchet step are domain-separated. If a tag equalled the next state,
        // anyone observing the wire could continue the chain and forge every later message.
        let mut tx = Chain::new(&ROOT);
        let before = tx.state;
        let (_seq, tag) = tx.send(b"hello");
        assert_ne!(tag, tx.state);
        assert_ne!(tag, before);
    }

    #[test]
    fn both_directions_need_separate_chains() {
        // Documented requirement, asserted: two peers each sending on their own chain do not
        // interfere. Sharing one chain would make every concurrent exchange look like tampering.
        let (mut a_tx, mut b_rx) = pair();
        let mut b_tx = Chain::new(&[0x99; 32]);
        let mut a_rx = Chain::new(&[0x99; 32]);

        let (s, t) = a_tx.send(b"from A");
        let (s2, t2) = b_tx.send(b"from B");
        assert_eq!(b_rx.recv(s, b"from A", &t), Ok(Received::InOrder));
        assert_eq!(a_rx.recv(s2, b"from B", &t2), Ok(Received::InOrder));
    }
}

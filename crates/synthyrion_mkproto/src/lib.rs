// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The multikernel protocol, as functions.** `boot_uefi/src/mk.rs` runs a clustered multikernel: independent kernels per node, one-writer message rings with IPI doorbells, and an ownership hand-off (offer, accept,
//! commit by ONE compare-and-set on a packed owner/epoch word, join). The ENCODINGS and every node-side DECISION of that protocol are here, as pure functions over integers, so that
//!
//! * the running code (`mk.rs`) calls them, and
//! * `synthyrion_kmath::mkproof` checks them against the exhaustive protocol model (`synthyrion_mkmodel`) on every edge, with seeded faults,
//!
//! are the SAME code. What stays in `mk.rs` is the machine: atomics, the `compare_exchange` that performs the commit, the volatile slot access, the doorbell IPI, the memory pages.
//!
//! First-party, `no_std`, no unsafe, no dependencies.
#![no_std]
#![forbid(unsafe_code)]

// ------------------------------------------------------------------------------------------------ message kinds
pub const K_DATA: u32 = 1;
pub const K_OFFER: u32 = 2;
pub const K_ACCEPT: u32 = 3;
pub const K_REFUSE: u32 = 4;
pub const K_COMMIT: u32 = 5;

// ------------------------------------------------------------------------------------------------ the owner / epoch record
/// The owner value of a free resource.
pub const FREE: u32 = 0xFFFF_FFFF;

/// The owner/epoch record word: `owner << 32 | epoch`. THE decision point of a hand-off is one compare-and-set on this word.
pub const fn pack(owner: u32, epoch: u32) -> u64 {
    ((owner as u64) << 32) | epoch as u64
}
/// The owner field of a record word ([`FREE`] when none).
pub const fn rec_owner(w: u64) -> u32 {
    (w >> 32) as u32
}
/// The epoch field of a record word.
pub const fn rec_epoch(w: u64) -> u32 {
    w as u32
}

// ------------------------------------------------------------------------------------------------ a node's belief
/// What a node believes about a resource.
pub const B_NONE: u64 = 0;
pub const B_OWNED: u64 = 1;
pub const B_OFFERED: u64 = 2;
/// A belief word: the state in the low byte, the epoch above, the peer node from bit 40.
pub const fn belief(state: u64, epoch: u32, to: usize) -> u64 {
    state | ((epoch as u64) << 8) | ((to as u64) << 40)
}
pub const fn b_state(b: u64) -> u64 {
    b & 0xFF
}
pub const fn b_epoch(b: u64) -> u32 {
    ((b >> 8) & 0xFFFF_FFFF) as u32
}
pub const fn b_to(b: u64) -> usize {
    (b >> 40) as usize
}

// ------------------------------------------------------------------------------------------------ the one-writer ring
/// May a message be pushed on a ring whose writer counter is `tail` and reader counter `head`, of `depth` slots? A full ring REFUSES (nothing is overwritten) unless `overwrite` (the plant).
pub const fn ring_may_push(tail: u64, head: u64, depth: usize, overwrite: bool) -> bool {
    // `wrapping_sub`: a corrupt pair with head ahead of tail reads as a huge distance, i.e. FULL (refuse), never a panic
    tail.wrapping_sub(head) < depth as u64 || overwrite
}
/// The slot a counter value lives in.
pub const fn ring_index(counter: u64, depth: usize) -> usize {
    // a ring of depth 0 has no slot: index 0, never a division by zero
    match counter.checked_rem(depth as u64) {
        Some(i) => i as usize,
        None => 0,
    }
}
/// The reader found slot sequence `slot_seq` where it expected counter `head`: if they differ the slot was overwritten before it was read. Returns the counter to resume from and how many messages were lost.
pub const fn ring_resync(head: u64, slot_seq: u64) -> (u64, u64) {
    if slot_seq != head {
        (slot_seq, slot_seq.saturating_sub(head))
    } else {
        (head, 0)
    }
}

// ------------------------------------------------------------------------------------------------ the node-side decisions
/// Node `b` receives an OFFER while it believes `belief_word` about the resource: ACCEPT if it holds nothing, else REFUSE.
pub const fn offer_reply(belief_word: u64) -> u32 {
    if b_state(belief_word) == B_NONE {
        K_ACCEPT
    } else {
        K_REFUSE
    }
}
/// The offerer receives an ACCEPT from `src` at `epoch`: is it the answer to an offer THIS node has outstanding to `src` at that epoch? (`any` = the plant that believes every ACCEPT.)
pub const fn accept_answers_offer(belief_word: u64, src: usize, epoch: u32, any: bool) -> bool {
    any || (b_state(belief_word) == B_OFFERED && b_to(belief_word) == src && b_epoch(belief_word) == epoch)
}
/// The two words of the commit's compare-and-set at the offerer `n`, handing to `src`, at `epoch`: (expected record, new record). `None` if the epoch cannot advance (it is at its maximum): the commit is REFUSED rather
/// than wrapping to an epoch an old message could still name.
pub const fn commit_words(n: u32, src: u32, epoch: u32) -> Option<(u64, u64)> {
    match epoch.checked_add(1) {
        Some(next) => Some((pack(n, epoch), pack(src, next))),
        None => None,
    }
}
/// The offerer receives a REFUSE from `src` at `epoch`: does it undo an offer this node has outstanding?
pub const fn refuse_applies(belief_word: u64, src: usize, epoch: u32) -> bool {
    b_state(belief_word) == B_OFFERED && b_to(belief_word) == src && b_epoch(belief_word) == epoch
}
/// Node `n` receives a COMMIT at `epoch`: join only if the record NAMES this node at that epoch (`any` = the plant that trusts the message).
pub const fn join_current(record: u64, n: u32, epoch: u32, any: bool) -> bool {
    any || record == pack(n, epoch)
}
/// May a node with belief `belief_word` start a hand-off? Only an OWNER may (a node already mid-hand-off, or one that does not own it, starts none); `busy_too` = the plant that lets a busy owner offer again.
pub const fn may_offer(belief_word: u64, busy_too: bool) -> bool {
    b_state(belief_word) == B_OWNED || (busy_too && b_state(belief_word) == B_OFFERED)
}

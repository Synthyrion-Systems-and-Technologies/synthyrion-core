// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE SCHEDULING CONTEXTS, ALL OF THEIR STATE IN THE FRAMES THEY WERE CHARGED** (F6/F7 gap U1, "unit 5", lane SCHED-U5, 2026-11-10): the scheduling-context table is the generic in-frame
//! chain table (`chainstore.rs`, one body for every fixed-capacity object table) instantiated for [`Sc`]. The record is a sealed block of `SC_D` data words (the 25 words of the record
//! codec, `FrameRec::to_words`, then the context's id, the previous and next context's address and the allocator frame it owns, then zeros) in the context's own frame; the kernel holds
//! three scalars. See `chainstore.rs` for the layout, the lookup, the containment and the stated limits.
use super::objguard::{DOM_SC, SC_W_AFTER};
use super::{Sc, MAX_SCHED_CONTEXTS};
use crate::chainstore::{ChainRec, ChainStore};
use crate::framemap::{FrameRec, SLOT_WORDS};
use crate::rowseal::block_words;

/// Data words of a context's block: the record codec's slot (32 words, 25 used) and the four link words fit in it.
pub(crate) const SC_D: usize = 32;
/// Words of the sealed block.
pub(crate) const SC_B: usize = 51;
const _: () = assert!(SC_D == SLOT_WORDS, "the record codec fills the data words");
const _: () = assert!(SC_B == block_words(SC_D), "32 data words + 17 check words + parity + block check = 51");
const _: () = assert!(SC_W_AFTER + crate::chainstore::LINK_WORDS <= SC_D, "the record and its links fit the data words");

/// The scheduling-context table: three scalars in the kernel, every record in its own frame.
pub(crate) type ScStore = ChainStore<Sc, MAX_SCHED_CONTEXTS, SC_D, SC_B>;

impl ChainRec for Sc {
    const DOM: u64 = DOM_SC;
    const WORDS: usize = SC_W_AFTER;

    fn to_words(&self, out: &mut [u64]) {
        let w = <Sc as FrameRec>::to_words(self);
        for i in 0..SC_W_AFTER {
            if let (Some(d), Some(s)) = (out.get_mut(i), w.get(i)) {
                *d = *s;
            }
        }
    }

    fn from_words(w: &[u64]) -> (Self, bool) {
        let mut slot = [0u64; SLOT_WORDS];
        let mut whole = w.len() == SC_W_AFTER;
        for i in 0..SC_W_AFTER {
            match (slot.get_mut(i), w.get(i)) {
                (Some(d), Some(s)) => *d = *s,
                _ => whole = false,
            }
        }
        let (sc, legal) = <Sc as FrameRec>::from_words(&slot);
        (sc, legal && whole)
    }

    fn word(&self, k: usize) -> u64 {
        self.scalar_words().get(k).copied().unwrap_or(0)
    }
}

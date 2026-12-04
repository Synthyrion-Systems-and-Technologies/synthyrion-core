// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A TWO-WORD RECORD IN THE OBJECT'S OWN FRAME** (HEAP-1 unit 3, F6/F7; U14). A badged endpoint is `(target task, badge)`, a signal slot is `(notification, badge)`: two words each,
//! fixed when the object is retyped. They used to be entries of kernel `BTreeMap`s that the charged frame only ACCOUNTED for; as seL4's badged endpoint and notification capability
//! state they now live in the frame the retype charged, as a sealed block of the generic chain table (`chainstore.rs`: check words, parity, block check and the table's links, all in the frame).
//!
//! ONE record type serves both tables: `PairRec<K>`, `BadgedRec = PairRec<0>` and `SignalRec = PairRec<1>`, with its OWN guard domain per table. One generic type means ONE `ChainRec`
//! implementation, so the bound analysis (which keys functions by module and name) sees one body per method, not two identical ones under one name.
use crate::chainstore::{ChainRec, LINK_WORDS};
use crate::rowseal::block_words;

/// The `domain` of a badged-endpoint record's check words ("BDGE").
pub(crate) const DOM_BADGED: u64 = 0x4244_4745;

/// The `domain` of a signal-slot record's check words ("SGNL").
pub(crate) const DOM_SIGNAL: u64 = 0x5347_4E4C;

/// The nonzero words one record holds in its frame (what the host emulation of object memory must be able to hold per record, `objmem::EMU_WORDS`).
pub(crate) const PAIR_WORDS: usize = 2;

/// Data words of a pair record's block (the two words and the four link words) and the words of the sealed block (`chainstore.rs`): what the host object-memory emulation must hold per record.
pub(crate) const PAIR_D: usize = 6;
pub(crate) const PAIR_BLOCK_WORDS: usize = 12;
const _: () = assert!(PAIR_D == PAIR_WORDS + LINK_WORDS && PAIR_BLOCK_WORDS == block_words(PAIR_D), "6 data words + 4 check words + parity + block check = 12");

/// A pair record of table `K` (0 = badged endpoints, 1 = signal slots): `a` the target task / notification, `b` the badge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PairRec<const K: u8> {
    pub(crate) a: u64,
    pub(crate) b: u64,
}

/// A badged endpoint's record: `a` the target task, `b` the badge.
pub(crate) type BadgedRec = PairRec<0>;
/// A signal slot's record: `a` the notification, `b` the badge.
pub(crate) type SignalRec = PairRec<1>;

impl<const K: u8> PairRec<K> {
    pub(crate) fn new(a: u64, b: u64) -> Self {
        PairRec { a, b }
    }
}

impl<const K: u8> ChainRec for PairRec<K> {
    const DOM: u64 = if K == 0 { DOM_BADGED } else { DOM_SIGNAL };
    const WORDS: usize = PAIR_WORDS;

    fn to_words(&self, out: &mut [u64]) {
        if let Some(x) = out.get_mut(0) {
            *x = self.a;
        }
        if let Some(x) = out.get_mut(1) {
            *x = self.b;
        }
    }

    /// The record the two words describe; legal only when the slice is exactly two words long.
    fn from_words(w: &[u64]) -> (Self, bool) {
        match (w.get(0), w.get(1)) {
            (Some(a), Some(b)) => (PairRec { a: *a, b: *b }, w.len() == PAIR_WORDS),
            _ => (PairRec { a: 0, b: 0 }, false),
        }
    }

    fn word(&self, k: usize) -> u64 {
        match k {
            0 => self.a,
            1 => self.b,
            _ => 0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type P = BadgedRec;

    /// **The codec round-trips every record and refuses a wrong-length slice.** Both fields over zero, one, all ones and a high pattern: the record written reads back and is legal; a slice
    /// of one word, three words or none is not a legal record.
    #[test]
    fn the_pair_codec_round_trips_and_refuses_a_wrong_length() {
        for a in [0u64, 1, u64::MAX, 0xDEAD_BEEF_0000_0001] {
            for b in [0u64, 1, u64::MAX, 0xDEAD_BEEF_0000_0001] {
                let r = P::new(a, b);
                let mut w = [0u64; PAIR_WORDS];
                r.to_words(&mut w);
                assert_eq!(w, [a, b]);
                let (back, legal) = P::from_words(&w);
                assert!(legal, "a record the codec wrote is legal");
                assert_eq!(back, r);
                assert_eq!((r.word(0), r.word(1), r.word(2)), (a, b, 0));
                assert!(!P::from_words(&w[..1]).1 && !P::from_words(&[a, b, 0]).1 && !P::from_words(&[]).1, "a slice that is not exactly two words is not a legal record");
            }
        }
    }

    /// The two tables' domains are their own: the check words of a badged endpoint can never be mistaken for a signal slot's.
    #[test]
    fn the_two_tables_have_their_own_domains() {
        assert_eq!(<BadgedRec as ChainRec>::DOM, DOM_BADGED);
        assert_eq!(<SignalRec as ChainRec>::DOM, DOM_SIGNAL);
        assert_ne!(DOM_BADGED, DOM_SIGNAL);
    }
}

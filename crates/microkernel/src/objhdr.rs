// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **AN OBJECT HEADER THAT CARRIES ITS OWN CHECK WORDS** (HEAP-C unit 4, F6/F7). The `objs` header of every object (untyped, frame, CNode, task, notification, ...) used to be a `GMap<Obj>`
//! node in the kernel heap (a working copy, a guarded copy and a children guard: 653 B measured, `tests/heap_born_census.rs`). A header is eleven data words in one 256-byte slot of a
//! RESERVED frame region (seL4 keeps object state in the memory it was retyped from; a Frame's own memory is user data, so headers live in their own region). The guard moves INTO the slot, the
//! scheme of `cspace/caprec.rs`: a CRC-32C check word per word bound to the slot's PLACE, one XOR parity word that rebuilds ONE bad word.
//!
//! ```text
//!  word  0..14  the data words  (0 own id, 1 parent, 2 flags | payload tag << 8 | born << 16, 3 payload value (an untyped's revoke descent cursor), 4 first, 5 frames, 6 pad, 7 mark, 8 first_child, 9 next_sibling,
//!               10 prev_sibling, 11 hdr, 12 hframe, 13 the tombstone-removal cursor)
//!  word 14..22  the check words, two to a word (low half first); check 14 is the parity word's
//!  word 22      the parity word: the XOR of the fourteen data words
//!  word 23..32  zero
//! ```
//!
//! The children are the intrusive ring of `cspace/linktree.rs` (parent, first_child, next, prev): no `Vec`. This file is the CODEC and the REPAIR only; the store, the id index and the
//! `objects.rs` hook are the next units. `heal` repairs one flipped bit (or one bad word); anything else is `Unrepairable` and the block is LEFT AS FOUND (the review-fix-3 rule).
#![allow(dead_code)] // HEAP-C unit 4: the superseded global HdrStore (kept, never deleted), the packed-locator helpers (the capability-record path lands after SCHED-STATE's locator) and the chain-walk functions the scrubber uses in the next unit are not all called yet
use crate::objmem::ObjRam;
use crate::slotjrn::TargetWrite;
use synthyrion_kheal::check_word;

/// Words of one record slot (256 bytes, 16 to a 4 KiB frame).
pub(crate) const REC_WORDS: usize = 32;
/// Bytes of one record slot.
pub(crate) const REC_BYTES: usize = REC_WORDS * 8;
/// Data words of a record.
pub(crate) const DATA_WORDS: usize = 14;
/// The first word holding check words, and the parity word's place. Layout (WALK-RM-INTERLEAVE-1 added the 14th data word, the tombstone-removal cursor): words 0..14 the data, words 14..22 the check words (two to a
/// word: fourteen data places and the parity word's), word 22 the parity word, words 23..32 zero. Nothing grew: the slot is still 256 bytes.
const SUM_BASE: usize = 14;
const PARITY_W: usize = 22;
/// The place index of the parity word's own check word (after the fourteen data places).
const PARITY_PLACE: u64 = 14;
const _: () = assert!(SUM_BASE == DATA_WORDS && PARITY_W == SUM_BASE + (DATA_WORDS + 1).div_ceil(2) && PARITY_W < REC_WORDS, "the layout: data, then their check words and the parity word's, then the parity word, then zero");
const _: () = assert!(PARITY_PLACE as usize == DATA_WORDS, "the parity word's check place follows the data places");
/// The domain of a record's check words ("OBHD").
const DOM_CAPREC: u64 = 0x4F42_4844;

/// One record slot as words.
pub(crate) type Block = [u64; REC_WORDS];
/// The fourteen data words of a header.
pub(crate) type Data = [u64; DATA_WORDS];

/// What a repair found and did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Healed {
    /// Every check and the parity agree; nothing was changed.
    Clean,
    /// The slot is all zero: no record.
    Empty,
    /// One data word was wrong and was rebuilt from the parity.
    RepairedWord(usize),
    /// A data word was right and its check word was wrong; the check word was rewritten.
    RepairedSum(usize),
    /// The parity word (or its check word) was wrong and was recomputed.
    RepairedParity,
    /// More than one word is bad, or the word and the parity both are: nothing was changed, the caller must contain.
    Unrepairable,
}

/// The word at `i` (0 past the block): the one place that reads a block word, so no loop here indexes.
fn at(b: &Block, i: usize) -> u64 {
    b.get(i).copied().unwrap_or(0)
}

fn put(b: &mut Block, i: usize, v: u64) {
    if let Some(s) = b.get_mut(i) {
        *s = v;
    }
}

/// The check word stored for place `i` (0..=9): the low half of word `SUM_BASE + i / 2` for even `i`, the high half for odd.
fn stored_sum(b: &Block, i: usize) -> u32 {
    let w = at(b, SUM_BASE.saturating_add(i / 2));
    if i % 2 == 0 {
        w as u32
    } else {
        (w >> 32) as u32
    }
}

fn set_sum(b: &mut Block, i: usize, s: u32) {
    let k = SUM_BASE.saturating_add(i / 2);
    let w = at(b, k);
    let nw = if i % 2 == 0 { (w & 0xFFFF_FFFF_0000_0000) | u64::from(s) } else { (w & 0x0000_0000_FFFF_FFFF) | (u64::from(s) << 32) };
    put(b, k, nw);
}


/// The last check word: fifteen check halves (fourteen data places and the parity word's) fill seven words and the LOW half of the eighth; its HIGH half is unused and must be zero like the tail (a flip there is
/// detected and cleared, so every one of the 2,048 bits of a slot's 32 words is covered).
const FREE_HALF_W: usize = SUM_BASE + DATA_WORDS / 2;
const _: () = assert!((DATA_WORDS + 1) % 2 == 1 && FREE_HALF_W == PARITY_W - 1, "an odd number of check halves leaves the high half of the word before the parity word unused");

/// Whether every word after the parity word, and the unused high half of the last check word, is zero.
fn tail_zero(b: &Block) -> bool {
    let mut any = at(b, FREE_HALF_W) >> 32;
    for i in PARITY_W.saturating_add(1)..REC_WORDS {
        any |= at(b, i);
    }
    any == 0
}

/// Zero every word after the parity word.
fn clear_tail(b: &mut Block) {
    put(b, FREE_HALF_W, at(b, FREE_HALF_W) & 0xFFFF_FFFF);
    for i in PARITY_W.saturating_add(1)..REC_WORDS {
        put(b, i, 0);
    }
}

/// The XOR of the fourteen data words.
fn parity_of(b: &Block) -> u64 {
    let mut p = 0u64;
    for i in 0..DATA_WORDS {
        p ^= at(b, i);
    }
    p
}

/// The check word of data word `i` (value `w`) at `loc`: the ONE place a data word's check is computed (seal, verify, repair). F29 U-B2b: header word 2 carries the destruction link `dq` in bits 40..63, and these
/// checks cover them like every other bit. PLANT (feature `plant_dq_unguarded`, tests only, never shipped): the link bits are left OUT of word 2's check, so a corrupted link bit goes undetected.
fn data_check(loc: u64, i: usize, w: u64) -> u32 {
    #[cfg(feature = "plant_dq_unguarded")]
    let w = if i == 2 { w & !(((1u64 << crate::objstore::DQ_BITS) - 1) << crate::objstore::DQ_SHIFT) } else { w };
    check_word(DOM_CAPREC, loc, i as u64, w)
}

/// Whether data word `i` verifies against its stored check word at `loc`.
fn word_ok(b: &Block, loc: u64, i: usize) -> bool {
    data_check(loc, i, at(b, i)) == stored_sum(b, i)
}

/// Whether the parity word verifies against its stored check word at `loc`.
fn parity_sum_ok(b: &Block, loc: u64) -> bool {
    check_word(DOM_CAPREC, loc, PARITY_PLACE, at(b, PARITY_W)) == stored_sum(b, DATA_WORDS)
}

/// Whether the slot is all zero (no record).
pub(crate) fn is_empty(b: &Block) -> bool {
    let mut any = 0u64;
    for i in 0..REC_WORDS {
        any |= at(b, i);
    }
    any == 0
}

/// The block that holds `data` at `loc`, sealed: check words and parity written.
pub(crate) fn seal(data: &Data, loc: u64) -> Block {
    let mut b = [0u64; REC_WORDS];
    for i in 0..DATA_WORDS {
        put(&mut b, i, data.get(i).copied().unwrap_or(0));
    }
    for i in 0..DATA_WORDS {
        let s = data_check(loc, i, at(&b, i));
        set_sum(&mut b, i, s);
    }
    let p = parity_of(&b);
    put(&mut b, PARITY_W, p);
    set_sum(&mut b, DATA_WORDS, check_word(DOM_CAPREC, loc, PARITY_PLACE, p));
    b
}

/// Whether the block is a record that verifies completely at `loc`: every data word against its check word, the parity against the data and its own check word, and the unused word zero.
pub(crate) fn verifies(b: &Block, loc: u64) -> bool {
    if !tail_zero(b) || (!cfg!(feature = "plant_objhdr_skip_parity") && (!parity_sum_ok(b, loc) || at(b, PARITY_W) != parity_of(b))) {
        return false;
    }
    for i in 0..DATA_WORDS {
        // PLANTS: the read stops checking one word (the id, the watermark)
        #[cfg(feature = "plant_objhdr_skip_id")]
        if i == 0 {
            continue;
        }
        #[cfg(feature = "plant_objhdr_skip_mark")]
        if i == 7 {
            continue;
        }
        if !word_ok(b, loc, i) {
            return false;
        }
    }
    true
}

/// The data words of a block that verifies at `loc`, else `None`. A block that does not verify is NEVER read as data (fail closed); `heal` is the way back.
pub(crate) fn data_of(b: &Block, loc: u64) -> Option<Data> {
    if !verifies(b, loc) {
        return None;
    }
    let mut d = [0u64; DATA_WORDS];
    for i in 0..DATA_WORDS {
        if let Some(s) = d.get_mut(i) {
            *s = at(b, i);
        }
    }
    Some(d)
}

/// Check the block at `loc` and repair what one bad word can be repaired from. The block is changed only when the answer is a `Repaired*`.
pub(crate) fn heal(b: &mut Block, loc: u64) -> Healed {
    if is_empty(b) {
        return Healed::Empty;
    }
    // the words whose check fails (at most thirteen; one is repairable)
    let mut bad = 0usize;
    let mut first_bad = 0usize;
    for i in 0..DATA_WORDS {
        if !word_ok(b, loc, i) {
            if bad == 0 {
                first_bad = i;
            }
            bad = bad.saturating_add(1);
        }
    }
    let psum_ok = parity_sum_ok(b, loc);
    let parity_matches = at(b, PARITY_W) == parity_of(b);
    if bad == 0 {
        if psum_ok && parity_matches {
            if !tail_zero(b) {
                clear_tail(b);
                return Healed::RepairedParity;
            }
            return Healed::Clean;
        }
        if psum_ok {
            // every data word verifies against its check word AND the parity word verifies against its own, yet the two disagree: the data and their check words were changed together.
            // Neither can be trusted: the caller contains. (Recomputing the parity here would bless the changed data.)
            return Healed::Unrepairable;
        }
        // every data word verifies and the parity word (or its check word) does not: the parity is the bad one
        let p = parity_of(b);
        put(b, PARITY_W, p);
        set_sum(b, DATA_WORDS, check_word(DOM_CAPREC, loc, PARITY_PLACE, p));
        clear_tail(b);
        return Healed::RepairedParity;
    }
    if parity_matches && psum_ok {
        // the data words agree with the parity, which verifies against its own check word: they are right, and every failing data check word is the bad one -- UNLESS the same bit was flipped
        // in two data words (the parity cannot see two equal flips cancel). A flipped CHECK word differs from the right one in exactly ONE bit; a changed DATA word makes its right check word
        // differ in about sixteen. Any failing word whose stored check word is not one bit from the right one is changed data: nothing can be trusted (review of sched_2b2d, finding 3).
        for i in 0..DATA_WORDS {
            if !word_ok(b, loc, i) {
                let right = data_check(loc, i, at(b, i));
                if (right ^ stored_sum(b, i)).count_ones() != 1 {
                    return Healed::Unrepairable;
                }
            }
        }
        for i in 0..DATA_WORDS {
            if !word_ok(b, loc, i) {
                let w = at(b, i);
                set_sum(b, i, data_check(loc, i, w));
            }
        }
        clear_tail(b);
        return Healed::RepairedSum(first_bad);
    }
    if bad > 1 || !psum_ok {
        return Healed::Unrepairable;
    }
    // one data word fails its check and the parity is trustworthy: rebuild the word from the parity and the others
    let mut others = 0u64;
    for i in 0..DATA_WORDS {
        if i != first_bad {
            others ^= at(b, i);
        }
    }
    // PLANT (feature `plant_objhdr_restore_wrong`): the rebuilt word is wrong by one bit
    #[cfg(not(feature = "plant_objhdr_restore_wrong"))]
    let rebuilt = at(b, PARITY_W) ^ others;
    #[cfg(feature = "plant_objhdr_restore_wrong")]
    let rebuilt = at(b, PARITY_W) ^ others ^ 1;
    if data_check(loc, first_bad, rebuilt) == stored_sum(b, first_bad) {
        put(b, first_bad, rebuilt);
        clear_tail(b);
        return Healed::RepairedWord(first_bad);
    }
    // the rebuilt word does not match its check word: the CHECK word was the bad one if the data and the parity agree as they are
    if parity_matches {
        let w = at(b, first_bad);
        set_sum(b, first_bad, data_check(loc, first_bad, w));
        clear_tail(b);
        return Healed::RepairedSum(first_bad);
    }
    Healed::Unrepairable
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample(seed: u64) -> Data {
        let mut d = [0u64; DATA_WORDS];
        for (i, w) in d.iter_mut().enumerate() {
            *w = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(i as u32 * 7).wrapping_add(i as u64 + 1);
        }
        d[0] = seed | 1 << 40; // the own id (word 0) is never 0
        d
    }

    /// **A sealed record verifies, reads back, and its slot reads empty only when all zero.**
    #[test]
    fn a_sealed_record_verifies_and_reads_back() {
        for seed in [1u64, 2, 0xDEAD_BEEF, u64::MAX, 1 << 63] {
            let d = sample(seed);
            let b = seal(&d, 0x0301);
            assert!(verifies(&b, 0x0301));
            assert_eq!(data_of(&b, 0x0301), Some(d));
            assert!(!is_empty(&b));
            assert!(!verifies(&b, 0x0302), "bound to its place: the same words at another slot do not verify");
            let mut c = b;
            assert_eq!(heal(&mut c, 0x0301), Healed::Clean);
            assert_eq!(c, b, "a clean block is not changed");
        }
        assert!(is_empty(&[0u64; REC_WORDS]));
        assert_eq!(heal(&mut [0u64; REC_WORDS], 5), Healed::Empty);
    }

    /// **EVERY single-bit flip of EVERY word of the block is DETECTED, and every one is REPAIRED back to the original block** (1,024 flips, several records). No flip is read as data
    /// before it is healed; none is `Unrepairable`.
    /// Planted faults: `heal` that repairs nothing (the plant returns Clean) -> the repair assertion fails; a check that skips the parity -> the detection assertion fails for parity flips.
    #[test]
    fn every_single_bit_flip_is_detected_and_repaired() {
        for seed in [3u64, 0x1234_5678_9ABC_DEF0, u64::MAX - 5] {
            let d = sample(seed);
            let good = seal(&d, 0x2A07);
            for w in 0..REC_WORDS {
                for bit in 0..64 {
                    let mut b = good;
                    b[w] ^= 1u64 << bit;
                    assert!(!verifies(&b, 0x2A07), "flip of word {w} bit {bit} is detected");
                    assert_eq!(data_of(&b, 0x2A07), None, "and never read as data");
                    let how = heal(&mut b, 0x2A07);
                    assert!(!matches!(how, Healed::Unrepairable | Healed::Clean | Healed::Empty), "word {w} bit {bit}: {how:?}");
                    assert_eq!(b, good, "word {w} bit {bit} is repaired to the original block ({how:?})");
                    assert_eq!(data_of(&b, 0x2A07), Some(d));
                }
            }
        }
    }

    /// **Two bad words are not repairable and nothing is changed** (the caller contains); a bad word with a bad parity likewise. Every pair of data words, one bit each.
    #[test]
    fn two_bad_words_are_unrepairable_and_change_nothing() {
        let d = sample(9);
        let good = seal(&d, 77);
        for a in 0..DATA_WORDS {
            for c in (a + 1)..DATA_WORDS {
                let mut b = good;
                b[a] ^= 1 << 3;
                b[c] ^= 1 << 41;
                let before = b;
                assert_eq!(heal(&mut b, 77), Healed::Unrepairable, "words {a} and {c}");
                assert_eq!(b, before, "an unrepairable block is left as found");
            }
        }
        let mut b = good;
        b[2] ^= 1 << 9;
        b[PARITY_W] ^= 1 << 9;
        let before = b;
        assert_eq!(heal(&mut b, 77), Healed::Unrepairable, "a bad word and a bad parity");
        assert_eq!(b, before);
    }

    /// **The SAME bit flipped in TWO data words is not "repaired" into a wrong capability** (review of sched_2b2d, finding 3). The XOR parity cannot see it (two equal flips cancel), the parity
    /// word still verifies, and both words fail their own check word: the heal used to take them for two bad CHECK words and rewrite the check words from the corrupted data, so the record
    /// verified completely and read as a different capability (a rights bit, a badge bit, a link). Every pair of data words x every bit position is Unrepairable and left as found; the check
    /// words of a single bad CHECK word (one bit apart from the right one) are still repaired.
    /// Planted fault: the repair accepts any bad check word (no one-bit test) -> RED.
    #[test]
    fn the_same_bit_flipped_in_two_data_words_is_unrepairable_and_changes_nothing() {
        let good = seal(&sample(31), 0x91);
        let mut cases = 0u32;
        for a in 0..DATA_WORDS {
            for c in (a + 1)..DATA_WORDS {
                for bit in 0..64u32 {
                    let mut b = good;
                    b[a] ^= 1u64 << bit;
                    b[c] ^= 1u64 << bit;
                    let before = b;
                    assert_eq!(heal(&mut b, 0x91), Healed::Unrepairable, "words {a} and {c}, bit {bit}: a same-bit pair must not be blessed");
                    assert_eq!(b, before, "words {a} and {c}, bit {bit}: an unrepairable block is left as found");
                    cases += 1;
                }
            }
        }
        assert_eq!(cases, (DATA_WORDS * (DATA_WORDS - 1) / 2) as u32 * 64, "every pair of data words, every bit");
        // a single bad CHECK word is still repaired (one bit apart), whichever bit
        for i in 0..DATA_WORDS {
            for bit in 0..32u32 {
                let mut b = good;
                let s = stored_sum(&b, i);
                set_sum(&mut b, i, s ^ (1u32 << bit));
                assert!(matches!(heal(&mut b, 0x91), Healed::RepairedSum(_)), "check word {i} bit {bit}");
                assert_eq!(b, good);
            }
        }
    }

    /// **A data word changed TOGETHER with its own check word (two coordinated flips) is caught by the parity, and is not repaired from itself.** The check word alone would accept it;
    /// the parity does not agree with the data, so `verifies` is false and the heal does not call it clean.
    /// Planted fault: `verifies` without the parity comparison -> this goes RED.
    #[test]
    fn a_word_changed_with_its_check_word_is_caught_by_the_parity() {
        let good = seal(&sample(11), 0x400);
        let mut b = good;
        b[3] ^= 0xFFFF; // the data word
        let s = check_word(DOM_CAPREC, 0x400, 3, b[3]);
        set_sum(&mut b, 3, s); // and its check word, made consistent
        assert!(word_ok(&b, 0x400, 3), "the word and its check word agree");
        assert!(!verifies(&b, 0x400), "but the parity does not");
        assert_eq!(heal(&mut b, 0x400), Healed::Unrepairable, "the data and their check word changed together: contained, never blessed");
    }

    /// **A bad CHECK word of one word together with ANOTHER word changed coherently (data and check word) is never "repaired" from the parity.** The parity then disagrees with the data, one data
    /// word fails its check, and rebuilding that word from the parity and the others would put a WRONG value there: the rebuilt word must itself verify before it is restored.
    /// Planted fault: the rebuilt word is restored without that verification -> RED.
    #[test]
    fn a_rebuilt_word_that_does_not_verify_is_never_restored() {
        let good = seal(&sample(13), 0x400);
        let mut b = good;
        b[5] ^= 0xFF00; // word 5 changed ...
        let s5 = check_word(DOM_CAPREC, 0x400, 5, b[5]);
        set_sum(&mut b, 5, s5); // ... together with its check word
        let bad = stored_sum(&b, 2) ^ 1;
        set_sum(&mut b, 2, bad); // and the check word of word 2 alone is bad (word 2's data are intact)
        assert!(!word_ok(&b, 0x400, 2) && word_ok(&b, 0x400, 5));
        let before = b;
        assert_eq!(heal(&mut b, 0x400), Healed::Unrepairable, "the rebuilt word would be wrong: nothing is restored");
        assert_eq!(b, before, "an unrepairable block is left as found");
    }

    /// **Several bad CHECK words with intact data are repaired** (the parity vouches for the data): every pair of the eleven DATA check words flipped at once is detected and repaired back to the
    /// original block, and the data are never read before.
    /// Planted fault: the repair of several check words is dropped (they fall to Unrepairable) -> RED.
    #[test]
    fn several_bad_check_words_are_repaired_when_the_data_agree_with_the_parity() {
        let good = seal(&sample(21), 0x77);
        let mut n = 0;
        for a in 0..DATA_WORDS {
            for c in (a + 1)..DATA_WORDS {
                let mut b = good;
                let (sa, sc) = (stored_sum(&b, a) ^ 0x10, stored_sum(&b, c) ^ 0x4000_0000);
                set_sum(&mut b, a, sa);
                set_sum(&mut b, c, sc);
                assert!(!verifies(&b, 0x77));
                assert_eq!(data_of(&b, 0x77), None);
                let how = heal(&mut b, 0x77);
                assert!(matches!(how, Healed::RepairedSum(_) | Healed::RepairedParity), "check words {a} and {c}: {how:?}");
                assert_eq!(b, good, "check words {a} and {c} are repaired to the original block");
                n += 1;
            }
        }
        assert_eq!(n, DATA_WORDS * (DATA_WORDS - 1) / 2, "every pair of check words");
    }

    /// **A record moved or swapped to another slot fails its checks** (the place is in every check word).
    #[test]
    fn a_record_at_the_wrong_slot_does_not_verify() {
        let (a, b) = (seal(&sample(1), 0x100), seal(&sample(2), 0x101));
        assert!(verifies(&a, 0x100) && verifies(&b, 0x101));
        assert!(!verifies(&a, 0x101) && !verifies(&b, 0x100));
    }
}

// ====================================================================================================================================================================================
// THE STORE (HEAP-C unit 4, part 2): headers in a RESERVED region, found by a bounded id index kept in the same region. NOTHING here is on the kernel heap: the struct holds five numbers.
// ====================================================================================================================================================================================

/// The memory the store lives in: 8-byte words at byte addresses. `rd` is `None` and `wr` is `false` when the memory REFUSES the access (never a panic, never silent: the caller reports it).
/// The kernel adapter is `ObjRam` (`peek_checked` / `write`); the tests use a plain array.
pub(crate) trait HdrMem {
    fn rd(&self, addr: u64) -> Option<u64>;
    fn wr(&mut self, addr: u64, v: u64) -> bool;
    /// Count a refusal the caller detected itself (a stale locator, a failed check): the same fault counter the scrubber reads. The default does nothing (a test memory that does not count).
    fn note_fault(&self) {}
    /// A header frame is about to be used (`init_frame`): back it. The default has nothing to do (a test memory that is already flat). `false` refuses.
    fn claim(&mut self, _frame: u64) -> bool {
        true
    }
    /// A header frame left the chain: give its backing back.
    fn release(&mut self, _frame: u64) {}
}

/// Words of the meta block: count, fresh, free_top, check.
const META_WORDS: u64 = 4;
/// Words of one index entry: the id, then the slot with its check word in the high half.
const IDX_WORDS: u64 = 2;
/// The domain of the meta block's check word ("OHMT") and of an index entry's ("OHIX").
const DOM_META: u64 = 0x4F48_4D54;
const DOM_IDX: u64 = 0x4F48_4958;

/// Why an operation on the store did not happen. Nothing was changed unless the variant says otherwise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HdrErr {
    /// The store holds `cap` headers already.
    Full,
    /// The id is already present.
    Dup,
    /// The id is 0 (0 is "none": a header is never filed under it), or `d[0]` is not the id.
    BadId,
    /// The memory refused an access, or the meta block or an index entry does not verify: nothing is believed.
    Refused,
    /// No header with this id (or its slot does not verify: it reads as absent).
    Absent,
}

/// Where the store's words are. `slots` holds `cap` slots of [`REC_BYTES`]; `index` holds `cap` entries; `free` holds `cap` words (the stack of freed slots); `meta` holds [`META_WORDS`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct HdrStore {
    meta: u64,
    index: u64,
    free: u64,
    slots: u64,
    cap: usize,
}

/// The bytes a store of `cap` headers needs: meta, index, free stack, slots (every part 8-aligned).
pub(crate) const fn region_bytes(cap: usize) -> u64 {
    (META_WORDS.saturating_mul(8)).saturating_add((cap as u64).saturating_mul(IDX_WORDS).saturating_mul(8)).saturating_add((cap as u64).saturating_mul(8)).saturating_add((cap as u64).saturating_mul(REC_BYTES as u64))
}

/// The binary-search probes of an index of `cap` entries: `floor(log2 cap) + 1`.
pub(crate) const fn probes_for(cap: usize) -> usize {
    usize::BITS.saturating_sub(cap.leading_zeros()) as usize
}

fn sum3(c: u64, f: u64, t: u64) -> u64 {
    u64::from(check_word(DOM_META, 0, 0, c) ^ check_word(DOM_META, 0, 1, f) ^ check_word(DOM_META, 0, 2, t))
}

impl HdrStore {
    /// A store of `cap` headers over the region starting at `base` (8-aligned, `region_bytes(cap)` long, ZERO). An all-zero meta block is the empty store; the check word is written with the
    /// first change.
    pub(crate) fn new(base: u64, cap: usize) -> Self {
        let index = base.saturating_add(META_WORDS * 8);
        let free = index.saturating_add((cap as u64).saturating_mul(IDX_WORDS * 8));
        let slots = free.saturating_add((cap as u64).saturating_mul(8));
        HdrStore { meta: base, index, free, slots, cap }
    }

    fn rd_meta<M: HdrMem>(&self, m: &M) -> Result<(u64, u64, u64), HdrErr> {
        let (Some(c), Some(f), Some(t), Some(s)) = (m.rd(self.meta), m.rd(self.meta.saturating_add(8)), m.rd(self.meta.saturating_add(16)), m.rd(self.meta.saturating_add(24))) else {
            return Err(HdrErr::Refused);
        };
        if (c, f, t, s) == (0, 0, 0, 0) {
            return Ok((0, 0, 0));
        }
        if s != sum3(c, f, t) || c > self.cap as u64 || f > self.cap as u64 || t > f {
            return Err(HdrErr::Refused);
        }
        Ok((c, f, t))
    }

    fn wr_meta<M: HdrMem>(&self, m: &mut M, c: u64, f: u64, t: u64) -> Result<(), HdrErr> {
        if m.wr(self.meta, c) && m.wr(self.meta.saturating_add(8), f) && m.wr(self.meta.saturating_add(16), t) && m.wr(self.meta.saturating_add(24), sum3(c, f, t)) {
            Ok(())
        } else {
            Err(HdrErr::Refused)
        }
    }

    fn slot_addr(&self, slot: u64) -> u64 {
        self.slots.saturating_add(slot.saturating_mul(REC_BYTES as u64))
    }

    fn idx_addr(&self, pos: u64) -> u64 {
        self.index.saturating_add(pos.saturating_mul(IDX_WORDS * 8))
    }

    /// The entry at `pos`: (id, slot); `Err` when the memory refuses or the entry's check word fails.
    fn entry<M: HdrMem>(&self, m: &M, pos: u64) -> Result<(u64, u64), HdrErr> {
        let a = self.idx_addr(pos);
        let (Some(id), Some(w)) = (m.rd(a), m.rd(a.saturating_add(8))) else { return Err(HdrErr::Refused) };
        let (slot, sum) = (w & 0xFFFF_FFFF, (w >> 32) as u32);
        // PLANT (feature `plant_objhdr_index_unchecked`): the entry's check word is not compared
        #[cfg(not(feature = "plant_objhdr_index_unchecked"))]
        if check_word(DOM_IDX, id, slot, id) != sum {
            return Err(HdrErr::Refused);
        }
        Ok((id, slot))
    }

    fn set_entry<M: HdrMem>(&self, m: &mut M, pos: u64, id: u64, slot: u64) -> Result<(), HdrErr> {
        let a = self.idx_addr(pos);
        let s = slot & 0xFFFF_FFFF;
        let w = s | (u64::from(check_word(DOM_IDX, id, s, id)) << 32);
        if m.wr(a, id) && m.wr(a.saturating_add(8), w) {
            Ok(())
        } else {
            Err(HdrErr::Refused)
        }
    }

    /// The position of the first entry whose id is at least `id` among `count` entries, and whether it is exactly `id`. A COUNTED binary search of at most `probes_for(cap)` probes.
    fn lower<M: HdrMem>(&self, m: &M, count: u64, id: u64) -> Result<(u64, bool), HdrErr> {
        let (mut lo, mut hi) = (0u64, count);
        for _ in 0..probes_for(self.cap) {
            if lo >= hi {
                break;
            }
            let mid = lo.saturating_add(hi.saturating_sub(lo) / 2);
            let (eid, _) = self.entry(m, mid)?;
            if eid < id {
                lo = mid.saturating_add(1);
            } else {
                hi = mid;
            }
        }
        if lo < count {
            let (eid, _) = self.entry(m, lo)?;
            return Ok((lo, eid == id));
        }
        Ok((lo, false))
    }

    /// The slot of `id`.
    fn slot_of<M: HdrMem>(&self, m: &M, id: u64) -> Result<u64, HdrErr> {
        let (c, _, _) = self.rd_meta(m)?;
        let (pos, hit) = self.lower(m, c, id)?;
        if !hit {
            return Err(HdrErr::Absent);
        }
        Ok(self.entry(m, pos)?.1)
    }

    fn rd_block<M: HdrMem>(&self, m: &M, slot: u64) -> Option<Block> {
        let a = self.slot_addr(slot);
        let mut b = [0u64; REC_WORDS];
        for i in 0..REC_WORDS {
            *b.get_mut(i)? = m.rd(a.checked_add((i as u64).checked_mul(8)?)?)?;
        }
        Some(b)
    }

    fn wr_block<M: HdrMem>(&self, m: &mut M, slot: u64, b: &Block) -> bool {
        let a = self.slot_addr(slot);
        let mut ok = true;
        for i in 0..REC_WORDS {
            ok &= m.wr(a.saturating_add((i as u64).saturating_mul(8)), at(b, i));
        }
        ok
    }

    /// How many headers the store holds (`Err` when the meta block does not verify).
    pub(crate) fn len<M: HdrMem>(&self, m: &M) -> Result<usize, HdrErr> {
        Ok(self.rd_meta(m)?.0 as usize)
    }

    /// The data words of the header `id`; `Absent` when its slot does not verify (FAIL CLOSED: a damaged header is never read; `heal` is the way back).
    pub(crate) fn get<M: HdrMem>(&self, m: &M, id: u64) -> Result<Data, HdrErr> {
        let slot = self.slot_of(m, id)?;
        let b = self.rd_block(m, slot).ok_or(HdrErr::Refused)?;
        let d = data_of(&b, slot).ok_or(HdrErr::Absent)?;
        if d.first().copied() != Some(id) {
            return Err(HdrErr::Absent);
        }
        Ok(d)
    }

    /// Replace the data words of the existing header `id` (`d[0]` must be `id`).
    pub(crate) fn put<M: HdrMem>(&self, m: &mut M, id: u64, d: &Data) -> Result<(), HdrErr> {
        if d.first().copied() != Some(id) {
            return Err(HdrErr::BadId);
        }
        let slot = self.slot_of(m, id)?;
        if self.wr_block(m, slot, &seal(d, slot)) {
            Ok(())
        } else {
            Err(HdrErr::Refused)
        }
    }

    /// File a NEW header under `d[0]`. Nothing changes on any error except `Refused` (the index is written last, so a refused write leaves at most an unreachable slot).
    pub(crate) fn insert<M: HdrMem>(&self, m: &mut M, d: &Data) -> Result<(), HdrErr> {
        let id = d.first().copied().unwrap_or(0);
        if id == 0 {
            return Err(HdrErr::BadId);
        }
        let (c, f, t) = self.rd_meta(m)?;
        let (pos, hit) = self.lower(m, c, id)?;
        if hit {
            return Err(HdrErr::Dup);
        }
        let (slot, nf, nt) = if t > 0 {
            (m.rd(self.free.saturating_add(t.saturating_sub(1).saturating_mul(8))).ok_or(HdrErr::Refused)?, f, t.saturating_sub(1))
        } else if f < self.cap as u64 {
            (f, f.saturating_add(1), t)
        } else {
            return Err(HdrErr::Full);
        };
        // PLANT (feature `plant_objhdr_free_unbounded`): a slot popped from the free stack is not bounded by the capacity
        #[cfg(not(feature = "plant_objhdr_free_unbounded"))]
        let out_of_range = slot >= self.cap as u64;
        #[cfg(feature = "plant_objhdr_free_unbounded")]
        let out_of_range = false;
        if out_of_range || !self.wr_block(m, slot, &seal(d, slot)) {
            return Err(HdrErr::Refused);
        }
        // shift the tail up one place (counted, at most cap steps)
        let mut j = c;
        for _ in 0..self.cap {
            if j <= pos {
                break;
            }
            let (pid, pslot) = self.entry(m, j.saturating_sub(1))?;
            self.set_entry(m, j, pid, pslot)?;
            j = j.saturating_sub(1);
        }
        self.set_entry(m, pos, id, slot)?;
        self.wr_meta(m, c.saturating_add(1), nf, nt)
    }

    /// Remove the header `id`: its slot is ZEROED (nothing an earlier holder left survives) and returned to the free stack.
    pub(crate) fn remove<M: HdrMem>(&self, m: &mut M, id: u64) -> Result<(), HdrErr> {
        let (c, f, t) = self.rd_meta(m)?;
        let (pos, hit) = self.lower(m, c, id)?;
        if !hit {
            return Err(HdrErr::Absent);
        }
        let slot = self.entry(m, pos)?.1;
        // PLANT (feature `plant_objhdr_remove_keeps_slot`): the freed slot is not zeroed
        #[cfg(not(feature = "plant_objhdr_remove_keeps_slot"))]
        let zeroed = self.wr_block(m, slot, &[0u64; REC_WORDS]);
        #[cfg(feature = "plant_objhdr_remove_keeps_slot")]
        let zeroed = true;
        if !zeroed || !m.wr(self.free.saturating_add(t.saturating_mul(8)), slot) {
            return Err(HdrErr::Refused);
        }
        let mut j = pos;
        for _ in 0..self.cap {
            if j.saturating_add(1) >= c {
                break;
            }
            let (nid, nslot) = self.entry(m, j.saturating_add(1))?;
            self.set_entry(m, j, nid, nslot)?;
            j = j.saturating_add(1);
        }
        self.set_entry(m, c.saturating_sub(1), 0, 0)?;
        self.wr_meta(m, c.saturating_sub(1), f, t.saturating_add(1))
    }

    /// Repair header `id` in place (one flipped bit or bad word only; anything else is `Unrepairable`, left as found).
    pub(crate) fn heal<M: HdrMem>(&self, m: &mut M, id: u64) -> Result<Healed, HdrErr> {
        let slot = self.slot_of(m, id)?;
        let mut b = self.rd_block(m, slot).ok_or(HdrErr::Refused)?;
        let h = heal(&mut b, slot);
        if matches!(h, Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity) && !self.wr_block(m, slot, &b) {
            return Err(HdrErr::Refused);
        }
        Ok(h)
    }

    /// The ids of every header, ascending, into `out` (a fixed buffer); the number written. A whole-table scan: bounded by `cap`.
    pub(crate) fn ids_into<M: HdrMem>(&self, m: &M, out: &mut [u64]) -> Result<usize, HdrErr> {
        let (c, _, _) = self.rd_meta(m)?;
        let mut n = 0usize;
        for i in 0..self.cap {
            if i as u64 >= c || n >= out.len() {
                break;
            }
            let (id, _) = self.entry(m, i as u64)?;
            if let Some(s) = out.get_mut(n) {
                *s = id;
            }
            n = n.saturating_add(1);
        }
        Ok(n)
    }
}

#[cfg(test)]
mod store_tests {
    use super::*;
    // F29-CNODE (2026-11-21): the header store's link adapter is built by tests only (no kernel path constructs it), so it lives in the test module: the WCET table's
    // `<A as LinkAccess>::links` row then names exactly the four implementors the kernel image holds (Tree, TreeRo, RoLinks, RwLinks).
    /// The intrusive children chain over the store: the four link words of `linktree` are data words 1 (parent), 8 (first_child), 9 (next) and 10 (prev). A header whose slot does not verify
    /// has NO links (the walk reads it as absent: fail closed, the same as a missing record).
    pub(crate) struct HdrLinks<'a, M: HdrMem> {
        pub(crate) store: &'a HdrStore,
        pub(crate) mem: &'a mut M,
    }

    fn links_of(d: &Data) -> crate::cspace::linktree::Links {
        let w = |i: usize| d.get(i).copied().unwrap_or(0);
        crate::cspace::linktree::Links { parent: w(1), first: w(8), next: w(9), prev: w(10) }
    }

    impl<M: HdrMem> crate::cspace::linktree::LinkAccess for HdrLinks<'_, M> {
        fn links(&self, id: u64) -> Option<crate::cspace::linktree::Links> {
            self.store.get(&*self.mem, id).ok().map(|d| links_of(&d))
        }
        fn set_links(&mut self, id: u64, l: crate::cspace::linktree::Links) -> bool {
            let Ok(mut d) = self.store.get(&*self.mem, id) else { return false };
            for (i, v) in [(1usize, l.parent), (8, l.first), (9, l.next), (10, l.prev)] {
                if let Some(s) = d.get_mut(i) {
                    *s = v;
                }
            }
            self.store.put(self.mem, id, &d).is_ok()
        }
    }

    use crate::cspace::linktree::{append_child, children_into, first_child, is_childless, last_child, unlink};
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    const CAP: usize = 24;
    const BASE: u64 = 0x1000;

    /// A window over a plain array of words (the host's stand-in for the reserved frames); a word outside it is REFUSED.
    struct VecMem {
        w: Vec<u64>,
        refuse_writes: bool,
    }

    impl VecMem {
        fn new() -> Self {
            VecMem { w: alloc::vec![0u64; (region_bytes(CAP) / 8) as usize + 8 * REC_WORDS], refuse_writes: false }
        }
        fn ix(a: u64) -> Option<usize> {
            a.checked_sub(BASE).filter(|d| d % 8 == 0).map(|d| (d / 8) as usize)
        }
    }

    impl HdrMem for VecMem {
        fn rd(&self, a: u64) -> Option<u64> {
            self.w.get(Self::ix(a)?).copied()
        }
        fn wr(&mut self, a: u64, v: u64) -> bool {
            if self.refuse_writes {
                return false;
            }
            match Self::ix(a).and_then(|i| self.w.get_mut(i)) {
                Some(s) => {
                    *s = v;
                    true
                }
                None => false,
            }
        }
    }

    fn data(id: u64, tag: u64) -> Data {
        let mut d = [0u64; DATA_WORDS];
        d[0] = id;
        for (i, w) in d.iter_mut().enumerate().skip(2).take(6) {
            *w = tag.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(i as u32 * 5) ^ i as u64;
        }
        d
    }

    /// **DIFFERENTIAL: the store answers exactly as a `BTreeMap` over a long random sequence** of inserts, replacements, removals and reads on a small id domain, so that ids collide, the index
    /// shifts, and slots are freed and reused constantly; the full-store refusal and the duplicate refusal are exercised.
    #[test]
    fn the_store_agrees_with_a_btreemap_on_a_long_random_sequence() {
        let (mut m, s) = (VecMem::new(), HdrStore::new(BASE, CAP));
        let mut model: BTreeMap<u64, Data> = BTreeMap::new();
        let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
        let (mut fulls, mut dups) = (0u32, 0u32);
        for step in 0..30_000u32 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let id = (x % 40) + 1;
            match (x >> 8) % 4 {
                0 | 1 => {
                    let d = data(id, x >> 20);
                    let r = s.insert(&mut m, &d);
                    if model.contains_key(&id) {
                        assert_eq!(r, Err(HdrErr::Dup), "step {step}");
                        dups += 1;
                    } else if model.len() == CAP {
                        assert_eq!(r, Err(HdrErr::Full), "step {step}");
                        fulls += 1;
                    } else {
                        assert_eq!(r, Ok(()), "step {step}");
                        model.insert(id, d);
                    }
                }
                2 => {
                    let r = s.remove(&mut m, id);
                    assert_eq!(r.is_ok(), model.remove(&id).is_some(), "step {step}");
                }
                _ => {
                    let d = data(id, x >> 24);
                    let r = s.put(&mut m, id, &d);
                    if let Some(e) = model.get_mut(&id) {
                        assert_eq!(r, Ok(()));
                        *e = d;
                    } else {
                        assert_eq!(r, Err(HdrErr::Absent));
                    }
                }
            }
            assert_eq!(s.len(&m), Ok(model.len()), "step {step}: the count");
            assert_eq!(s.get(&m, id).ok(), model.get(&id).copied(), "step {step}: read of {id}");
        }
        assert!(fulls > 0 && dups > 0, "the refusals were exercised ({fulls} full, {dups} dup)");
        let mut ids = [0u64; CAP];
        let n = s.ids_into(&m, &mut ids).unwrap();
        assert_eq!(&ids[..n], model.keys().copied().collect::<Vec<_>>().as_slice(), "every id, ascending");
        for (id, d) in &model {
            assert_eq!(s.get(&m, *id), Ok(*d));
        }
    }

    /// **A removed header's slot is ZEROED and a refused id is never filed.** id 0 is refused; a refusing memory refuses and does not corrupt the count.
    #[test]
    fn a_removed_slot_is_zero_and_bad_requests_are_refused() {
        let (mut m, s) = (VecMem::new(), HdrStore::new(BASE, CAP));
        assert_eq!(s.insert(&mut m, &data(0, 1)), Err(HdrErr::BadId));
        assert_eq!(s.insert(&mut m, &data(7, 1)), Ok(()));
        assert_eq!(s.put(&mut m, 8, &data(7, 2)), Err(HdrErr::BadId), "d[0] must be the id");
        let slot_words = m.w.iter().filter(|w| **w != 0).count();
        assert!(slot_words > 0);
        assert_eq!(s.remove(&mut m, 7), Ok(()));
        let (a, b) = (s.slot_addr(0), s.slot_addr(1));
        for i in 0..REC_WORDS as u64 {
            assert_eq!(m.rd(a + i * 8), Some(0), "the freed slot is zero (word {i})");
        }
        let _ = b;
        assert_eq!(s.remove(&mut m, 7), Err(HdrErr::Absent));
        m.refuse_writes = true;
        assert_eq!(s.insert(&mut m, &data(9, 1)), Err(HdrErr::Refused));
        m.refuse_writes = false;
        assert_eq!(s.len(&m), Ok(0), "a refused insert did not change the count");
    }

    /// **Every single-bit flip of a header slot reads as ABSENT, and `heal` restores it.** No flip is read as data first.
    #[test]
    fn a_flipped_header_reads_absent_until_healed() {
        let (mut m, s) = (VecMem::new(), HdrStore::new(BASE, CAP));
        for id in [3u64, 9, 5] {
            s.insert(&mut m, &data(id, id)).unwrap();
        }
        let good = s.get(&m, 5).unwrap();
        let slot = s.slot_of(&m, 5).unwrap();
        let a = s.slot_addr(slot);
        for w in 0..REC_WORDS as u64 {
            for bit in [0u32, 17, 63] {
                let v = m.rd(a + w * 8).unwrap();
                m.wr(a + w * 8, v ^ (1u64 << bit));
                assert_eq!(s.get(&m, 5), Err(HdrErr::Absent), "word {w} bit {bit}: a flipped header is never read");
                assert!(matches!(s.heal(&mut m, 5), Ok(Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity)), "word {w} bit {bit}");
                assert_eq!(s.get(&m, 5), Ok(good), "word {w} bit {bit}: restored");
            }
        }
        // two bad words: Unrepairable and left as found
        m.wr(a, m.rd(a).unwrap() ^ 1);
        m.wr(a + 8 * 3, m.rd(a + 8 * 3).unwrap() ^ 1);
        let before = m.w.clone();
        assert_eq!(s.heal(&mut m, 5), Ok(Healed::Unrepairable));
        assert_eq!(m.w, before, "an unrepairable header is left as found");
    }

    /// **A damaged index entry or meta block is not believed.** A flipped bit in an index id or its slot word makes the lookups through it `Refused`, never a wrong header.
    #[test]
    fn a_damaged_index_or_meta_block_is_refused() {
        let (mut m, s) = (VecMem::new(), HdrStore::new(BASE, CAP));
        for id in 1..=6u64 {
            s.insert(&mut m, &data(id, id)).unwrap();
        }
        for pos in 0..6u64 {
            for off in [0u64, 8] {
                let a = s.idx_addr(pos) + off;
                let v = m.rd(a).unwrap();
                m.wr(a, v ^ 4);
                let bad = (1..=6u64).filter(|id| s.get(&m, *id).is_err()).count();
                assert!(bad > 0, "entry {pos} word {off}: a flipped index word is noticed by some lookup");
                m.wr(a, v);
            }
        }
        let c = m.rd(s.meta).unwrap();
        m.wr(s.meta, c ^ 1);
        assert_eq!(s.len(&m), Err(HdrErr::Refused));
        assert_eq!(s.insert(&mut m, &data(40, 1)), Err(HdrErr::Refused));
        m.wr(s.meta, c);
        assert_eq!(s.len(&m), Ok(6));
    }

    /// **The children chain over the store: creation order, youngest last, unlink, and a damaged link reads as absent.** Mirrors `linktree`'s own plants: an ASYMMETRIC ring (a next that does not
    /// point back), an ORPHANED child (parent word cleared), and REVOKE REACHES ALL (every child is found by walking from the parent, whatever its position).
    #[test]
    fn the_children_chain_works_over_the_store_and_catches_damage() {
        let (mut m, s) = (VecMem::new(), HdrStore::new(BASE, CAP));
        for id in 1..=9u64 {
            s.insert(&mut m, &data(id, id)).unwrap();
        }
        {
            let mut l = HdrLinks { store: &s, mem: &mut m };
            for c in 2..=8u64 {
                assert!(append_child(&mut l, 1, c));
            }
            assert_eq!(first_child(&l, 1), Some(2));
            assert_eq!(last_child(&l, 1), Some(8));
            let mut out = [0u64; 16];
            let n = children_into(&l, 1, &mut out);
            assert_eq!(&out[..n], &[2, 3, 4, 5, 6, 7, 8], "revoke reaches all, in creation order");
            assert!(unlink(&mut l, 5));
            let n = children_into(&l, 1, &mut out);
            assert_eq!(&out[..n], &[2, 3, 4, 6, 7, 8]);
            assert!(is_childless(&l, 9));
        }
        // ASYMMETRIC RING: child 3's `next` is moved to 7: the ring no longer closes consistently, and the walk from the parent must not return a full chain silently
        let mut d3 = s.get(&m, 3).unwrap();
        let good3 = d3;
        d3[9] = 7;
        s.put(&mut m, 3, &d3).unwrap();
        {
            let l = HdrLinks { store: &s, mem: &mut m };
            let mut out = [0u64; 16];
            let n = children_into(&l, 1, &mut out);
            assert_ne!(&out[..n], &[2, 3, 4, 6, 7, 8], "an asymmetric ring is not reported as the intact chain");
        }
        s.put(&mut m, 3, &good3).unwrap();
        // ORPHANED child: parent word cleared on child 4
        let mut d4 = s.get(&m, 4).unwrap();
        let good4 = d4;
        d4[1] = 0;
        s.put(&mut m, 4, &d4).unwrap();
        assert_eq!(links_of(&s.get(&m, 4).unwrap()).parent, 0);
        s.put(&mut m, 4, &good4).unwrap();
        // a flipped link word fails the header's check: the header reads as absent and has no links
        let slot = s.slot_of(&m, 6).unwrap();
        let a = s.slot_addr(slot) + 9 * 8;
        let v = m.rd(a).unwrap();
        m.wr(a, v ^ 2);
        {
            let l = HdrLinks { store: &s, mem: &mut m };
            use crate::cspace::linktree::LinkAccess;
            assert!(l.links(6).is_none(), "a damaged header has no links");
        }
        assert!(matches!(s.heal(&mut m, 6), Ok(Healed::RepairedWord(_) | Healed::RepairedSum(_))));
    }

    /// **A freed slot is zero; a corrupt free-stack word is refused, never used.** Planted faults: `plant_objhdr_remove_keeps_slot` (slot kept) and
    /// `plant_objhdr_free_unbounded` (a free-stack word past the capacity is used as a slot) -> RED.
    #[test]
    fn the_free_stack_is_bounded_and_a_freed_slot_is_zero() {
        let (mut m, s) = (VecMem::new(), HdrStore::new(BASE, CAP));
        s.insert(&mut m, &data(1, 1)).unwrap();
        s.insert(&mut m, &data(2, 2)).unwrap();
        let slot1 = s.slot_of(&m, 1).unwrap();
        s.remove(&mut m, 1).unwrap();
        let a = s.slot_addr(slot1);
        for i in 0..REC_WORDS as u64 {
            assert_eq!(m.rd(a + i * 8), Some(0), "freed slot word {i}");
        }
        m.wr(s.free, CAP as u64 + 5);
        assert_eq!(s.insert(&mut m, &data(3, 3)), Err(HdrErr::Refused), "an out-of-range slot from the free stack is refused");
    }

    /// **An index entry whose check word is damaged is REFUSED, even when its id and slot words are intact.** Planted fault `plant_objhdr_index_unchecked` (the check word is not compared) -> RED.
    #[test]
    fn an_index_entry_with_a_bad_check_word_is_refused() {
        let (mut m, s) = (VecMem::new(), HdrStore::new(BASE, CAP));
        for id in 1..=4u64 {
            s.insert(&mut m, &data(id, id)).unwrap();
        }
        let a = s.idx_addr(1) + 8; // the second entry's slot word: slot in the low half, check word in the high half
        let v = m.rd(a).unwrap();
        m.wr(a, v ^ (1u64 << 40));
        assert_eq!(s.get(&m, 2), Err(HdrErr::Refused), "a bad entry check word is refused, the header is not read through it");
        m.wr(a, v);
        assert!(s.get(&m, 2).is_ok());
    }

    /// The region size and the probe count are the formulas.
    #[test]
    fn the_region_and_probe_counts_are_the_formulas() {
        assert_eq!(region_bytes(CAP), 32 + 24 * 16 + 24 * 8 + 24 * 256);
        assert_eq!(probes_for(CAP), 5);
        assert_eq!(probes_for(65_536), 17);
        assert_eq!(probes_for(1), 1);
    }
}

/// The kernel's object memory IS a header memory: a read is `peek_checked` (a refused access is `None`, never a zero word), a write is `write` (a refusal is counted by `ObjRam` and returned).
impl HdrMem for ObjRam {
    fn rd(&self, addr: u64) -> Option<u64> {
        #[cfg(any(test, feature = "host-emu"))]
        if let Some(v) = self.dense_get(addr) {
            return Some(v);
        }
        self.peek_counted(addr)
    }
    fn wr(&mut self, addr: u64, v: u64) -> bool {
        #[cfg(any(test, feature = "host-emu"))]
        if let Some(ok) = self.dense_set(addr, v) {
            return ok;
        }
        self.write(addr, v)
    }
    fn claim(&mut self, frame: u64) -> bool {
        // PLANT (feature `plant_dense_claim_skipped`): the dense block is never claimed, so header words fall to the bounded sorted emulation
        #[cfg(all(any(test, feature = "host-emu"), not(feature = "plant_dense_claim_skipped")))]
        if self.has_dense() {
            return self.dense_claim(frame);
        }
        let _ = frame;
        true
    }
    fn release(&mut self, frame: u64) {
        #[cfg(any(test, feature = "host-emu"))]
        self.dense_release(frame);
        #[cfg(not(any(test, feature = "host-emu")))]
        let _ = frame;
    }
    fn note_fault(&self) {
        self.note_fault_cell();
    }
}

#[cfg(test)]
mod objram_tests {
    use super::*;
    use crate::objmem::ObjRam;

    /// **The store works over the kernel's own `ObjRam` (the host emulation), and over a kernel with NO window every write is refused and COUNTED, never silent.**
    #[test]
    fn the_store_runs_over_objram_and_a_windowless_kernel_refuses() {
        let base = 0x4000_0000u64;
        let s = HdrStore::new(base, 8);
        let mut r = ObjRam::new();
        let mut d = [0u64; DATA_WORDS];
        d[0] = 5;
        d[3] = 77;
        assert_eq!(s.insert(&mut r, &d), Ok(()));
        assert_eq!(s.get(&r, 5), Ok(d));
        assert_eq!(r.faults(), 0);
        assert_eq!(s.remove(&mut r, 5), Ok(()));
        assert_eq!(s.get(&r, 5), Err(HdrErr::Absent));
        let mut none = ObjRam::without_emulation();
        assert_eq!(s.insert(&mut none, &d), Err(HdrErr::Refused), "no window: the insert is refused");
        assert!(none.faults() > 0, "and the refused header read is COUNTED (OBJMEM-WINDOW-DEFECT-1 class: never silent)");
    }
}

// ====================================================================================================================================================================================
// THE PER-FRAME STORE (HEAP-C unit 4, HEADER-PLACEMENT-1 + the LOCATOR ruling). The global `HdrStore` above is SUPERSEDED in design (kept, never deleted): a fixed-capacity global index is a cap.
// A header frame is one 4 KiB frame of 16 slots of 256 B: slot 0 is the FRAME META (next frame in the one intrusive chain, the used mask, checks), slots 1..=15 hold headers. An object is found
// by its LOCATOR = (frame address | slot), kept beside every stored id; the slot's stored id must equal the expected id, so a stale or wrong locator is a typed refusal, never a wrong object.
// Every operation touches one frame: O(1). The chain of all header frames (one kernel word is its head) serves the scrubber, check_invariants and reverse queries as budgeted steps.
// ====================================================================================================================================================================================

/// Bytes of a header frame, slots per frame (meta included).
pub(crate) const FRAME_BYTES: u64 = 4096;
pub(crate) const FRAME_SLOTS: u64 = 16;
/// The domain of a frame meta's check word ("OHFM").
const DOM_FM: u64 = 0x4F48_464D;
// every word of every slot lies inside its frame: the last word of the last slot ends at or before the frame's end (so `frame + slot * REC_BYTES + word * 8` cannot overflow for a frame-aligned
// address, and never reaches the next frame)
const _: () = assert!((FRAME_SLOTS - 1) * (REC_BYTES as u64) + ((REC_WORDS as u64) - 1) * 8 + 8 <= FRAME_BYTES);
const _: () = assert!(FRAME_SLOTS * (REC_BYTES as u64) == FRAME_BYTES && FRAME_SLOTS <= 64);

/// Why a locator operation failed. Nothing was changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LocErr {
    /// The memory refused an access, or the frame meta does not verify (counted).
    Refused,
    /// The locator names no live slot, or its slot holds another id or does not verify (a STALE or wrong locator; counted).
    Stale,
    /// The frame has no free slot.
    Full,
    /// The id is 0.
    BadId,
}

/// A locator: the header frame's address (4 KiB aligned) with the slot number in the low bits. 0 is "none".
pub(crate) type Loc = u64;

pub(crate) const fn loc_of(frame: u64, slot: u64) -> Loc {
    frame | slot
}
pub(crate) const fn loc_frame(l: Loc) -> u64 {
    l & !(FRAME_BYTES - 1)
}
pub(crate) const fn loc_slot(l: Loc) -> u64 {
    l & (FRAME_SLOTS - 1)
}

/// Bits of a PACKED locator: the frame NUMBER (address >> 12, at most 40 bits: a 52-bit physical address) above the 4-bit slot. This is the form other records store beside an object id.
pub(crate) const LOC_PACK_BITS: u32 = 44;

/// The packed locator of `loc` (`None` when the frame number does not fit [`LOC_PACK_BITS`] - 4 bits, i.e. a physical address of 2^52 or more).
pub(crate) const fn loc_pack(loc: Loc) -> Option<u64> {
    let n = loc_frame(loc) >> 12;
    if n >> (LOC_PACK_BITS - 4) != 0 {
        return None;
    }
    Some((n << 4) | loc_slot(loc))
}

/// The locator a packed value names (0 stays "none").
pub(crate) const fn loc_unpack(p: u64) -> Loc {
    ((p >> 4) << 12) | (p & (FRAME_SLOTS - 1))
}

/// The header-frame operations, written against any [`HdrMem`]; no state of their own (the memory holds everything).
pub(crate) struct HdrFrames;

impl HdrFrames {
    // ======================= the frame META: every word is ONE atomic store (a value with its own check) =======================
    // word 0 next frame, word 1 used mask, word 3 the frame's own address (echo), word 4 previous frame. A change of the chain or of the used mask is a single word, so a cut can never leave a meta
    // that is half old and half new (SLOT-WRITE-ATOMIC-1).

    /// The 24-bit check of the link word `idx` of `frame` holding frame number `n`.
    fn chk24(frame: u64, idx: u64, n: u64) -> u64 {
        u64::from(check_word(DOM_FM, frame, idx, n)) & 0xFF_FFFF
    }

    /// A link word: the frame NUMBER of `target` (0 = none) in the low 40 bits, its check above.
    fn pack_link(frame: u64, idx: u64, target: u64) -> u64 {
        let n = (target >> 12) & 0xFF_FFFF_FFFF;
        n | (Self::chk24(frame, idx, n) << 40)
    }

    fn unpack_link(frame: u64, idx: u64, w: u64) -> Option<u64> {
        let n = w & 0xFF_FFFF_FFFF;
        if w >> 40 != Self::chk24(frame, idx, n) {
            return None;
        }
        Some(n << 12)
    }

    fn pack_used(frame: u64, used: u64) -> u64 {
        (used & 0xFFFF_FFFF) | (u64::from(check_word(DOM_FM, frame, 1, used & 0xFFFF_FFFF)) << 32)
    }

    fn unpack_used(frame: u64, w: u64) -> Option<u64> {
        let used = w & 0xFFFF_FFFF;
        if (w >> 32) as u32 != check_word(DOM_FM, frame, 1, used) || used >> FRAME_SLOTS != 0 || used & 1 != 0 {
            return None;
        }
        Some(used)
    }

    fn aligned(frame: u64) -> bool {
        frame != 0 && frame & (FRAME_BYTES - 1) == 0
    }

    /// The USED mask of `frame` alone (its word and the address echo): the hot path (`get`, `put`) needs only this.
    fn used_mask<M: HdrMem>(m: &M, frame: u64) -> Result<u64, LocErr> {
        if !Self::aligned(frame) {
            m.note_fault();
            return Err(LocErr::Refused);
        }
        let (Some(w), Some(echo)) = (m.rd(frame.saturating_add(8)), m.rd(frame.saturating_add(24))) else { return Err(LocErr::Refused) };
        match Self::unpack_used(frame, w) {
            Some(u) if echo == frame => Ok(u),
            _ => {
                m.note_fault();
                Err(LocErr::Refused)
            }
        }
    }

    /// The meta of `frame`: (next, prev, used); `Err(Refused)` (counted) when the memory refuses or a check fails. An all-zero meta is NOT a frame.
    fn meta3<M: HdrMem>(m: &M, frame: u64) -> Result<(u64, u64, u64), LocErr> {
        if !Self::aligned(frame) {
            m.note_fault();
            return Err(LocErr::Refused);
        }
        let (Some(wn), Some(wu), Some(echo), Some(wp)) = (m.rd(frame), m.rd(frame.saturating_add(8)), m.rd(frame.saturating_add(24)), m.rd(frame.saturating_add(32))) else {
            return Err(LocErr::Refused);
        };
        match (Self::unpack_link(frame, 0, wn), Self::unpack_used(frame, wu), Self::unpack_link(frame, 4, wp)) {
            (Some(next), Some(used), Some(prev)) if echo == frame => Ok((next, prev, used)),
            _ => {
                m.note_fault();
                Err(LocErr::Refused)
            }
        }
    }

    fn meta<M: HdrMem>(m: &M, frame: u64) -> Result<(u64, u64), LocErr> {
        let (n, _, u) = Self::meta3(m, frame)?;
        Ok((n, u))
    }

    fn set_used<M: HdrMem>(m: &mut M, frame: u64, used: u64) -> bool {
        m.wr(frame.saturating_add(8), Self::pack_used(frame, used))
    }

    fn set_next<M: HdrMem>(m: &mut M, frame: u64, next: u64) -> bool {
        m.wr(frame, Self::pack_link(frame, 0, next))
    }

    fn set_prev<M: HdrMem>(m: &mut M, frame: u64, prev: u64) -> bool {
        m.wr(frame.saturating_add(32), Self::pack_link(frame, 4, prev))
    }

    /// Turn the 4 KiB at `frame` (zero, carved from an untyped by the caller) into a header frame linked in FRONT of `head`. The new frame is made complete FIRST and linked LAST (the old head's
    /// previous word is one atomic store), so a cut leaves either no new frame in the chain or a whole one. Returns the new head (`frame`).
    pub(crate) fn init_frame<M: HdrMem>(m: &mut M, frame: u64, head: u64) -> Result<u64, LocErr> {
        if !Self::aligned(frame) || !m.claim(frame) {
            return Err(LocErr::Refused);
        }
        if !(m.wr(frame.saturating_add(24), frame) && Self::set_prev(m, frame, 0) && Self::set_next(m, frame, head) && Self::set_used(m, frame, 0)) {
            return Err(LocErr::Refused);
        }
        if head != 0 && (Self::meta3(m, head).is_err() || !Self::set_prev(m, head, frame)) {
            return Err(LocErr::Refused);
        }
        Ok(frame)
    }

    /// Take `frame` out of the chain (O(1), it needs only its own meta and its two neighbours'). `head` is the chain head; returns the NEW head. Only an EMPTY frame leaves; its meta is zeroed.
    pub(crate) fn unlink_frame<M: HdrMem>(m: &mut M, frame: u64, head: u64) -> Result<u64, LocErr> {
        let (next, prev, used) = Self::meta3(m, frame)?;
        if used != 0 {
            return Err(LocErr::Full); // still holds headers
        }
        if next != 0 && (Self::meta3(m, next).is_err() || !Self::set_prev(m, next, prev)) {
            return Err(LocErr::Refused);
        }
        let mut new_head = head;
        if prev != 0 {
            if Self::meta3(m, prev).is_err() || !Self::set_next(m, prev, next) {
                return Err(LocErr::Refused);
            }
        } else {
            new_head = next;
        }
        for i in 0..6u64 {
            if !m.wr(frame.saturating_add(i.saturating_mul(8)), 0) {
                return Err(LocErr::Refused);
            }
        }
        m.release(frame);
        Ok(new_head)
    }

    /// The previous frame in the chain (0 at the head).
    pub(crate) fn prev_frame<M: HdrMem>(m: &M, frame: u64) -> Result<u64, LocErr> {
        Ok(Self::meta3(m, frame)?.1)
    }

    // ======================= the SLOT: the shared crash-consistent write (SLOT-WRITE-ATOMIC-1, `slotjrn.rs`) =======================
    // The journal is the frame's meta slot from word 8 (the meta uses words 0..5): the 14 data words (13 before WALK-RM-INTERLEAVE-1), the tag, the target slot, the commit word: 8 + 17 = word 25 of the slot's 32. Recovery runs first in every repair (`heal`).

    /// The journal's address in `frame`.
    fn journal(frame: u64) -> u64 {
        frame.saturating_add(8 * 8)
    }

    fn rd_block<M: HdrMem>(m: &M, loc: Loc) -> Option<Block> {
        // the address of a slot word cannot overflow: a frame address has its low 12 bits clear (`loc_frame` masks them), so it is at most 2^64 - FRAME_BYTES, and the offset of the last word of
        // the last slot is below FRAME_BYTES (the const assert under `FRAME_SLOTS`). The saturating forms are that fact stated, not a clamp that could change a read.
        let a = loc_frame(loc).saturating_add(loc_slot(loc).saturating_mul(REC_BYTES as u64));
        let mut b = [0u64; REC_WORDS];
        for i in 0..REC_WORDS {
            match m.rd(a.saturating_add((i as u64).saturating_mul(8))) {
                Some(w) => put(&mut b, i, w),
                None => return None,
            }
        }
        Some(b)
    }

    /// Plain rewrite of the 32 words of the slot (the redo step, and the zeroing of a freed slot). NOT crash-consistent by itself.
    fn wr_block<M: HdrMem>(m: &mut M, loc: Loc, b: &Block) -> bool {
        let a = loc_frame(loc).saturating_add(loc_slot(loc).saturating_mul(REC_BYTES as u64));
        let mut ok = true;
        for i in 0..REC_WORDS {
            ok &= m.wr(a.saturating_add((i as u64).saturating_mul(8)), at(b, i));
        }
        ok
    }

    /// **THE CRASH-CONSISTENT SLOT WRITE** ([`crate::slotjrn::write_atomic`]): after it, or after a cut at any point followed by [`HdrFrames::recover`], the slot holds the OLD block or the NEW one.
    fn write_slot_atomic<M: HdrMem>(m: &mut M, loc: Loc, b: &Block) -> bool {
        let data = b.get(..DATA_WORDS).unwrap_or(&[]);
        crate::slotjrn::write_atomic(m, Self::journal(loc_frame(loc)), loc_slot(loc), data, &mut SlotTarget { loc, b, mem: core::marker::PhantomData })
    }

    /// Finish an interrupted slot update of `frame` (a committed journal is redone, one that does not vouch is cleared). Returns whether an update was redone.
    pub(crate) fn recover<M: HdrMem>(m: &mut M, frame: u64) -> bool {
        if !Self::aligned(frame) {
            return false;
        }
        let journal = Self::journal(frame);
        let Some((tag, data)) = crate::slotjrn::recover_begin(m, journal, DATA_WORDS) else { return false };
        if tag < 1 || tag >= FRAME_SLOTS {
            return false;
        }
        let mut d = [0u64; DATA_WORDS];
        for i in 0..DATA_WORDS {
            if let (Some(s), Some(w)) = (d.get_mut(i), data.get(i)) {
                *s = *w;
            }
        }
        let loc = loc_of(frame, tag);
        // the journal is cleared ONLY when the redo succeeded: a failed redo leaves the commit standing, so the next recovery redoes it (PLANT `plant_recover_end_regardless`: cleared regardless)
        let redone = Self::wr_block(m, loc, &seal(&d, loc));
        (redone || cfg!(feature = "plant_recover_end_regardless")) && crate::slotjrn::end(m, journal, DATA_WORDS)
    }

    /// The slot the locator names, checked: live in its frame's used mask, in 1..=15.
    fn live<M: HdrMem>(m: &M, loc: Loc) -> Result<(), LocErr> {
        let s = loc_slot(loc);
        let used = Self::used_mask(m, loc_frame(loc))?;
        if s == 0 || used & (1u64 << (s & 63)) == 0 {
            m.note_fault();
            return Err(LocErr::Stale);
        }
        Ok(())
    }

    /// The data words of the header at `loc`, which must hold `id`. A locator that names a free slot, a slot of another id, or a damaged slot is `Stale` (counted): never a wrong object.
    pub(crate) fn get<M: HdrMem>(m: &M, loc: Loc, id: u64) -> Result<Data, LocErr> {
        Self::live(m, loc)?;
        let b = Self::rd_block(m, loc).ok_or(LocErr::Refused)?;
        let Some(d) = data_of(&b, loc) else {
            m.note_fault();
            return Err(LocErr::Stale);
        };
        // PLANT (feature `plant_objhdr_loc_id_unchecked`): the stored id is not compared with the expected one
        #[cfg(not(feature = "plant_objhdr_loc_id_unchecked"))]
        if id == 0 || d.first().copied() != Some(id) {
            m.note_fault();
            return Err(LocErr::Stale);
        }
        #[cfg(feature = "plant_objhdr_loc_id_unchecked")]
        let _ = id;
        Ok(d)
    }

    /// The data words of the live slot at `loc` WITHOUT an expected id (the walk of every header reads ids from the slots); `None` when the slot is free, does not verify, or the memory refuses. Counted.
    pub(crate) fn peek_data<M: HdrMem>(m: &M, loc: Loc) -> Option<Data> {
        Self::live(m, loc).ok()?;
        let b = Self::rd_block(m, loc)?;
        let d = data_of(&b, loc);
        if d.is_none() {
            m.note_fault();
        }
        d
    }

    /// Replace the words of the header at `loc` (it must hold `d[0]`), CRASH-CONSISTENTLY ([`HdrFrames::write_slot_atomic`]).
    pub(crate) fn put<M: HdrMem>(m: &mut M, loc: Loc, d: &Data) -> Result<(), LocErr> {
        let id = d.first().copied().unwrap_or(0);
        // the data in `d` came from a header this caller READ (verified); here only that the slot is live and still holds this id (the stored id word), so a write is never made into a free slot or
        // another object's: the full verification (14 check words) is not paid twice per update
        Self::live(m, loc)?;
        let a = loc_frame(loc).saturating_add(loc_slot(loc).saturating_mul(REC_BYTES as u64));
        if id == 0 || m.rd(a) != Some(id) {
            m.note_fault();
            return Err(LocErr::Stale);
        }
        if Self::write_slot_atomic(m, loc, &seal(d, loc)) {
            Ok(())
        } else {
            Err(LocErr::Refused)
        }
    }

    /// File a NEW header in `frame` (the first free slot); returns its locator. The slot is written crash-consistently and only THEN marked used (one atomic word), so a cut leaves the slot free.
    /// `Full` when the 15 slots are taken.
    pub(crate) fn insert<M: HdrMem>(m: &mut M, frame: u64, d: &Data) -> Result<Loc, LocErr> {
        let id = d.first().copied().unwrap_or(0);
        if id == 0 {
            return Err(LocErr::BadId);
        }
        let (_, used) = Self::meta(m, frame)?;
        let mut slot = 0u64;
        for s in 1..FRAME_SLOTS {
            if used & (1u64 << (s & 63)) == 0 {
                slot = s;
                break;
            }
        }
        if slot == 0 {
            return Err(LocErr::Full);
        }
        let loc = loc_of(frame, slot);
        if !Self::write_slot_atomic(m, loc, &seal(d, loc)) || !Self::set_used(m, frame, used | (1u64 << (slot & 63))) {
            return Err(LocErr::Refused);
        }
        Ok(loc)
    }

    /// The first FREE slot of `frame` (1..=15), without changing anything: the caller composes the new object's id from the locator ([`crate::objstore::hdr_id`]) and then files it there with
    /// [`HdrFrames::insert_at`]. `Full` when the 15 slots are taken; `Refused` (counted) when the frame meta does not verify.
    pub(crate) fn free_slot<M: HdrMem>(m: &M, frame: u64) -> Result<u64, LocErr> {
        let (_, used) = Self::meta(m, frame)?;
        for s in 1..FRAME_SLOTS {
            if used & (1u64 << (s & 63)) == 0 {
                return Ok(s);
            }
        }
        Err(LocErr::Full)
    }

    /// File a NEW header at exactly `loc` (a slot [`HdrFrames::free_slot`] returned): written crash-consistently, THEN marked used (one atomic word), as [`HdrFrames::insert`] does. `Full` when the
    /// slot is taken now (nothing changed), `BadId` for id 0, `Refused` when the meta does not verify or the memory refused.
    pub(crate) fn insert_at<M: HdrMem>(m: &mut M, loc: Loc, d: &Data) -> Result<(), LocErr> {
        let id = d.first().copied().unwrap_or(0);
        if id == 0 {
            return Err(LocErr::BadId);
        }
        let s = loc_slot(loc);
        if s == 0 {
            return Err(LocErr::Refused);
        }
        let (_, used) = Self::meta(m, loc_frame(loc))?;
        if used & (1u64 << (s & 63)) != 0 {
            return Err(LocErr::Full);
        }
        if !Self::write_slot_atomic(m, loc, &seal(d, loc)) || !Self::set_used(m, loc_frame(loc), used | (1u64 << (s & 63))) {
            return Err(LocErr::Refused);
        }
        Ok(())
    }

    /// **The lookup of an id at the locator its id names** (no index: the id carries the locator, `objstore.rs`). A slot that is FREE, or live, VERIFIED and holding ANOTHER id, is an ordinary
    /// absence (`Ok(None)`, nothing counted): the id names an object that is gone (its slot was freed, or refilled by a younger object, whose id differs). A live slot that does NOT verify is a
    /// fault whichever id it seems to hold (`Err(Stale)`, counted: a flipped id word must not pass for an absence), and a frame meta that does not verify is `Err(Refused)` (counted).
    /// PLANT (feature `plant_objhdr_loc_id_unchecked`): the stored id is not compared, so a refilled slot answers for the old id (`get` carries the same plant).
    pub(crate) fn probe<M: HdrMem>(m: &M, loc: Loc, id: u64) -> Result<Option<Data>, LocErr> {
        // plain matches, no combinators: this is the read every object lookup makes (the WCET analysis bounds it from these lines)
        let s = loc_slot(loc);
        if s == 0 || id == 0 {
            return Ok(None);
        }
        let used = match Self::used_mask(m, loc_frame(loc)) {
            Ok(u) => u,
            Err(e) => return Err(e),
        };
        if used & (1u64 << (s & 63)) == 0 {
            return Ok(None);
        }
        let b = match Self::rd_block(m, loc) {
            Some(b) => b,
            None => return Err(LocErr::Refused),
        };
        let d = match data_of(&b, loc) {
            Some(d) => d,
            None => {
                m.note_fault();
                return Err(LocErr::Stale);
            }
        };
        #[cfg(not(feature = "plant_objhdr_loc_id_unchecked"))]
        if at(&b, 0) != id {
            return Ok(None);
        }
        Ok(Some(d))
    }

    /// Whether the slot `loc` names is marked USED in its frame (nothing about its content). `Refused` (counted) when the frame meta does not verify.
    pub(crate) fn slot_used<M: HdrMem>(m: &M, loc: Loc) -> Result<bool, LocErr> {
        let s = loc_slot(loc);
        let used = Self::used_mask(m, loc_frame(loc))?;
        Ok(s != 0 && used & (1u64 << (s & 63)) != 0)
    }

    /// The first USED slot of `frame` after slot `after` (0 = from the start), as a locator; `None` when there is none. No loop: the used mask is one word.
    pub(crate) fn next_used<M: HdrMem>(m: &M, frame: u64, after: u64) -> Result<Option<Loc>, LocErr> {
        let used = Self::used_mask(m, frame)?;
        // the slots above `after`: bits after+1 ..= 15 (slot 0 is the meta and is never marked)
        let above = if after >= FRAME_SLOTS.saturating_sub(1) { 0 } else { used & !((2u64 << (after & 63)).wrapping_sub(1)) & ((1u64 << (FRAME_SLOTS & 63)).wrapping_sub(1)) };
        if above == 0 {
            return Ok(None);
        }
        Ok(Some(loc_of(frame, u64::from(above.trailing_zeros()))))
    }

    /// The id WORD of the slot at `loc` as stored, NOT verified (containment of a header that does not verify asks what it claims to be). `None` when the memory refuses.
    pub(crate) fn raw_id<M: HdrMem>(m: &M, loc: Loc) -> Option<u64> {
        m.rd(loc_frame(loc).checked_add(loc_slot(loc).checked_mul(REC_BYTES as u64)?)?)
    }

    /// The id word of the used slot at `loc` when THAT WORD verifies against its own check word (bound to this place), whatever the rest of the slot looks like: containment of a header that
    /// does not verify as a whole may still be told its id. `None` when the word does not verify, the slot is free, or the memory refuses.
    pub(crate) fn id_if_word_ok<M: HdrMem>(m: &M, loc: Loc) -> Option<u64> {
        if !Self::slot_used(m, loc).ok()? {
            return None;
        }
        let b = Self::rd_block(m, loc)?;
        if at(&b, 0) != 0 && word_ok(&b, loc, 0) {
            Some(at(&b, 0))
        } else {
            None
        }
    }

    /// Data word `i` of the used slot at `loc` when THAT WORD verifies against its own check word (bound to this place), whatever the rest of the slot looks like (the destruction queue reads a head's link this way
    /// when the header as a whole no longer verifies). `None` when the word does not verify, the slot is free, or the memory refuses.
    pub(crate) fn word_if_ok<M: HdrMem>(m: &M, loc: Loc, i: usize) -> Option<u64> {
        if !Self::slot_used(m, loc).ok()? {
            return None;
        }
        let b = Self::rd_block(m, loc)?;
        if i < DATA_WORDS && word_ok(&b, loc, i) {
            Some(at(&b, i))
        } else {
            None
        }
    }

    /// Remove the header at `loc` (it must hold `id`): the slot is marked FREE first (one atomic word), then zeroed. A cut between leaves a free slot with residue, overwritten at its next use.
    /// Returns how many headers the frame still holds (0: the caller may unlink and free the frame).
    pub(crate) fn remove<M: HdrMem>(m: &mut M, loc: Loc, id: u64) -> Result<u32, LocErr> {
        Self::get(m, loc, id)?;
        let (_, used) = Self::meta(m, loc_frame(loc))?;
        let nu = used & !(1u64 << (loc_slot(loc) & 63));
        if !Self::set_used(m, loc_frame(loc), nu) || !Self::wr_block(m, loc, &[0u64; REC_WORDS]) {
            return Err(LocErr::Refused);
        }
        Ok(nu.count_ones())
    }

    /// How many headers `frame` holds.
    pub(crate) fn used_count<M: HdrMem>(m: &M, frame: u64) -> Result<u32, LocErr> {
        Ok(Self::meta(m, frame)?.1.count_ones())
    }

    /// Remove the slot at `loc` WITHOUT verifying its header (containment of a header that cannot be trusted): marked free, then zeroed. `false` when the frame meta itself is refused.
    pub(crate) fn force_remove<M: HdrMem>(m: &mut M, loc: Loc) -> bool {
        let Ok((_, used)) = Self::meta(m, loc_frame(loc)) else { return false };
        if loc_slot(loc) == 0 || used & (1u64 << (loc_slot(loc) & 63)) == 0 {
            return false;
        }
        Self::set_used(m, loc_frame(loc), used & !(1u64 << (loc_slot(loc) & 63))) && Self::wr_block(m, loc, &[0u64; REC_WORDS])
    }

    /// The next header frame in the chain after `frame` (0 at the end). One step of the budgeted walk.
    pub(crate) fn next_frame<M: HdrMem>(m: &M, frame: u64) -> Result<u64, LocErr> {
        Ok(Self::meta(m, frame)?.0)
    }

    /// The locators of every live header in `frame`, into `out`; the number written (at most 15).
    pub(crate) fn locs_into<M: HdrMem>(m: &M, frame: u64, out: &mut [Loc]) -> Result<usize, LocErr> {
        let (_, used) = Self::meta(m, frame)?;
        let mut n = 0usize;
        for s in 1..FRAME_SLOTS {
            if used & (1u64 << (s & 63)) != 0 {
                if let Some(o) = out.get_mut(n) {
                    *o = loc_of(frame, s);
                    n = n.saturating_add(1);
                }
            }
        }
        Ok(n)
    }

    /// Repair the header at `loc`: FIRST finish an interrupted update of its frame ([`HdrFrames::recover`]), then repair one bad word (else Unrepairable, left as found).
    pub(crate) fn heal<M: HdrMem>(m: &mut M, loc: Loc) -> Result<Healed, LocErr> {
        let _ = Self::recover(m, loc_frame(loc));
        Self::live(m, loc)?;
        let mut b = Self::rd_block(m, loc).ok_or(LocErr::Refused)?;
        let h = heal(&mut b, loc);
        if matches!(h, Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity) && !Self::wr_block(m, loc, &b) {
            return Err(LocErr::Refused);
        }
        Ok(h)
    }
}

/// The target write of a header-slot journal: the sealed 32-word block at `loc` (F29-CNODE: a named implementor of `slotjrn::TargetWrite`, not a closure).
struct SlotTarget<'a, M> {
    loc: Loc,
    b: &'a Block,
    mem: core::marker::PhantomData<fn(&mut M)>,
}

impl<M: HdrMem> TargetWrite for SlotTarget<'_, M> {
    type M = M;
    fn write_target(&mut self, m: &mut M) -> bool {
        HdrFrames::wr_block(m, self.loc, self.b)
    }
}

#[cfg(test)]
mod frame_tests {
    use super::*;
    use alloc::vec::Vec;
    use core::cell::Cell;

    const BASE: u64 = 0x10_0000;
    const FRAMES: usize = 3;

    struct Mem {
        w: Vec<u64>,
        faults: Cell<u64>,
    }
    impl Mem {
        fn new() -> Self {
            Mem { w: alloc::vec![0u64; FRAMES * 512], faults: Cell::new(0) }
        }
        fn ix(a: u64) -> Option<usize> {
            a.checked_sub(BASE).filter(|d| d % 8 == 0).map(|d| (d / 8) as usize)
        }
    }
    impl HdrMem for Mem {
        fn rd(&self, a: u64) -> Option<u64> {
            self.w.get(Self::ix(a)?).copied()
        }
        fn wr(&mut self, a: u64, v: u64) -> bool {
            match Self::ix(a).and_then(|i| self.w.get_mut(i)) {
                Some(s) => {
                    *s = v;
                    true
                }
                None => false,
            }
        }
        fn note_fault(&self) {
            self.faults.set(self.faults.get() + 1);
        }
    }

    fn d(id: u64) -> Data {
        let mut x = [0u64; DATA_WORDS];
        x[0] = id;
        x[3] = id * 3;
        x
    }

    fn two() -> (Mem, u64, u64) {
        let mut m = Mem::new();
        let f0 = BASE;
        let f1 = BASE + FRAME_BYTES;
        let h = HdrFrames::init_frame(&mut m, f0, 0).unwrap();
        let h = HdrFrames::init_frame(&mut m, f1, h).unwrap();
        assert_eq!(h, f1);
        (m, f0, f1)
    }

    /// **A header is found in O(1) by its locator, and only for its own id; 15 per frame; the chain walks every frame.**
    #[test]
    fn insert_get_put_remove_by_locator_and_the_chain() {
        let (mut m, f0, f1) = two();
        let mut locs = Vec::new();
        for id in 1..=15u64 {
            locs.push(HdrFrames::insert(&mut m, f1, &d(id)).unwrap());
        }
        assert_eq!(HdrFrames::insert(&mut m, f1, &d(99)), Err(LocErr::Full), "a 16th header does not fit one frame");
        for (i, l) in locs.iter().enumerate() {
            assert_eq!(HdrFrames::get(&m, *l, i as u64 + 1), Ok(d(i as u64 + 1)));
        }
        let mut out = [0u64; 16];
        assert_eq!(HdrFrames::locs_into(&m, f1, &mut out), Ok(15));
        let mut nd = d(4);
        nd[3] = 12345;
        assert_eq!(HdrFrames::put(&mut m, locs[3], &nd), Ok(()));
        assert_eq!(HdrFrames::get(&m, locs[3], 4), Ok(nd));
        assert_eq!(HdrFrames::remove(&mut m, locs[3], 4), Ok(14));
        let a = loc_frame(locs[3]) + loc_slot(locs[3]) * REC_BYTES as u64;
        for i in 0..REC_WORDS as u64 {
            assert_eq!(m.rd(a + i * 8), Some(0), "the removed slot is zero, word {i}");
        }
        assert_eq!(HdrFrames::next_frame(&m, f1), Ok(f0), "the chain: newest frame first");
        assert_eq!(HdrFrames::next_frame(&m, f0), Ok(0));
        assert_eq!(HdrFrames::insert(&mut m, f1, &d(77)), Ok(locs[3]), "the freed slot is reused by the next insert");
    }

    /// **A STALE locator is refused, not followed**: the slot was freed and reused by another id; the old id with the old locator reads `Stale` and the fault is counted.
    /// Planted fault `plant_objhdr_loc_id_unchecked` (the id comparison is skipped) -> the old id reads the NEW object: RED.
    #[test]
    fn a_stale_locator_is_refused_and_counted() {
        let (mut m, _f0, f1) = two();
        let l = HdrFrames::insert(&mut m, f1, &d(5)).unwrap();
        HdrFrames::remove(&mut m, l, 5).unwrap();
        let l2 = HdrFrames::insert(&mut m, f1, &d(6)).unwrap();
        assert_eq!(l, l2, "the slot is reused");
        let before = m.faults.get();
        assert_eq!(HdrFrames::get(&m, l, 5), Err(LocErr::Stale), "the old id with the reused slot's locator is refused");
        assert!(m.faults.get() > before, "and counted");
        assert_eq!(HdrFrames::get(&m, l, 6), Ok(d(6)));
        assert_eq!(HdrFrames::get(&m, loc_of(f1, 9), 1), Err(LocErr::Stale), "a free slot");
        assert_eq!(HdrFrames::get(&m, loc_of(f1, 0), 1), Err(LocErr::Stale), "slot 0 is the frame meta");
        assert_eq!(HdrFrames::get(&m, 0xDEAD_B000 | 3, 1), Err(LocErr::Refused), "a garbage locator");
    }

    /// **A packed locator round-trips for every slot and every frame number up to 40 bits, and a larger frame is refused (never truncated).**
    #[test]
    fn a_packed_locator_round_trips_and_never_truncates() {
        for frame_no in [1u64, 2, 0x1234, 0x7F_FFFF_FFFF, 0xFF_FFFF_FFFF] {
            for slot in 1..FRAME_SLOTS {
                let l = loc_of(frame_no << 12, slot);
                let p = loc_pack(l).expect("fits");
                assert!(p >> LOC_PACK_BITS == 0);
                assert_eq!(loc_unpack(p), l);
            }
        }
        assert_eq!(loc_pack(loc_of(1u64 << 52, 1)), None, "a frame number past 40 bits is refused");
        assert_eq!(loc_unpack(0), 0);
    }

    /// **A header frame leaves the chain in O(1), only when empty, and the chain stays consistent in both directions** (head, middle and tail).
    #[test]
    fn a_frame_is_unlinked_from_the_chain_only_when_empty() {
        let mut m = Mem::new();
        let (a, b, c) = (BASE, BASE + FRAME_BYTES, BASE + 2 * FRAME_BYTES);
        let mut h = HdrFrames::init_frame(&mut m, a, 0).unwrap();
        h = HdrFrames::init_frame(&mut m, b, h).unwrap();
        h = HdrFrames::init_frame(&mut m, c, h).unwrap(); // chain c -> b -> a
        assert_eq!((HdrFrames::next_frame(&m, c), HdrFrames::prev_frame(&m, b), HdrFrames::prev_frame(&m, a)), (Ok(b), Ok(c), Ok(b)));
        let l = HdrFrames::insert(&mut m, b, &d(1)).unwrap();
        assert_eq!(HdrFrames::unlink_frame(&mut m, b, h), Err(LocErr::Full), "a frame that holds a header stays");
        HdrFrames::remove(&mut m, l, 1).unwrap();
        h = HdrFrames::unlink_frame(&mut m, b, h).unwrap(); // the middle one
        assert_eq!((h, HdrFrames::next_frame(&m, c), HdrFrames::prev_frame(&m, a)), (c, Ok(a), Ok(c)));
        assert!(HdrFrames::next_frame(&m, b).is_err(), "an unlinked frame is no longer a header frame");
        h = HdrFrames::unlink_frame(&mut m, c, h).unwrap(); // the head
        assert_eq!((h, HdrFrames::prev_frame(&m, a)), (a, Ok(0)));
        h = HdrFrames::unlink_frame(&mut m, a, h).unwrap(); // the last one
        assert_eq!(h, 0);
    }

    /// **A flipped bit in a header or in the frame meta is never read as data; a header flip is healed in place.**
    #[test]
    fn flips_in_a_header_or_the_meta_are_caught() {
        let (mut m, _f0, f1) = two();
        let l = HdrFrames::insert(&mut m, f1, &d(8)).unwrap();
        let a = loc_frame(l) + loc_slot(l) * REC_BYTES as u64;
        for w in 0..REC_WORDS as u64 {
            let v = m.rd(a + w * 8).unwrap();
            m.wr(a + w * 8, v ^ 4);
            assert_eq!(HdrFrames::get(&m, l, 8), Err(LocErr::Stale), "word {w}");
            assert!(matches!(HdrFrames::heal(&mut m, l), Ok(Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity)), "word {w}");
            assert_eq!(HdrFrames::get(&m, l, 8), Ok(d(8)));
        }
        // the meta: word 0 next, 1 used mask, 3 the address echo, 4 previous (each one atomic store with its own check; words 2 and 5 are unused)
        for w in [0u64, 1, 3, 4] {
            for bit in [0u32, 5, 39, 40, 63] {
                let v = m.rd(f1 + w * 8).unwrap();
                m.wr(f1 + w * 8, v ^ (1u64 << bit));
                // the hot path (`get`) verifies only the used word and the echo (words 1, 3); the chain words (0 next, 4 prev) are verified by the chain walk
                if matches!(w, 1 | 3) {
                    assert!(HdrFrames::get(&m, l, 8).is_err(), "a flipped meta word {w} bit {bit} is refused by a read");
                }
                assert!(HdrFrames::next_frame(&m, f1).is_err() || HdrFrames::prev_frame(&m, f1).is_err(), "a flipped meta word {w} bit {bit} is refused by the chain walk");
                m.wr(f1 + w * 8, v);
            }
        }
        assert_eq!(HdrFrames::get(&m, l, 8), Ok(d(8)));
    }
}

#[cfg(test)]
mod cut_tests {
    //! **SLOT-WRITE-ATOMIC-1: a slot update cut at ANY point reads OLD or NEW after recovery, never a mix.** The memory refuses every write after the k-th (`limit`), for EVERY k from 0 up to the number
    //! of writes the whole operation makes (so every prefix of the write sequence), and then the scrubber's repair (`HdrFrames::heal`) runs on a memory that works again.
    use super::*;
    use alloc::vec::Vec;
    use core::cell::Cell;

    const BASE: u64 = 0x30_0000;

    struct CutMem {
        w: Vec<u64>,
        /// addresses `[lo, hi)` whose writes are refused (a bad region of the memory); `None` = none
        deny: Option<(u64, u64)>,
        /// writes still allowed; `None` = unlimited
        limit: Option<usize>,
        /// writes made (stored) so far
        done: usize,
        faults: Cell<u64>,
    }
    impl CutMem {
        fn new() -> Self {
            CutMem { w: alloc::vec![0u64; 2 * 512], deny: None, limit: None, done: 0, faults: Cell::new(0) }
        }
        fn ix(a: u64) -> Option<usize> {
            a.checked_sub(BASE).filter(|d| d % 8 == 0).map(|d| (d / 8) as usize)
        }
    }
    impl HdrMem for CutMem {
        fn rd(&self, a: u64) -> Option<u64> {
            self.w.get(Self::ix(a)?).copied()
        }
        fn wr(&mut self, a: u64, v: u64) -> bool {
            if let Some((lo, hi)) = self.deny {
                if a >= lo && a < hi {
                    return false;
                }
            }
            if let Some(l) = self.limit {
                if self.done >= l {
                    return false;
                }
            }
            match Self::ix(a).and_then(|i| self.w.get_mut(i)) {
                Some(s) => {
                    *s = v;
                    self.done += 1;
                    true
                }
                None => false,
            }
        }
        fn note_fault(&self) {
            self.faults.set(self.faults.get() + 1);
        }
    }

    fn data(id: u64, salt: u64) -> Data {
        let mut x = [0u64; DATA_WORDS];
        x[0] = id;
        for (i, w) in x.iter_mut().enumerate().skip(1) {
            *w = salt.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(i as u32 * 3) ^ i as u64;
        }
        x
    }

    /// (OLD, NEW) pairs: every word changed; one word changed; only the link words changed; nothing changed.
    fn pairs() -> Vec<(&'static str, Data, Data)> {
        let old = data(7, 1);
        let mut one = old;
        one[7] ^= 0xFFFF;
        let mut links = old;
        links[8] ^= 4;
        links[9] ^= 8;
        links[10] ^= 16;
        vec![("every word", old, data(7, 2)), ("one word", old, one), ("links", old, links), ("nothing", old, old)]
    }

    /// Run `op` on a fresh frame holding `old` at slot 1, with the memory cut after `k` writes; then recover. Returns (the slot read, writes `op` made when uncut).
    fn cut_run(old: &Data, k: Option<usize>, op: &dyn Fn(&mut CutMem, Loc)) -> (Result<Data, LocErr>, usize) {
        let mut m = CutMem::new();
        let f = BASE;
        HdrFrames::init_frame(&mut m, f, 0).unwrap();
        let loc = HdrFrames::insert(&mut m, f, old).unwrap();
        let before = m.done;
        m.limit = k.map(|k| before + k);
        op(&mut m, loc);
        let writes = m.done - before;
        m.limit = None;
        let _ = HdrFrames::heal(&mut m, loc);
        (HdrFrames::get(&m, loc, old[0]), writes)
    }

    /// **EVERY PREFIX of an update's write sequence is repaired to OLD or NEW** (and a second repair finds nothing to do). Counts the prefixes it covers.
    /// RED on a routine that rewrites the slot word by word (a cut leaves new data beside old check words: Unrepairable). Planted faults: `plant_slot_write_reordered` (the journal's commit word is written
    /// BEFORE its body) and `plant_slot_recovery_skipped` (recovery does nothing) -> RED.
    #[test]
    fn every_prefix_of_a_slot_update_reads_old_or_new_after_recovery() {
        let mut prefixes = 0usize;
        for (name, old, new) in pairs() {
            let (_, total) = cut_run(&old, None, &|m, loc| {
                let _ = HdrFrames::put(m, loc, &new);
            });
            assert!(total >= 1, "{name}: the update writes something");
            assert_eq!(total, DATA_WORDS + 1 + 1 + REC_WORDS + 1, "{name}: 13 journal data words + the tag + the commit + 32 slot words + the clear");
            for k in 0..=total {
                let (got, _) = cut_run(&old, Some(k), &|m, loc| {
                    let _ = HdrFrames::put(m, loc, &new);
                });
                prefixes += 1;
                match got {
                    Ok(d) => assert!(d == old || d == new, "{name}: cut after {k} of {total} writes: the slot reads neither OLD nor NEW"),
                    Err(e) => panic!("{name}: cut after {k} of {total} writes: the slot does not read after recovery ({e:?})"),
                }
            }
        }
        assert!(prefixes >= 4 * 20, "the test covered {prefixes} prefixes");
        // the number of prefixes is part of the evidence: the update makes 21 journal words + the slot word + the commit + 32 slot words + the clear = 56 writes, so 57 prefixes a pair
        assert_eq!(prefixes, 4 * (DATA_WORDS + 1 + 1 + REC_WORDS + 1 + 1), "every prefix of every pair");
    }

    /// **RECOVERY IS RESTARTABLE: a refusal INSIDE `recover` itself is survived.** For every prefix k of a slot update (the journal body words, the tag, the commit, the slot rewrite, the commit
    /// clear) and for every prefix j of the recovery that follows (the redo of the slot, the commit clear), the memory refuses at j; then recovery runs again on a memory that works, and the slot
    /// reads OLD or NEW. Counts the (k, j) pairs. Planted fault `plant_slot_recovery_skipped` -> RED.
    #[test]
    fn a_recovery_cut_at_every_point_is_finished_by_the_next_recovery() {
        let mut pairs_covered = 0usize;
        for (name, old, new) in pairs() {
            let (_, total) = cut_run(&old, None, &|m, loc| {
                let _ = HdrFrames::put(m, loc, &new);
            });
            for k in 0..=total {
                // the recovery's own write count after this update cut at k
                let rec_writes = {
                    let mut m = CutMem::new();
                    HdrFrames::init_frame(&mut m, BASE, 0).unwrap();
                    let loc = HdrFrames::insert(&mut m, BASE, &old).unwrap();
                    m.limit = Some(m.done + k);
                    let _ = HdrFrames::put(&mut m, loc, &new);
                    m.limit = None;
                    let before = m.done;
                    let _ = HdrFrames::recover(&mut m, BASE);
                    m.done - before
                };
                for j in 0..=rec_writes {
                    let mut m = CutMem::new();
                    HdrFrames::init_frame(&mut m, BASE, 0).unwrap();
                    let loc = HdrFrames::insert(&mut m, BASE, &old).unwrap();
                    m.limit = Some(m.done + k);
                    let _ = HdrFrames::put(&mut m, loc, &new);
                    m.limit = Some(m.done + j);
                    let _ = HdrFrames::recover(&mut m, BASE); // refused after j writes
                    m.limit = None;
                    let _ = HdrFrames::heal(&mut m, loc); // recovery again, on a memory that works
                    let got = HdrFrames::get(&m, loc, old[0]);
                    assert!(matches!(got, Ok(d) if d == old || d == new), "{name}: update cut after {k}, recovery cut after {j} of {rec_writes}: reads neither OLD nor NEW ({got:?})");
                    pairs_covered += 1;
                }
            }
        }
        eprintln!("RECOVERY-CUT PAIRS (headers): {pairs_covered}");
        assert!(pairs_covered >= 4 * 49, "the test covered {pairs_covered} (update prefix, recovery prefix) pairs");
    }

    /// **A FAILED REDO NEVER CLEARS THE JOURNAL** (the order `redo && end` in `HdrFrames::recover`): an update is cut right after its commit word; the recovery's redo is refused (the slot's own words are a bad
    /// region of the memory) while the journal's words still write. The commit must still stand, so a later recovery on a memory that works redoes the update and the slot reads NEW. Planted fault
    /// `plant_recover_end_regardless` (the journal is cleared even though the redo failed) -> the update is lost for good, the slot reads OLD, and this test goes RED. (`plant_slot_recovery_skipped` -> RED too.)
    #[test]
    fn a_failed_redo_never_clears_the_journal_so_the_next_recovery_redoes_the_update() {
        for (name, old, new) in pairs() {
            if old == new {
                continue;
            }
            let mut m = CutMem::new();
            HdrFrames::init_frame(&mut m, BASE, 0).unwrap();
            let loc = HdrFrames::insert(&mut m, BASE, &old).unwrap();
            // cut right after the commit word: the journal body words, the tag and the commit are written, the slot is not
            m.limit = Some(m.done + DATA_WORDS + 1 + 1);
            let _ = HdrFrames::put(&mut m, loc, &new);
            m.limit = None;
            // the slot's 32 words are refused; the journal's words are not
            let slot_at = loc_frame(loc) + loc_slot(loc) * REC_BYTES as u64;
            m.deny = Some((slot_at, slot_at + REC_BYTES as u64));
            let redone = HdrFrames::recover(&mut m, BASE);
            assert!(!redone, "{name}: the redo into a refused slot must report failure");
            // the commit still stands: the journal is still pending
            m.deny = None;
            let pending = crate::slotjrn::pending_n::<{ crate::slotjrn::MAX_DATA_WORDS }, _>(&mut m, HdrFrames::journal(BASE), DATA_WORDS);
            assert!(matches!(pending, crate::slotjrn::Pending::Redo { .. }), "{name}: a failed redo cleared the journal: the update is lost for good");
            // and the next recovery, on a memory that works, finishes it
            assert!(HdrFrames::recover(&mut m, BASE), "{name}: the next recovery redoes the update");
            assert_eq!(HdrFrames::get(&m, loc, old[0]), Ok(new), "{name}: the slot reads NEW after the second recovery");
        }
    }

    /// **INSERT and REMOVE cut at every point:** an insert leaves the slot FREE (invisible) or filed with the NEW header, never a used slot that does not read; a remove leaves the header there
    /// with OLD, or gone, never a used slot that does not read. Every prefix of both.
    #[test]
    fn every_prefix_of_an_insert_and_of_a_remove_leaves_the_frame_readable() {
        let (old, new) = (data(7, 1), data(9, 2));
        // INSERT
        let (mut ins_prefixes, mut rem_prefixes) = (0usize, 0usize);
        let uncut = {
            let mut m = CutMem::new();
            HdrFrames::init_frame(&mut m, BASE, 0).unwrap();
            let before = m.done;
            HdrFrames::insert(&mut m, BASE, &new).unwrap();
            m.done - before
        };
        for k in 0..=uncut {
            let mut m = CutMem::new();
            HdrFrames::init_frame(&mut m, BASE, 0).unwrap();
            let before = m.done;
            m.limit = Some(before + k);
            let r = HdrFrames::insert(&mut m, BASE, &new);
            m.limit = None;
            let _ = HdrFrames::recover(&mut m, BASE);
            let mut locs = [0u64; 16];
            let n = HdrFrames::locs_into(&m, BASE, &mut locs).expect("the frame meta reads after a cut insert");
            for l in &locs[..n] {
                assert_eq!(HdrFrames::get(&m, *l, 9), Ok(new), "insert cut after {k} of {uncut}: a USED slot must read the NEW header");
            }
            assert!(n <= 1 && (r.is_ok() == (n == 1) || r.is_err()), "insert cut after {k}: at most the one header");
            ins_prefixes += 1;
        }
        // REMOVE
        let uncut = {
            let mut m = CutMem::new();
            HdrFrames::init_frame(&mut m, BASE, 0).unwrap();
            let loc = HdrFrames::insert(&mut m, BASE, &old).unwrap();
            let before = m.done;
            HdrFrames::remove(&mut m, loc, 7).unwrap();
            m.done - before
        };
        for k in 0..=uncut {
            let mut m = CutMem::new();
            HdrFrames::init_frame(&mut m, BASE, 0).unwrap();
            let loc = HdrFrames::insert(&mut m, BASE, &old).unwrap();
            let before = m.done;
            m.limit = Some(before + k);
            let _ = HdrFrames::remove(&mut m, loc, 7);
            m.limit = None;
            let _ = HdrFrames::heal(&mut m, loc);
            let mut locs = [0u64; 16];
            let n = HdrFrames::locs_into(&m, BASE, &mut locs).expect("the frame meta reads after a cut remove");
            for l in &locs[..n] {
                assert_eq!(HdrFrames::get(&m, *l, 7), Ok(old), "remove cut after {k} of {uncut}: a USED slot must read the OLD header");
            }
            rem_prefixes += 1;
        }
        assert!(ins_prefixes >= 50 && rem_prefixes >= 30, "insert {ins_prefixes} prefixes, remove {rem_prefixes} prefixes");
    }
}

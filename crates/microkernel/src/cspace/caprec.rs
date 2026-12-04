// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A CAPABILITY RECORD THAT CARRIES ITS OWN CHECK WORDS** (HEAP-1 arena stages 2b+2d, ARENA-2B2D-MERGE-1). The records of the capability tree move out of the kernel heap into the frames
//! of the CNode that holds them (a capability IS its slot, as in seL4). Their self-heal (T2.11) must not lapse for a moment on the way, and a heap guard for up to a million records is not
//! possible, so the guard moves INTO the record: the same scheme as `synthyrion_kheal::Guarded` (a CRC-32C check word per word bound to its place, plus one XOR parity word that rebuilds ONE bad
//! word), laid out in one 128-byte slot:
//!
//! ```text
//!  word  0..9   the nine data words            (kind|rights, object, badge, parent, first_child, next_sibling, prev_sibling, obj+1, own id)
//!  word  9..14  the check words, two to a word (the low half first); check 9 is the parity word's
//!  word 14      the parity word: the XOR of the nine data words
//!  word 15      zero
//! ```
//!
//! The place constant of every check word is the SLOT'S LOCATION `(cn_idx << 8 | slot)`, known from where the record is, never read from the record: a record copied to another slot, or
//! two records swapped, fail their checks. An all-zero slot is EMPTY (a record is never all zero: its own id is word 8 and never 0).
//!
//! `heal` repairs what one flipped bit (or one bad word) can do: a single bad data word is rebuilt from the parity; a bad check word is rewritten from its (verifying) data word; a bad parity
//! word is recomputed. Two bad words, or a bad word with a bad parity, are `Unrepairable`: the caller contains (deletes the capability and its subtree), it never trusts the record.
use synthyrion_kheal::check_word;

/// Words of one record slot (128 bytes, 32 to a 4 KiB frame).
pub(crate) const REC_WORDS: usize = 16;
/// Bytes of one record slot.
pub(crate) const REC_BYTES: usize = REC_WORDS * 8;
/// Data words of a record.
pub(crate) const DATA_WORDS: usize = 9;
/// The first word holding check words, and the parity word's place.
const SUM_BASE: usize = 9;
const PARITY_W: usize = 14;
/// The place index of the parity word's own check word (after the nine data places).
const PARITY_PLACE: u64 = 9;
/// The domain of a record's check words ("CAPR").
const DOM_CAPREC: u64 = 0x4341_5052;

/// One record slot as words.
pub(crate) type Block = [u64; REC_WORDS];
/// The nine data words of a record.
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

/// The check word of DATA word `i` holding `w` at `loc`. PLANT (feature `plant_locator_unchecked`): word 0's check ignores its locator bits (16..63), so a flip there goes undetected.
fn dcw(loc: u64, i: u64, w: u64) -> u32 {
    #[cfg(feature = "plant_locator_unchecked")]
    let w = if i == 0 { w & 0xFFFF } else { w };
    check_word(DOM_CAPREC, loc, i, w)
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

/// The XOR of the nine data words.
fn parity_of(b: &Block) -> u64 {
    let mut p = 0u64;
    for i in 0..DATA_WORDS {
        p ^= at(b, i);
    }
    p
}

/// Whether data word `i` verifies against its stored check word at `loc`.
fn word_ok(b: &Block, loc: u64, i: usize) -> bool {
    dcw(loc, i as u64, at(b, i)) == stored_sum(b, i)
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
        let s = dcw(loc, i as u64, at(&b, i));
        set_sum(&mut b, i, s);
    }
    let p = parity_of(&b);
    put(&mut b, PARITY_W, p);
    set_sum(&mut b, DATA_WORDS, check_word(DOM_CAPREC, loc, PARITY_PLACE, p));
    b
}

/// Whether the block is a record that verifies completely at `loc`: every data word against its check word, the parity against the data and its own check word, and the unused word zero.
pub(crate) fn verifies(b: &Block, loc: u64) -> bool {
    if at(b, 15) != 0 || !parity_sum_ok(b, loc) || at(b, PARITY_W) != parity_of(b) {
        return false;
    }
    for i in 0..DATA_WORDS {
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

/// Data word `i` of a block, accepted on ITS OWN check word alone (the rest of the block may be beyond repair): `None` when that word fails its check or `i` is not a data word. Only for a
/// caller that must still learn one fact from a record it is about to contain (the object a capability keeps alive).
pub(crate) fn word_checked(b: &Block, loc: u64, i: usize) -> Option<u64> {
    if i >= DATA_WORDS || !word_ok(b, loc, i) {
        return None;
    }
    Some(at(b, i))
}

/// Check the block at `loc` and repair what one bad word can be repaired from. The block is changed only when the answer is a `Repaired*`.
pub(crate) fn heal(b: &mut Block, loc: u64) -> Healed {
    if is_empty(b) {
        return Healed::Empty;
    }
    // the words whose check fails (at most nine; one is repairable)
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
            if at(b, 15) != 0 {
                put(b, 15, 0);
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
        put(b, 15, 0);
        return Healed::RepairedParity;
    }
    if parity_matches && psum_ok {
        // the data words agree with the parity, which verifies against its own check word: they are right, and every failing data check word is the bad one -- UNLESS the same bit was flipped
        // in two data words (the parity cannot see two equal flips cancel). A flipped CHECK word differs from the right one in exactly ONE bit; a changed DATA word makes its right check word
        // differ in about sixteen. Any failing word whose stored check word is not one bit from the right one is changed data: nothing can be trusted (review of sched_2b2d, finding 3).
        for i in 0..DATA_WORDS {
            if !word_ok(b, loc, i) {
                let right = dcw(loc, i as u64, at(b, i));
                if (right ^ stored_sum(b, i)).count_ones() != 1 {
                    return Healed::Unrepairable;
                }
            }
        }
        for i in 0..DATA_WORDS {
            if !word_ok(b, loc, i) {
                let w = at(b, i);
                set_sum(b, i, dcw(loc, i as u64, w));
            }
        }
        put(b, 15, 0);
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
    // PLANT (feature `plant_cap_restore_wrong`): the rebuilt word is wrong by one bit
    #[cfg(not(feature = "plant_cap_restore_wrong"))]
    let rebuilt = at(b, PARITY_W) ^ others;
    #[cfg(feature = "plant_cap_restore_wrong")]
    let rebuilt = at(b, PARITY_W) ^ others ^ 1;
    if dcw(loc, first_bad as u64, rebuilt) == stored_sum(b, first_bad) {
        put(b, first_bad, rebuilt);
        put(b, 15, 0);
        return Healed::RepairedWord(first_bad);
    }
    // the rebuilt word does not match its check word: the CHECK word was the bad one if the data and the parity agree as they are
    if parity_matches {
        let w = at(b, first_bad);
        set_sum(b, first_bad, dcw(loc, first_bad as u64, w));
        put(b, 15, 0);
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
        d[8] = seed | 1 << 40; // the own id is never 0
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
        assert_eq!(cases, 36 * 64);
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

    /// **Several bad CHECK words with intact data are repaired** (the parity vouches for the data): every pair of the nine DATA check words flipped at once is detected and repaired back to the
    /// original block, and the data are never read before.
    /// Planted fault: the repair of several check words is dropped (they fall to Unrepairable) -> RED.
    #[test]
    fn several_bad_check_words_are_repaired_when_the_data_agree_with_the_parity() {
        let good = seal(&sample(21), 0x77);
        let mut n = 0;
        for a in 0..9usize {
            for c in (a + 1)..9usize {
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
        assert_eq!(n, 36);
    }

    /// **A record moved or swapped to another slot fails its checks** (the place is in every check word).
    #[test]
    fn a_record_at_the_wrong_slot_does_not_verify() {
        let (a, b) = (seal(&sample(1), 0x100), seal(&sample(2), 0x101));
        assert!(verifies(&a, 0x100) && verifies(&b, 0x101));
        assert!(!verifies(&a, 0x101) && !verifies(&b, 0x100));
    }
}

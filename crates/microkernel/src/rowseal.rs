// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A ROW THAT CARRIES ITS OWN CHECK WORDS, OF ANY SIZE** (HEAP-1 unit 1, lane SCHED-STATE). `cspace/caprec.rs` seals ONE record shape (nine data words in a 16-word slot). The task row
//! and its parts need the same guard (a CRC-32C check word per word bound to its PLACE, one XOR parity word that rebuilds ONE bad word, an all-zero slot meaning EMPTY) over `D` data words in
//! a block of `B` words. This is that scheme as const generics, written once, with the SAME repair decisions (including review fix 3 of sched_2b2d: a failing check word must be exactly one
//! bit from the right one, or the data was changed together with its check word and nothing can be trusted).
//!
//! ```text
//!  word 0..D        the D data words
//!  word D..D+S      the check words, two to a word (low half first), S = (D + 3) / 2 words: D data checks, the parity word's check and the BLOCK-CHECK word's own check
//!  word B-2         the parity word: the XOR of the D data words
//!  word B-1         the BLOCK CHECK: a 64-bit check over the D data words and the block's place
//! ```
//! `B` must be exactly [`block_words`]`(D) = D + (D + 3) / 2 + 2`. With `D` EVEN the D + 2 check values fill the S words exactly; with `D` ODD the last check word has one spare half (see `HAS_SPARE`).
//!
//! The place constant of every check word is the block's LOCATION, never read from the block: a block copied to another place, or two swapped, fail their checks.
//!
//! **The block check (ROWSEAL-CHECK-WIDTH, rulings 2026-11-10).** The per-word checks are 32-bit CRCs, so a torn or damaged block whose words each verify by chance is accepted at about 2^-32 per
//! changed word. The last word of the block is a 64-bit check over ALL the data words and the place: a block that passes every per-word check and the parity but is not the block that was
//! sealed fails it at about 2^-64. It is an ERROR-DETECTING CODE WITH NO SECRET: it guards against FAULTS (bit flips, torn or misplaced writes), NOT against a writer, who can compute it.
//! A sealed block whose data are all zero has a non-zero block check, so it is never mistaken for an empty (all-zero) block.
//!
//! **The block-check word has its OWN per-word check** (place `D + 1`, the same CRC-32C scheme as every data word), so repair DECIDES BY EVIDENCE, and a tear is never laundered:
//!  * the block-check word's own check FAILS: that word (or its check) is the damaged one, so it is recomputed from the data and written back;
//!  * its own check PASSES but it disagrees with the data: the DATA are torn, the answer is `Unrepairable` (Corrupt) and nothing is rewritten.
//! Cost: one extra word per block for odd `D` (zero for even `D`): the ring slot and the vault chunk, +100 words per task object (12 frames, TASK-OBJECT-CHARGE-1).
//! Planted faults: `plant_rowseal_blockcheck_ignored` (the block check is neither written nor looked at), `plant_rowseal_heal_rewrites_any_mismatch` (heal rewrites the block check on ANY
//! mismatch, which launders a tear).
use crate::cspace::caprec::Healed;
use synthyrion_kheal::check_word;

/// The width of a block of `d` data words: `d` data, `(d + 3) / 2` check words (d + 2 check values, two to a word), the parity word and the block check.
pub(crate) const fn block_words(d: usize) -> usize {
    // Evaluated only at compile time, by the const asserts that pin every block width to it (LAYOUT_EXACT and the literal widths): an overflow answers 0, which no block width equals,
    // so the assert stops the build. Checked forms, so the function carries no overflow assertion of its own.
    match d.checked_add(3) {
        Some(a) => match d.checked_add(a / 2) {
            Some(b) => match b.checked_add(2) {
                Some(w) => w,
                None => 0,
            },
            None => 0,
        },
        None => 0,
    }
}

/// A sealed block: `B` words.
pub(crate) type Block<const B: usize> = [u64; B];

/// The codec for `D` data words in a block of `B` words, with check words in domain `dom`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Seal<const D: usize, const B: usize> {
    pub(crate) dom: u64,
}

impl<const D: usize, const B: usize> Seal<D, B> {
    /// **The block is EXACTLY as wide as the layout**: `D` data words, `(D + 3) / 2` check words, the parity word and the block check. A wider block would hold words no check covers (a pad word is a
    /// place where corruption is silently accepted); the constraint is evaluated for every instantiation (referenced by `seal`, `verifies` and `heal`).
    const LAYOUT_EXACT: () = assert!(B == block_words(D), "a rowseal block must be exactly block_words(D) = D + (D + 3) / 2 + 2 words wide: no word may be left unchecked");

    /// The word at `i` (0 past the block): the one place that reads a block word, so no loop here indexes.
    fn at(b: &Block<B>, i: usize) -> u64 {
        b.get(i).copied().unwrap_or(0)
    }

    fn put(b: &mut Block<B>, i: usize, v: u64) {
        if let Some(s) = b.get_mut(i) {
            *s = v;
        }
    }

    /// **The spare half-word.** There are `D + 2` check values, two to a word: with `D` ODD the last check word holds one value and its HIGH half is spare. A bit that no check covers is a place
    /// where corruption is silently accepted, so the spare half is PART OF THE PROTECTED VALUE: it must be ZERO, `verifies` refuses a block where it is not, and `heal` repairs it to zero (an
    /// ordinary one-bad-word repair). With `D` even the last word is full and there is no spare. PLANT (feature `plant_rowseal_spare_ignored`): the spare half is not looked at.
    ///
    /// ANALYSER NOTE (SCHED-U5, 2026-11-10): the condition and the word index are written out in `spare_ok` and `clear_spare` (`D % 2 == 1`, `D + (D + 2) / 2`), not as associated consts: a branch on
    /// an unevaluated generic associated const reads to `synthyrion_wcetan` as control flow that leaves the graph ("unmodelled"), which kept every entry that verifies a block UNBOUNDED.
    #[cfg(not(feature = "plant_rowseal_spare_ignored"))]
    fn spare_ok(b: &Block<B>) -> bool {
        D % 2 == 0 || (Self::at(b, Self::SPARE_W) >> 32) == 0
    }
    #[cfg(feature = "plant_rowseal_spare_ignored")]
    fn spare_ok(_b: &Block<B>) -> bool {
        true
    }

    #[cfg(not(feature = "plant_rowseal_spare_ignored"))]
    fn clear_spare(b: &mut Block<B>) {
        if D % 2 == 1 {
            let w = Self::at(b, Self::SPARE_W);
            Self::put(b, Self::SPARE_W, w & 0xFFFF_FFFF);
        }
    }
    #[cfg(feature = "plant_rowseal_spare_ignored")]
    fn clear_spare(_b: &mut Block<B>) {}

    /// The word holding the parity.
    const PARITY_W: usize = B - 2;
    /// The block-check word (the last). Associated consts are evaluated per instantiation at compile time, where an overflow is a build error: the arithmetic below carries no runtime
    /// assertion (census R1), and `LAYOUT_EXACT` pins `B` to `block_words(D)`.
    const LAST_W: usize = B - 1;
    /// The check-value index of the block-check word (after the data places and the parity's).
    const LAST_SUM: usize = D + 1;
    /// The word holding the spare half (the last check word when `D` is odd): `D + (D + 2) / 2`.
    const SPARE_W: usize = D + (D + 2) / 2;
    /// The place index of the parity word's own check word (after the data places).
    const PARITY_PLACE: u64 = D as u64;
    /// The place index of the BLOCK-CHECK word's own check word.
    const BLOCK_PLACE: u64 = D as u64 + 1;

    /// The check word stored for place `i` (0..=D+1): the low half of word `D + i / 2` for even `i`, the high half for odd.
    fn stored_sum(b: &Block<B>, i: usize) -> u32 {
        let w = Self::at(b, D.saturating_add(i / 2));
        if i % 2 == 0 {
            w as u32
        } else {
            (w >> 32) as u32
        }
    }

    fn set_sum(b: &mut Block<B>, i: usize, s: u32) {
        let k = D.saturating_add(i / 2);
        let w = Self::at(b, k);
        let nw = if i % 2 == 0 { (w & 0xFFFF_FFFF_0000_0000) | u64::from(s) } else { (w & 0x0000_0000_FFFF_FFFF) | (u64::from(s) << 32) };
        Self::put(b, k, nw);
    }

    /// The check word of DATA word `i` holding `w` at `loc`.
    fn dcw(&self, loc: u64, i: u64, w: u64) -> u32 {
        check_word(self.dom, loc, i, w)
    }

    fn parity_of(b: &Block<B>) -> u64 {
        let mut p = 0u64;
        for i in 0..D {
            p ^= Self::at(b, i);
        }
        p
    }

    fn word_ok(&self, b: &Block<B>, loc: u64, i: usize) -> bool {
        self.dcw(loc, i as u64, Self::at(b, i)) == Self::stored_sum(b, i)
    }

    fn parity_sum_ok(&self, b: &Block<B>, loc: u64) -> bool {
        check_word(self.dom, loc, Self::PARITY_PLACE, Self::at(b, Self::PARITY_W)) == Self::stored_sum(b, D)
    }

    /// Whether the block-check word verifies against ITS OWN per-word check.
    fn last_sum_ok(&self, b: &Block<B>, loc: u64) -> bool {
        check_word(self.dom, loc, Self::BLOCK_PLACE, Self::at(b, Self::LAST_W)) == Self::stored_sum(b, Self::LAST_SUM)
    }

    /// **The 64-bit block check** of the D data words of `b` at `loc` (domain-separated): a multiply-xorshift mix over every data word, so a change to any data word, or the same words at another
    /// place, changes it. NOT cryptographic and keyed by nothing: it detects faults, it does not resist a writer.
    fn block_check(&self, b: &Block<B>, loc: u64) -> u64 {
        let mut h = 0x9E37_79B9_7F4A_7C15u64 ^ self.dom.wrapping_mul(0xFF51_AFD7_ED55_8CCD) ^ loc.wrapping_mul(0xC4CE_B9FE_1A85_EC53);
        for i in 0..D {
            h = (h ^ Self::at(b, i)).wrapping_mul(0x9FB2_1C65_1E98_DF25);
            h ^= h >> 31;
            // i < D, so `i + 1` is at most D: the wrapping form never wraps (and carries no assertion)
            h = h.rotate_left(27).wrapping_add((i as u64).wrapping_add(1));
        }
        h ^= h >> 33;
        h = h.wrapping_mul(0xFF51_AFD7_ED55_8CCD);
        h ^ (h >> 29)
    }

    /// The value the last word must hold: the block check, or ZERO under the plant that ignores it.
    #[cfg(not(feature = "plant_rowseal_blockcheck_ignored"))]
    fn last_word(&self, b: &Block<B>, loc: u64) -> u64 {
        self.block_check(b, loc)
    }
    #[cfg(feature = "plant_rowseal_blockcheck_ignored")]
    fn last_word(&self, _b: &Block<B>, _loc: u64) -> u64 {
        0
    }

    /// Write the last word and ITS check for the data as they stand.
    fn put_last(&self, b: &mut Block<B>, loc: u64) {
        let lw = self.last_word(b, loc);
        Self::put(b, Self::LAST_W, lw);
        Self::set_sum(b, Self::LAST_SUM, check_word(self.dom, loc, Self::BLOCK_PLACE, lw));
    }

    /// **Settle the block-check word by EVIDENCE** once every data word and the parity verify. Its own check fails -> recompute and write it (and its check) back, `Ok(true)`. Its own check
    /// passes: it must agree with the data (`Ok(false)`), and a DISAGREEMENT means the data are torn, so `Err` (Corrupt, nothing rewritten). PLANT
    /// (`plant_rowseal_heal_rewrites_any_mismatch`): any mismatch is rewritten, which blesses a torn block.
    fn settle_last(&self, b: &mut Block<B>, loc: u64) -> Result<bool, ()> {
        let want = self.last_word(b, loc);
        let have = Self::at(b, Self::LAST_W);
        if self.last_sum_ok(b, loc) {
            if have == want {
                return Ok(false);
            }
            #[cfg(not(feature = "plant_rowseal_heal_rewrites_any_mismatch"))]
            return Err(());
        }
        self.put_last(b, loc);
        Ok(true)
    }

    /// Whether the block is all zero (no row).
    pub(crate) fn is_empty(b: &Block<B>) -> bool {
        let mut any = 0u64;
        for i in 0..B {
            any |= Self::at(b, i);
        }
        any == 0
    }

    /// The block that holds `data` at `loc`, sealed: check words, parity and block check written.
    pub(crate) fn seal(&self, data: &[u64; D], loc: u64) -> Block<B> {
        let () = Self::LAYOUT_EXACT;
        let mut b = [0u64; B];
        for i in 0..D {
            Self::put(&mut b, i, data.get(i).copied().unwrap_or(0));
        }
        for i in 0..D {
            let s = self.dcw(loc, i as u64, Self::at(&b, i));
            Self::set_sum(&mut b, i, s);
        }
        let p = Self::parity_of(&b);
        Self::put(&mut b, Self::PARITY_W, p);
        Self::set_sum(&mut b, D, check_word(self.dom, loc, Self::PARITY_PLACE, p));
        self.put_last(&mut b, loc);
        b
    }

    /// Whether the block is a row that verifies completely at `loc`.
    pub(crate) fn verifies(&self, b: &Block<B>, loc: u64) -> bool {
        let () = Self::LAYOUT_EXACT;
        if Self::is_empty(b) || !self.last_sum_ok(b, loc) || Self::at(b, Self::LAST_W) != self.last_word(b, loc) || !Self::spare_ok(b) {
            return false;
        }
        for i in 0..D {
            if !self.word_ok(b, loc, i) {
                return false;
            }
        }
        self.parity_sum_ok(b, loc) && Self::at(b, Self::PARITY_W) == Self::parity_of(b)
    }

    /// The `D` data words of a block that verifies at `loc`; `None` for an empty or damaged block.
    pub(crate) fn data_of(&self, b: &Block<B>, loc: u64) -> Option<[u64; D]> {
        if !self.verifies(b, loc) {
            return None;
        }
        let mut d = [0u64; D];
        for i in 0..D {
            if let Some(s) = d.get_mut(i) {
                *s = Self::at(b, i);
            }
        }
        Some(d)
    }

    /// Repair what one flipped bit (or one bad word) can do, by the decisions of `caprec::heal` on the data and the parity, and by EVIDENCE on the block-check word (see `settle_last`).
    pub(crate) fn heal(&self, b: &mut Block<B>, loc: u64) -> Healed {
        let () = Self::LAYOUT_EXACT;
        if Self::is_empty(b) {
            return Healed::Empty;
        }
        let mut bad = 0usize;
        let mut first_bad = 0usize;
        for i in 0..D {
            if !self.word_ok(b, loc, i) {
                if bad == 0 {
                    first_bad = i;
                }
                bad = bad.saturating_add(1);
            }
        }
        let psum_ok = self.parity_sum_ok(b, loc);
        let parity_matches = Self::at(b, Self::PARITY_W) == Self::parity_of(b);
        if bad == 0 {
            if psum_ok && parity_matches {
                let spare_bad = !Self::spare_ok(b);
                return match self.settle_last(b, loc) {
                    Err(()) => Healed::Unrepairable,
                    Ok(changed) => {
                        if spare_bad {
                            Self::clear_spare(b);
                        }
                        if changed || spare_bad {
                            Healed::RepairedParity
                        } else {
                            Healed::Clean
                        }
                    }
                };
            }
            if psum_ok {
                // every data word verifies AND the parity verifies against its own check word, yet the two disagree: the data and their check words were changed together
                return Healed::Unrepairable;
            }
            let p = Self::parity_of(b);
            Self::put(b, Self::PARITY_W, p);
            Self::set_sum(b, D, check_word(self.dom, loc, Self::PARITY_PLACE, p));
            Self::clear_spare(b);
            return match self.settle_last(b, loc) {
                Err(()) => Healed::Unrepairable,
                Ok(_) => Healed::RepairedParity,
            };
        }
        if parity_matches && psum_ok {
            // the data agree with a trustworthy parity: every failing data check word is the bad one, unless the same bit was flipped in two data words. A flipped CHECK word differs from the
            // right one in exactly ONE bit; any failing word whose stored check word is not one bit from the right one is changed data.
            for i in 0..D {
                if !self.word_ok(b, loc, i) {
                    let right = self.dcw(loc, i as u64, Self::at(b, i));
                    if (right ^ Self::stored_sum(b, i)).count_ones() != 1 {
                        return Healed::Unrepairable;
                    }
                }
            }
            for i in 0..D {
                if !self.word_ok(b, loc, i) {
                    let w = Self::at(b, i);
                    let s = self.dcw(loc, i as u64, w);
                    Self::set_sum(b, i, s);
                }
            }
            Self::clear_spare(b);
            return match self.settle_last(b, loc) {
                Err(()) => Healed::Unrepairable,
                Ok(_) => Healed::RepairedSum(first_bad),
            };
        }
        if bad > 1 || !psum_ok {
            return Healed::Unrepairable;
        }
        // one data word fails its check and the parity is trustworthy: rebuild the word from the parity and the others
        let mut others = 0u64;
        for i in 0..D {
            if i != first_bad {
                others ^= Self::at(b, i);
            }
        }
        // PLANT (feature `plant_rowseal_restore_wrong`): the rebuilt word is wrong by one bit
        #[cfg(not(feature = "plant_rowseal_restore_wrong"))]
        let rebuilt = Self::at(b, Self::PARITY_W) ^ others;
        #[cfg(feature = "plant_rowseal_restore_wrong")]
        let rebuilt = Self::at(b, Self::PARITY_W) ^ others ^ 1;
        if self.dcw(loc, first_bad as u64, rebuilt) == Self::stored_sum(b, first_bad) {
            // the rebuilt word satisfies its check word: put it back, then the block-check word decides by evidence (a passing own check that disagrees with the REBUILT data fails the repair)
            let keep = *b;
            Self::put(b, first_bad, rebuilt);
            Self::clear_spare(b);
            return match self.settle_last(b, loc) {
                Err(()) => {
                    *b = keep;
                    Healed::Unrepairable
                }
                Ok(_) => Healed::RepairedWord(first_bad),
            };
        }
        // the rebuilt word does not match its check word: the CHECK word was the bad one if the data and the parity agree as they are
        if parity_matches {
            let w = Self::at(b, first_bad);
            let s = self.dcw(loc, first_bad as u64, w);
            Self::set_sum(b, first_bad, s);
            Self::clear_spare(b);
            return match self.settle_last(b, loc) {
                Err(()) => Healed::Unrepairable,
                Ok(_) => Healed::RepairedSum(first_bad),
            };
        }
        Healed::Unrepairable
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cspace::caprec;

    /// `caprec`'s domain ("CAPR"), private there: the differential test needs the same check words.
    const DOM_CAPREC: u64 = 0x4341_5052;

    fn xs(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    fn same_outcome(a: Healed, b: Healed) -> bool {
        a == b
    }

    /// **The generic codec at `D = 9` repairs by `caprec`'s decisions on the data and the parity.** The block is 17 words here, not `caprec`'s 16 (it carries the block check word's OWN check, so one more
    /// check word: the parity and the block check sit one word later), so the blocks are no longer byte for byte; words 0..13 (the data words and the first five check words, which hold the same
    /// check halves because both use `check_word` in `caprec`'s domain) ARE identical, and for EVERY single-bit flip of those 14 words of 60 blocks the outcome (`Healed` variant) and the repaired
    /// words 0..13 are caprec's. The flips of the words past them (parity, block check, own check, spare) are the new words' and are held by the other tests.
    #[test]
    fn at_nine_data_words_the_repair_decisions_are_caprecs_on_every_single_flip_of_the_shared_words() {
        let s9 = Seal::<9, 17> { dom: DOM_CAPREC };
        let mut r = 0x2545_F491_4F6C_DD1Du64;
        for _ in 0..60 {
            let mut d = [0u64; 9];
            for w in d.iter_mut() {
                *w = xs(&mut r);
            }
            d[8] |= 1 << 40;
            let loc = xs(&mut r) & 0x3F_FFFF;
            let a = s9.seal(&d, loc);
            let b = caprec::seal(&d, loc);
            assert_eq!(a[..14], b[..14], "words 0..13 of the sealed block are caprec's");
            assert_eq!(s9.data_of(&a, loc), caprec::data_of(&b, loc));
            for word in 0..14 {
                for bit in 0..64 {
                    let (mut x, mut y) = (a, b);
                    x[word] ^= 1u64 << bit;
                    y[word] ^= 1u64 << bit;
                    let (hx, hy) = (s9.heal(&mut x, loc), caprec::heal(&mut y, loc));
                    assert!(same_outcome(hx, hy), "flip word {word} bit {bit}: {hx:?} vs {hy:?}");
                    assert_eq!(x[..14], y[..14], "the repaired words after flip word {word} bit {bit}");
                    assert_eq!(s9.data_of(&x, loc), Some(d), "flip word {word} bit {bit} repaired to the original data");
                }
            }
        }
        let mut z = [0u64; 17];
        assert_eq!(s9.heal(&mut z, 5), Healed::Empty);
    }

    /// **A row of 24 data words (the shape a task row needs) round-trips, repairs every single flip to the ORIGINAL data, and never reads wrong data after any double flip.** Block of 39 words.
    #[test]
    fn a_twenty_four_word_row_repairs_every_single_flip_and_never_reads_wrong_data() {
        let s = Seal::<24, 39> { dom: 0x5441_534B };
        let mut r = 0x9E37_79B9_7F4A_7C15u64;
        let mut d = [0u64; 24];
        for w in d.iter_mut() {
            *w = xs(&mut r);
        }
        let loc = 0x1234;
        let good = s.seal(&d, loc);
        assert_eq!(s.data_of(&good, loc), Some(d));
        assert_eq!(s.data_of(&good, loc + 1), None, "bound to its place: the same block at another place does not verify");
        for word in 0..39 {
            for bit in 0..64 {
                let mut x = good;
                x[word] ^= 1u64 << bit;
                match s.heal(&mut x, loc) {
                    Healed::Unrepairable | Healed::Empty => panic!("single flip word {word} bit {bit} not repaired"),
                    _ => {}
                }
                assert_eq!(s.data_of(&x, loc), Some(d), "flip word {word} bit {bit} repaired to the original");
                assert_eq!(x, good, "flip word {word} bit {bit}: the repaired block IS the original block (no bit, spare half included, is left unchecked)");
            }
        }
        for _ in 0..300_000 {
            let mut x = good;
            for _ in 0..2 {
                let k = xs(&mut r);
                x[(k % 39) as usize] ^= 1u64 << ((k >> 8) % 64);
            }
            let _ = s.heal(&mut x, loc);
            if let Some(got) = s.data_of(&x, loc) {
                assert_eq!(got, d, "a double flip must never be read as OTHER data");
            }
        }
    }

    fn row24() -> (Seal<24, 39>, [u64; 24], u64) {
        let s = Seal::<24, 39> { dom: 0x5441_534B };
        let mut r = 0x1357_9BDF_2468_ACE1u64;
        let mut d = [0u64; 24];
        for w in d.iter_mut() {
            *w = xs(&mut r);
        }
        (s, d, 0x77)
    }

    /// **A flip in the block check word itself is repaired** (the data and their checks are intact; the last word is rewritten): the repaired block is the original.
    #[test]
    fn a_flip_in_the_block_check_word_is_repaired() {
        let (s, d, loc) = row24();
        let good = s.seal(&d, loc);
        for bit in 0..64 {
            let mut x = good;
            x[38] ^= 1u64 << bit;
            assert!(!s.verifies(&x, loc), "a damaged block check does not verify (bit {bit})");
            assert!(matches!(s.heal(&mut x, loc), Healed::RepairedParity), "bit {bit}");
            assert_eq!(x, good);
        }
    }

    /// **A SEALED block whose data are all zero is not an empty block**: its checks and block check are non-zero, it verifies and returns its (zero) data, and the all-zero block is still Empty.
    #[test]
    fn an_all_zero_data_block_is_sealed_not_empty() {
        let (s, _, loc) = row24();
        let b = s.seal(&[0u64; 24], loc);
        assert!(!Seal::<24, 39>::is_empty(&b), "a sealed block of zero data is not all zero");
        assert!(b[38] != 0, "its block check is non-zero");
        assert_eq!(s.data_of(&b, loc), Some([0u64; 24]));
        let mut z = [0u64; 39];
        assert_eq!(s.heal(&mut z, loc), Healed::Empty);
    }

    /// **THE TORN-BLOCK FALSE-ACCEPT TEST** (ROWSEAL-CHECK-WIDTH). Model a tear the 32-bit per-word checks cannot see: every data word is paired with ITS OWN check half from the old or the new block (so every
    /// word verifies), and the parity word with its check is recomputed for the mixed data (so the parity verifies too). Only the block check still belongs to the OLD block. For EVERY mix (each of
    /// the 24 words old or new, 2^24 sampled by 20,000 random masks plus every single-word mix), the block must NOT verify and NOT read as other data: it reads as exactly old or new data, or as damaged.
    /// Planted fault (`plant_rowseal_blockcheck_ignored`): the block check is not looked at, the mixed block verifies as OTHER data -> RED.
    #[test]
    fn a_tear_that_passes_every_word_check_and_the_parity_fails_the_block_check() {
        let (s, old, loc) = row24();
        let mut new = old;
        for (i, w) in new.iter_mut().enumerate() {
            *w ^= 0x0123_4567_89AB_CDEF_u64.rotate_left(i as u32);
        }
        let (bo, bn) = (s.seal(&old, loc), s.seal(&new, loc));
        let mut r = 0xDEAD_BEEF_1234_5678u64;
        let mut masks: Vec<u32> = (0..24).map(|i| 1u32 << i).collect();
        for _ in 0..20_000 {
            masks.push((xs(&mut r) as u32) & 0xFF_FFFF);
        }
        for m in masks {
            // data words and their check halves
            let mut mixed = bo;
            let mut data = old;
            for i in 0..24 {
                if m >> i & 1 == 1 {
                    data[i] = new[i];
                }
            }
            for (i, w) in data.iter().enumerate() {
                mixed[i] = *w;
            }
            // each check half from the same side as its data word
            for i in 0..24usize {
                let src = if m >> i & 1 == 1 { &bn } else { &bo };
                let half = if i % 2 == 0 { src[24 + i / 2] & 0xFFFF_FFFF } else { src[24 + i / 2] >> 32 };
                let w = mixed[24 + i / 2];
                mixed[24 + i / 2] = if i % 2 == 0 { (w & 0xFFFF_FFFF_0000_0000) | half } else { (w & 0xFFFF_FFFF) | (half << 32) };
            }
            // the parity word and its check for the mixed data (so the parity verifies), the block check left as the OLD block's
            let mut p = 0u64;
            for w in data.iter() {
                p ^= *w;
            }
            mixed[37] = p;
            let pc = u64::from(synthyrion_kheal::check_word(s.dom, loc, 24, p));
            let k = 24 + 24 / 2;
            mixed[k] = (mixed[k] & 0xFFFF_FFFF_0000_0000) | pc;
            let is_old = data == old;
            let is_new = data == new;
            let got = s.data_of(&mixed, loc);
            if is_old || is_new {
                // the mix IS the old (or new) data: it may verify only if its block check is that data's block check
                if let Some(g) = got {
                    assert!(g == old || g == new, "a mix of old and new read as other data");
                }
            } else {
                assert!(got.is_none(), "a mixed block (mask {m:#x}) passed every word check and the parity and verified as OTHER data: the block check did not catch it");
            }
            // HEAL DECIDES BY EVIDENCE: the block-check word is intact (its own check passes) and disagrees with the mixed data, so the data are TORN: Unrepairable, and nothing is rewritten.
            // (A mix that happens to be exactly the old or the new data heals to that data.) Planted fault `plant_rowseal_heal_rewrites_any_mismatch`: heal rewrites the block check over the torn
            // data and blesses it -> this assertion fails.
            let mut h = mixed;
            let before = h;
            let out = s.heal(&mut h, loc);
            if is_old || is_new {
                if let Some(g) = s.data_of(&h, loc) {
                    assert!(g == old || g == new);
                }
            } else {
                assert_eq!(out, Healed::Unrepairable, "heal accepted a torn block (mask {m:#x}) as {out:?}");
                assert_eq!(h, before, "heal rewrote a torn block (mask {m:#x})");
                assert!(s.data_of(&h, loc).is_none());
            }
        }
    }
}

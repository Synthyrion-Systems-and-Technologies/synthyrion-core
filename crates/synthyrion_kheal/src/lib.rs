// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELF-HEAL (L5-PREFREEZE-1, owner 2026-10-22; builds on T2.11): detect and repair or contain a flipped bit in protected kernel state.
//!
//! WHAT THIS IS. Error DETECTION and REPAIR, not cryptography. A flipped bit (cosmic ray, Rowhammer, a bad DRAM cell) must be caught and either
//! repaired from redundancy or contained, never silently break a kernel invariant. Each protected table is a [`Guarded`] array of `u64` words:
//!
//! * every word has a 32-bit CHECK WORD, CRC-32C over `word ^ place(domain, key, index)`. The place is part of the check, so a word moved to
//!   another slot or table does not verify;
//! * the table has one XOR PARITY word over all its words, with its own check word. If exactly one word (or exactly one check word) is bad,
//!   the parity of the others rebuilds it. If two or more are bad there is nothing to rebuild from and the caller must CONTAIN;
//! * a write first verifies the word it replaces (and the parity), so a flip is never baked into the parity by an update.
//!
//! WHAT THE CHECK IS NOT. CRC-32C is a LINEAR error-detecting code. It is NOT a MAC and gives no protection against a deliberate writer, who can
//! compute it. Tamper by an attacker is the job of the sealed capabilities (`synthyrion_capauth`); this crate answers accidents only. Where a keyed
//! MAC is ever added it must be SHA-512-class (CRYPTO-SYM-512) and live behind the kernel's authentication-only crypto (B0-5); none is used here.
//!
//! GUARANTEES (measured by `tests/coverage.rs`, not assumed). The stored codeword per word is 64 + 32 = 96 bits. CRC-32C has Hamming distance 6 up
//! to 5243 bits, so EVERY pattern of 1 to 5 flipped bits inside one word and its own check word is detected; the tests check every 1-, 2- and 3-bit
//! pattern exhaustively and every 4-bit pattern over the 96 bits. A larger pattern in one word is missed with probability 2^-32 (about 2.3e-10),
//! assuming it behaves like a random corruption. Flips spread over DIFFERENT words are each caught by their own check word; the parity repairs one
//! bad word per table and a second bad word in the same table is reported as UNREPAIRABLE (contain), never repaired wrongly: a repair is only
//! made when every other word and the parity verify.
//!
//! RESIDUAL RISK, stated at the granularity of the mechanism. (a) a corruption that matches its check by chance (2^-32 per word for a wide
//! random corruption; zero for 1 to 5 bits in one word); (b) state NOT in a guarded table: the Rust heap's own metadata, the `BTreeMap`/`Vec` node
//! structure and pointers, code and stacks are not covered; (c) a flip that lands after the last check and before the use: the window is the
//! scrub period for state the scrubber alone watches, and zero for state read through [`Guarded::get`]; (d) a flip in the hardware's own copy of
//! a page table (the CPU walks the physical frame, not the model) between two scrubs is used before it is seen; (e) bits excluded from the
//! check by `MASK` (the hardware-written Accessed/Dirty bits of a PTE) are unprotected by design.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

/// Reflected CRC-32C (Castagnoli) polynomial.
const POLY: u32 = 0x82F6_3B78;

/// Tables of the slicing step: four.
const SLICES: usize = 4;

const fn crc_tables() -> [[u32; 256]; SLICES] {
    let mut t = [[0u32; 256]; SLICES];
    let mut i = 0;
    while i < 256 {
        let mut c = i as u32;
        let mut k = 0;
        while k < 8 {
            c = if c & 1 != 0 { (c >> 1) ^ POLY } else { c >> 1 };
            k += 1;
        }
        t[0][i] = c;
        i += 1;
    }
    let mut n = 1;
    while n < SLICES {
        let mut i = 0;
        while i < 256 {
            let prev = t[n - 1][i];
            t[n][i] = (prev >> 8) ^ t[0][(prev & 0xFF) as usize];
            i += 1;
        }
        n += 1;
    }
    t
}
const TABLES_C: [[u32; 256]; SLICES] = crc_tables();
/// Slicing-by-4 tables (4 KB): one 64-bit word is two 32-bit rounds of four independent lookups each, so still EIGHT lookups per word and no loop. SLOT-HEADROOM-1: this was
/// slicing-by-8 (8 KB of `.rodata` in every image); the legacy-firmware disk slot has no room for it, and the lookup count the WCET rows are stated in ([`CHECK_LOOKUPS`]) did not change.
static TABLES: [[u32; 256]; SLICES] = TABLES_C;

/// `!crc(0)`: the CRC-32C check of the all-zero word before the place is mixed in, computed at compile time with the byte-at-a-time recurrence (so it also
/// cross-checks the slicing tables: a test compares it with `crc32c_u64`).
const ZERO_CRC: u32 = {
    let mut c = 0xFFFF_FFFFu32;
    let mut k = 0;
    while k < 8 {
        c = (c >> 8) ^ TABLES_C[0][(c & 0xFF) as usize];
        k += 1;
    }
    !c
};

/// Table lookups one check word costs (WCET: a constant, no loop).
pub const CHECK_LOOKUPS: usize = 8;

/// The table size the generic `Guarded` / `GuardedVec` code is instantiated at for the WCET table: the page-table size (512 words). Every bound that depends on the
/// table size is a formula in this constant (a CNode's guarded copy has at most 256 + 3 words, a capability record 9, so 512 is an upper bound for every table the kernel builds).
pub const KHEAL_REF_N: usize = 512;

#[inline]
fn tab(n: usize, ix: u64) -> u32 {
    match TABLES.get(n) {
        Some(t) => match t.get((ix & 0xFF) as usize) {
            Some(&v) => v,
            None => 0,
        },
        None => 0,
    }
}

/// CRC-32C of one 64-bit value (little-endian bytes), starting from `crc` (slicing-by-8, no loop).
#[inline]
fn crc32c_u64(crc: u32, v: u64) -> u32 {
    // two slicing-by-4 rounds: the start crc is xored into the low word, the first round's result into the high word (CRC is linear, so this equals one slicing-by-8 step)
    let x = v ^ crc as u64;
    let r1 = tab(3, x) ^ tab(2, x >> 8) ^ tab(1, x >> 16) ^ tab(0, x >> 24);
    let y = (x >> 32) ^ r1 as u64;
    tab(3, y) ^ tab(2, y >> 8) ^ tab(1, y >> 16) ^ tab(0, y >> 24)
}

/// The per-table half of the place constant: a mix of `(domain, key)`. Not stored; the check word is `!crc(word) ^ place(base, index)`.
#[inline]
fn place_base(domain: u64, key: u64) -> u32 {
    let mut h = domain.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ key.rotate_left(23).wrapping_mul(0xC2B2_AE3D_27D4_EB4F);
    h ^= h >> 32;
    h = h.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    h ^= h >> 29;
    ((h >> 32) as u32) ^ (h as u32)
}

/// Odd, so `index * STEP` is a bijection of the low 32 bits of the index: two slots of ONE table (fewer than 2^32 of them) never share a place constant. A CRC is
/// affine, so xoring a place constant binds the word to its place without changing which flips are detected, and a scan can step the constant by one addition.
const PLACE_STEP: u32 = 0x9E37_79B1;

#[inline]
fn place_at(base: u32, index: u64) -> u32 {
    base.wrapping_add((index as u32).wrapping_mul(PLACE_STEP))
}

/// The check word: CRC-32C of `word`, xor a constant for the place `(domain, key, index)`. NOT cryptographic. WCET: `CHECK_LOOKUPS` table lookups and a few ALU
/// operations, no loop.
pub fn check_word(domain: u64, key: u64, index: u64, word: u64) -> u32 {
    #[cfg(feature = "plant_check_ignores_place")]
    let (key, index) = (0, 0);
    !crc32c_u64(0xFFFF_FFFF, word) ^ place_at(place_base(domain, key), index)
}

/// Place used for the parity word's check.
const PARITY_PLACE: u64 = u64::MAX;

/// What a check, a repair or a scrub found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    /// The index is outside the table.
    Range,
    /// The word (or its check word) does not verify. `get` reports this; nothing was changed.
    Corrupt { index: usize },
    /// More than one word of the table is bad (or the parity is bad too): no repair is possible. The caller MUST contain.
    Unrepairable { index: usize },
}

/// What a heal did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Heal {
    Clean,
    /// The word was wrong and was rebuilt from the parity.
    RepairedWord,
    /// The word was right and its check word was wrong; the check word was rewritten.
    RepairedSum,
    /// The parity word (or its check) was wrong and was recomputed from the words.
    RepairedParity,
}

/// Counts of one scrub step.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ScrubStats {
    pub checked: u64,
    pub repaired: u64,
    pub unrepairable: u64,
}

impl ScrubStats {
    pub fn add(&mut self, o: ScrubStats) {
        self.checked = self.checked.saturating_add(o.checked);
        self.repaired = self.repaired.saturating_add(o.repaired);
        self.unrepairable = self.unrepairable.saturating_add(o.unrepairable);
    }
}

/// The READ methods a guarded table has (they need only `&self`): shared by `Guarded`, `GuardedVec`, `GuardedView` and the shared-borrow `GuardedRef`. One body, so they cannot drift.
macro_rules! guarded_read_methods {
    () => {
        /// The check word of `w` at place `i` (the parity word uses `PARITY_PLACE`).
        #[inline]
        fn sum_idx(&self, i: u64, w: u64) -> u32 {
            #[cfg(not(feature = "plant_check_ignores_place"))]
            {
                !crc32c_u64(0xFFFF_FFFF, w) ^ place_at(self.base, i)
            }
            #[cfg(feature = "plant_check_ignores_place")]
            {
                check_word(self.domain, self.key, i, w)
            }
        }

        fn sum_of(&self, i: usize, w: u64) -> u32 {
            self.sum_idx(i as u64, w & MASK)
        }

        /// Whether word `i` verifies against its check word. An index outside the table does not.
        pub fn word_ok(&self, i: usize) -> bool {
            match (self.words.get(i), self.sums.get(i)) {
                // an all-zero word (most of a page table) is checked without a table lookup: `ZERO_CRC` is the CRC part of its check word
                (Some(&w), Some(&s)) if w & MASK == 0 && !cfg!(feature = "plant_check_ignores_place") => s == ZERO_CRC ^ place_at(self.base, i as u64),
                (Some(&w), Some(&s)) => self.sum_of(i, w) == s,
                _ => false,
            }
        }

        /// Whether the parity word verifies against its check word.
        pub fn parity_ok(&self) -> bool {
            self.sum_idx(PARITY_PLACE, self.par()) == self.psm()
        }

        /// CHECK ON READ. The word at `i`, if it verifies. A bad word is `Corrupt` and nothing is changed (use `get_heal` where the table is `&mut`).
        pub fn get(&self, i: usize) -> Result<u64, Fault> {
            let w = *self.words.get(i).ok_or(Fault::Range)?;
            #[cfg(feature = "plant_no_check_on_read")]
            return Ok(w);
            #[cfg(not(feature = "plant_no_check_on_read"))]
            if self.word_ok(i) {
                Ok(w)
            } else {
                Err(Fault::Corrupt { index: i })
            }
        }

        /// SCAN every word in index order, checking each: `Ok((index, word))` for a word that verifies and is not zero, `Err(Fault::Corrupt)` for one that does not, and
        /// NOTHING for a word that is zero and verifies. A page-table walk wants exactly this: an absent (zero) entry costs one addition and one compare, not a CRC. WCET: N steps.
        pub fn scan(&self) -> Scan<'_, MASK> {
            Scan { words: &self.words, sums: &self.sums, domain: self.domain, key: self.key, i: 0, q: self.base }
        }

        /// The stored word without a check (for a repair-free dump in a test or a log). Not a read path of the kernel.
        pub fn raw(&self, i: usize) -> Option<u64> {
            self.words.get(i).copied()
        }

    };
}

/// The WRITE methods (they need `&mut self`): shared by `Guarded`, `GuardedVec` and `GuardedView`. One body, so they cannot drift.
macro_rules! guarded_write_methods {
    () => {
        /// Every word but `skip` and the parity verify. WCET: N iterations.
        fn others_ok(&self, skip: usize) -> bool {
            if !self.parity_ok() {
                return false;
            }
            let n = self.words.len();
            let mut i = 0;
            while i < n {
                if i != skip && !self.word_ok(i) {
                    return false;
                }
                i += 1;
            }
            true
        }

        /// XOR of the covered bits of every word but `skip`. WCET: N iterations.
        fn xor_others(&self, skip: usize) -> u64 {
            let mut x = 0u64;
            let n = self.words.len();
            let mut i = 0;
            while i < n {
                if i != skip {
                    x ^= self.words.get(i).copied().unwrap_or(0) & MASK;
                }
                i += 1;
            }
            x
        }

        /// Verify word `i`; if it is bad and every other word and the parity verify, rebuild it. Otherwise `Unrepairable`.
        pub fn heal_word(&mut self, i: usize) -> Result<Heal, Fault> {
            if i >= self.words.len() {
                return Err(Fault::Range);
            }
            if self.word_ok(i) {
                return Ok(Heal::Clean);
            }
            if !self.others_ok(i) {
                return Err(Fault::Unrepairable { index: i });
            }
            #[allow(unused_mut)]
            let mut rebuilt = (self.par() ^ self.xor_others(i)) & MASK;
            #[cfg(feature = "plant_repair_wrong_value")]
            {
                rebuilt ^= 1;
            }
            let was = self.words.get(i).copied().unwrap_or(0) & MASK;
            let sum = self.sum_of(i, rebuilt);
            if let (Some(w), Some(s)) = (self.words.get_mut(i), self.sums.get_mut(i)) {
                *w = (*w & !MASK) | rebuilt;
                *s = sum;
            }
            Ok(if rebuilt == was { Heal::RepairedSum } else { Heal::RepairedWord })
        }

        /// Verify the parity; if bad and every word verifies, recompute it. Otherwise `Unrepairable`.
        pub fn heal_parity(&mut self) -> Result<Heal, Fault> {
            if self.parity_ok() {
                return Ok(Heal::Clean);
            }
            let n = self.words.len();
            let mut i = 0;
            while i < n {
                if !self.word_ok(i) {
                    return Err(Fault::Unrepairable { index: n });
                }
                i += 1;
            }
            let p = self.xor_others(self.words.len());
            self.set_par(p);
            let c = self.sum_idx(PARITY_PLACE, p);
            self.set_psm(c);
            Ok(Heal::RepairedParity)
        }

        /// Check on read, repairing when possible.
        pub fn get_heal(&mut self, i: usize) -> Result<u64, Fault> {
            self.heal_word(i)?;
            self.get(i)
        }

        /// Write word `i`. The word it replaces and the parity are verified (and healed) first, so a flip is never folded into the parity.
        pub fn set(&mut self, i: usize, v: u64) -> Result<(), Fault> {
            self.set_counted(i, v).map(|_| ())
        }

        /// `set` for a caller that verified word `i` ITSELF just before, with no write to the table in between (it read it through `get`, `get_heal` or `heal_word`): one CRC
        /// less than `set_counted`. The word is NOT checked again; a caller that did not check it must use `set`.
        pub fn set_prechecked(&mut self, i: usize, v: u64) -> Result<(), Fault> {
            let old = self.words.get(i).copied().ok_or(Fault::Range)? & MASK;
            let new = v & MASK;
            let sum = self.sum_of(i, v);
            if let (Some(w), Some(s)) = (self.words.get_mut(i), self.sums.get_mut(i)) {
                *w = v;
                *s = sum;
            }
            #[cfg(not(feature = "plant_set_skips_parity"))]
            {
                let d = old ^ new;
                let p = self.par() ^ d;
                self.set_par(p);
                let c = self.psm() ^ crc32c_u64(0xFFFF_FFFF, d) ^ !ZERO_CRC;
                self.set_psm(c);
            }
            #[cfg(feature = "plant_set_skips_parity")]
            let _ = (old, new);
            Ok(())
        }

        /// `set`, reporting how many repairs it made on the way (0 or 1: the word). The word it replaces is verified first. The PARITY is NOT verified here: it is updated
        /// INCREMENTALLY (the XOR of the change) and its check word by the CRC's affinity (`crc(p ^ d) = crc(p) ^ crc(d) ^ crc(0)`), so a corrupt parity stays inconsistent with
        /// its check word after the write instead of being re-summed into a "valid" one, and a write costs three CRCs (the old word, the new word, the change) and not
        /// the five of verify-everything-and-recompute. A bad parity is repaired by the scrubber (`heal_parity`) or found by `heal_word` (`others_ok`).
        pub fn set_counted(&mut self, i: usize, v: u64) -> Result<u8, Fault> {
            let mut fixed = 0u8;
            if self.heal_word(i)? != Heal::Clean {
                fixed += 1;
            }
            let old = self.words.get(i).copied().ok_or(Fault::Range)? & MASK;
            let new = v & MASK;
            let sum = self.sum_of(i, v);
            if let (Some(w), Some(s)) = (self.words.get_mut(i), self.sums.get_mut(i)) {
                *w = v;
                *s = sum;
            }
            #[cfg(not(feature = "plant_set_skips_parity"))]
            {
                let d = old ^ new;
                let p = self.par() ^ d;
                self.set_par(p);
                let c = self.psm() ^ crc32c_u64(0xFFFF_FFFF, d) ^ !ZERO_CRC;
                self.set_psm(c);
            }
            #[cfg(feature = "plant_set_skips_parity")]
            let _ = (old, new);
            Ok(fixed)
        }

        /// SCRUB the slots `from .. from + count` (slot `len` is the parity word). Heals what it can; counts what it cannot. WCET: `count` slots, each
        /// O(1) when clean and O(N) when it repairs. Returns the stats and the slot to resume from (0 after the last slot).
        pub fn scrub_range(&mut self, from: usize, count: usize) -> (ScrubStats, usize) {
            let mut st = ScrubStats { checked: 0, repaired: 0, unrepairable: 0 };
            let n = self.words.len();
            let total = n + 1;
            #[cfg(feature = "plant_scrub_skips_last_word")]
            let total = total - 1 - usize::from(n > 0);
            let end = from.saturating_add(count).min(total);
            // PLANT (`plant_scrub_range_no_clamp`, tests only, never shipped): the caller's count is NOT clamped to the table, so the walk runs past the parity word (synthyrion_kheal/tests/scrub_range_clamp.rs is RED).
            #[cfg(feature = "plant_scrub_range_no_clamp")]
            let end = from.saturating_add(count).min(total.saturating_add(5));
            let mut s = from;
            while s < end {
                st.checked += 1;
                let r = if s == n { self.heal_parity() } else { self.heal_word(s) };
                match r {
                    Ok(Heal::Clean) => {}
                    Ok(_) => st.repaired += 1,
                    Err(_) => st.unrepairable += 1,
                }
                s += 1;
            }
            (st, if end >= total { 0 } else { end })
        }

        /// Scrub the whole table.
        pub fn scrub_all(&mut self) -> ScrubStats {
            self.scrub_range(0, self.words.len() + 1).0
        }

        /// Slots a scrub of this table covers: its words and the parity word.
        /// Slots a scrub of this table covers: its words and the parity word.
        pub fn scrub_slots(&self) -> usize {
            self.words.len() + 1
        }

        /// TEST HOOK: write word `i` WITHOUT touching its check word or the parity (a plant that makes the frame and its check disagree on purpose).
        #[cfg(any(test, feature = "fault_injection"))]
        pub fn set_unsummed(&mut self, i: usize, v: u64) -> bool {
            match self.words.get_mut(i) {
                Some(w) => {
                    *w = v;
                    true
                }
                None => false,
            }
        }

        /// TEST HOOK: flip one bit of the chosen stored field. `bit` is taken modulo the field width. Returns false when the target does not exist.
        #[cfg(any(test, feature = "fault_injection"))]
        pub fn inject(&mut self, t: Target, bit: u32) -> bool {
            match t {
                Target::Word(i) => match self.words.get_mut(i) {
                    Some(w) => {
                        *w ^= 1u64 << (bit % 64);
                        true
                    }
                    None => false,
                },
                Target::Sum(i) => match self.sums.get_mut(i) {
                    Some(s) => {
                        *s ^= 1u32 << (bit % 32);
                        true
                    }
                    None => false,
                },
                Target::Parity => {
                    let p = self.par() ^ (1u64 << (bit % 64));
                    self.set_par(p);
                    true
                }
                Target::ParitySum => {
                    let c = self.psm() ^ (1u32 << (bit % 32));
                    self.set_psm(c);
                    true
                }
            }
        }
    };
}

/// A list that does not fit a fixed-capacity guarded table: refused, the table unchanged ([`Guarded::reload_as`], [`GuardedArr::reload_as`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReloadRefused {
    /// The length of the list offered.
    pub len: usize,
    /// The capacity of the table.
    pub cap: usize,
}

/// A table of `N` words, each with a check word, plus one parity word. `MASK` selects the bits the checks and the parity cover (all by default);
/// the other bits are stored but unprotected (a PTE's hardware-written Accessed and Dirty bits).
#[derive(Clone, Debug)]
pub struct Guarded<const N: usize, const MASK: u64 = { u64::MAX }> {
    words: [u64; N],
    sums: [u32; N],
    parity: u64,
    psum: u32,
    domain: u64,
    key: u64,
    /// `place_base(domain, key)`, derived once (a flip in it fails every check of the table: a false alarm, never a missed fault).
    base: u32,
}

impl<const N: usize, const MASK: u64> Guarded<N, MASK> {
    /// An all-zero table. `domain` names the kind of table, `key` the table (a frame, a CNode id).
    pub fn new(domain: u64, key: u64) -> Self {
        let mut sums = [0u32; N];
        fill_zero_sums(&mut sums, domain, key);
        Guarded { words: [0; N], sums, parity: 0, psum: check_word(domain, key, PARITY_PLACE, 0), domain, key, base: place_base(domain, key) }
    }

    /// A table holding `words`, with every check word and the parity computed.
    pub fn from_words(domain: u64, key: u64, words: [u64; N]) -> Self {
        let mut sums = [0u32; N];
        let mut parity = 0u64;
        // an index loop over the table width (F29-HEAL 2b-ii: a counted `for i in 0..N`, bounded by the width row like `reload_as`; the zip / enumerate adapters were iterators the table would have to cost)
        for i in 0..N {
            let w = words.get(i).copied().unwrap_or(0);
            if let Some(s) = sums.get_mut(i) {
                *s = check_word(domain, key, i as u64, w & MASK);
            }
            parity ^= w & MASK;
        }
        Guarded { words, sums, parity, psum: check_word(domain, key, PARITY_PLACE, parity), domain, key, base: place_base(domain, key) }
    }

    pub const fn len(&self) -> usize {
        N
    }

    pub const fn is_empty(&self) -> bool {
        N == 0
    }

    /// **Re-seal this table IN PLACE to hold `words`** (FIXED CAPACITY, never allocates): word `i` becomes `words[i]` (0 past the list), every check word and the parity are recomputed,
    /// and the domain and key (and the derived place base) are set afresh. ONE counted `for i in 0..N` loop writes every word and its check word, so the tail of a short list is zeroed
    /// and sealed too. A list longer than `N` is REFUSED with [`ReloadRefused`] BEFORE anything changes: nothing is dropped and nothing saturates.
    pub fn reload_as(&mut self, domain: u64, key: u64, words: &[u64]) -> Result<(), ReloadRefused> {
        if words.len() > N {
            return Err(ReloadRefused { len: words.len(), cap: N });
        }
        self.domain = domain;
        self.key = key;
        self.base = place_base(domain, key);
        let mut parity = 0u64;
        for i in 0..N {
            let w = words.get(i).copied().unwrap_or(0);
            let s = self.sum_of(i, w);
            if let (Some(dw), Some(ds)) = (self.words.get_mut(i), self.sums.get_mut(i)) {
                *dw = w;
                *ds = s;
            }
            parity ^= w & MASK;
        }
        #[cfg(feature = "plant_reload_allocs")]
        {
            // PLANT: the reload path allocates (a heap copy of the list): the zero-allocation test and the analyser's heap rule must convict it.
            let heap: Vec<u64> = words.to_vec();
            parity ^= core::hint::black_box(heap).len() as u64 & 0;
        }
        self.parity = parity;
        self.psum = check_word(domain, key, PARITY_PLACE, parity);
        Ok(())
    }

    /// The parity word and its check word are read and written through these four accessors, so a table whose parity lives in memory it does not own (`GuardedView`) shares every method body.
    #[inline]
    fn par(&self) -> u64 {
        self.parity
    }
    #[inline]
    fn set_par(&mut self, v: u64) {
        self.parity = v;
    }
    #[inline]
    fn psm(&self) -> u32 {
        self.psum
    }
    #[inline]
    fn set_psm(&mut self, v: u32) {
        self.psum = v;
    }

    guarded_read_methods!();
    guarded_write_methods!();
}

/// **A guarded table that lives in memory it does not own** (F7 step 3b-1): `N` words, and a SIDECAR of `u32`s laid out as `N` check words, then the parity word (low half, high half), then the
/// parity's check word: `N + 3` `u32`s (for a page table, 515 of the 1024 a 4 KiB frame holds). Every method is the SAME body as `Guarded`'s (the shared macro), so a table in a donated frame and
/// a table on the heap cannot drift. `words` is the hardware table itself; nothing is copied. Safe code only: the physical window that hands the two slices out is the arch layer's.
pub struct GuardedView<'a, const MASK: u64 = { u64::MAX }> {
    words: &'a mut [u64],
    sums: &'a mut [u32],
    tail: &'a mut [u32],
    domain: u64,
    key: u64,
    base: u32,
}

/// Why a view could not be made over the memory it was given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ViewError {
    /// The sidecar holds fewer than `words + 3` `u32`s.
    SidecarTooSmall,
}

impl<'a, const MASK: u64> GuardedView<'a, MASK> {
    /// The number of `u32`s a sidecar needs for `n` words.
    pub const fn sidecar_len(n: usize) -> usize {
        n.saturating_add(3)
    }

    /// A view over memory that ALREADY holds a table (its check words and parity are whatever the memory says: a bad one is found by the checks, never trusted).
    pub fn open(words: &'a mut [u64], side: &'a mut [u32], domain: u64, key: u64) -> Result<Self, ViewError> {
        let n = words.len();
        if side.len() < Self::sidecar_len(n) {
            return Err(ViewError::SidecarTooSmall);
        }
        let (sums, tail) = side.split_at_mut(n);
        Ok(GuardedView { words, sums, tail, domain, key, base: place_base(domain, key) })
    }

    /// A view over memory that is FORMATTED first: every word zero, every check word and the parity written for an all-zero table.
    pub fn format(words: &'a mut [u64], side: &'a mut [u32], domain: u64, key: u64) -> Result<Self, ViewError> {
        // F29-MAP B2: `match`, not `?` (a `?` on a Result is a call to a core Try::branch instance the WCET table would need a row for)
        let mut v = match Self::open(words, side, domain, key) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        // F29-MAP B2: a counted loop over the table's words (not `iter_mut()`): one step per word
        let n = v.words.len();
        let mut i = 0usize;
        while i < n {
            if let Some(w) = v.words.get_mut(i) {
                *w = 0;
            }
            i += 1;
        }
        fill_zero_sums(v.sums, domain, key);
        v.set_par(0);
        let c = check_word(domain, key, PARITY_PLACE, 0);
        v.set_psm(c);
        Ok(v)
    }

    #[inline]
    fn par(&self) -> u64 {
        let lo = u64::from(self.tail.first().copied().unwrap_or(0));
        let hi = u64::from(self.tail.get(1).copied().unwrap_or(0));
        lo | (hi << 32)
    }
    #[inline]
    fn set_par(&mut self, v: u64) {
        #[cfg(not(feature = "plant_view_parity_not_stored"))]
        {
            if let Some(x) = self.tail.get_mut(0) {
                *x = v as u32;
            }
            if let Some(x) = self.tail.get_mut(1) {
                *x = (v >> 32) as u32;
            }
        }
        #[cfg(feature = "plant_view_parity_not_stored")]
        let _ = v; // the plant: the parity word is computed and dropped, never written to the sidecar
    }
    #[inline]
    fn psm(&self) -> u32 {
        self.tail.get(2).copied().unwrap_or(0)
    }
    #[inline]
    fn set_psm(&mut self, v: u32) {
        if let Some(x) = self.tail.get_mut(2) {
            *x = v;
        }
    }

    /// An all-zero table's length in words.
    pub fn len(&self) -> usize {
        self.words.len()
    }

    pub fn is_empty(&self) -> bool {
        self.words.is_empty()
    }

    guarded_read_methods!();
    guarded_write_methods!();
}

/// **The READ-ONLY twin of [`GuardedView`]**: a guarded table seen through SHARED borrows of its words and sidecar (a `&self` reader of a page table that lives in memory the reader does not own).
/// Same check-on-read, same scan, same raw dump (the read macro); no method that writes exists on it.
pub struct GuardedRef<'a, const MASK: u64 = { u64::MAX }> {
    words: &'a [u64],
    sums: &'a [u32],
    tail: &'a [u32],
    domain: u64,
    key: u64,
    base: u32,
}

impl<'a, const MASK: u64> GuardedRef<'a, MASK> {
    /// A read-only view over memory that already holds a table (a bad check word or parity is found by the checks, never trusted).
    pub fn open(words: &'a [u64], side: &'a [u32], domain: u64, key: u64) -> Result<Self, ViewError> {
        let n = words.len();
        if side.len() < GuardedView::<MASK>::sidecar_len(n) {
            return Err(ViewError::SidecarTooSmall);
        }
        let (sums, tail) = side.split_at(n);
        Ok(GuardedRef { words, sums, tail, domain, key, base: place_base(domain, key) })
    }

    #[inline]
    fn par(&self) -> u64 {
        let lo = u64::from(self.tail.first().copied().unwrap_or(0));
        let hi = u64::from(self.tail.get(1).copied().unwrap_or(0));
        lo | (hi << 32)
    }
    #[inline]
    fn psm(&self) -> u32 {
        self.tail.get(2).copied().unwrap_or(0)
    }

    /// The table's length in words.
    pub fn len(&self) -> usize {
        self.words.len()
    }

    pub fn is_empty(&self) -> bool {
        self.words.is_empty()
    }

    guarded_read_methods!();
}

/// `Guarded` with a size chosen at run time (the slots of a CNode). Same code, same guarantees.
#[derive(Clone, Debug)]
pub struct GuardedVec<const MASK: u64 = { u64::MAX }> {
    words: Vec<u64>,
    sums: Vec<u32>,
    parity: u64,
    psum: u32,
    domain: u64,
    key: u64,
    /// `place_base(domain, key)`, derived once (a flip in it fails every check of the table: a false alarm, never a missed fault).
    base: u32,
}

impl<const MASK: u64> GuardedVec<MASK> {
    /// An all-zero table of `n` words.
    pub fn new(n: usize, domain: u64, key: u64) -> Self {
        let mut sums = alloc::vec![0u32; n];
        fill_zero_sums(&mut sums, domain, key);
        GuardedVec { words: alloc::vec![0; n], sums, parity: 0, psum: check_word(domain, key, PARITY_PLACE, 0), domain, key, base: place_base(domain, key) }
    }

    /// An EMPTY table (no words) whose buffers are reserved for `cap` words, so [`GuardedVec::reload`] of a list up to `cap` long never allocates. The reservation is made here, once.
    pub fn with_capacity(cap: usize, domain: u64, key: u64) -> Self {
        GuardedVec {
            words: Vec::with_capacity(cap),
            sums: Vec::with_capacity(cap),
            parity: 0,
            psum: check_word(domain, key, PARITY_PLACE, 0),
            domain,
            key,
            base: place_base(domain, key),
        }
    }

    /// How many words the buffers can hold without growing (the smaller of the two buffers).
    pub fn capacity(&self) -> usize {
        self.words.capacity().min(self.sums.capacity())
    }

    /// A table holding `words`, with every check word and the parity computed.
    pub fn from_words(domain: u64, key: u64, words: Vec<u64>) -> Self {
        let mut sums = alloc::vec![0u32; words.len()];
        let mut parity = 0u64;
        for (i, (w, s)) in words.iter().zip(sums.iter_mut()).enumerate() {
            *s = check_word(domain, key, i as u64, w & MASK);
            parity ^= w & MASK;
        }
        GuardedVec { words, sums, parity, psum: check_word(domain, key, PARITY_PLACE, parity), domain, key, base: place_base(domain, key) }
    }

    /// **Re-seal this table IN PLACE to hold `words`**: the same domain and key, every check word and the parity recomputed, and the existing buffers reused (no table is dropped and
    /// replaced, so a mutation that changes a child list's length needs no destructor in the kernel). Growing past the buffers' capacity allocates; the callers hold lists bounded by a
    /// fixed capacity (a scheduling context's refill array) or by the object's own size.
    pub fn reload(&mut self, words: &[u64]) {
        self.reload_as(self.domain, self.key, words);
    }

    /// [`GuardedVec::reload`] with the domain and key (and the derived place base) set afresh: what `from_words(domain, key, ..)` gives, in place. A repair uses this so a flipped
    /// identity field is replaced, not kept.
    pub fn reload_as(&mut self, domain: u64, key: u64, words: &[u64]) {
        self.domain = domain;
        self.key = key;
        self.base = place_base(domain, key);
        self.words.clear();
        self.words.extend_from_slice(words);
        self.sums.clear();
        let mut parity = 0u64;
        for (i, w) in words.iter().enumerate() {
            self.sums.push(check_word(domain, key, i as u64, w & MASK));
            parity ^= w & MASK;
        }
        self.parity = parity;
        self.psum = check_word(domain, key, PARITY_PLACE, parity);
    }

    /// The stored words as they are (unchecked; `get` / `word_ok` are the checked reads).
    pub fn raw_words(&self) -> &[u64] {
        &self.words
    }

    pub fn len(&self) -> usize {
        self.words.len()
    }

    pub fn is_empty(&self) -> bool {
        self.words.is_empty()
    }

    /// The parity word and its check word are read and written through these four accessors, so a table whose parity lives in memory it does not own (`GuardedView`) shares every method body.
    #[inline]
    fn par(&self) -> u64 {
        self.parity
    }
    #[inline]
    fn set_par(&mut self, v: u64) {
        self.parity = v;
    }
    #[inline]
    fn psm(&self) -> u32 {
        self.psum
    }
    #[inline]
    fn set_psm(&mut self, v: u32) {
        self.psum = v;
    }

    guarded_read_methods!();
    guarded_write_methods!();
}

/// **A guarded list of at most `N` words with a length, in FIXED storage** (F29-GUARD, GUARDEDVEC-CAP-1): what `GuardedVec` is for a list whose longest case is known, with no heap. The
/// words live in a [`Guarded<N>`] (every word past the length is held at zero and checked like any other), so [`GuardedArr::reload_as`] never allocates; a list longer than `N` is REFUSED
/// ([`ReloadRefused`]) before anything changes. The read methods answer as `GuardedVec`'s do (`raw` and `word_ok` are `None` / `false` at or past the length), so a record's repair code
/// is one body for both. The length is NOT itself guarded (as `GuardedVec`'s is not): a record keeps the child COUNT in a guarded scalar word and compares.
#[derive(Clone, Debug)]
pub struct GuardedArr<const N: usize, const MASK: u64 = { u64::MAX }> {
    g: Guarded<N, MASK>,
    len: usize,
}

impl<const N: usize, const MASK: u64> GuardedArr<N, MASK> {
    /// An EMPTY list (length 0; every word zero and sealed).
    pub fn new(domain: u64, key: u64) -> Self {
        GuardedArr { g: Guarded::new(domain, key), len: 0 }
    }

    /// The most words the list holds: the constant `N`. It never changes (no growth path exists).
    pub const fn capacity(&self) -> usize {
        N
    }

    /// Re-seal in place to hold `words`, keeping the domain and key. `Err` (nothing changed) when the list is longer than `N`.
    pub fn reload(&mut self, words: &[u64]) -> Result<(), ReloadRefused> {
        self.reload_as(self.g.domain, self.g.key, words)
    }

    /// [`GuardedArr::reload`] with the domain and key set afresh. Never allocates; one counted loop of `N` steps (see [`Guarded::reload_as`]).
    pub fn reload_as(&mut self, domain: u64, key: u64, words: &[u64]) -> Result<(), ReloadRefused> {
        // a `match`, not `?`: the conversion calls of `?` are core rows the analysis has no reason to need here
        match self.g.reload_as(domain, key, words) {
            Ok(()) => {
                self.len = words.len();
                Ok(())
            }
            Err(e) => Err(e),
        }
    }

    /// The stored words in `0..len`, as they are (unchecked).
    pub fn raw_words(&self) -> &[u64] {
        self.g.words.get(..self.len).unwrap_or(&[])
    }

    pub const fn len(&self) -> usize {
        self.len
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The stored word `i` of the list, unchecked; `None` at or past the length.
    pub fn raw(&self, i: usize) -> Option<u64> {
        if i < self.len {
            self.g.raw(i)
        } else {
            None
        }
    }

    /// Whether word `i` of the list verifies; `false` at or past the length.
    pub fn word_ok(&self, i: usize) -> bool {
        i < self.len && self.g.word_ok(i)
    }

    pub fn parity_ok(&self) -> bool {
        self.g.parity_ok()
    }

    /// CHECK ON READ of word `i` of the list.
    pub fn get(&self, i: usize) -> Result<u64, Fault> {
        if i < self.len {
            self.g.get(i)
        } else {
            Err(Fault::Range)
        }
    }

    /// Scrub the whole table (the `N` words, so a flip in the zero tail is caught too, and the parity).
    pub fn scrub_all(&mut self) -> ScrubStats {
        self.g.scrub_all()
    }

    /// TEST HOOK: flip one bit of the chosen stored field.
    #[cfg(any(test, feature = "fault_injection"))]
    pub fn inject(&mut self, t: Target, bit: u32) -> bool {
        self.g.inject(t, bit)
    }
}

/// The check words of an all-zero table: N additions and no table lookups.
fn fill_zero_sums(sums: &mut [u32], domain: u64, key: u64) {
    let base = place_base(domain, key);
    // F29-MAP B2: a counted loop (not `iter_mut().enumerate()`, an adaptor chain the WCET table cannot cost): one step per check word, `n` = the table's words (512 for a page table)
    let n = sums.len();
    let mut i = 0usize;
    while i < n {
        if let Some(s) = sums.get_mut(i) {
            #[cfg(not(feature = "plant_check_ignores_place"))]
            {
                *s = ZERO_CRC ^ place_at(base, i as u64);
            }
            #[cfg(feature = "plant_check_ignores_place")]
            {
                let _ = base;
                *s = check_word(domain, key, 0, 0);
            }
        }
        i += 1;
    }
}

/// The iterator of `scan`.
pub struct Scan<'a, const MASK: u64> {
    words: &'a [u64],
    sums: &'a [u32],
    domain: u64,
    key: u64,
    i: usize,
    /// The place constant of word `i`, stepped by one addition per word.
    q: u32,
}

impl<const MASK: u64> Iterator for Scan<'_, MASK> {
    type Item = Result<(usize, u64), Fault>;

    fn next(&mut self) -> Option<Self::Item> {
        while self.i < self.words.len() {
            let i = self.i;
            let q = self.q;
            self.i += 1;
            self.q = self.q.wrapping_add(PLACE_STEP);
            let (Some(&w), Some(&s)) = (self.words.get(i), self.sums.get(i)) else { return Some(Err(Fault::Range)) };
            if cfg!(feature = "plant_check_ignores_place") {
                let ok = s == check_word(self.domain, self.key, i as u64, w & MASK);
                return if ok {
                    if w & MASK == 0 {
                        continue;
                    }
                    Some(Ok((i, w)))
                } else {
                    Some(Err(Fault::Corrupt { index: i }))
                };
            }
            if w & MASK == 0 {
                if s == ZERO_CRC ^ q {
                    continue;
                }
                return Some(Err(Fault::Corrupt { index: i }));
            }
            return if s == (!crc32c_u64(0xFFFF_FFFF, w & MASK) ^ q) { Some(Ok((i, w))) } else { Some(Err(Fault::Corrupt { index: i })) };
        }
        None
    }
}

/// A stored field a fault can hit.
#[cfg(any(test, feature = "fault_injection"))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    Word(usize),
    Sum(usize),
    Parity,
    ParitySum,
}

/// Result of one region step reported to the [`Scrubber`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct RegionStep {
    pub stats: ScrubStats,
    /// The region's slot count now (so the scrubber knows when to move on).
    pub total_slots: usize,
}

/// The most slots one [`Scrubber::step`] verifies, whatever budget the caller asks for (PREEMPTIBLE-LONG-OPS-1: the per-call bound is this constant times the cost of one slot).
pub const KHEAL_STEP_BUDGET: usize = 4096;
/// The most regions one [`Scrubber::step`] walks past (skipped or finished), whatever `region_count` the caller passes; the cursor resumes in the next call.
pub const KHEAL_STEP_REGIONS: usize = 4096;

/// The BUDGETED BACKGROUND SCRUBBER's cursor: a region ordinal and a slot within it. One `step` verifies at most `budget` slots (plus O(regions)
/// bookkeeping) and then returns, so a tick can never spend longer than the budget says. Regions are numbered 0..region_count by the kernel
/// in any order it keeps stable between passes; a region made or destroyed between steps may be skipped once, and is covered by the next pass.
#[derive(Clone, Copy, Debug, Default)]
pub struct Scrubber {
    region: usize,
    slot: usize,
    /// Completed passes over every region.
    pub passes: u64,
    pub totals: ScrubStats,
}

impl Scrubber {
    pub const fn new() -> Self {
        Scrubber { region: 0, slot: 0, passes: 0, totals: ScrubStats { checked: 0, repaired: 0, unrepairable: 0 } }
    }

    pub const fn cursor(&self) -> (usize, usize) {
        (self.region, self.slot)
    }

    /// Where the next scrub work is: `Some((region, slot))`, or `None` when the cursor had passed the last region (it wraps to the start and counts a pass). O(1).
    pub fn locate(&mut self, region_count: usize) -> Option<(usize, usize)> {
        if self.region >= region_count {
            self.region = 0;
            self.slot = 0;
            self.passes = self.passes.saturating_add(1);
            return None;
        }
        Some((self.region, self.slot))
    }

    /// Record what the caller did at the located place: `Some(step)` is the region's report for the slots it scrubbed (at most `left`); `None` says the region does not exist
    /// (skip it). Returns the slots used. O(1). The loop around `locate` / `advance` lives in the caller (see `step`), so the cursor's own functions are straight-line.
    pub fn advance(&mut self, ran: Option<RegionStep>, left: usize) -> usize {
        match ran {
            Some(r) => {
                self.totals.add(r.stats);
                let avail = r.total_slots.saturating_sub(self.slot);
                let used = avail.min(left);
                self.slot += used;
                if self.slot >= r.total_slots {
                    self.region += 1;
                    self.slot = 0;
                }
                used
            }
            None => {
                self.region += 1;
                self.slot = 0;
                0
            }
        }
    }

    /// One budgeted step. `run(region, from, n)` scrubs up to `n` slots of that region from `from` and reports its slot total, or `None` when the
    /// region does not exist (skipped). The loop runs at most `budget + region_count + 1` times.
    pub fn step<F: FnMut(usize, usize, usize) -> Option<RegionStep>>(&mut self, region_count: usize, budget: usize, mut run: F) -> ScrubStats {
        let mut got = ScrubStats { checked: 0, repaired: 0, unrepairable: 0 };
        // PREEMPTIBLE-LONG-OPS-1: a call does at most KHEAL_STEP_BUDGET slots and visits at most KHEAL_STEP_REGIONS regions; the cursor (region, slot) persists, so the NEXT call resumes where this
        // one stopped and repeated calls finish the pass (a region count past the clamp is reached by later calls, nothing is skipped).
        let budget = if cfg!(feature = "plant_scrub_budget_unclamped") { budget } else { budget.min(KHEAL_STEP_BUDGET) };
        let mut left = budget;
        let regions = if cfg!(feature = "plant_scrub_budget_unclamped") { region_count } else { region_count.min(KHEAL_STEP_REGIONS) };
        let bound = budget.saturating_add(regions).saturating_add(1);
        for _ in 0..bound {
            let Some((region, from)) = self.locate(region_count) else { break };
            if left == 0 {
                break;
            }
            let res = run(region, from, left);
            if let Some(r) = &res {
                got.add(r.stats);
            }
            left -= self.advance(res, left);
        }
        got
    }
}

/// The budgeted scrubber's cursor over regions KEYED by a stable id (a space's root), not numbered by their position (PREEMPTIBLE-LONG-OPS-1). The caller finds the first existing key at or after
/// [`KeyScrubber::key`] with an ordered-map `range` query (O(log n)), so the cost of one step does not grow with the number of regions walked past, and a region made or destroyed between steps
/// neither shifts the others nor is visited twice: a destroyed key is simply not found, a new key beyond the cursor is reached in this pass, one below it in the next. Every function is straight-line.
#[derive(Clone, Copy, Debug, Default)]
pub struct KeyScrubber {
    key: u64,
    slot: usize,
    /// Completed passes over every region.
    pub passes: u64,
    pub totals: ScrubStats,
}

impl KeyScrubber {
    pub const fn new() -> Self {
        KeyScrubber { key: 0, slot: 0, passes: 0, totals: ScrubStats { checked: 0, repaired: 0, unrepairable: 0 } }
    }

    /// The key the next region search starts from (`range(key..)`).
    pub const fn key(&self) -> u64 {
        self.key
    }

    pub const fn cursor(&self) -> (u64, usize) {
        (self.key, self.slot)
    }

    /// `first` is the smallest existing key at or after [`KeyScrubber::key`] (`None` when there is none: the pass is over, the cursor wraps to the start and counts a pass). Returns the
    /// region and the slot to continue from; a key other than the one the cursor stood on starts at slot 0. O(1).
    pub fn locate(&mut self, first: Option<u64>) -> Option<(u64, usize)> {
        let Some(k) = first else {
            self.key = 0;
            self.slot = 0;
            self.passes = self.passes.saturating_add(1);
            return None;
        };
        if k != self.key {
            self.key = k;
            self.slot = 0;
        }
        Some((k, self.slot))
    }

    /// Record what the caller did at the located region: `Some(step)` scrubbed up to `left` slots, `None` says the region vanished (move on). Returns the slots used. O(1).
    pub fn advance(&mut self, ran: Option<RegionStep>, left: usize) -> usize {
        let used = match ran {
            Some(r) => {
                self.totals.add(r.stats);
                let avail = r.total_slots.saturating_sub(self.slot);
                let used = avail.min(left);
                self.slot += used;
                if self.slot < r.total_slots {
                    return used;
                }
                used
            }
            None => 0,
        };
        // this region is finished (or gone): continue from the next key
        self.slot = 0;
        if cfg!(feature = "plant_keyscrub_revisits") {
            return used;
        }
        match self.key.checked_add(1) {
            Some(n) => self.key = n,
            None => {
                self.key = 0;
                self.passes = self.passes.saturating_add(1);
            }
        }
        used
    }
}

/// What the kernel did about a detected fault.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    Repaired,
    /// Unrepairable: the owner was contained (subtree revoked, task killed, or the operation refused).
    Contained,
}

/// One logged event.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Event {
    pub domain: u64,
    pub key: u64,
    pub index: u64,
    pub outcome: Outcome,
}

/// Counters plus a fixed ring of the last `L` events. No allocation; `record` is O(1).
#[derive(Clone, Debug)]
pub struct FaultLog<const L: usize> {
    ring: [Option<Event>; L],
    next: usize,
    pub detected: u64,
    pub repaired: u64,
    pub contained: u64,
    /// Events pushed out of the ring unread.
    pub overwritten: u64,
}

impl<const L: usize> FaultLog<L> {
    pub const fn new() -> Self {
        FaultLog { ring: [None; L], next: 0, detected: 0, repaired: 0, contained: 0, overwritten: 0 }
    }

    pub fn record(&mut self, e: Event) {
        self.detected = self.detected.saturating_add(1);
        match e.outcome {
            Outcome::Repaired => self.repaired = self.repaired.saturating_add(1),
            Outcome::Contained => self.contained = self.contained.saturating_add(1),
        }
        if L == 0 {
            return;
        }
        if let Some(slot) = self.ring.get_mut(self.next) {
            if slot.is_some() {
                self.overwritten = self.overwritten.saturating_add(1);
            }
            *slot = Some(e);
        }
        self.next = (self.next + 1) % L;
    }

    /// The event `back` places before the newest (0 = newest).
    pub fn recent(&self, back: usize) -> Option<Event> {
        if L == 0 || back >= L {
            return None;
        }
        let at = (self.next + L - 1 - back) % L;
        match self.ring.get(at) {
            Some(e) => *e,
            None => None,
        }
    }
}

impl<const L: usize> Default for FaultLog<L> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod unit {
    use super::*;

    /// The zero-word fast path and the compile-time constant agree with the real check word, and the slicing step agrees with the byte-at-a-time recurrence.
    #[cfg(not(feature = "plant_check_ignores_place"))]
    #[test]
    fn the_zero_word_shortcut_equals_the_real_check_word() {
        for d in [0u64, 7, 0x5054] {
            for k in [0u64, 1, 0x1000, u64::MAX] {
                for i in 0..600u64 {
                    assert_eq!(check_word(d, k, i, 0), ZERO_CRC ^ place_at(place_base(d, k), i));
                }
            }
        }
        assert_eq!(!crc32c_u64(0xFFFF_FFFF, 0), ZERO_CRC);
        // byte-at-a-time reference for an arbitrary word
        for w in [1u64, 0x0123_4567_89AB_CDEF, u64::MAX, 0x8000_0000_0000_0000] {
            let mut c = 0xFFFF_FFFFu32;
            for b in w.to_le_bytes() {
                c = (c >> 8) ^ TABLES_C[0][((c ^ b as u32) & 0xFF) as usize];
            }
            assert_eq!(crc32c_u64(0xFFFF_FFFF, w), c);
        }
        // a well-known CRC-32C value: "123456789" -> 0xE3069283 (checks the polynomial and reflection, not just self-consistency)
        let mut c = 0xFFFF_FFFFu32;
        for b in b"123456789" {
            c = (c >> 8) ^ TABLES_C[0][((c ^ *b as u32) & 0xFF) as usize];
        }
        assert_eq!(!c, 0xE306_9283);
    }

    /// SLOT-HEADROOM-1: the word-at-a-time step equals the byte-at-a-time recurrence for ANY start crc and ANY word, not only for the few fixed words above. Written BEFORE the table
    /// shrank from slicing-by-8 (8 KB) to slicing-by-4 twice (4 KB): the same 8 lookups per word, half the table, so this test must pass on both and a wrong slice order must fail it.
    #[cfg(not(feature = "plant_check_ignores_place"))]
    #[test]
    fn the_word_step_equals_the_byte_recurrence_for_any_start_crc_and_word() {
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..20_000 {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            let w = s;
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            let start = (s >> 16) as u32;
            let mut c = start;
            for b in w.to_le_bytes() {
                c = (c >> 8) ^ TABLES_C[0][((c ^ b as u32) & 0xFF) as usize];
            }
            assert_eq!(crc32c_u64(start, w), c, "start {start:#x} word {w:#x}");
        }
    }

    /// A word and its check word copied to ANOTHER slot (a misdirected write) does not verify there, in this table or in another table with the same words.
    #[test]
    fn a_word_and_its_check_copied_to_another_place_does_not_verify() {
        let mut g: Guarded<8> = Guarded::new(7, 0x1000);
        g.set(1, 0xDEAD_BEEF).unwrap();
        g.set(5, 0).unwrap();
        for to in [0usize, 2, 3, 5, 7] {
            let mut h = g.clone();
            h.words[to] = h.words[1];
            h.sums[to] = h.sums[1];
            assert!(!h.word_ok(to), "slot 1 copied to slot {to} verified there");
        }
        // the same word and check copied to the same slot of ANOTHER table (another key)
        let mut o: Guarded<8> = Guarded::new(7, 0x2000);
        o.words[1] = g.words[1];
        o.sums[1] = g.sums[1];
        assert!(!o.word_ok(1), "a word copied to another table verified there");
        // zero words: the all-zero check of slot i is not the all-zero check of slot j
        let z: Guarded<8> = Guarded::new(7, 0x1000);
        let mut h = z.clone();
        h.sums[3] = h.sums[4];
        assert!(!h.word_ok(3));
    }
}

/// F29-HEAL 2b-ii: `Guarded::from_words` was rewritten from `zip` + `enumerate` iterators to a `for i in 0..N` index loop (so the WCET table can derive it). The OLD construction is kept here as a test-only ORACLE and the two are
/// compared on every table width the kernel instantiates and on edge values plus thousands of random words: the words, check words, parity, parity check word, domain, key and place base must be bit-identical.
#[cfg(test)]
mod from_words_differential {
    use super::*;

    /// THE OLD CONSTRUCTION, verbatim (iterators), as the oracle.
    fn from_words_old<const N: usize, const MASK: u64>(domain: u64, key: u64, words: [u64; N]) -> Guarded<N, MASK> {
        let mut sums = [0u32; N];
        let mut parity = 0u64;
        for (i, (w, s)) in words.iter().zip(sums.iter_mut()).enumerate() {
            *s = check_word(domain, key, i as u64, w & MASK);
            parity ^= w & MASK;
        }
        Guarded { words, sums, parity, psum: check_word(domain, key, PARITY_PLACE, parity), domain, key, base: place_base(domain, key) }
    }

    fn same<const N: usize, const MASK: u64>(a: &Guarded<N, MASK>, b: &Guarded<N, MASK>) -> bool {
        a.words == b.words && a.sums == b.sums && a.parity == b.parity && a.psum == b.psum && a.domain == b.domain && a.key == b.key && a.base == b.base
    }

    /// xorshift64*: a fixed-seed generator, no dependency.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
    }

    fn run<const N: usize, const MASK: u64>(rounds: usize, seed: u64) -> usize {
        let mut rng = Rng(seed | 1);
        let mut cases = 0usize;
        let edge = [0u64, 1, u64::MAX, u64::MAX - 1, 1 << 63, MASK, !MASK, MASK & !(MASK - 1), 0x5555_5555_5555_5555, 0xAAAA_AAAA_AAAA_AAAA];
        // every edge value in every position, and every edge value everywhere
        for e in edge {
            for pos in 0..N.max(1) {
                let mut w = [0u64; N];
                if let Some(x) = w.get_mut(pos) {
                    *x = e;
                }
                assert!(same(&Guarded::<N, MASK>::from_words(3, 7, w), &from_words_old::<N, MASK>(3, 7, w)), "N={N} MASK={MASK:#x}: edge {e:#x} at {pos}");
                cases += 1;
            }
            let w = [e; N];
            assert!(same(&Guarded::<N, MASK>::from_words(0, 0, w), &from_words_old::<N, MASK>(0, 0, w)), "N={N}: all {e:#x}");
            cases += 1;
        }
        for _ in 0..rounds {
            let mut w = [0u64; N];
            for x in w.iter_mut() {
                *x = rng.next();
            }
            let (d, k) = (rng.next(), rng.next());
            assert!(same(&Guarded::<N, MASK>::from_words(d, k, w), &from_words_old::<N, MASK>(d, k, w)), "N={N} MASK={MASK:#x}: random words, domain {d:#x}, key {k:#x}");
            cases += 1;
        }
        cases
    }

    #[test]
    fn the_index_loop_builds_exactly_what_the_iterator_loop_built_for_every_table_width_the_kernel_uses() {
        let mut total = 0usize;
        total += run::<0, { u64::MAX }>(50, 1);
        total += run::<1, { u64::MAX }>(2000, 2);
        total += run::<3, { u64::MAX }>(4000, 3);
        total += run::<4, { u64::MAX }>(4000, 4);
        total += run::<8, { u64::MAX }>(4000, 5);
        total += run::<9, { u64::MAX }>(4000, 6);
        total += run::<10, { u64::MAX }>(4000, 7);
        total += run::<13, { u64::MAX }>(3000, 8);
        total += run::<16, { u64::MAX }>(3000, 9);
        total += run::<17, { u64::MAX }>(3000, 10);
        total += run::<32, { u64::MAX }>(3000, 11);
        // the page-table instantiation: 512 words, a MASK that leaves the hardware-written bits out; and a 4-word table with a partial mask
        total += run::<512, 18446744073709551519>(600, 12);
        total += run::<4, 0x00FF_00FF_00FF_00FF>(4000, 13);
        eprintln!("GUARDED from_words differential: {total} cases, index loop == iterator loop in every one");
        assert!(total > 40_000);
    }

    /// The oracle can fail: a construction that drops the last word from the parity is convicted by `same`.
    #[test]
    fn the_comparison_convicts_a_different_construction() {
        let w = [1u64, 2, 3, 4];
        let good = Guarded::<4, { u64::MAX }>::from_words(1, 2, w);
        let mut bad = from_words_old::<4, { u64::MAX }>(1, 2, w);
        bad.parity ^= 4;
        assert!(!same(&good, &bad));
        let mut bad2 = from_words_old::<4, { u64::MAX }>(1, 2, w);
        bad2.sums[3] ^= 1;
        assert!(!same(&good, &bad2));
    }
}

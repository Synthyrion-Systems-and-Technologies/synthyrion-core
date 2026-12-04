// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TREE RECORD: a tree's fixed fields live in its ROOT table frame's own sidecar (BYROOT-1 unit 2, F28d).**
//!
//! `AddressSpace` and `ChargedTables` kept, per tree, about 112 bytes of plain scalars on the kernel heap (the `Spaces.by_root` map holds them inline): the next intermediate-table frame, the supply flag, the poison
//! and repair counts, the mapper's two record words, the tree's owner root, the heads and counts of its three chains, and the health counters the readers keep. They are object state in a kernel heap table. The root
//! table frame already has a SIDECAR frame carved with it; the guarded format uses its first 515 `u32` words and the frame's link record ([`crate::tablelink`]) words 520..544. The words from [`TREE_BASE`] up are free:
//! the tree record goes there.
//!
//! **A record is [`N_FIELDS`] `u64` fields, each with its own check word, written TWICE** (copy A at [`TREE_BASE`], copy B [`COPY_U32S`] words above), exactly as the link record is. The integrity rule is the
//! same: a flipped bit is DETECTED, never followed. Every read verifies the field of each copy against its check word ([`synthyrion_kheal::check_word`], bound to the frame, the field's place and the copy). A copy that fails is
//! answered from the other copy (`Healed`), and [`get`]/[`set`] rewrite it from the good one; both copies bad, or both valid but different, is [`TreeFault::Unrepairable`] and the caller CONTAINS (poisons the tree).
//!
//! The ALL-ZERO region is the canonical blank record (a root nobody wrote yet): every field reads 0. The first write fills EVERY field of both copies with its (zero) value and check word, then the field written, so a
//! live record never has a field whose check word is missing.
//!
//! WCET: every function is a fixed number of check-word computations and word moves; no loop depends on a value read from memory.
use synthyrion_kheal::check_word;

/// The first word of copy A (`u32` index into the 1,024-word sidecar): past the guard's 515 words and the link record's 24 (520..544), with a gap kept zero.
pub const TREE_BASE: usize = 560;
/// Fields in a record.
pub const N_FIELDS: usize = 16;
/// `u32` words of one copy: the fields (2 each) and their check words (1 each).
pub const COPY_U32S: usize = 3 * N_FIELDS;
/// One past the last tree-record word (both copies).
pub const TREE_END: usize = TREE_BASE + 2 * COPY_U32S;
/// The words of the tree record (both copies): the bound of [`blank`]'s one loop (the WCET table names it).
pub const TREE_WORDS: usize = 96;
const _: () = assert!(TREE_WORDS == TREE_END - TREE_BASE, "TREE_WORDS is the whole tree record");
const _: () = assert!(TREE_BASE >= crate::tablelink::LINK_END + 8 && TREE_END <= crate::tablelink::SIDECAR_U32S, "the tree record sits past the link record and inside the sidecar frame");

/// The check domain of tree-record words (a constant of its own: a table word's or a link word's check can never validate a tree word).
const TREE_DOMAIN: u64 = 0x5452_4545_5245_4344;

/// The next free bump frame for an intermediate table.
pub const NEXT_FRAME: usize = 0;
/// Bit flags: [`FLAG_SUPPLY_ON`], [`FLAG_POISONED`], [`FLAG_SUSPECT`].
pub const FLAGS: usize = 1;
/// How many bad entries a heal repaired.
pub const REPAIRED: usize = 2;
/// How many tables a scrub contained.
pub const CONTAINED: usize = 3;
/// The kernel's first word for this mapper's mapping-record frames.
pub const REC0: usize = 4;
/// The kernel's second word for this mapper's mapping-record frames.
pub const REC1: usize = 5;
/// The tree's owner root (the owner written in each frame's link record).
pub const OWNER: usize = 6;
/// Head of the table chain.
pub const TAB_HEAD: usize = 7;
/// Length of the table chain.
pub const TAB_N: usize = 8;
/// Head of the supply chain.
pub const SUP_HEAD: usize = 9;
/// Length of the supply chain.
pub const SUP_N: usize = 10;
/// Head of the supplied chain.
pub const SD_HEAD: usize = 11;
/// Length of the supplied chain.
pub const SD_N: usize = 12;
/// Reads that found a bad or missing entry.
pub const READ_FAULTS: usize = 13;
/// Link records found unrepairable.
pub const LINK_BAD: usize = 14;
/// How many frames the tree provided to the memory it lives in (its root table included).
pub const PROVIDED: usize = 15;

/// LLC-2: SUPPLIED mode is on.
pub const FLAG_SUPPLY_ON: u64 = 1;
/// SELF-HEAL: a table could not be repaired (every later map is refused).
pub const FLAG_POISONED: u64 = 2;
/// SELF-HEAL: a read found a bad entry; a heal or a scrub should run.
pub const FLAG_SUSPECT: u64 = 4;

/// A record that cannot be trusted: the caller must CONTAIN.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TreeFault {
    /// The sidecar is too short for a record, or `field` is not one of the [`N_FIELDS`].
    Short,
    /// Both copies of the field fail, or both verify and disagree: there is nothing to rebuild from.
    Unrepairable,
}

/// A verified value: whether a bad copy had to be answered from the other one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TreeRead {
    /// Both copies verified and agree (or the region is the blank record).
    Clean(u64),
    /// One copy was bad and the value is the good copy's.
    Healed(u64),
}

impl TreeRead {
    /// The value, whichever way it was found.
    pub fn value(self) -> u64 {
        match self {
            TreeRead::Clean(v) | TreeRead::Healed(v) => v,
        }
    }
}

/// Where each copy starts in the sidecar (`u32` index): constants, so no address is computed from a runtime value.
const COPY_AT: [usize; 2] = [TREE_BASE, TREE_BASE + COPY_U32S];

/// The check word of field `i` of copy `c`, for the frame `base`. The place folds the copy and the field into one number; `None` beyond the table (refused, never clamped to a wrong place).
fn sum(base: u64, c: usize, i: usize, value: u64) -> Option<u32> {
    if c >= 2 || i >= N_FIELDS {
        return None;
    }
    let place = ((c as u64) << 8) | (i as u64);
    Some(check_word(TREE_DOMAIN, base, place, value))
}

fn lo_hi(v: u64) -> (u32, u32) {
    (v as u32, (v >> 32) as u32)
}

fn join(lo: u32, hi: u32) -> u64 {
    u64::from(lo) | (u64::from(hi) << 32)
}

/// The sidecar indices of field `i` of copy `c`: value low, value high, check. `None`: `c` or `i` is out of range (a place beyond the table has no words).
fn at(c: usize, i: usize) -> Option<(usize, usize, usize)> {
    if i >= N_FIELDS {
        return None;
    }
    let base = *COPY_AT.get(c)?;
    let lo = base.checked_add(i.checked_mul(2)?)?;
    let hi = lo.checked_add(1)?;
    let ck = base.checked_add(N_FIELDS.checked_mul(2)?)?.checked_add(i)?;
    Some((lo, hi, ck))
}

/// The three words of field `i` of copy `c`: value low, value high, check. `None`: the sidecar is too short or `c`/`i` is out of range.
fn words(side: &[u32], c: usize, i: usize) -> Option<(u32, u32, u32)> {
    let (a, b, d) = at(c, i)?;
    Some((*side.get(a)?, *side.get(b)?, *side.get(d)?))
}

/// Field `i` of copy `c` as written, `Some` only when it verifies against its check word.
fn field_ok(side: &[u32], base: u64, c: usize, i: usize) -> Option<u64> {
    let (lo, hi, ck) = words(side, c, i)?;
    let v = join(lo, hi);
    (ck == sum(base, c, i, v)?).then_some(v)
}

fn put_field(side: &mut [u32], base: u64, c: usize, i: usize, v: u64) -> bool {
    let (Some((a, b, d)), Some(ck)) = (at(c, i), sum(base, c, i, v)) else { return false };
    let (lo, hi) = lo_hi(v);
    if side.get(a).is_none() || side.get(b).is_none() || side.get(d).is_none() {
        return false;
    }
    if let Some(x) = side.get_mut(a) {
        *x = lo;
    }
    if let Some(x) = side.get_mut(b) {
        *x = hi;
    }
    if let Some(x) = side.get_mut(d) {
        *x = ck;
    }
    true
}

/// Whether the whole record region is zero: the blank record.
fn blank(side: &[u32]) -> bool {
    let Some(w) = side.get(TREE_BASE..TREE_END) else { return false };
    for x in w {
        if *x != 0 {
            return false;
        }
    }
    true
}

/// Fill both copies with every field's value from `vals` (value and check word).
fn fill(side: &mut [u32], base: u64, vals: &[u64; N_FIELDS]) -> bool {
    for c in 0..2 {
        for i in 0..N_FIELDS {
            let v = match vals.get(i) {
                Some(v) => *v,
                None => 0,
            };
            if !put_field(side, base, c, i, v) {
                return false;
            }
        }
    }
    true
}

/// Format a fresh sidecar's tree record as the blank record (ALL ZERO). Called once, when the root pair is provided.
pub fn format(side: &mut [u32]) -> bool {
    match side.get_mut(TREE_BASE..TREE_END) {
        Some(w) => {
            for x in w {
                *x = 0;
            }
            true
        }
        None => false,
    }
}

/// The verified value of field `i`, WITHOUT writing (for a `&self` reader): the good copy's value, or a fault.
pub fn peek(side: &[u32], base: u64, i: usize) -> Result<TreeRead, TreeFault> {
    if side.len() < TREE_END || i >= N_FIELDS {
        return Err(TreeFault::Short);
    }
    // PLANT `plant_treerec_unchecked`: the field is trusted as written (no check word is looked at): a flipped bit is followed
    #[cfg(feature = "plant_treerec_unchecked")]
    {
        return Ok(TreeRead::Clean(words(side, 0, i).map(|(lo, hi, _)| join(lo, hi)).unwrap_or(0)));
    }
    #[cfg(not(feature = "plant_treerec_unchecked"))]
    {
        if blank(side) {
            return Ok(TreeRead::Clean(0));
        }
        match (field_ok(side, base, 0, i), field_ok(side, base, 1, i)) {
            (Some(a), Some(b)) if a == b => Ok(TreeRead::Clean(a)),
            (Some(a), None) | (None, Some(a)) => Ok(TreeRead::Healed(a)),
            _ => Err(TreeFault::Unrepairable),
        }
    }
}

/// The verified value of field `i`; a copy found bad is rewritten from the good one (the heal).
pub fn get(side: &mut [u32], base: u64, i: usize) -> Result<TreeRead, TreeFault> {
    let r = peek(side, base, i)?;
    if let TreeRead::Healed(v) = r {
        if !put_field(side, base, 0, i, v) || !put_field(side, base, 1, i, v) {
            return Err(TreeFault::Short);
        }
    }
    Ok(r)
}

/// Write field `i` in both copies. A blank record is first filled (every field zero, with its check word), so no field of a live record lacks a check word. Writing a field whose OTHER copy is unrepairable
/// is allowed: the write is the rebuild (both copies get the new value).
pub fn set(side: &mut [u32], base: u64, i: usize, v: u64) -> Result<(), TreeFault> {
    if side.len() < TREE_END || i >= N_FIELDS {
        return Err(TreeFault::Short);
    }
    if blank(side) && !fill(side, base, &[0u64; N_FIELDS]) {
        return Err(TreeFault::Short);
    }
    if put_field(side, base, 0, i, v) && put_field(side, base, 1, i, v) {
        Ok(())
    } else {
        Err(TreeFault::Short)
    }
}

/// TEST HOOK: flip bit `bit` (0..32) of tree word `i` (`0..2 * COPY_U32S`, copy A first) WITHOUT touching any check word, so the record and its check disagree on purpose.
pub fn corrupt(side: &mut [u32], i: usize, bit: u32) -> bool {
    match side.get_mut(TREE_BASE..).and_then(|s| s.get_mut(i)) {
        Some(x) => {
            *x ^= 1u32.wrapping_shl(bit & 31);
            true
        }
        None => false,
    }
}

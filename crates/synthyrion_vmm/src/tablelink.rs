// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE LINK RECORD: a table frame's membership and chain links live in its OWN sidecar frame (BYROOT-1, F28d, unit 1).**
//!
//! `AddressSpace` used to keep, per tree, three kernel-heap collections of frame numbers: `bases` (the tables), `supply` (donated frames waiting) and `supplied` (donated frames turned into tables or record frames).
//! They grew with the tree's table frames: object state in a kernel heap table. Each frame already has a SIDECAR frame carved with it (`TableMem::provide(table, sidecar)`); the guarded format
//! ([`synthyrion_kheal::GuardedView`]) uses only the first `N + 3` = 515 of its 1,024 `u32` words (512 check words, the parity word's two halves, the parity's check word). The words from [`LINK_BASE`] up
//! are free: the frame's own link record goes there.
//!
//! **A record is four `u64`s, each with its own check word, and every record is written TWICE** (copy A at [`LINK_BASE`], copy B [`COPY_U32S`] words above):
//! * `marker`: the frame's kind flags in the high byte ([`F_TABLE`], [`F_SUPPLY`], [`F_SUPPLIED`]) and the root of the tree that owns it in the low 48 bits (so "is this frame one of MY tables" is one read, O(1));
//! * `next_t`: the next frame of the tree's TABLE chain (0 ends it);
//! * `next_s`: the next frame of the tree's SUPPLY chain, or of its SUPPLIED chain, whichever the marker says (0 ends it);
//! * `side`: the model address of the frame's own SIDECAR frame as it was provided (0 = not recorded): what a legacy tree's teardown hands back, so no kernel list of sidecar frames is kept.
//!
//! **The integrity rule (the same bar as the rest of the sidecar): a flipped link bit is DETECTED, never followed.** Every read verifies each word of a copy against its check word
//! ([`synthyrion_kheal::check_word`], bound to the frame, the word and the copy). A copy that fails is repaired from the other copy (`Healed`); both copies bad, or both valid but different, is
//! [`LinkFault::Unrepairable`]: the caller CONTAINS (poisons the tree), exactly as for an unrepairable table word. A `&self` reader ([`peek`]) verifies and answers from the good copy without writing.
//! The guard's words (0..515) are never touched here, and the guard never reads these words (`GuardedView::open` splits the sidecar at `N` and reads `tail[0..3]` only).
//!
//! WCET: every function is a fixed number of check-word computations and word moves, no loop that depends on a value read from memory.
use synthyrion_kheal::check_word;

/// The first link word of copy A (`u32` index into the 1,024-word sidecar): past the guard's 515 words, with room for a 5-word gap kept zero.
pub const LINK_BASE: usize = 520;
/// `u32` words of one copy: four `u64`s (8) and four check words (4).
pub const LINK_COPY_U32S: usize = 12;
/// One copy's words, as the record code names them.
pub const COPY_U32S: usize = LINK_COPY_U32S;
/// One past the last link word (both copies).
pub const LINK_END: usize = LINK_BASE + 2 * COPY_U32S;
/// The sidecar every charged store gets (a 4 KiB frame).
pub const SIDECAR_U32S: usize = 1024;
const _: () = assert!(LINK_BASE >= 512 + 3 + 5 && LINK_END <= SIDECAR_U32S, "the link record sits past the guard's N+3 words and inside the sidecar frame");

/// The check domain of link words (a constant of its own: a table word's check can never validate a link word).
const LINK_DOMAIN: u64 = 0x4c49_4e4b_5441_424c;

/// Marker flag: the frame is one of its tree's page tables (it is on the table chain).
pub const F_TABLE: u64 = 1 << 56;
/// Marker flag: the frame is donated and WAITING in its tree's supply (not yet a table).
pub const F_SUPPLY: u64 = 1 << 57;
/// Marker flag: the frame was taken from the supply (a table, or a mapping-record frame) and is on the tree's SUPPLIED chain.
pub const F_SUPPLIED: u64 = 1 << 58;
/// The owner root occupies the low 48 bits of the marker.
pub const OWNER_MASK: u64 = (1 << 48) - 1;
/// The flag bits (the high byte).
pub const FLAG_MASK: u64 = 0xFF << 56;

/// One frame's link record.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Link {
    /// Kind flags (high byte) and owner root (low 48 bits); zero = the frame is on no chain of any tree.
    pub marker: u64,
    /// The next frame of the table chain.
    pub next_t: u64,
    /// The next frame of the supply or supplied chain.
    pub next_s: u64,
    /// The sidecar frame provided with this table frame (0 = none recorded).
    pub side: u64,
}

impl Link {
    /// The owner root recorded in the marker.
    pub fn owner(&self) -> u64 {
        self.marker & OWNER_MASK
    }
    /// Whether the marker carries `flag`.
    pub fn has(&self, flag: u64) -> bool {
        self.marker & flag != 0
    }
}

/// What a verified read found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LinkRead {
    /// Both copies verified and agree.
    Clean(Link),
    /// One copy was bad (or differed from a good one) and was rewritten from the other: the value is the good one.
    Healed(Link),
}

/// A link record that cannot be trusted: the caller must CONTAIN.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LinkFault {
    /// The sidecar is too short for a record (a window that hands out less than a frame).
    Short,
    /// Both copies fail, or both verify and disagree: there is nothing to rebuild from.
    Unrepairable,
}

/// The place of each check word: word `w` (0 marker, 1 next_t, 2 next_s, 3 side) of copy `c`. A table of exactly 2 x 4 entries: a copy or a word beyond it has NO place.
const PLACES: [[u64; 4]; 2] = [[0, 1, 2, 3], [4, 5, 6, 7]];

/// Where each copy starts in the sidecar (`u32` index): constants, so no address is computed from a runtime value.
const COPY_AT: [usize; 2] = [LINK_BASE, LINK_BASE + COPY_U32S];

/// The check word of word `w` of copy `c`, for the frame `base`; `None` beyond the 2 x 4 table (refused, never clamped to a wrong place).
fn sum(base: u64, c: usize, w: usize, value: u64) -> Option<u32> {
    let place = PLACES.get(c)?.get(w)?;
    Some(check_word(LINK_DOMAIN, base, *place, value))
}

fn lo_hi(v: u64) -> (u32, u32) {
    (v as u32, (v >> 32) as u32)
}

fn join(lo: u32, hi: u32) -> u64 {
    u64::from(lo) | (u64::from(hi) << 32)
}

/// The twelve words of copy `c` as written (`None`: the sidecar is too short or `c` is not a copy).
fn words(side: &[u32], c: usize) -> Option<[u32; COPY_U32S]> {
    let at = *COPY_AT.get(c)?;
    side.get(at..)?.get(..COPY_U32S)?.try_into().ok()
}

/// A copy's four values and its four check words, as stored.
fn decode(w: [u32; COPY_U32S]) -> (Link, [u32; 4]) {
    let [m0, m1, t0, t1, s0, s1, d0, d1, cm, ct, cs, cd] = w;
    (Link { marker: join(m0, m1), next_t: join(t0, t1), next_s: join(s0, s1), side: join(d0, d1) }, [cm, ct, cs, cd])
}

/// Copy `c` as written, `Some` only when every value of it verifies against its check word.
fn copy_ok(side: &[u32], base: u64, c: usize) -> Option<Link> {
    let (l, [cm, ct, cs, cd]) = decode(words(side, c)?);
    let ok = cm == sum(base, c, 0, l.marker)? && ct == sum(base, c, 1, l.next_t)? && cs == sum(base, c, 2, l.next_s)? && cd == sum(base, c, 3, l.side)?;
    ok.then_some(l)
}

fn put_copy(side: &mut [u32], base: u64, c: usize, l: Link) -> bool {
    let Some(&at) = COPY_AT.get(c) else { return false };
    let Some(dst) = side.get_mut(at..).and_then(|s| s.get_mut(..COPY_U32S)) else { return false };
    let (Some(cm), Some(ct), Some(cs), Some(cd)) = (sum(base, c, 0, l.marker), sum(base, c, 1, l.next_t), sum(base, c, 2, l.next_s), sum(base, c, 3, l.side)) else { return false };
    let ((m0, m1), (t0, t1), (s0, s1), (d0, d1)) = (lo_hi(l.marker), lo_hi(l.next_t), lo_hi(l.next_s), lo_hi(l.side));
    let image: [u32; COPY_U32S] = [m0, m1, t0, t1, s0, s1, d0, d1, cm, ct, cs, cd];
    for (x, v) in dst.iter_mut().zip(image.iter()) {
        *x = *v;
    }
    true
}

/// Write a record, both copies. `false` when the sidecar is too short. The BLANK record (no flags, no links) is written as ALL ZERO words: the canonical "never linked" state, so a frame that leaves every chain
/// (and one that is scrubbed at teardown) carries no nonzero check word in its sidecar.
pub fn write(side: &mut [u32], base: u64, l: Link) -> bool {
    if l == Link::default() {
        return match side.get_mut(LINK_BASE..LINK_END) {
            Some(w) => {
                for x in w {
                    *x = 0;
                }
                true
            }
            None => false,
        };
    }
    put_copy(side, base, 0, l) && put_copy(side, base, 1, l)
}

/// Format a fresh sidecar's link record as "on no chain": both copies valid and blank. Called once, when the pair is provided.
pub fn format(side: &mut [u32], base: u64) -> bool {
    write(side, base, Link::default())
}

/// The words of the link record (both copies): the bound of [`all_zero`]'s one loop.
const LINK_WORDS: usize = 24;
const _: () = assert!(LINK_WORDS == LINK_END - LINK_BASE, "LINK_WORDS is the whole link record");

/// Whether every word of `w` (the whole link record, `LINK_WORDS` words) is zero. A counted loop over a literal-const range, not `.iter().all(closure)`: a closure-taking adaptor cannot be costed by the WCET table (F29-MAP B2).
fn all_zero(w: &[u32]) -> bool {
    for i in 0..LINK_WORDS {
        match w.get(i) {
            Some(x) if *x != 0 => return false,
            _ => {}
        }
    }
    true
}

/// The verified record, WITHOUT writing (for a `&self` reader): the good copy's value, or a fault. A copy that is bad while the other is good is answered from the good one.
pub fn peek(side: &[u32], base: u64) -> Result<LinkRead, LinkFault> {
    if side.len() < LINK_END {
        return Err(LinkFault::Short);
    }
    // PLANT `plant_link_unchecked`: the record is trusted as written (no check word is looked at): a flipped link bit is followed
    #[cfg(feature = "plant_link_unchecked")]
    {
        return Ok(LinkRead::Clean(words(side, 0).map(|w| decode(w).0).unwrap_or_default()));
    }
    // a sidecar whose link words are ALL zero was never written (a frame no tree has linked): that is the blank record, not a fault. A live record is never all zero (its check words are not).
    #[cfg(not(feature = "plant_link_unchecked"))]
    if let Some(w) = side.get(LINK_BASE..LINK_END) {
        if all_zero(w) {
            return Ok(LinkRead::Clean(Link::default()));
        }
    }
    #[cfg(not(feature = "plant_link_unchecked"))]
    match (copy_ok(side, base, 0), copy_ok(side, base, 1)) {
        (Some(a), Some(b)) if a == b => Ok(LinkRead::Clean(a)),
        (Some(a), None) | (None, Some(a)) => Ok(LinkRead::Healed(a)),
        _ => Err(LinkFault::Unrepairable),
    }
}

/// The verified record; a copy found bad is rewritten from the good one (the heal). Both bad, or both good and different: [`LinkFault::Unrepairable`].
pub fn read(side: &mut [u32], base: u64) -> Result<LinkRead, LinkFault> {
    let r = peek(side, base)?;
    if let LinkRead::Healed(l) = r {
        if !write(side, base, l) {
            return Err(LinkFault::Short);
        }
    }
    Ok(r)
}

/// TEST HOOK: flip bit `bit` (0..32) of link word `i` (`0..2 * COPY_U32S`, copy A first) WITHOUT touching any check word, so the record and its check disagree on purpose.
pub fn corrupt(side: &mut [u32], i: usize, bit: u32) -> bool {
    match side.get_mut(LINK_BASE..).and_then(|s| s.get_mut(i)) {
        Some(x) => {
            *x ^= 1u32.wrapping_shl(bit & 31);
            true
        }
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sidecar() -> Vec<u32> {
        vec![0u32; SIDECAR_U32S]
    }

    #[test]
    fn a_formatted_record_is_blank_and_clean() {
        let mut s = sidecar();
        assert!(format(&mut s, 0x7000));
        assert_eq!(peek(&s, 0x7000), Ok(LinkRead::Clean(Link::default())));
        // the guard's words and the gap before the record are untouched
        assert!(s[..LINK_BASE].iter().all(|w| *w == 0));
        assert!(s[LINK_END..].iter().all(|w| *w == 0));
    }

    #[test]
    fn a_record_is_bound_to_its_frame() {
        let mut s = sidecar();
        write(&mut s, 0x7000, Link { marker: F_TABLE | 0x1_0000, next_t: 0x8000, next_s: 0, side: 0x9000 });
        assert_eq!(peek(&s, 0x9000), Err(LinkFault::Unrepairable), "a record copied under another frame's address does not verify");
    }
}

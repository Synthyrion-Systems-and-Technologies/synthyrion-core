// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE SHARED CRASH-CONSISTENT SLOT WRITE** (SLOT-WRITE-ATOMIC-1; used by the object headers, `objhdr.rs`, and the capability records, `cspace/framenodes.rs`).
//!
//! A slot is several words that must agree (data words, their check words, a parity word). A word-by-word rewrite that the memory refuses part-way leaves NEW data beside OLD check words:
//! more bad words than the one-word repair can fix, and the object would be condemned. So every update goes through a REDO JOURNAL, a block of words next to the slots it protects:
//!
//! 1. the NEW data words and the target's tag are written to the journal body;
//! 2. the journal's COMMIT word is written LAST. It is a single word (one atomic store) made of two check words over the body, the tag and the journal's own place, so a body that is not whole
//!    never gets a commit that vouches for it, and a commit never vouches for a body of another update;
//! 3. the slot is written from the data (re-sealed: check words and parity are computed again, not journaled);
//! 4. the commit word is cleared.
//!
//! A cut before (2) leaves the slot untouched: OLD (a stale body without a vouching commit is ignored). A cut after (2) is FINISHED by [`recover`], which redoes (3) and (4) from the committed
//! body: NEW. Either way the slot reads OLD or NEW, never a mix. `recover` runs first in every repair. One journal serves one update at a time (the kernel's updates are serial); the caller
//! passes the journal's address and a `redo` that rewrites the target slot from the data words.
//!
//! Journal layout (word offsets from `journal`): `0..n` the data words, `n` the target's tag, `n + 1` the commit word. `n` is fixed per user (13 for a header, 9 for a capability record).
use crate::objhdr::HdrMem;
use synthyrion_kheal::check_word;

/// The domain of the commit word's check words ("SJRN").
const DOM_SJRN: u64 = 0x534A_524E;

/// What the journaled write does to the TARGET slot between the journal and the clear (F29-CNODE: a trait with named implementors, not a `&mut dyn FnMut`, whose indirect call the WCET analyser cannot
/// cost; the table's `<T as TargetWrite>::write_target` row is the worst of the implementors, and `synthyrion_wcetan check` fails when one exists that the row lacks). `write_target` rewrites the target
/// slot from the data (re-sealing it) and answers whether the memory took every word.
pub(crate) trait TargetWrite {
    /// The memory the journal and the target live in.
    type M: HdrMem;
    fn write_target(&mut self, m: &mut Self::M) -> bool;
}

/// The default capacity (the object headers carry 14 data words (13 before WALK-RM-INTERLEAVE-1), the capability records 9): unchanged by the task pieces, which carry 40 and size their own journal (`write_atomic_n::<40>`),
/// so HEAP-C's frame layouts and census numbers are not touched by another client's size.
pub(crate) const MAX_DATA_WORDS: usize = 16;

fn fold<const N: usize>(data: &[u64], tag: u64) -> u64 {
    let mut f = tag.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    for i in 0..N {
        f = f.rotate_left(7) ^ data.get(i).copied().unwrap_or(0);
    }
    f
}

/// The commit word: two check words over the fold, bound to the journal's place and the target's tag; the top bit is set so a commit is never zero.
fn commit_word<const N: usize>(journal: u64, tag: u64, data: &[u64]) -> u64 {
    let f = fold::<N>(data, tag);
    let lo = check_word(DOM_SJRN, journal, tag, f);
    let hi = check_word(DOM_SJRN, journal, tag.wrapping_add(1 << 32), f.rotate_left(32));
    u64::from(lo) | (u64::from(hi) << 32) | (1u64 << 63)
}

/// What [`pending_n`] found in a journal.
pub(crate) enum Pending<const N: usize> {
    /// No committed update: nothing to redo (an empty journal, a body the memory would not give, or a commit that does not vouch for its body, which is cleared).
    None,
    /// A committed update whose target may be half written: `data` (the journal's body, `n` words, the rest zero) must be written to the target named by `tag`, then [`end`] called.
    Redo { tag: u64, data: [u64; N] },
}

/// **PHASE 1 of an atomic write: the journal.** The body, the tag and LAST the commit word. Once this returns `true` the update is decided: a stop anywhere after it is finished by the recovery.
/// `false` when the body is longer than `N` (nothing written) or the memory refused a word (no commit word was written, so the target is untouched and stays OLD).
pub(crate) fn begin_n<const N: usize, M: HdrMem>(m: &mut M, journal: u64, tag: u64, data: &[u64]) -> bool {
    let n = data.len();
    if n > N {
        return false;
    }
    let commit = commit_word::<N>(journal, tag, data);
    // a COUNTED range over the journal's capacity N (n <= N was checked above): the analyser proves the bound, no iterator length
    for i in 0..N {
        let Some(w) = data.get(i) else { break };
        if !m.wr(journal.saturating_add((i as u64).saturating_mul(8)), *w) {
            return false;
        }
    }
    if !m.wr(journal.saturating_add((n as u64).saturating_mul(8)), tag) {
        return false;
    }
    m.wr(journal.saturating_add((n as u64).saturating_add(1).saturating_mul(8)), commit)
}

/// **PHASE 3 of an atomic write (and the last step of a redo): clear the commit word** of a journal carrying `n` data words. The target is whole before this runs.
pub(crate) fn end<M: HdrMem>(m: &mut M, journal: u64, n: usize) -> bool {
    m.wr(journal.saturating_add((n as u64).saturating_add(1).saturating_mul(8)), 0)
}

/// **What the journal asks the recovery to do.** A commit word that vouches for its body is a decided update: its tag and body are returned for the caller to write to the target (then [`end`]).
/// A commit that does not vouch for its body is cleared (the target was never touched).
pub(crate) fn pending_n<const N: usize, M: HdrMem>(m: &mut M, journal: u64, n: usize) -> Pending<N> {
    if n > N {
        return Pending::None;
    }
    let Some(commit) = m.rd(journal.saturating_add((n as u64).saturating_add(1).saturating_mul(8))) else { return Pending::None };
    if commit == 0 {
        return Pending::None;
    }
    let mut data = [0u64; N];
    // a COUNTED range over the capacity N (n <= N was checked at the top): the analyser proves the bound
    for i in 0..N {
        if i >= n {
            break;
        }
        let Some(w) = m.rd(journal.saturating_add((i as u64).saturating_mul(8))) else { return Pending::None };
        if let Some(s) = data.get_mut(i) {
            *s = w;
        }
    }
    let Some(tag) = m.rd(journal.saturating_add((n as u64).saturating_mul(8))) else { return Pending::None };
    let body = data.get(..n).unwrap_or(&[]);
    if commit != commit_word::<N>(journal, tag, body) {
        // a commit that does not vouch for its body: the target was never touched; clear the leftover
        let _ = end(m, journal, n);
        return Pending::None;
    }
    Pending::Redo { tag, data }
}

/// Write `data` into the target through the journal at `journal`. `write_target` rewrites the target slot from the data (re-sealing it) and answers whether the memory took every word.
/// `false` when the memory refused any step (the slot is then OLD or recoverable to NEW; [`recover`] decides which).
pub(crate) fn write_atomic_n<const N: usize, T: TargetWrite>(m: &mut T::M, journal: u64, tag: u64, data: &[u64], write_target: &mut T) -> bool {
    let n = data.len();
    if n > N {
        return false;
    }
    // PLANT (feature `plant_slot_write_reordered`): the slot is rewritten BEFORE the journal exists, so a cut in the middle of the slot leaves new data beside old check words and NO journal to finish it
    #[cfg(feature = "plant_slot_write_reordered")]
    if !write_target.write_target(m) {
        return false;
    }
    if !begin_n::<N, T::M>(m, journal, tag, data) {
        return false;
    }
    #[cfg(not(feature = "plant_slot_write_reordered"))]
    if !write_target.write_target(m) {
        return false;
    }
    end(m, journal, n)
}

/// **THE FIRST HALF OF A RECOVERY** (F29-HEAL 2b-ii: replaces `recover` / `recover_n`, which took the redo as a callback; a callback is a dynamic call the WCET table cannot name, so the two clients now do the redo in their own body
/// and call [`end`] themselves): a journal whose commit vouches for its body gives `(tag, body)`, the body `n` words and the rest zero; the caller writes it to the target the tag names and then calls [`end`] with the
/// same `n`. `None`: nothing to redo (an empty journal, a body the memory would not give, or a commit that does not vouch for its body, which is cleared).
pub(crate) fn recover_begin<M: HdrMem>(m: &mut M, journal: u64, n: usize) -> Option<(u64, [u64; MAX_DATA_WORDS])> {
    // PLANT (feature `plant_slot_recovery_skipped`): nothing is recovered
    #[cfg(feature = "plant_slot_recovery_skipped")]
    {
        let _ = (&m, journal, n);
        return None;
    }
    #[cfg(not(feature = "plant_slot_recovery_skipped"))]
    {
        match pending_n::<MAX_DATA_WORDS, M>(m, journal, n) {
            Pending::None => None,
            Pending::Redo { tag, data } => Some((tag, data)),
        }
    }
}

/// Write `data` (at most [`MAX_DATA_WORDS`] words) through the journal at `journal`: the capacity every existing client (object headers, capability records) uses.
pub(crate) fn write_atomic<T: TargetWrite>(m: &mut T::M, journal: u64, tag: u64, data: &[u64], write_target: &mut T) -> bool {
    write_atomic_n::<MAX_DATA_WORDS, T>(m, journal, tag, data, write_target)
}

/// A closure as the target (tests only: no kernel path builds one, so the WCET row names the two kernel implementors only).
#[cfg(test)]
pub mod test_support {
    use super::TargetWrite;
    use crate::objhdr::HdrMem;
    use core::marker::PhantomData;

    pub struct FnTarget<M, F>(F, PhantomData<fn(&mut M)>);

    /// A closure as a target.
    pub fn fn_target<M: HdrMem, F: FnMut(&mut M) -> bool>(f: F) -> FnTarget<M, F> {
        FnTarget(f, PhantomData)
    }

    impl<M: HdrMem, F: FnMut(&mut M) -> bool> TargetWrite for FnTarget<M, F> {
        type M = M;
        fn write_target(&mut self, m: &mut M) -> bool {
            (self.0)(m)
        }
    }
}

#[cfg(test)]
mod capacity_tests {
    use super::test_support::fn_target;
    use super::*;

    struct Flat(std::collections::BTreeMap<u64, u64>);
    impl HdrMem for Flat {
        fn rd(&self, addr: u64) -> Option<u64> {
            Some(self.0.get(&addr).copied().unwrap_or(0))
        }
        fn wr(&mut self, addr: u64, v: u64) -> bool {
            self.0.insert(addr, v);
            true
        }
    }

    /// The ORIGINAL algorithm (main, before the per-client capacity), copied here as the reference.
    fn original_commit(journal: u64, tag: u64, data: &[u64]) -> u64 {
        let mut f = tag.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        for i in 0..16 {
            f = f.rotate_left(7) ^ data.get(i).copied().unwrap_or(0);
        }
        let lo = check_word(DOM_SJRN, journal, tag, f);
        let hi = check_word(DOM_SJRN, journal, tag.wrapping_add(1 << 32), f.rotate_left(32));
        u64::from(lo) | (u64::from(hi) << 32) | (1u64 << 63)
    }

    /// **The default journal is byte for byte the original at 13 and at 9 data words** (the object header and the capability record): for several bodies and tags the memory image `write_atomic`
    /// leaves (before the target write and its clear) is exactly the original algorithm's, so another client's capacity (the task pieces' 40) changes neither HEAP-C's journal regions nor its
    /// frame layouts. The default capacity, the header and record word counts are pinned to main's values.
    #[test]
    fn the_default_journal_is_byte_for_byte_the_original_for_headers_and_records() {
        assert_eq!(MAX_DATA_WORDS, 16, "the default capacity is main's");
        assert_eq!(crate::objhdr::DATA_WORDS, 14, "an object header's journal body is 14 words since WALK-RM-INTERLEAVE-1 (the removal cursor; main had 13): inside the default capacity of 16");
        assert_eq!(crate::cspace::caprec::DATA_WORDS, 9, "a capability record's journal body is main's 9 words");
        for (n, tag, journal) in [(14usize, 5u64, 0x1000u64), (9, 77, 0x2040), (14, 0, 0x8), (9, u64::MAX, 0xF000)] {
            let data: Vec<u64> = (0..n as u64).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xABCD).collect();
            let mut m = Flat(Default::default());
            let seen = std::cell::RefCell::new(Vec::new());
            assert!(write_atomic(&mut m, journal, tag, &data, &mut fn_target(|mm: &mut Flat| {
                // the journal body, the tag and the commit word are all in place BEFORE the target is written
                let mut img = Vec::new();
                for i in 0..=(n as u64 + 1) {
                    img.push(mm.rd(journal + i * 8).unwrap());
                }
                *seen.borrow_mut() = img;
                true
            })));
            let img = seen.borrow().clone();
            assert_eq!(&img[..n], &data[..], "n = {n}: the body");
            assert_eq!(img[n], tag, "n = {n}: the tag");
            assert_eq!(img[n + 1], original_commit(journal, tag, &data), "n = {n}: the commit word is the original algorithm's");
            assert_eq!(m.rd(journal + (n as u64 + 1) * 8), Some(0), "the commit is cleared at the end");
        }
    }

    /// A journal sized for a larger client refuses one word more and leaves the default capacity alone: `write_atomic_n::<40>` carries 40 words and refuses 41; the default refuses 17.
    #[test]
    fn a_per_client_capacity_refuses_one_word_more_and_the_default_still_refuses_seventeen() {
        let mut m = Flat(Default::default());
        assert!(write_atomic_n::<40, _>(&mut m, 0x100, 1, &[3u64; 40], &mut fn_target(|_: &mut Flat| true)));
        let mut m = Flat(Default::default());
        assert!(!write_atomic_n::<40, _>(&mut m, 0x100, 1, &[3u64; 41], &mut fn_target(|_: &mut Flat| true)));
        assert!(m.0.is_empty(), "nothing written for a 41-word body");
        assert!(!write_atomic(&mut m, 0x100, 1, &[3u64; 17], &mut fn_target(|_: &mut Flat| true)), "the default capacity is unchanged");
        assert!(m.0.is_empty());
    }
}

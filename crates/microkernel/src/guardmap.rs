// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELF-HEAL, the two-copy record table (L5-PREFREEZE-1, T2.11): a `BTreeMap<u64, T>` look-alike whose every record has a WORKING copy (the `T` the code uses) and a GUARDED
//! copy (`synthyrion_kheal` words, each with a check word, plus one parity word) that must agree. It serves the capability records (`cspace/capguard.rs`), the object headers and the
//! scheduling contexts (`objects/objguard.rs`).
//!
//! * A record is a `Rec`: up to eight scalar words, and optionally a CHILD LIST (a `Vec<u64>`). The guarded copy of the scalars is `Guarded<10>` (the eight words, the child count,
//!   an XOR fold of the child ids); the guarded copy of the child list is a `GuardedVec` of the ids themselves, so the child list's CONTENT is checked on every read, not only
//!   by the scrubber.
//! * CHECK ON EVERY READ: `get` / `get_mut` / `remove` compare the working copy with the guarded words (word equality, no CRC). A mismatch FAILS CLOSED (the record reads as
//!   absent) and the map is marked suspect and remembers the id so the next scrub step heals it first. A mutation re-seals the guarded copy when its guard is dropped.
//! * REPAIR (`heal_entry`): a guarded copy repairs itself from its parity when exactly one of its words is bad; a working copy that differs from a guarded copy that verifies is
//!   restored from it; a guarded copy with several bad words is rebuilt from the working copy ONLY if the working copy agrees with every guarded word that still verifies; a
//!   verified guarded word that disagrees with the working copy while another guarded word is bad is two faults: `Conflict`, and the caller CONTAINS. A child list that no
//!   guarded copy can settle is rebuilt from the children's own parent words (`heal_children_from_mirror`).
//!
//! NOT cryptography: equality and CRC-32C detect accidents. The sealed capabilities (`synthyrion_capauth`) are the defence against a deliberate writer.
#![allow(dead_code)] // the guarded map keeps its full interface; the object headers (its first user of the children list) moved to header frames (objects/objtab.rs)
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use synthyrion_kheal::{Guarded, GuardedVec};
use core::cell::Cell;

/// Words of the scalar guard: eight scalar words, the child count, the child fold.
pub(crate) const GUARD_WORDS: usize = 10;
pub(crate) const W_COUNT: usize = 8;
pub(crate) const W_FOLD: usize = 9;

/// A record the table can guard.
pub(crate) trait Rec: Clone {
    /// The `domain` of this record type's check words.
    const DOMAIN: u64;
    /// Which scalar word holds the id of the record's parent (0 = none); `usize::MAX` if the type has no parent link.
    const PARENT_WORD: usize;
    /// The eight scalar words (unused words are 0).
    fn scalars(&self) -> [u64; 8];
    /// Restore the scalar fields from eight words; `false` (and nothing changed) if a word is not a legal value of its field.
    fn set_scalars(&mut self, w: &[u64; 8]) -> bool;
    /// The child list (empty for a type without one).
    fn children(&self) -> &[u64];
    /// Replace the child list with `c`. `false`, and nothing changed, when the record cannot hold it (a fixed-size child list, as a scheduling context's refill array,
    /// REFUSES a longer list rather than dropping entries) or the type has no child list.
    fn set_children(&mut self, c: &[u64]) -> bool;
}

pub(crate) fn mix(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

/// Order-independent fold of a child list (XOR of a mix of each id). WCET: one step per child.
pub(crate) fn fold(children: &[u64]) -> u64 {
    let mut f = 0u64;
    let mut i = 0;
    while i < children.len() {
        f ^= mix(children.get(i).copied().unwrap_or(0));
        i += 1;
    }
    f
}

pub(crate) fn gwords<T: Rec>(t: &T) -> [u64; GUARD_WORDS] {
    let s = t.scalars();
    let c = t.children();
    [s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], c.len() as u64, fold(c)]
}

/// Re-seal the guarded copies `g` and `cg` of record `key` from its working copy `node` (after a mutation).
pub(crate) fn parts_reseal<T: Rec>(node: &T, g: &mut Guarded<GUARD_WORDS>, cg: &mut GuardedVec, key: u64) {
    let s = node.scalars();
    for (i, v) in s.iter().enumerate() {
        if g.raw(i) != Some(*v) {
            let _ = g.set(i, *v);
        }
    }
    if !parts_children_agree(node, cg) {
        let c = node.children();
        let _ = key; // the child guard keeps the domain and key it was made with
        cg.reload(c);
        let (n, f) = (c.len() as u64, fold(c));
        let _ = g.set(W_COUNT, n);
        let _ = g.set(W_FOLD, f);
    }
}

/// Whether the child list of `node` still disagrees with its guards.
pub(crate) fn parts_children_bad<T: Rec>(node: &T, g: &Guarded<GUARD_WORDS>, cg: &GuardedVec) -> bool {
    !parts_children_agree(node, cg) || g.raw(W_COUNT) != Some(node.children().len() as u64) || g.raw(W_FOLD) != Some(fold(node.children()))
}

#[derive(Clone, Debug)]
pub(crate) struct Entry<T: Rec> {
    pub(crate) node: T,
    pub(crate) g: Guarded<GUARD_WORDS>,
    pub(crate) cg: GuardedVec,
}

/// The child list of `node` agrees with its content guard `cg` (length and every id).
pub(crate) fn parts_children_agree<T: Rec>(node: &T, cg: &GuardedVec) -> bool {
    let c = node.children();
    if c.len() != cg.len() {
        return false;
    }
    let mut i = 0;
    while i < c.len() {
        if cg.raw(i) != c.get(i).copied() {
            return false;
        }
        i += 1;
    }
    true
}

/// The working copy `node` agrees with both guarded copies (scalar words, child count, child content). One test for a record held in a `GMap` and for one assembled from a frame (`framemap.rs`).
pub(crate) fn parts_consistent<T: Rec>(node: &T, g: &Guarded<GUARD_WORDS>, cg: &GuardedVec) -> bool {
    let s = node.scalars();
    let mut i = 0;
    while i < 8 {
        if g.raw(i) != s.get(i).copied() {
            return false;
        }
        i += 1;
    }
    g.raw(W_COUNT) == Some(node.children().len() as u64) && parts_children_agree(node, cg)
}

impl<T: Rec> Entry<T> {
    pub(crate) fn new(id: u64, node: T) -> Self {
        let g = Guarded::from_words(T::DOMAIN, id, gwords(&node));
        let cg = GuardedVec::from_words(T::DOMAIN ^ 0x4348, id, node.children().to_vec());
        Entry { node, g, cg }
    }

    /// The working copy agrees with both guarded copies (scalar words, child count, child content).
    pub(crate) fn consistent(&self) -> bool {
        parts_consistent(&self.node, &self.g, &self.cg)
    }

    /// Scalar word `k`: from the working copy if it checks, else from the guarded copy if that word verifies.
    pub(crate) fn scalar_word(&self, k: usize) -> Option<u64> {
        if self.consistent() {
            self.node.scalars().get(k).copied()
        } else if self.g.word_ok(k) {
            self.g.raw(k)
        } else {
            None
        }
    }

    /// Whether the child list still disagrees with its guards (after `heal`).
    pub(crate) fn children_bad(&self) -> bool {
        parts_children_bad(&self.node, &self.g, &self.cg)
    }

    /// Re-seal the guarded copies from the working copy after a mutation (what dropping a `GMut` does).
    pub(crate) fn reseal(&mut self, key: u64) {
        parts_reseal(&self.node, &mut self.g, &mut self.cg, key);
    }

    /// Rebuild the child list from `mirror` (the children's own parent words, sorted) and re-seal the guards, IF the mirror agrees with at least one verified guarded description of the
    /// list (the count and fold, or the content guard). `false` (nothing changed) otherwise.
    pub(crate) fn heal_from_mirror(&mut self, id: u64, mirror: &[u64]) -> bool {
        let e = self;
        let by_summary = e.g.word_ok(W_COUNT) && e.g.word_ok(W_FOLD) && e.g.raw(W_COUNT) == Some(mirror.len() as u64) && e.g.raw(W_FOLD) == Some(fold(mirror));
        let by_content = e.cg.len() == mirror.len() && (0..e.cg.len()).all(|i| e.cg.word_ok(i) && e.cg.raw(i) == mirror.get(i).copied());
        if !(by_summary || by_content) {
            return false;
        }
        if !e.node.set_children(mirror) {
            return false;
        }
        e.g = Guarded::from_words(T::DOMAIN, id, gwords(&e.node));
        e.cg.reload(e.node.children());
        true
    }

    /// **Verify and repair this record** (module doc): the body of `GMap::heal_entry`, shared with the frame-held table.
    pub(crate) fn heal(&mut self, id: u64) -> RecHeal {
        heal_parts(&mut self.node, &mut self.g, &mut self.cg, id)
    }
}

/// The child guard of a record, as `heal_parts` uses it: a heap `GuardedVec` (the object-header maps) or the fixed `GuardedArr` (the frame tables). One repair body for both.
pub(crate) trait KidGuard {
    fn scrub_all(&mut self) -> synthyrion_kheal::ScrubStats;
    fn len(&self) -> usize;
    fn word_ok(&self, i: usize) -> bool;
    fn parity_ok(&self) -> bool;
    fn raw(&self, i: usize) -> Option<u64>;
    fn raw_words(&self) -> &[u64];
    /// Re-seal in place to hold `words` under a fresh domain and key; `false` when the guard cannot hold the list (nothing changed).
    fn reseal_as(&mut self, domain: u64, key: u64, words: &[u64]) -> bool;
}

impl KidGuard for GuardedVec {
    fn scrub_all(&mut self) -> synthyrion_kheal::ScrubStats {
        GuardedVec::scrub_all(self)
    }
    fn len(&self) -> usize {
        GuardedVec::len(self)
    }
    fn word_ok(&self, i: usize) -> bool {
        GuardedVec::word_ok(self, i)
    }
    fn parity_ok(&self) -> bool {
        GuardedVec::parity_ok(self)
    }
    fn raw(&self, i: usize) -> Option<u64> {
        GuardedVec::raw(self, i)
    }
    fn raw_words(&self) -> &[u64] {
        GuardedVec::raw_words(self)
    }
    fn reseal_as(&mut self, domain: u64, key: u64, words: &[u64]) -> bool {
        self.reload_as(domain, key, words);
        true
    }
}

impl<const N: usize> KidGuard for synthyrion_kheal::GuardedArr<N> {
    fn scrub_all(&mut self) -> synthyrion_kheal::ScrubStats {
        synthyrion_kheal::GuardedArr::scrub_all(self)
    }
    fn len(&self) -> usize {
        synthyrion_kheal::GuardedArr::len(self)
    }
    fn word_ok(&self, i: usize) -> bool {
        synthyrion_kheal::GuardedArr::word_ok(self, i)
    }
    fn parity_ok(&self) -> bool {
        synthyrion_kheal::GuardedArr::parity_ok(self)
    }
    fn raw(&self, i: usize) -> Option<u64> {
        synthyrion_kheal::GuardedArr::raw(self, i)
    }
    fn raw_words(&self) -> &[u64] {
        synthyrion_kheal::GuardedArr::raw_words(self)
    }
    fn reseal_as(&mut self, domain: u64, key: u64, words: &[u64]) -> bool {
        self.reload_as(domain, key, words).is_ok()
    }
}

/// [`parts_children_agree`] over any [`KidGuard`] (the repair's own copy, so the shared `GMap` read path keeps its one non-generic body): the child list of `node` agrees with `cg` in length and every id.
fn kids_agree<T: Rec, C: KidGuard>(node: &T, cg: &C) -> bool {
    let c = node.children();
    if c.len() != cg.len() {
        return false;
    }
    let mut i = 0;
    while i < c.len() {
        if cg.raw(i) != c.get(i).copied() {
            return false;
        }
        i += 1;
    }
    true
}

/// **Verify and repair one record given as its three parts** (the working copy and the two guarded copies): `Entry::heal`, and the frame-held table's repair, which holds the working copy
/// as words in a frame and the guards in its index, so no `Entry` is ever assembled (and no placeholder guard is built and dropped).
pub(crate) fn heal_parts<T: Rec, C: KidGuard>(node: &mut T, g: &mut Guarded<GUARD_WORDS>, cg: &mut C, id: u64) -> RecHeal {
    let st = g.scrub_all();
    let cst = cg.scrub_all();
    let repaired_guard = st.repaired > 0 || cst.repaired > 0;
    let g_ok = st.unrepairable == 0 && (0..GUARD_WORDS).all(|i| g.word_ok(i)) && g.parity_ok();
    let cg_ok = cst.unrepairable == 0 && (0..cg.len()).all(|i| cg.word_ok(i)) && cg.parity_ok();
    let mut how = if repaired_guard { RecHeal::RepairedGuard } else { RecHeal::Clean };
    // ── the scalar words ──
    let w = gwords(&*node);
    if g_ok {
        let scalar_differs = (0..8).any(|i| g.raw(i) != w.get(i).copied());
        if scalar_differs {
            let gw: [u64; 8] = core::array::from_fn(|i| g.raw(i).unwrap_or(0));
            if !node.set_scalars(&gw) {
                return RecHeal::Conflict;
            }
            #[cfg(feature = "plant_cap_restore_wrong")]
            {
                let mut bad = gw;
                bad[2] ^= 1;
                let _ = node.set_scalars(&bad);
            }
            how = RecHeal::RestoredWorking;
        }
    } else {
        // several bad guarded words: only the working copy can rebuild them, and only if it agrees with every one that still verifies
        for (i, wi) in w.iter().enumerate().take(8) {
            if g.word_ok(i) && g.raw(i) != Some(*wi) {
                return RecHeal::Conflict;
            }
        }
        *g = Guarded::from_words(T::DOMAIN, id, gwords(&*node));
        how = RecHeal::ResealedGuard;
    }
    // ── the child list ──
    if !kids_agree(&*node, &*cg) {
        if cg_ok {
            if node.set_children(cg.raw_words()) {
                how = RecHeal::RestoredWorking;
            } else {
                return RecHeal::Conflict; // the verified guarded list does not fit the record: two faults' worth of disagreement, CONTAIN
            }
        } else if node.children().len() == cg.len() && (0..cg.len()).all(|i| !cg.word_ok(i) || cg.raw(i) == node.children().get(i).copied()) {
            if !cg.reseal_as(T::DOMAIN ^ 0x4348, id, node.children()) {
                return RecHeal::Conflict;
            }
            how = RecHeal::ResealedGuard;
        }
        // else: left for the mirror (`children_bad`)
    } else if !cg_ok {
        if !cg.reseal_as(T::DOMAIN ^ 0x4348, id, node.children()) {
            return RecHeal::Conflict;
        }
        if how == RecHeal::Clean {
            how = RecHeal::ResealedGuard;
        }
    }
    // the scalar guard's count and fold must describe the (now settled) child list
    if kids_agree(&*node, &*cg) && g_ok {
        let c = node.children();
        if g.raw(W_COUNT) != Some(c.len() as u64) || g.raw(W_FOLD) != Some(fold(c)) {
            // the child list is settled by the content guard; the scalar guard's summary is the stale one
            *g = Guarded::from_words(T::DOMAIN, id, gwords(&*node));
            if how == RecHeal::Clean {
                how = RecHeal::RepairedGuard;
            }
        }
    }
    how
}

/// What `heal_entry` did to one record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum RecHeal {
    Missing,
    Clean,
    /// A guarded copy had one bad word, rebuilt from its parity; the working copy was right.
    RepairedGuard,
    /// The working copy was wrong and was restored from a guarded copy that verifies.
    RestoredWorking,
    /// A guarded copy had several bad words; the working copy agreed with every one that verified, so it was rebuilt from the working copy.
    ResealedGuard,
    /// A verified guarded word and the working copy disagree while another guarded word is bad: two faults. CONTAIN (or try the mirror for a child list).
    Conflict,
}

/// A `BTreeMap<u64, T>` look-alike that checks on every read (module doc).
#[derive(Clone, Debug)]
pub(crate) struct GMap<T: Rec> {
    m: BTreeMap<u64, Entry<T>>,
    /// Reads that found a record that disagrees with its guarded copy.
    pub(crate) faults: Cell<u64>,
    pub(crate) suspect: Cell<bool>,
    last_bad: Cell<u64>,
}

impl<T: Rec> Default for GMap<T> {
    fn default() -> Self {
        GMap { m: BTreeMap::new(), faults: Cell::new(0), suspect: Cell::new(false), last_bad: Cell::new(0) }
    }
}

impl<T: Rec> GMap<T> {
    fn note(&self, id: u64) {
        self.faults.set(self.faults.get().saturating_add(1));
        self.suspect.set(true);
        self.last_bad.set(id);
    }

    /// The id of the most recent record a read found bad, once (0 when none).
    pub(crate) fn take_last_bad(&self) -> u64 {
        self.last_bad.replace(0)
    }

    pub(crate) fn clear_suspect(&self) {
        self.suspect.set(false);
    }

    pub(crate) fn insert(&mut self, id: u64, node: T) {
        self.m.insert(id, Entry::new(id, node));
    }

    fn checks(&self, e: &Entry<T>) -> bool {
        #[cfg(feature = "plant_cap_read_unchecked")]
        return true;
        #[cfg(not(feature = "plant_cap_read_unchecked"))]
        e.consistent()
    }

    /// CHECK ON READ: the record, or `None` when it is absent OR disagrees with its guarded copy (fail closed, and the map is marked suspect).
    pub(crate) fn get(&self, id: &u64) -> Option<&T> {
        let e = self.m.get(id)?;
        if !self.checks(e) {
            self.note(*id);
            return None;
        }
        Some(&e.node)
    }

    /// CHECK ON READ for a mutation: the record, which re-seals its guarded copy when the guard is dropped.
    pub(crate) fn get_mut(&mut self, id: &u64) -> Option<GMut<'_, T>> {
        let ok = self.m.get(id).map(|e| self.checks(e))?;
        if !ok {
            self.note(*id);
            return None;
        }
        let key = *id;
        let e = self.m.get_mut(id)?;
        Some(GMut { e, key })
    }

    /// Remove and return a record that checks. A record that does not stays (for `heal_entry` / containment, which must not unlink through fields it cannot trust).
    pub(crate) fn remove(&mut self, id: &u64) -> Option<T> {
        let ok = self.m.get(id).map(|e| self.checks(e))?;
        if !ok {
            self.note(*id);
            return None;
        }
        self.m.remove(id).map(|e| e.node)
    }

    /// Remove a record WITHOUT checking it (containment only).
    pub(crate) fn remove_unchecked(&mut self, id: &u64) -> bool {
        self.m.remove(id).is_some()
    }

    pub(crate) fn contains_key(&self, id: &u64) -> bool {
        self.m.contains_key(id)
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.m.len()
    }

    /// The smallest id above `after` (the scrubber's cursor).
    pub(crate) fn next_id(&self, after: u64) -> Option<u64> {
        self.m.range((core::ops::Bound::Excluded(after), core::ops::Bound::Unbounded)).next().map(|(k, _)| *k)
    }

    /// Scalar word `k` of record `id`: from the working copy if it checks, else from the guarded copy if that word verifies.
    pub(crate) fn scalar_word(&self, id: u64, k: usize) -> Option<u64> {
        self.m.get(&id)?.scalar_word(k)
    }

    /// Every record whose scalar word `k` is `value` (a checking record by its working copy, a bad one by its guarded word if that verifies), ascending.
    pub(crate) fn members_where(&self, k: usize, value: u64) -> Vec<u64> {
        self.m
            .iter()
            .filter(|(_, e)| if e.consistent() { e.node.scalars().get(k).copied() == Some(value) } else { e.g.word_ok(k) && e.g.raw(k) == Some(value) })
            .map(|(id, _)| *id)
            .collect()
    }

    /// Every checking record whose child list names `x`, plus the record `x` itself names as its parent.
    pub(crate) fn parents_of_any(&self, x: u64) -> Vec<u64> {
        let mut v: Vec<u64> = self.m.iter().filter(|(_, e)| e.consistent() && e.node.children().contains(&x)).map(|(id, _)| *id).collect();
        if T::PARENT_WORD != usize::MAX {
            if let Some(p) = self.scalar_word(x, T::PARENT_WORD).filter(|p| *p != 0) {
                if !v.contains(&p) {
                    v.push(p);
                }
            }
        }
        v
    }

    /// Verify and repair one record (module doc). A child list that no guarded copy can settle is left for `heal_children_from_mirror`; `children_bad` says whether it needs it.
    pub(crate) fn heal_entry(&mut self, id: u64) -> RecHeal {
        let Some(e) = self.m.get_mut(&id) else { return RecHeal::Missing };
        e.heal(id)
    }

    /// Whether the child list of `id` still disagrees with its guards (after `heal_entry`). `false` for an absent record.
    pub(crate) fn children_bad(&self, id: u64) -> bool {
        match self.m.get(&id) {
            Some(e) => e.children_bad(),
            None => false,
        }
    }

    /// Rebuild the child list of `id` from the children's own parent words and re-seal the guards, IF the mirror agrees with at least one verified guarded description of the
    /// list (the count and fold, or the content guard). `false` (nothing changed) otherwise: two independent faults, the caller contains.
    pub(crate) fn heal_children_from_mirror(&mut self, id: u64) -> bool {
        if T::PARENT_WORD == usize::MAX {
            return false;
        }
        let mut mirror = self.members_where(T::PARENT_WORD, id);
        mirror.sort_unstable();
        let Some(e) = self.m.get_mut(&id) else { return false };
        e.heal_from_mirror(id, &mirror)
    }

    /// TEST HOOK: flip a bit of the WORKING copy's packed word `word` (0..=7 the scalar words, 8 a child id), by editing the field it encodes. A flip the field cannot hold
    /// (an out-of-range `ObjKind`, a right no bit occupies) is refused.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_working(&mut self, id: u64, word: usize, bit: u32) -> bool {
        let Some(e) = self.m.get_mut(&id) else { return false };
        flip_working(&mut e.node, word, bit)
    }

    /// TEST HOOK: flip a bit of a stored field of the scalar GUARD.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_guard(&mut self, id: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        self.m.get_mut(&id).is_some_and(|e| e.g.inject(t, bit))
    }

    /// TEST HOOK: flip a bit of a stored field of the child-list GUARD.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_children_guard(&mut self, id: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        self.m.get_mut(&id).is_some_and(|e| e.cg.inject(t, bit))
    }
}

/// TEST HOOK: flip a bit of a record's WORKING copy (see `GMap::inject_working`); shared with the frame-held table.
#[cfg(feature = "fault_injection")]
pub(crate) fn flip_working<T: Rec>(node: &mut T, word: usize, bit: u32) -> bool {
    let b = 1u64 << (bit % 64);
    if word < 8 {
        let mut w = node.scalars();
        w[word] ^= b;
        let mut t = node.clone();
        if !t.set_scalars(&w) || t.scalars() != w {
            return false;
        }
        *node = t;
        return true;
    }
    let mut c = node.children().to_vec();
    match c.first_mut() {
        Some(x) => *x ^= b,
        None => c.push(b),
    }
    node.set_children(&c)
}

/// A mutable reference to a record that has checked; dropping it re-seals the guarded copies from the working copy.
pub(crate) struct GMut<'a, T: Rec> {
    e: &'a mut Entry<T>,
    key: u64,
}

impl<T: Rec> core::ops::Deref for GMut<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.e.node
    }
}

impl<T: Rec> core::ops::DerefMut for GMut<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.e.node
    }
}

impl<T: Rec> Drop for GMut<'_, T> {
    fn drop(&mut self) {
        self.e.reseal(self.key);
    }
}

impl<'a, T: Rec> IntoIterator for &'a GMap<T> {
    type Item = (&'a u64, &'a T);
    type IntoIter = core::iter::Map<alloc::collections::btree_map::Iter<'a, u64, Entry<T>>, fn((&'a u64, &'a Entry<T>)) -> (&'a u64, &'a T)>;
    fn into_iter(self) -> Self::IntoIter {
        fn pick<'b, U: Rec>((k, e): (&'b u64, &'b Entry<U>)) -> (&'b u64, &'b U) {
            (k, &e.node)
        }
        self.m.iter().map(pick::<T> as fn((&'a u64, &'a Entry<T>)) -> (&'a u64, &'a T))
    }
}

impl<T: Rec> GMap<T> {
    /// Apply `f` to every record that checks (a bad one is skipped, marked suspect, and left for the scrubber), re-sealing each. No allocation.
    // The only user was the aligned window's per-context refill sweep in `sched_context_advance`; the sporadic refill queue (F10 MCS 3/n) compares its stamps with the clock instead, so
    // nothing sweeps the table now. Kept (not deleted): it is the map's one whole-table mutation that re-seals every record it touches.
    #[allow(dead_code)]
    pub(crate) fn for_each_mut(&mut self, mut f: impl FnMut(&mut T)) {
        let mut bad = 0u64;
        for (id, e) in self.m.iter_mut() {
            if !e.consistent() {
                bad = *id;
                continue;
            }
            let mut g = GMut { e, key: *id };
            f(&mut g);
        }
        if bad != 0 {
            self.note(bad);
        }
    }
}

/// A small two-copy array of words: a WORKING `Vec<u64>` and a `GuardedVec` that must agree. The task roots (one word), the region bookkeeping (a sorted id list) and the
/// destruction work items (three words) are built on it. Same rules as a `GMap` record: compare on every read, repair from a guard that verifies, rebuild the guard from
/// the working copy only if it agrees with every guarded word that still verifies, otherwise `Conflict`.
#[derive(Clone, Debug)]
pub(crate) struct Dual {
    pub(crate) w: Vec<u64>,
    g: GuardedVec,
    domain: u64,
    key: u64,
}

impl Dual {
    pub(crate) fn new(domain: u64, key: u64, w: Vec<u64>) -> Self {
        let g = GuardedVec::from_words(domain, key, w.clone());
        Dual { w, g, domain, key }
    }

    /// The two copies agree word for word (O(n), no CRC).
    pub(crate) fn agrees(&self) -> bool {
        if self.w.len() != self.g.len() {
            return false;
        }
        let mut i = 0;
        while i < self.w.len() {
            if self.g.raw(i) != self.w.get(i).copied() {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Re-seal the guarded copy from the working copy (after the working copy was changed on purpose).
    pub(crate) fn reseal(&mut self) {
        self.g = GuardedVec::from_words(self.domain, self.key, self.w.clone());
    }

    pub(crate) fn heal(&mut self) -> RecHeal {
        let st = self.g.scrub_all();
        let g_ok = st.unrepairable == 0 && (0..self.g.len()).all(|i| self.g.word_ok(i)) && self.g.parity_ok();
        if g_ok {
            if self.agrees() {
                return if st.repaired > 0 { RecHeal::RepairedGuard } else { RecHeal::Clean };
            }
            self.w = (0..self.g.len()).map(|i| self.g.raw(i).unwrap_or(0)).collect();
            return RecHeal::RestoredWorking;
        }
        if self.w.len() != self.g.len() || (0..self.g.len()).any(|i| self.g.word_ok(i) && self.g.raw(i) != self.w.get(i).copied()) {
            return RecHeal::Conflict;
        }
        self.reseal();
        RecHeal::ResealedGuard
    }

    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_working(&mut self, idx: usize, bit: u32) -> bool {
        match self.w.get_mut(idx) {
            Some(x) => {
                *x ^= 1u64 << (bit % 64);
                true
            }
            None => false,
        }
    }

    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_guard(&mut self, t: synthyrion_kheal::Target, bit: u32) -> bool {
        self.g.inject(t, bit)
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE FRAME TABLE (F29 map_frame, unit U-B): one fixed-size entry per frame of the arena, indexed by the frame's number.**
//!
//! What the kernel knows about a frame used to live in two ordered maps keyed by address (`frame_refs`: how many PTEs point at it) and a set of object ids
//! (`frozen`), so every lookup was a search whose cost grew with the number of frames in play. A WCET bound that depends on how much memory is mapped is
//! a bound the kernel cannot state. The arena is a fixed set of frames the kernel owns, so a table of one entry per frame needs no cap on anything the
//! kernel can do: its size IS the memory that exists (MAPFRAME-NO-CAPS-1, option (b)). Every lookup here is one index: no search, no loop, no allocation.
//!
//! **Entry layout: 5 words (40 B), the layout agreed with the scheduling-state lane (U-C):**
//!
//! | word | holds | owner |
//! |------|-------|-------|
//! | w0 | low 32 bits: references (PTEs pointing at the frame); high 32 bits: mappings recorded against the frame | refs: this unit; mappings: U-C |
//! | w1 | the id of the frame object that owns the frame (plus one; 0 = none): written ONLY for the capability-less frame object a table frame's sidecar is (RECLAIM-SIDECAR-1), checked before use | RECLAIM-SIDECAR-1 (U-C reserved it) |
//! | w2 | head of the frame's mapping chain (a mapping-record id) | U-C |
//! | w3 | low 32 bits: live writable mappings; high 32 bits: live executable mappings | U-C |
//! | w4 | low 32 bits: flags (bit 0 = FROZEN, bit 1 = HEADER FRAME: HEAP-C unit 2a); high 32 bits spare | flags: this unit (bit 1: HEAP-C) |
//!
//! The words U-C owns are reserved and zero here: this unit never reads or writes them, and an accessor that touched one would be a second writer of a word
//! somebody else owns. A frame object that spans several frames (a 2 MiB or 1 GiB frame) keeps its per-object state on the entry of its FIRST frame.
//!
//! The table is a `Vec` sized once, when the arena is built; nothing grows it afterwards. An address outside the arena (or not frame-aligned) has no entry:
//! every read of it answers "nothing recorded" and every write is refused, which is exactly what the map it replaces did for a frame it had never been told of.
use crate::space::{FRAME_ARENA_BASE, FRAME_SIZE};
use alloc::vec::Vec;

/// Words of one entry (40 B).
pub(crate) const ENTRY_WORDS: usize = 5;
/// w0: the mask of the reference count (the low 32 bits).
const REFS_MASK: u64 = 0xFFFF_FFFF;
/// w4: the FROZEN flag (the frame object lost its write right; set by `freeze_frame`, cleared when the object is deleted).
const F_FROZEN: u64 = 1;
/// w4: the HEADER-FRAME flag (HEAP-C unit 2a): the frame is one of the object-header frames (`objhdr.rs`). An object id carries the locator of its header (`objstore.rs`), so a lookup reads the
/// frame the id names; it reads it ONLY when this kernel-held flag says the frame is a header frame now. A frame that was a header frame and went back to its untyped (and may since be a user's
/// frame, whose words the user writes) is never read as headers for a stale id. Set when the frame joins the chain, cleared when it leaves.
const F_HDR: u64 = 2;
/// R13 (SIDECAR-A-SPLIT-1): the frame has been mapped into an IO space since it last died: set by `io_map_core`, cleared when the frame teardown has swept the IO spaces. A sidecar (capability-less) never carries it.
const F_IOMAP: u64 = 4;
/// w4: the mask of the flag bits (the low 32 bits).
const FLAGS_MASK: u64 = 0xFFFF_FFFF;

const W_REFS: usize = 0;
const W_OBJ: usize = 1;
const W_CHAIN: usize = 2;
const W_WX: usize = 3;
const W_FLAGS: usize = 4;
/// w3: the mask of one counter half (writers in the low half, executors in the high half).
const HALF_MASK: u64 = 0xFFFF_FFFF;

/// The dense table: entry `n` belongs to the frame at `FRAME_ARENA_BASE + n * FRAME_SIZE`.
pub(crate) struct FrameTab {
    ents: Vec<[u64; ENTRY_WORDS]>,
    /// How many entries carry a reference. Kept exact by every writer of the count; it lets the proof-read `referenced` stop at the last referenced frame instead of
    /// visiting the whole arena (the model checker reads it at every state it explores).
    held: usize,
    /// F28d M3: the space (its root) that holds each arena frame as a page-table page; 0 = none. A separate column, sized once with the table (the U-C words of the entry are not touched).
    owners: Vec<u64>,
    /// F28d M4: per frame, how many WRITABLE I/O-space mappings point at it (a device can write the frame iff nonzero). A separate column, sized once with the table.
    devw: Vec<u32>,
    /// DESTROY-HEAP-1 kind A: the MODELLED CONTENTS of each arena frame (the one word `Kernel::frame_word` / `write_frame_word` and the file door model): a dense column, one word per frame, sized once with the table. It was a
    /// `BTreeMap<u64, u64>` of the frames written: an allocating insert on the write path and an allocating remove on EVERY destroy and scrub path. A scrub is now one store of zero; no operation allocates.
    words: Vec<u64>,
}

impl FrameTab {
    /// A table for an arena of `frames` frames, every entry zero (no references, no flags). The one allocation of the table's life.
    pub(crate) fn new(frames: usize) -> Self {
        let mut ents = Vec::new();
        ents.resize(frames, [0u64; ENTRY_WORDS]);
        let mut owners = Vec::new();
        owners.resize(frames, 0u64);
        let mut devw = Vec::new();
        devw.resize(frames, 0u32);
        let mut words = Vec::new();
        words.resize(frames, 0u64);
        FrameTab { ents, held: 0, owners, devw, words }
    }

    /// Frames the table covers (a test reads it).
    #[cfg(test)]
    pub(crate) fn frames(&self) -> usize {
        self.ents.len()
    }

    /// The index of the entry of the frame at `phys`: `None` below the arena, past its end, or not frame-aligned.
    fn slot(&self, phys: u64) -> Option<usize> {
        self.entry_index(phys)
    }

    /// [`FrameTab::slot`], under a name NO other kernel function carries and in plain matches (HEAP-C unit 2a): the WCET analyser resolves a call by its last name segment, and a call
    /// written `self.slot(..)` was costed as the free function `slot` of vcpu/ept_tables.rs. The header-frame flag is read on every object lookup, so its index computation must be the
    /// one the analysis costs. The index is compared as a `u64` against the table length BEFORE it is narrowed, so the narrowing loses nothing.
    fn entry_index(&self, phys: u64) -> Option<usize> {
        let off = match phys.checked_sub(FRAME_ARENA_BASE) {
            Some(o) => o,
            None => return None,
        };
        if off % FRAME_SIZE != 0 {
            return None;
        }
        let n = off / FRAME_SIZE;
        if n < self.ents.len() as u64 {
            Some(n as usize)
        } else {
            None
        }
    }

    fn word(&self, phys: u64, w: usize) -> u64 {
        match self.slot(phys).and_then(|n| self.ents.get(n)).and_then(|e| e.get(w)) {
            Some(x) => *x,
            None => 0,
        }
    }

    /// Replace word `w` of the entry of `phys`; `false` when the frame has no entry.
    fn set_word(&mut self, phys: u64, w: usize, v: u64) -> bool {
        let Some(n) = self.slot(phys) else { return false };
        match self.ents.get_mut(n).and_then(|e| e.get_mut(w)) {
            Some(x) => {
                *x = v;
                true
            }
            None => false,
        }
    }

    /// F28d M3: record that the space `root` holds the arena frame `phys` as a page-table page (`false` for an address with no entry: a frame outside the arena has no owner column).
    pub(crate) fn set_table_owner(&mut self, phys: u64, root: u64) -> bool {
        match self.slot(phys).and_then(|n| self.owners.get_mut(n)) {
            Some(o) => {
                *o = root;
                true
            }
            None => false,
        }
    }

    /// F28d M3: the frame is no longer a page-table page of any space.
    pub(crate) fn clear_table_owner(&mut self, phys: u64) {
        let _ = self.set_table_owner(phys, 0);
    }

    /// F28d M3: the root of the space recorded as holding `phys` as a page-table page, if any (one index, no search).
    pub(crate) fn table_owner_hint(&self, phys: u64) -> Option<u64> {
        match self.slot(phys).and_then(|n| self.owners.get(n)) {
            Some(&r) if r != 0 => Some(r),
            _ => None,
        }
    }

    /// BYROOT-1 unit 3: record `side` as the SIDECAR frame of the table frame `phys` (w4, high 32 bits: the sidecar's arena frame index plus one). `false`: either address is not an arena frame (nothing recorded: only
    /// a host emulation keyed by table frame ever holds such a frame, and it needs no sidecar address).
    pub(crate) fn set_side(&mut self, phys: u64, side: u64) -> bool {
        let Some(idx) = self.entry_index(side) else { return false };
        let w = self.word(phys, W_FLAGS);
        self.set_word(phys, W_FLAGS, (w & FLAGS_MASK) | ((idx as u64).saturating_add(1) << 32))
    }

    /// BYROOT-1 unit 3: the table frame `phys` has no recorded sidecar any more.
    pub(crate) fn io_mark(&mut self, phys: u64) {
        let w = self.word(phys, W_FLAGS);
        let _ = self.set_word(phys, W_FLAGS, w | F_IOMAP);
    }

    /// R13: the IO-mapped mark of the frame is cleared (its teardown has swept every IO space).
    pub(crate) fn io_unmark(&mut self, phys: u64) {
        let w = self.word(phys, W_FLAGS);
        let _ = self.set_word(phys, W_FLAGS, w & !F_IOMAP);
    }

    /// R13: whether the frame carries the IO-mapped mark.
    pub(crate) fn io_marked(&self, phys: u64) -> bool {
        self.word(phys, W_FLAGS) & F_IOMAP != 0
    }

    pub(crate) fn clear_side(&mut self, phys: u64) {
        let w = self.word(phys, W_FLAGS);
        let _ = self.set_word(phys, W_FLAGS, w & FLAGS_MASK);
    }

    /// DESTROY-HEAP-1: the modelled word of the arena frame at `phys` (0 = scrubbed or never written; also 0 for an address that is not an arena frame).
    pub(crate) fn word_get(&self, phys: u64) -> u64 {
        self.slot(phys).and_then(|n| self.words.get(n)).copied().unwrap_or(0)
    }

    /// DESTROY-HEAP-1: store the modelled word of the arena frame at `phys`. `false` for an address that is not an arena frame (nothing changes).
    pub(crate) fn word_set(&mut self, phys: u64, v: u64) -> bool {
        match self.slot(phys).and_then(|n| self.words.get_mut(n)) {
            Some(w) => {
                *w = v;
                true
            }
            None => false,
        }
    }

    /// DESTROY-HEAP-1: scrub the modelled word of the frame at `phys` (one store of zero).
    pub(crate) fn word_clear(&mut self, phys: u64) {
        let _ = self.word_set(phys, 0);
    }

    /// RECLAIM-SIDECAR-1: record `id` as the frame OBJECT that owns the frame `phys` (w1, stored plus one so 0 = none). Written where a capability-less frame object is made for the kernel's own use (a table
    /// frame's sidecar, `carve_sidecar`), read back by [`FrameTab::obj_of`] so the object is destroyed by one index and not found by a scan of the object table.
    pub(crate) fn set_obj(&mut self, phys: u64, id: u64) -> bool {
        self.set_word(phys, W_OBJ, id.wrapping_add(1))
    }

    /// RECLAIM-SIDECAR-1: the frame object recorded for `phys` (`None` = none recorded). A HINT: the caller checks the object it names is alive and still starts at `phys` before acting on it.
    pub(crate) fn obj_of(&self, phys: u64) -> Option<u64> {
        match self.word(phys, W_OBJ) {
            0 => None,
            w => Some(w.wrapping_sub(1)),
        }
    }

    /// RECLAIM-SIDECAR-1: nothing is recorded for `phys` any more.
    pub(crate) fn clear_obj(&mut self, phys: u64) {
        let _ = self.set_word(phys, W_OBJ, 0);
    }

    /// BYROOT-1 unit 3: the sidecar frame recorded for the table frame `phys` (`0` = none): one index, no search.
    pub(crate) fn side_of(&self, phys: u64) -> u64 {
        let hi = self.word(phys, W_FLAGS) >> 32;
        if hi == 0 {
            0
        } else {
            FRAME_ARENA_BASE.saturating_add(hi.saturating_sub(1).saturating_mul(FRAME_SIZE))
        }
    }

    /// F28d M4: one more writable I/O mapping points at the arena frame `phys` (`false` for an address with no entry).
    pub(crate) fn devw_inc(&mut self, phys: u64) -> bool {
        match self.slot(phys).and_then(|n| self.devw.get_mut(n)) {
            Some(c) => {
                *c = c.saturating_add(1);
                true
            }
            None => false,
        }
    }

    /// F28d M4: one writable I/O mapping of `phys` is gone (never below zero).
    pub(crate) fn devw_dec(&mut self, phys: u64) {
        if let Some(c) = self.slot(phys).and_then(|n| self.devw.get_mut(n)) {
            *c = c.saturating_sub(1);
        }
    }

    /// F28d M4: can a device write the frame (some I/O space maps it writable)?
    pub(crate) fn devw_nonzero(&self, phys: u64) -> bool {
        self.slot(phys).and_then(|n| self.devw.get(n)).is_some_and(|c| *c != 0)
    }

    /// How many PTEs point at the frame (0 when none, and for an address with no entry).
    pub(crate) fn refs(&self, phys: u64) -> u64 {
        self.word(phys, W_REFS) & REFS_MASK
    }

    /// One more PTE points at the frame. Saturates at the field's width (4.29 billion: unreachable, a frame is held by at most two trees plus its object's hold);
    /// `false` when the address has no entry (the map this replaces would have stored it; the table has no place to, and a frame the kernel never issued carries no count).
    pub(crate) fn inc_ref(&mut self, phys: u64) -> bool {
        let w = self.word(phys, W_REFS);
        let before = w & REFS_MASK;
        let n = before.saturating_add(1).min(REFS_MASK);
        let ok = self.set_word(phys, W_REFS, (w & !REFS_MASK) | n);
        if ok && before == 0 && !cfg!(feature = "plant_f29_frame_count_drift") {
            self.held = self.held.saturating_add(1);
        }
        ok
    }

    /// One PTE fewer points at the frame; returns the count AFTER, or `None` when it was already 0 (nothing to release). Never goes below 0.
    pub(crate) fn dec_ref(&mut self, phys: u64) -> Option<u64> {
        let w = self.word(phys, W_REFS);
        let n = w & REFS_MASK;
        if n == 0 {
            return None;
        }
        let after = n.saturating_sub(1);
        self.set_word(phys, W_REFS, (w & !REFS_MASK) | after);
        if after == 0 {
            self.held = self.held.saturating_sub(1);
        }
        Some(after)
    }

    /// Give the frame its first reference when it has none (the frame object's own hold). A frame that already carries a count is left as it is.
    pub(crate) fn hold_if_none(&mut self, phys: u64) {
        let w = self.word(phys, W_REFS);
        if w & REFS_MASK == 0 && self.set_word(phys, W_REFS, (w & !REFS_MASK) | 1) {
            self.held = self.held.saturating_add(1);
        }
    }

    /// Forget every reference to the frame (it is being deleted or returned).
    pub(crate) fn clear_refs(&mut self, phys: u64) {
        let w = self.word(phys, W_REFS);
        if w & REFS_MASK != 0 && self.set_word(phys, W_REFS, w & !REFS_MASK) {
            self.held = self.held.saturating_sub(1);
        }
    }

    /// Whether the frame's object has lost its write right.
    pub(crate) fn frozen(&self, phys: u64) -> bool {
        if cfg!(feature = "plant_f29_frozen_flag_ignored") {
            return false;
        }
        self.word(phys, W_FLAGS) & F_FROZEN != 0
    }

    /// Set or clear the FROZEN flag; `false` when the address has no entry (nothing was frozen).
    pub(crate) fn set_frozen(&mut self, phys: u64, on: bool) -> bool {
        let w = self.word(phys, W_FLAGS);
        let flags = if on { (w & FLAGS_MASK) | F_FROZEN } else { (w & FLAGS_MASK) & !F_FROZEN };
        self.set_word(phys, W_FLAGS, (w & !FLAGS_MASK) | flags)
    }

    // ── U-C (HEAP-UC): the mapping chain head (w2), the writer/executor counters (w3) and the mapping count (w0 high half) ──────────────────────────
    // Each is one index and one word: no search, no allocation. The kernel keeps them exact because every removal of a mapping goes through `mapchain::unlink`.

    /// The id of the first mapping record on the frame's chain (0 = none).
    pub(crate) fn chain_head(&self, phys: u64) -> u64 {
        self.word(phys, W_CHAIN)
    }

    /// Replace the chain head; `false` when the frame has no entry.
    pub(crate) fn set_chain_head(&mut self, phys: u64, id: u64) -> bool {
        self.set_word(phys, W_CHAIN, id)
    }

    /// Live writable mappings of the frame.
    pub(crate) fn writers(&self, phys: u64) -> u64 {
        self.word(phys, W_WX) & HALF_MASK
    }

    /// Live executable mappings of the frame.
    pub(crate) fn executors(&self, phys: u64) -> u64 {
        self.word(phys, W_WX) >> 32
    }

    /// Mappings recorded against the frame (the length of its chain).
    pub(crate) fn map_count(&self, phys: u64) -> u64 {
        self.word(phys, W_REFS) >> 32
    }

    /// TEST ONLY (R10): damage a frame's record count (the high 32 bits of its reference word) to `n`.
    #[cfg(test)]
    pub(crate) fn set_map_count_for_test(&mut self, phys: u64, n: u64) {
        let w = self.word(phys, W_REFS);
        let _ = self.set_word(phys, W_REFS, (w & 0xFFFF_FFFF) | (n << 32));
    }

    /// A mapping is recorded: the count goes up, and the writer / executor counters with it. `false` when the frame has no entry (nothing changed).
    pub(crate) fn note_mapping(&mut self, phys: u64, writable: bool, exec: bool) -> bool {
        if self.slot(phys).is_none() {
            return false;
        }
        let w0 = self.word(phys, W_REFS);
        let c = (w0 >> 32).saturating_add(1).min(HALF_MASK);
        self.set_word(phys, W_REFS, (c << 32) | (w0 & REFS_MASK));
        let wx = self.word(phys, W_WX);
        let (mut w, mut x) = (wx & HALF_MASK, wx >> 32);
        if writable {
            w = w.saturating_add(1).min(HALF_MASK);
        }
        if exec {
            x = x.saturating_add(1).min(HALF_MASK);
        }
        self.set_word(phys, W_WX, (x << 32) | w)
    }

    /// A mapping is removed: the exact inverse of [`FrameTab::note_mapping`] (never below zero).
    /// PLANT `plant_uc_counter_not_decremented`: the writer / executor counters keep the removed mapping.
    pub(crate) fn drop_mapping(&mut self, phys: u64, writable: bool, exec: bool) {
        let w0 = self.word(phys, W_REFS);
        let c = (w0 >> 32).saturating_sub(1);
        self.set_word(phys, W_REFS, (c << 32) | (w0 & REFS_MASK));
        if cfg!(feature = "plant_uc_counter_not_decremented") {
            return;
        }
        let wx = self.word(phys, W_WX);
        let (mut w, mut x) = (wx & HALF_MASK, wx >> 32);
        if writable {
            w = w.saturating_sub(1);
        }
        if exec {
            x = x.saturating_sub(1);
        }
        self.set_word(phys, W_WX, (x << 32) | w);
    }

    /// Whether the frame is an object-header frame NOW (HEAP-C unit 2a): the one test a header lookup makes before it reads the frame an object id names. `false` for an address with no entry.
    pub(crate) fn is_hdr(&self, phys: u64) -> bool {
        // plain matches, no closures: every object lookup asks this, and the WCET analysis reads it call by call
        let n = match self.entry_index(phys) {
            Some(n) => n,
            None => return false,
        };
        match self.ents.get(n) {
            Some(e) => match e.get(W_FLAGS) {
                Some(w) => *w & F_HDR != 0,
                None => false,
            },
            None => false,
        }
    }

    /// Set or clear the HEADER-FRAME flag (the frame joins or leaves the chain of header frames); `false` when the address has no entry (nothing was marked). The other flag bits and the spare
    /// half of the word are untouched.
    pub(crate) fn set_hdr(&mut self, phys: u64, on: bool) -> bool {
        let w = self.word(phys, W_FLAGS);
        let flags = if on { (w & FLAGS_MASK) | F_HDR } else { (w & FLAGS_MASK) & !F_HDR };
        self.set_word(phys, W_FLAGS, (w & !FLAGS_MASK) | flags)
    }

    /// Every frame that carries a reference, as `(address, count)`, in address order. A read for the proof's concrete state (`Kernel::frame_holders`), not a
    /// path the kernel takes: it stops once it has seen every referenced frame, so its cost follows the highest referenced frame, not the size of the arena.
    pub(crate) fn referenced(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.ents
            .iter()
            .enumerate()
            .scan(self.held, |left, (i, e)| {
                if *left == 0 {
                    return None;
                }
                let n = e.first().copied().unwrap_or(0) & REFS_MASK;
                if n == 0 {
                    return Some(None);
                }
                *left = left.saturating_sub(1);
                Some(Some((FRAME_ARENA_BASE.saturating_add((i as u64).saturating_mul(FRAME_SIZE)), n)))
            })
            .flatten()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::space::Spaces;

    /// The entry is 40 bytes and the table is indexed by frame number: the layout the scheduling-state lane builds on.
    #[test]
    fn an_entry_is_forty_bytes_and_a_table_has_one_per_frame() {
        assert_eq!(core::mem::size_of::<[u64; ENTRY_WORDS]>(), 40);
        let t = FrameTab::new(7);
        assert_eq!(t.frames(), 7);
        assert_eq!(t.refs(FRAME_ARENA_BASE), 0);
    }

    /// An address outside the arena, or not frame-aligned, has no entry: reads say "nothing", writes are refused, and nothing else is disturbed.
    #[test]
    fn an_address_with_no_entry_reads_empty_and_refuses_writes() {
        let mut t = FrameTab::new(4);
        let end = FRAME_ARENA_BASE + 4 * FRAME_SIZE;
        for p in [0, FRAME_ARENA_BASE - FRAME_SIZE, end, end + FRAME_SIZE, FRAME_ARENA_BASE + 1, u64::MAX] {
            assert_eq!(t.refs(p), 0);
            assert!(!t.inc_ref(p), "{p:#x}");
            assert!(!t.set_frozen(p, true), "{p:#x}");
            assert!(!t.frozen(p));
            assert_eq!(t.dec_ref(p), None);
        }
        assert_eq!(t.referenced().count(), 0, "no write reached an entry");
    }

    /// A count goes up and down by one, never below zero, and one frame's count does not touch its neighbours' or the flag word.
    #[test]
    fn references_count_up_and_down_without_touching_a_neighbour_or_the_flags() {
        let mut t = FrameTab::new(4);
        let a = FRAME_ARENA_BASE + FRAME_SIZE;
        let b = a + FRAME_SIZE;
        assert!(t.set_frozen(a, true));
        assert!(t.inc_ref(a) && t.inc_ref(a) && t.inc_ref(b));
        assert_eq!((t.refs(a), t.refs(b), t.refs(FRAME_ARENA_BASE)), (2, 1, 0));
        assert_eq!(t.dec_ref(a), Some(1));
        assert_eq!(t.dec_ref(a), Some(0));
        assert_eq!(t.dec_ref(a), None, "already zero");
        assert_eq!(t.refs(a), 0);
        assert!(t.frozen(a), "the reference count never touched the flags");
        assert!(!t.frozen(b));
        t.hold_if_none(b);
        assert_eq!(t.refs(b), 1, "a frame that has a count keeps it");
        t.hold_if_none(a);
        assert_eq!(t.refs(a), 1, "a frame with none takes the object's hold");
        t.clear_refs(a);
        assert_eq!(t.refs(a), 0);
        assert!(t.frozen(a), "clearing the references left the flag");
        assert_eq!(t.referenced().collect::<Vec<_>>(), [(b, 1)]);
        assert_eq!(t.held, 1, "the count of referenced frames is exact after every kind of write");
    }

    /// `referenced` stops at the last referenced frame, and a counter that drifted would make it miss one (or scan on): it is checked against a full scan.
    #[test]
    fn the_referenced_frames_are_all_found_and_the_counter_matches_a_full_scan() {
        let mut t = FrameTab::new(64);
        let at = |i: u64| FRAME_ARENA_BASE + i * FRAME_SIZE;
        for i in [3, 40, 63] {
            t.inc_ref(at(i));
        }
        t.inc_ref(at(40));
        t.hold_if_none(at(7));
        t.hold_if_none(at(3));
        t.dec_ref(at(63));
        t.clear_refs(at(3));
        let full = t.ents.iter().filter(|e| e[0] & REFS_MASK != 0).count();
        assert_eq!(t.held, full, "the counter: plant_f29_frame_count_drift");
        assert_eq!(t.referenced().collect::<Vec<_>>(), [(at(7), 1), (at(40), 2)]);
    }

    /// The count saturates at the field's width and the reserved high half of the word is never written.
    #[test]
    fn the_count_saturates_and_the_neighbour_half_of_the_word_is_untouched() {
        let mut t = FrameTab::new(1);
        let a = FRAME_ARENA_BASE;
        t.set_word(a, W_REFS, (0xABCD_u64 << 32) | REFS_MASK);
        assert!(t.inc_ref(a));
        assert_eq!(t.refs(a), REFS_MASK, "saturated, did not wrap to zero");
        assert_eq!(t.word(a, W_REFS) >> 32, 0xABCD, "the mapping-count half is U-C's");
        assert_eq!(t.dec_ref(a), Some(REFS_MASK - 1));
        assert_eq!(t.word(a, W_REFS) >> 32, 0xABCD);
    }

    /// The FROZEN flag is set, read, and cleared per frame; the words U-C owns stay zero.
    #[test]
    fn the_frozen_flag_is_per_frame_and_leaves_the_reserved_words_alone() {
        let mut t = FrameTab::new(3);
        let a = FRAME_ARENA_BASE + FRAME_SIZE;
        assert!(!t.frozen(a));
        assert!(t.set_frozen(a, true));
        assert!(t.frozen(a), "plant_f29_frozen_flag_ignored: the flag is read as false");
        assert!(!t.frozen(a + FRAME_SIZE) && !t.frozen(FRAME_ARENA_BASE));
        assert!(t.set_frozen(a, false));
        assert!(!t.frozen(a));
        for w in 1..4 {
            assert_eq!(t.word(a, w), 0, "word {w} belongs to the mapping-record unit");
        }
    }

    /// **The kernel's release path drops one reference per torn-down PTE and frees only at the last.** A frame two trees hold survives the first release; the
    /// second one returns it to the allocator. Plant `plant_f29_frame_ref_not_dropped` (the count is not decremented): the first release then reads as the last
    /// only if the count was 1, and the frame is never freed after two.
    /// The HEADER-FRAME flag is per frame and independent of FROZEN, the counts and the spare half (HEAP-C unit 2a).
    #[test]
    fn the_header_frame_flag_is_per_frame_and_leaves_everything_else_alone() {
        let mut t = FrameTab::new(4);
        let (a, b) = (FRAME_ARENA_BASE, FRAME_ARENA_BASE + FRAME_SIZE);
        assert!(!t.is_hdr(a));
        assert!(t.inc_ref(a) && t.set_frozen(a, true));
        assert!(t.set_hdr(a, true));
        assert!(t.is_hdr(a) && !t.is_hdr(b), "one frame's flag");
        assert!(t.frozen(a) && t.refs(a) == 1, "FROZEN and the count are untouched");
        assert!(t.set_frozen(a, false));
        assert!(t.is_hdr(a), "clearing FROZEN leaves the header flag");
        assert!(t.set_hdr(a, false));
        assert!(!t.is_hdr(a) && t.refs(a) == 1);
        assert!(!t.set_hdr(FRAME_ARENA_BASE + 4 * FRAME_SIZE, true), "a frame past the arena has no entry: refused");
        assert!(!t.is_hdr(FRAME_ARENA_BASE + 4 * FRAME_SIZE) && !t.is_hdr(a + 8), "no entry reads as not a header frame");
    }

    #[test]
    fn release_frees_only_when_the_last_reference_goes() {
        let mut s = Spaces::new();
        let base = s.pmm.used();
        let p = s.alloc_frame().expect("a frame");
        assert_eq!(s.pmm.used(), base + 1);
        s.note_ref(p);
        s.note_ref(p);
        assert_eq!(s.frame_tab.refs(p), 2);
        assert!(!s.release_frame(p), "one reference remains: not reclaimed");
        assert_eq!(s.frame_tab.refs(p), 1, "the count went down by exactly one");
        assert_eq!(s.pmm.used(), base + 1);
        assert!(s.release_frame(p), "the last reference: reclaimed");
        assert_eq!(s.frame_tab.refs(p), 0);
        assert_eq!(s.pmm.used(), base, "the arena has the frame back");
        assert!(!s.release_frame(p), "a third release finds nothing to free");
    }
}

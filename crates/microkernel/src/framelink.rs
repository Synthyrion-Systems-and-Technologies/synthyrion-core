// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE FRAME LINKS (HEAP-UC unit 1): what the kernel keeps about a FREED frame, and about a frame a colour domain owns, lives in dense per-frame columns, not in heap maps.**
//!
//! Before this unit the same two facts were kept in heap structures that grew with what happened to the frames:
//! * a colour domain's pool was a `BTreeMap<domain, Vec<frame>>` plus a `BTreeMap<frame, domain>` for its owners, so the free path asked `pool.contains(&frame)` (a scan) and the hold path
//!   took a frame back out with `pool.retain(..)` (a second scan);
//! * the frames freed while a TLB shootdown is open were a `VecDeque<HeldFrame>` plus two `BTreeMap<frame, count>` indexes (`FrameHold`), reserved with `try_reserve` when SMP tracking was
//!   switched on and grown by every free after the reserve ran out.
//!
//! Now every per-frame fact is one entry of a column sized ONCE with the arena (`FrameLinks::new`, the same pattern as the frame table's owner and device-writer columns: the table's size IS
//! the memory that exists, so nothing a caller can do makes it grow). A frame is on AT MOST ONE list at a time and the list is INTRUSIVE: the link to the next frame is the frame's own `next`
//! entry.
//!
//! | column | holds |
//! |--------|-------|
//! | `state` | `OWNED` (a colour domain donated the frame: it goes back to that domain), `IN_POOL` (free, on its domain's stack), `HELD` (freed, kept back until a shootdown completes), `UNPOOLED` (with `HELD`: a deleted region object's frame, only re-scrubbed) |
//! | `dom` | the owning domain, meaningful while `OWNED` |
//! | `epoch` | the epoch a held frame was freed under |
//! | `next` | the next frame (index + 1, 0 = end) of the pool stack or of the hold queue the frame is on |
//!
//! A pool is a LIFO stack (push and pop at the top, the order the `Vec` gave): one small `PoolHead { top, len }` record per domain that has a free frame. The record is removed when its pool
//! runs empty, so the map holds at most one record per distinct free frame, which is at most `MEM_MAX_FRAMES`. The hold queue is a FIFO (push at the tail, release from the head): the epoch only
//! rises, so the frames a completed shootdown may release are a PREFIX of the queue. Every operation here but [`FrameLinks::unpooled_in`] and the walk of one pool in `Spaces::return_pool` is
//! a handful of index reads and writes: no allocation, no search.
//!
//! **A frame that is held again** (a deleted region object killed twice before its first release) keeps its place in the queue and takes the LATER epoch: it is released no earlier than the
//! later free allows. The queue stays a prefix-release structure only in the safe direction (a later epoch at the front can delay the frames behind it, never release one early).
use crate::space::{FRAME_ARENA_BASE, FRAME_SIZE};
#[cfg(test)]
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

/// The domain donated this frame; it returns to that domain's pool when freed.
const OWNED: u8 = 1;
/// The frame is free and on its domain's pool stack.
const IN_POOL: u8 = 2;
/// The frame was freed and is held until the shootdown of its epoch completes.
const HELD: u8 = 4;
/// With `HELD`: the frame of a deleted region object (its region reissues it), not an allocator or pool frame.
const UNPOOLED: u8 = 8;

// A link is a frame index + 1 in a `u32`: the largest arena a kernel may build (`MEM_MAX_FRAMES` frames plus one guard frame per region) must fit, so `FrameLinks::new` never clamps a real arena.
const _: () = assert!(crate::MEM_MAX_FRAMES + (crate::MAX_MEM_REGIONS as u64) < u32::MAX as u64);

/// The most frames a column covers (a link is index + 1 in a `u32`): a constant, so `FrameLinks::new` carries no overflow check (census R1); the assert above pins that no real arena reaches it.
const MAX_LINK_FRAMES: usize = u32::MAX as usize - 1;

/// **The most pool records the table holds** (F29 #3, 2026-11-21): a record is created by the first frame pushed for a domain and kept, empty, until `pool_forget`, so records can outlive
/// their frames; without a limit the map has no worst case. A record's key is a space root (a distinct arena frame) or a colour domain, so a count above one per arena frame is not a
/// kernel state: the limit is `MEM_MAX_FRAMES`, written as a literal for `synthyrion_wcetan` (`wcet_constants.tsv`) and pinned to it below. A push that would create a record past it is REFUSED
/// (`false`, nothing changed), exactly as a push of an unusable frame is; no boot scene or test comes within four orders of magnitude of it (measured: `tests/pool_domains_limit.rs`).
pub(crate) const MAX_POOL_DOMAINS: usize = 1_048_576;
const _: () = assert!(MAX_POOL_DOMAINS as u64 == crate::MEM_MAX_FRAMES, "MAX_POOL_DOMAINS is one record per arena frame");

use crate::pooltab::{PoolHead, PoolTable};

/// The per-frame columns, the per-domain pool heads and the hold queue's ends.
#[derive(Debug)]
pub(crate) struct FrameLinks {
    state: Vec<u8>,
    dom: Vec<u64>,
    epoch: Vec<u64>,
    next: Vec<u32>,
    /// One record per domain that has a pool, in a bounded non-allocating table (R7c, `pooltab.rs`): its capacity is `pool_capacity(frames)` (a record's key is a space root or a colour domain), never above
    /// `MAX_POOL_DOMAINS` (= `MEM_MAX_FRAMES`, the old limit): a record past it is refused.
    pools: PoolTable,
    /// The hold queue: the oldest and the newest held frame (index + 1, 0 = none) and how many are held / how many of those are `UNPOOLED`.
    hold_head: u32,
    hold_tail: u32,
    held: usize,
    unpooled: usize,
    /// PLANT `plant_uc2_hold_side_list`: the heap list the hold queue used to be, kept beside the columns (never in a shipped build).
    #[cfg(feature = "plant_uc2_hold_side_list")]
    side: Vec<u64>,
}

impl FrameLinks {
    /// Columns for an arena of `frames` frames, every entry empty. The one allocation of the table's life.
    pub(crate) fn new(frames: usize) -> Self {
        let n = frames.min(MAX_LINK_FRAMES);
        let mut state = Vec::new();
        state.resize(n, 0u8);
        let mut dom = Vec::new();
        dom.resize(n, 0u64);
        let mut epoch = Vec::new();
        epoch.resize(n, 0u64);
        let mut next = Vec::new();
        next.resize(n, 0u32);
        FrameLinks {
            state,
            dom,
            epoch,
            next,
            pools: PoolTable::with_capacity(crate::pooltab::pool_capacity(frames)),
            hold_head: 0,
            hold_tail: 0,
            held: 0,
            unpooled: 0,
            #[cfg(feature = "plant_uc2_hold_side_list")]
            side: Vec::new(),
        }
    }

    /// The column index of the frame at `phys`: `None` below the arena, past the table, or not frame-aligned.
    fn slot(&self, phys: u64) -> Option<usize> {
        let off = phys.checked_sub(FRAME_ARENA_BASE)?;
        if off % FRAME_SIZE != 0 {
            return None;
        }
        let n = usize::try_from(off / FRAME_SIZE).ok()?;
        if n < self.state.len() {
            Some(n)
        } else {
            None
        }
    }

    /// The frame address of column index `i`.
    fn addr(i: usize) -> u64 {
        FRAME_ARENA_BASE.saturating_add((i as u64).saturating_mul(FRAME_SIZE))
    }

    fn st(&self, i: usize) -> u8 {
        self.state.get(i).copied().unwrap_or(0)
    }

    fn set_st(&mut self, i: usize, v: u8) {
        if let Some(s) = self.state.get_mut(i) {
            *s = v;
        }
    }

    fn set_next(&mut self, i: usize, v: u32) {
        if let Some(s) = self.next.get_mut(i) {
            *s = v;
        }
    }

    fn next_of(&self, i: usize) -> u32 {
        self.next.get(i).copied().unwrap_or(0)
    }

    /// The link value (index + 1) of column index `i`; `i` is below the table, so below `u32::MAX - 1`.
    fn link(i: usize) -> u32 {
        u32::try_from(i).map_or(0, |x| x.saturating_add(1))
    }

    // ---- ownership -------------------------------------------------------------------------------------------------------------------------------------

    /// The domain that donated the frame at `base` (it goes back to that domain's pool when freed).
    pub(crate) fn owner(&self, base: u64) -> Option<u64> {
        let i = self.slot(base)?;
        if self.st(i) & OWNED != 0 {
            self.dom.get(i).copied()
        } else {
            None
        }
    }

    /// Record that `domain` donated the frame at `base`; `false` for an address with no entry.
    pub(crate) fn set_owner(&mut self, base: u64, domain: u64) -> bool {
        let Some(i) = self.slot(base) else { return false };
        if let Some(d) = self.dom.get_mut(i) {
            *d = domain;
        }
        let s = self.st(i);
        self.set_st(i, s | OWNED);
        true
    }

    /// The frame is no longer a donated frame of any domain.
    pub(crate) fn clear_owner(&mut self, base: u64) {
        if let Some(i) = self.slot(base) {
            let s = self.st(i);
            self.set_st(i, s & !OWNED);
        }
    }

    // ---- pools -----------------------------------------------------------------------------------------------------------------------------------------

    /// Whether the frame at `base` is free on a domain's pool.
    pub(crate) fn in_pool(&self, base: u64) -> bool {
        self.slot(base).is_some_and(|i| self.st(i) & IN_POOL != 0)
    }

    /// Push the frame at `base` on `domain`'s pool, CREATING the pool's record if the domain has none (the one place a pool record is allocated: a donation or a space's teardown, never the hold or
    /// release path). `false`, with nothing changed, for an address with no entry or a frame that is already on a list (it has one `next` entry).
    pub(crate) fn pool_push(&mut self, domain: u64, base: u64) -> bool {
        // F29 #3: the record is created HERE and only here (the one allocation of the pool store); `push_inner`, which the hold and release paths reach, never inserts. The frame is checked
        // first, so a refused frame never leaves an empty record behind.
        if !self.push_ok(base) {
            return false;
        }
        // F29 #3 / R7c: creating a record past the table's capacity is REFUSED (`false`, nothing changed; PLANT `plant_f29_pool_cap_unchecked`: a full table aliases the newcomer onto its last record)
        if !self.pools.insert_new(domain, PoolHead { top: 0, len: 0 }) {
            return false;
        }
        self.push_inner(domain, base)
    }

    /// [`FrameLinks::pool_push`] for a domain whose pool record exists: it ALLOCATES NOTHING, so a frame released from the hold queue can always be handed back. `false` when the domain has no record.
    pub(crate) fn pool_push_existing(&mut self, domain: u64, base: u64) -> bool {
        self.push_inner(domain, base)
    }

    /// Whether the frame at `base` can go on a pool: it has an entry and is on no list yet. PLANT `plant_uc2_pool_double_free`: a frame already on the pool passes (its `next` entry then points at itself).
    fn push_ok(&self, base: u64) -> bool {
        let Some(i) = self.slot(base) else { return false };
        let on_list = if cfg!(feature = "plant_uc2_pool_double_free") { HELD } else { IN_POOL | HELD };
        self.st(i) & on_list == 0
    }

    /// Push onto a pool whose record EXISTS: no allocation, never an insert (F29 #3: the allocation-free body the hold and release paths reach).
    fn push_inner(&mut self, domain: u64, base: u64) -> bool {
        if !self.push_ok(base) {
            return false;
        }
        let Some(i) = self.slot(base) else { return false };
        let s = self.st(i);
        let old = match self.pools.get(domain) {
            Some(h) => h,
            None => return false,
        };
        // `len` counts distinct frames, so it stays below the table's length (below u32::MAX): the add cannot overflow; a refusal is the safe answer if it ever did
        let Some(len) = old.len.checked_add(1) else { return false };
        self.set_next(i, old.top);
        self.set_st(i, s | IN_POOL);
        let new = PoolHead { top: Self::link(i), len };
        // in place: no allocation; a refusal cannot happen (the record was read above)
        self.pools.set(domain, new)
    }

    /// Whether `domain` has a pool record (it keeps it, empty, until [`FrameLinks::pool_forget`]).
    pub(crate) fn has_pool(&self, domain: u64) -> bool {
        self.pools.contains(domain)
    }

    /// Whether a push for `domain` can be served: it has a record or the table has room to make one (R7c, the fail-closed question of a caller that must not lose the frame it is about to push).
    pub(crate) fn pool_has_room(&self, domain: u64) -> bool {
        self.pools.has_room_for(domain)
    }

    /// TEST ONLY: replace the pool table by an empty one with room for `cap` records.
    #[cfg(test)]
    pub(crate) fn set_pool_capacity_for_test(&mut self, cap: usize) {
        self.pools = PoolTable::with_capacity(cap);
    }

    /// How many pool records exist (a measurement: a record lives only between a root's table frames being pushed and the root being forgotten).
    #[cfg(test)]
    pub(crate) fn pool_records(&self) -> usize {
        self.pools.len()
    }

    /// The domain is gone: drop its (empty) pool record. A pool that still holds frames keeps its record.
    pub(crate) fn pool_forget(&mut self, domain: u64) {
        if self.pools.get(domain).is_some_and(|h| h.len == 0) {
            self.pools.remove(domain);
        }
    }

    /// Pop the top frame of `domain`'s pool (the one pushed last). The record stays, empty.
    pub(crate) fn pool_pop(&mut self, domain: u64) -> Option<u64> {
        let head = self.pools.get(domain)?;
        let i = usize::try_from(head.top).ok()?.checked_sub(1)?;
        let rest = self.next_of(i);
        let s = self.st(i);
        self.set_st(i, s & !IN_POOL);
        self.set_next(i, 0);
        let _ = self.pools.set(domain, PoolHead { top: rest, len: head.len.saturating_sub(1) });
        Some(Self::addr(i))
    }

    /// How many free frames `domain`'s pool holds.
    pub(crate) fn pool_len(&self, domain: u64) -> usize {
        self.pools.get(domain).map_or(0, |h| h.len as usize)
    }

    /// Take `n` frames off the top of `domain`'s pool into `out[..n]`, last pushed first, ALL OR NOTHING: a pool shorter than `n` (or none), or an `out` shorter than `n`, takes nothing and answers
    /// `false`.
    pub(crate) fn pool_take(&mut self, domain: u64, n: usize, out: &mut [u64]) -> bool {
        if self.pool_len(domain) < n || out.len() < n {
            return false;
        }
        for slot in out.iter_mut().take(n) {
            match self.pool_pop(domain) {
                Some(f) => *slot = f,
                None => return false, // unreachable: the length was checked above
            }
        }
        true
    }

    /// Replace `domain`'s pool by the frames at these byte OFFSETS from the arena base (pushed in order), as a test fixture. (The old fixtures named addresses below the arena, where no column entry
    /// exists; the offsets keep their numbers, so the fixtures and the expected values are the ones the tests always had.)
    #[cfg(test)]
    pub(crate) fn pool_set_for_test(&mut self, domain: u64, offsets: Vec<u64>) {
        while self.pool_pop(domain).is_some() {}
        for o in offsets {
            assert!(self.pool_push(domain, FRAME_ARENA_BASE + o), "fixture offset {o:#x} is not an arena frame on no list");
        }
    }

    /// The frames of `domain`'s pool, the one pushed first first (a test reads it).
    #[cfg(test)]
    pub(crate) fn pool_frames(&self, domain: u64) -> Vec<u64> {
        let mut v = Vec::new();
        let mut at = self.pools.get(domain).map_or(0, |h| h.top);
        while let Some(i) = (at as usize).checked_sub(1) {
            v.push(Self::addr(i));
            at = self.next_of(i);
        }
        v.reverse();
        v
    }

    /// The non-empty pools as the map they used to be: domain -> frames as OFFSETS from the arena base, the one pushed first first (a test reads it).
    #[cfg(test)]
    pub(crate) fn pools_view(&self) -> BTreeMap<u64, Vec<u64>> {
        self.pools.keys().into_iter().filter(|d| self.pool_len(*d) > 0).map(|d| (d, self.pool_frames(d).into_iter().map(|f| f - FRAME_ARENA_BASE).collect())).collect()
    }

    // ---- the hold queue --------------------------------------------------------------------------------------------------------------------------------

    /// Whether the frame at `base` is held.
    pub(crate) fn is_held(&self, base: u64) -> bool {
        self.slot(base).is_some_and(|i| self.st(i) & HELD != 0)
    }

    /// How many frames are held.
    pub(crate) fn held_len(&self) -> usize {
        self.held
    }

    /// Hold the frame at `base` under `epoch` (`pooled`: an allocator or pool frame handed back at release; otherwise a deleted region object's frame). A frame already held keeps its place and
    /// takes the LATER of the two epochs. `false` for an address with no entry, or a frame that is on a pool (a held frame is on no pool).
    pub(crate) fn hold_push(&mut self, base: u64, epoch: u64, pooled: bool) -> bool {
        let Some(i) = self.slot(base) else { return false };
        let s = self.st(i);
        if s & IN_POOL != 0 {
            return false;
        }
        if s & HELD != 0 {
            #[cfg(not(feature = "plant_uc2_reheld_keeps_old_epoch"))]
            if let Some(e) = self.epoch.get_mut(i) {
                *e = (*e).max(epoch);
            }
            return true;
        }
        let bits = if pooled { HELD } else { HELD | UNPOOLED };
        self.set_st(i, s | bits);
        if let Some(e) = self.epoch.get_mut(i) {
            *e = epoch;
        }
        self.set_next(i, 0);
        let me = Self::link(i);
        match usize::try_from(self.hold_tail).ok().and_then(|t| t.checked_sub(1)) {
            Some(t) => self.set_next(t, me),
            None => self.hold_head = me,
        }
        self.hold_tail = me;
        self.held = self.held.saturating_add(1); // distinct frames: bounded by the table, which fits a usize
        if !pooled {
            self.unpooled = self.unpooled.saturating_add(1);
        }
        #[cfg(feature = "plant_uc2_hold_side_list")]
        self.side.push(base);
        true
    }

    /// The oldest held frame if its epoch is `<= ticket`: it leaves the queue and is returned with whether it was `pooled`. `None` when the queue is empty or its oldest frame is held for a later epoch.
    pub(crate) fn hold_pop_released(&mut self, ticket: u64) -> Option<(u64, bool)> {
        let i = usize::try_from(self.hold_head).ok()?.checked_sub(1)?;
        #[cfg(not(feature = "plant_uc2_release_ignores_epoch"))]
        if self.epoch.get(i).copied().unwrap_or(0) > ticket {
            return None;
        }
        #[cfg(feature = "plant_uc2_release_ignores_epoch")]
        let _ = ticket;
        let rest = self.next_of(i);
        let s = self.st(i);
        let pooled = s & UNPOOLED == 0;
        self.set_st(i, s & !(HELD | UNPOOLED));
        self.set_next(i, 0);
        self.hold_head = rest;
        if rest == 0 {
            self.hold_tail = 0;
        }
        self.held = self.held.saturating_sub(1);
        if !pooled {
            self.unpooled = self.unpooled.saturating_sub(1);
        }
        #[cfg(feature = "plant_uc2_hold_side_list")]
        {
            let b = Self::addr(i);
            self.side.retain(|&x| x != b);
        }
        Some((Self::addr(i), pooled))
    }

    /// Whether a held region frame lies among the `frames` column entries from index `first`. The common answer (no region frame is held) is one comparison; otherwise the walk is the slice of the
    /// range, at most the table's length (`MEM_MAX_FRAMES` plus the guard frames).
    pub(crate) fn unpooled_in(&self, first: usize, frames: usize) -> bool {
        if self.unpooled == 0 {
            return false;
        }
        let end = first.saturating_add(frames).min(self.state.len());
        // a counted range loop (not an iterator adapter): at most `state.len()` iterations, and `state.len() <= MEM_MAX_FRAMES + MAX_MEM_REGIONS` (the arena plus one guard frame per region, pinned by the
        // const assert at the top of this file); the loop row for it is in wcet_loop_bounds.tsv
        for i in first..end {
            if self.st(i) & (HELD | UNPOOLED) == (HELD | UNPOOLED) {
                return true;
            }
        }
        false
    }

    /// How many region frames are held (a test reads it).
    #[cfg(test)]
    pub(crate) fn unpooled_len(&self) -> usize {
        self.unpooled
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::space::Spaces;

    #[global_allocator]
    static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

    fn a(n: u64) -> u64 {
        FRAME_ARENA_BASE + n * FRAME_SIZE
    }

    /// A pool is a stack: the last frame pushed comes off first, `pool_take` reads from the top, and a short pool loses nothing.
    #[test]
    fn a_pool_is_a_stack_and_a_short_take_changes_nothing() {
        let mut l = FrameLinks::new(16);
        for n in 1..=5 {
            assert!(l.set_owner(a(n), 7) && l.pool_push(7, a(n)));
        }
        assert_eq!(l.pool_len(7), 5);
        assert_eq!(l.pool_frames(7), alloc::vec![a(1), a(2), a(3), a(4), a(5)]);
        let mut out = [0u64; 8];
        assert!(!l.pool_take(7, 6, &mut out), "six from five: refused");
        assert_eq!(l.pool_len(7), 5, "and nothing was taken");
        assert!(l.pool_take(7, 3, &mut out));
        assert_eq!(&out[..3], &[a(5), a(4), a(3)], "last pushed first");
        assert_eq!(l.pool_frames(7), alloc::vec![a(1), a(2)]);
        assert!(!l.in_pool(a(5)) && l.in_pool(a(2)));
        assert!(!l.pool_push(7, a(2)), "a frame on a pool is not pushed twice");
        assert_eq!(l.pool_pop(7), Some(a(2)));
        assert_eq!(l.pool_pop(7), Some(a(1)));
        assert_eq!(l.pool_pop(7), None);
        assert_eq!(l.pool_len(7), 0);
        assert!(l.has_pool(7) && l.pool_len(7) == 0, "an emptied pool keeps its (empty) record, so a release can push without allocating");
        assert!(l.pool_push_existing(7, a(1)) && l.pool_pop(7) == Some(a(1)));
        assert!(!l.pool_push_existing(8, a(1)), "no record: the allocation-free push refuses");
        l.pool_forget(7);
        assert!(!l.has_pool(7), "the record leaves with the domain");
        assert_eq!(l.owner(a(1)), Some(7), "ownership outlives the pool membership");
        l.clear_owner(a(1));
        assert_eq!(l.owner(a(1)), None);
    }

    /// **F29 #3 / R7c: a pool record is never created past the capacity.** A kernel's capacity is `pool_capacity(frames)` (a record's key is a space root or a colour domain); the test builds a table with room for three. The fourth
    /// DOMAIN is refused with nothing changed, a domain that already has a record still takes frames, the allocation-free push is untouched, and `pool_forget` makes room again.
    /// Plant `plant_f29_pool_cap_unchecked`: the fourth record is created.
    #[test]
    fn a_pool_record_past_the_limit_is_refused_and_forgetting_makes_room() {
        let mut l = FrameLinks::new(16);
        l.pools = PoolTable::with_capacity(3);
        for (n, dom) in [(1, 10u64), (2, 11), (3, 12)] {
            assert!(l.set_owner(a(n), dom) && l.pool_push(dom, a(n)), "record {n} of 3");
        }
        assert!(l.set_owner(a(4), 13));
        assert!(!l.pool_push(13, a(4)), "a fourth domain's record is refused");
        assert!(!l.has_pool(13) && !l.in_pool(a(4)), "and nothing changed");
        assert!(l.set_owner(a(5), 10) && l.pool_push(10, a(5)), "a domain that has a record still takes frames");
        assert_eq!(l.pool_pop(12), Some(a(3)));
        l.pool_forget(12);
        assert!(l.pool_push(13, a(4)), "a forgotten record leaves room");
        assert_eq!(MAX_POOL_DOMAINS as u64, crate::MEM_MAX_FRAMES);
    }

    /// **R7c (lifetime): a pool record never outlives its root, so the derived capacity is enough.** A kernel's table holds `root_capacity(frames)` records; every root that gets a record (a dying space's table
    /// frames pushed on its pool) has it forgotten when the pool is returned (`Spaces::return_pool`: pop all, then `pool_forget`), before the root's slot can be made again. The test does that for as many roots as the arena has
    /// frames (one pushed frame each), three rounds over: the table is empty between rounds and NEVER refuses, whatever the keys. Plant `plant_f29_pool_cap_unchecked` does not touch this (it is the full-table
    /// test's); a table that forgot nothing would refuse in round two.
    #[test]
    fn pool_records_come_and_go_with_their_roots_and_the_table_never_refuses() {
        let frames = 38usize;
        let mut l = FrameLinks::new(frames + 2);
        assert_eq!(l.pools.cap(), crate::pooltab::pool_capacity(frames + 2), "the capacity is the root table's plus the colour domains'");
        assert!(l.pools.cap() >= frames, "room for a record per frame, so a root per frame");
        for round in 0..3u64 {
            for r in 0..frames as u64 {
                let root = round * 1000 + r * 7 + 3; // arbitrary distinct, unsorted-looking keys
                assert!(l.pool_push(root, a(r + 1)), "round {round}, root {r}: a record is made");
            }
            assert_eq!(l.pool_records(), frames);
            for r in 0..frames as u64 {
                let root = round * 1000 + r * 7 + 3;
                assert_eq!(l.pool_pop(root), Some(a(r + 1)));
                l.pool_forget(root);
            }
            assert_eq!(l.pool_records(), 0, "every record left with its root");
        }
    }

    /// The hold queue releases a PREFIX by epoch and refuses to release past a frame held for a later epoch.
    #[test]
    fn the_hold_queue_releases_a_prefix_by_epoch() {
        let mut l = FrameLinks::new(16);
        assert!(l.hold_push(a(1), 0, true) && l.hold_push(a(2), 0, false) && l.hold_push(a(3), 1, true));
        assert_eq!((l.held_len(), l.unpooled_len()), (3, 1));
        assert!(l.is_held(a(2)) && l.unpooled_in(2, 1) && !l.unpooled_in(1, 1) && !l.unpooled_in(3, 4));
        assert_eq!(l.hold_pop_released(0), Some((a(1), true)));
        assert_eq!(l.hold_pop_released(0), Some((a(2), false)));
        assert_eq!(l.hold_pop_released(0), None, "the third is held for epoch 1");
        assert_eq!((l.held_len(), l.unpooled_len()), (1, 0));
        assert!(!l.is_held(a(1)) && !l.unpooled_in(2, 1));
        assert_eq!(l.hold_pop_released(1), Some((a(3), true)));
        assert_eq!(l.hold_pop_released(9), None);
        assert_eq!(l.held_len(), 0);
        // a frame is held again after its release
        assert!(l.hold_push(a(1), 2, true));
        assert_eq!(l.hold_pop_released(2), Some((a(1), true)));
    }

    /// **A donated frame freed twice is refused the second time and lands on its pool once; with SMP on it is held (not pooled) until the release, which hands it back to ITS domain's pool, scrubbed.**
    /// Plant `plant_uc2_pool_double_free` (the double free is not refused) -> RED here.
    #[test]
    fn a_freed_donated_frame_is_pooled_once_and_a_held_one_returns_to_its_pool_at_release() {
        let mut sp = Spaces::new();
        let f = a(3);
        // a donation: the domain's pool record exists once a frame was donated; the frame is then in use (off the pool)
        assert!(sp.take_specific(f) && sp.links.set_owner(f, 9) && sp.links.pool_push(9, f));
        assert_eq!(sp.links.pool_pop(9), Some(f));
        assert!(sp.free_frame(f), "the first free lands on the pool");
        assert!(!sp.free_frame(f), "the second free of a frame already on the pool is refused");
        assert_eq!(sp.links.pool_len(9), 1);
        assert_eq!(sp.links.pool_frames(9), alloc::vec![f], "once, not twice");
        // SMP on: the next free of a pool frame is held, not pooled
        assert_eq!(sp.links.pool_pop(9), Some(f));
        sp.hold.epoch = Some(5);
        assert!(sp.frame_tab.word_set(f, 0xDEAD));
        assert!(sp.free_frame(f));
        assert_eq!((sp.links.pool_len(9), sp.links.held_len()), (0, 1), "held, and not on the pool");
        assert!(!sp.free_frame(f), "a held frame cannot be freed again");
        assert_eq!(sp.release_held(4), 0, "held for epoch 5");
        assert!(sp.frame_tab.word_set(f, 0xBEEF)); // a late store through a stale translation
        assert_eq!(sp.release_held(5), 1);
        assert_eq!((sp.links.pool_len(9), sp.links.held_len()), (1, 0), "back on ITS domain's pool");
        assert_eq!(sp.frame_tab.word_get(f), 0, "and scrubbed again");
        // an allocator frame is held out of the allocator and handed back to it
        let g = sp.alloc_frame().expect("a frame");
        assert!(sp.free_frame(g));
        assert_eq!(sp.links.held_len(), 1);
        assert_ne!(sp.alloc_frame(), Some(g), "a held frame is not reissued");
        assert_eq!(sp.release_held(5), 1);
        assert!(sp.take_specific(g), "released: free in the allocator again");
    }

    /// **THE HOLD AND RELEASE PATHS ALLOCATE NOTHING, SO THEY CANNOT FAIL FOR LACK OF MEMORY** (the replacement of the retired `a_failed_hold_reserve_is_exhausted_and_switches_nothing_on`).
    /// The old design reserved room for the held list when SMP tracking was switched on, because a hold at shootdown time must never be refused for memory; the hold is now a handful of writes into
    /// columns sized with the arena, and this test convicts ANY allocation on it: 2,000 pool frames (their domain's record already exists), 2,000 allocator frames and 2,000 region frames are held, every
    /// hold is accepted (a hold that could fail would show as `false`), and all of them are released through the step-limited release, inside `assert_no_alloc`.
    /// Plant `plant_uc2_hold_side_list` (a heap list beside the columns) -> RED (the first hold allocates).
    #[test]
    fn the_hold_and_release_paths_allocate_nothing_and_no_hold_is_refused() {
        let mut sp = Spaces::new();
        let n = 2000usize;
        let mut owned: Vec<u64> = Vec::with_capacity(n);
        for k in 0..n as u64 {
            let f = a(100 + k);
            assert!(sp.take_specific(f) && sp.links.set_owner(f, 9) && sp.links.pool_push(9, f));
            owned.push(f);
        }
        while sp.links.pool_pop(9).is_some() {} // the frames are in use now; the domain keeps its (empty) pool record
        let mut plain: Vec<u64> = Vec::with_capacity(n);
        for _ in 0..n {
            plain.push(sp.alloc_frame().expect("a frame"));
        }
        sp.hold.epoch = Some(1);
        let (held, pooled_back, released) = synthyrion_testalloc::assert_no_alloc(|| {
            let mut ok = true;
            for &f in owned.iter().chain(plain.iter()) {
                ok &= sp.free_frame(f);
            }
            for k in 0..n as u64 {
                ok &= sp.hold_frame(a(5000 + k), false);
            }
            let held = if ok { sp.links.held_len() } else { usize::MAX };
            let mut released = 0usize;
            loop {
                let r = sp.release_held(1);
                if r == 0 {
                    break;
                }
                released += r;
            }
            (held, sp.links.pool_len(9), released)
        });
        assert_eq!(held, 3 * n, "every hold was accepted");
        assert_eq!(released, 3 * n, "and every held frame was released");
        assert_eq!(pooled_back, n, "the pool frames went back to their domain's pool");
        assert_eq!(sp.links.held_len(), 0);
    }

    /// The region scan is clamped to the column: a range that starts or ends past the table is answered from the entries that exist, never by walking past them.
    #[test]
    fn the_region_scan_is_clamped_to_the_table() {
        let mut l = FrameLinks::new(16);
        assert!(l.hold_push(a(15), 0, false));
        assert!(l.unpooled_in(0, usize::MAX), "a range of any length ends at the table's end");
        assert!(l.unpooled_in(15, usize::MAX));
        assert!(!l.unpooled_in(16, usize::MAX) && !l.unpooled_in(usize::MAX, usize::MAX), "a start past the table finds nothing");
        assert!(!l.unpooled_in(0, 15), "and the scan stops at its own end");
    }

    /// A frame held twice keeps one place and the later epoch; a frame on a pool is not held; an address outside the table is refused.
    #[test]
    fn a_frame_held_twice_is_held_once_until_the_later_epoch() {
        let mut l = FrameLinks::new(16);
        assert!(l.hold_push(a(4), 0, false));
        assert!(l.hold_push(a(4), 3, false), "held again");
        assert_eq!(l.held_len(), 1, "one place");
        assert_eq!(l.hold_pop_released(2), None, "released no earlier than the later free allows");
        assert_eq!(l.hold_pop_released(3), Some((a(4), false)));
        assert!(l.set_owner(a(5), 1) && l.pool_push(1, a(5)));
        assert!(!l.hold_push(a(5), 0, true), "a pool frame is not held");
        assert!(!l.hold_push(a(99), 0, true) && !l.hold_push(FRAME_ARENA_BASE - FRAME_SIZE, 0, true) && !l.hold_push(a(1) + 8, 0, true));
        assert!(!l.pool_push(1, a(99)));
    }
}

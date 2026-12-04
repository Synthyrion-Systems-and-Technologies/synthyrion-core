// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE REVOCATION-EPOCH TABLE IN ITS OWN FRAMES** (F29 / F6-F7, EPOCHS-FRAME-1 unit 1, 2026-11-21; coordinator-approved option B). `epochs.rs` keeps the epochs in an [`crate::EpochTable`]: three
//! boxed arrays of `EPOCH_CAP` entries allocated once, in the kernel HEAP. This is the same table as WORDS IN FRAMES the kernel reserves ONCE out of its own arena, read and written through the
//! [`ObjRam`] seam exactly as the share table is (`sharetab.rs`, the precedent): [`EPOCH_TABLE_FRAMES`] of them, derived from the capacity and the slot size, never typed.
//!
//! **Same behaviour as the heap table, by construction and by a differential test** (`tests` below: one operation stream run against both, compared after every step): a sorted array of
//! slots keyed `(kind, id)`, the first `len` occupied, the same counted binary search of at most [`EPOCH_PROBES`] probes, `reserve` at the floor (REFUSED, counted, when the table is full or
//! the floor exhausted), `revoke` bumping in place and NEVER inserting, `release` freeing the slot and raising the floor past the dead epoch. A slot is TWO words: `[id]` and
//! `[kind * 2^32 + epoch]`; a kind is 1..=6, so a live slot's second word is never zero (a vacated slot is ZEROED and a frame never holds a record of an object that is gone). Only the COUNT, the
//! FLOOR and the refusal counter are scalars in the authority: three words of authority state, not per-object state.
//!
//! **Not wired yet (unit 1).** Nothing constructs an [`EpochFrames`] outside the tests: the kernel still mints and verifies through the heap table. Wiring is unit 2 (threading the object memory
//! through the ~85 `mint` / `verify` / `release_object` call sites, reserving the frames at boot on every arch, the host emulation's capacity). The module lands first with its proof so the
//! wiring is a change of storage, not of behaviour (the HEAP-1 unit-1 precedent, `ipcx.rs`).
#![allow(dead_code)] // EPOCHS-WIRE-1: `set_floor` is a test hook; the wiring is in epochs.rs

use crate::limits::EPOCH_CAP;
use crate::objmem::ObjRam;

/// Words of one slot: the object id, and the kind with the epoch.
pub(crate) const EPOCH_SLOT_WORDS: usize = 2;
/// Bytes of one slot.
pub(crate) const EPOCH_SLOT_BYTES: usize = EPOCH_SLOT_WORDS * 8;
/// **The frames the kernel would reserve for the epoch table**: `ceil(EPOCH_CAP * 16 / FRAME_SIZE)` (82 at 20,808 slots).
pub const EPOCH_TABLE_FRAMES: usize = (EPOCH_CAP * EPOCH_SLOT_BYTES).div_ceil(crate::space::FRAME_SIZE as usize);

/// The most probes a search makes: `floor(log2 EPOCH_CAP) + 1`, a COUNTED loop (the same figure as the heap table's, pinned by a test).
pub(crate) const EPOCH_PROBES: usize = 15;
const _: () = assert!(EPOCH_PROBES == (usize::BITS - EPOCH_CAP.leading_zeros()) as usize, "EPOCH_PROBES must be floor(log2 EPOCH_CAP) + 1");

/// The epoch no live object can have (the same value the heap table reserves: a capability stamped with it never verifies).
const EPOCH_DEAD: u32 = u32::MAX;
/// The highest epoch a live object may hold.
const EPOCH_MAX_LIVE: u32 = u32::MAX - 1;

/// 2^32, the weight of the kind in a slot's second word (a literal: no shift by a named constant, no overflow check).
const KIND_UNIT: u64 = 4_294_967_296;

/// The epoch table's scalars and where its first slot is (the physical address of the first reserved frame).
pub(crate) struct EpochFrames {
    len: usize,
    base: u64,
    /// The epoch of every key that has no slot, and the lowest a key reserved from now on may start at. Never decreases, never wraps.
    floor: u32,
    /// Reservations refused because the table was full or the floor exhausted.
    refused: u64,
}

impl EpochFrames {
    pub(crate) const fn new(base: u64) -> Self {
        EpochFrames { len: 0, base, floor: 0, refused: 0 }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// TEST HOOK: set the floor directly.
    #[cfg(test)]
    pub(crate) fn set_floor(&mut self, f: u32) {
        self.floor = f;
    }

    /// **Poison the table**: its floor is the end of the epoch range, so every later reservation is REFUSED (a move onto a window that refused a word must never leave a table that forgot slots).
    pub(crate) fn poison(&mut self) {
        self.floor = EPOCH_MAX_LIVE;
    }

    /// **Copy every live slot, the floor and the refusal count from `old` (read through `old_ram`, the memory the table lived in before) into this table (written through `ram`, the window
    /// the table moves onto)**: the move of the table onto a window attached after some capabilities were minted. `false` when a word is refused. BOUND: one pass over at most
    /// [`EPOCH_CAP`] slots.
    pub(crate) fn rebase_from(&mut self, old: &EpochFrames, old_ram: &ObjRam, ram: &mut ObjRam) -> bool {
        let mut i = 0usize;
        for _ in 0..EPOCH_CAP {
            if i >= old.len {
                break;
            }
            let id = match old.word_pa(i, 0) {
                Some(pa) => old_ram.peek(pa),
                None => 0,
            };
            let w1 = match old.word_pa(i, 1) {
                Some(pa) => old_ram.peek(pa),
                None => 0,
            };
            if !(self.wr(ram, i, 0, id) && self.wr(ram, i, 1, w1)) {
                return false;
            }
            i = i.saturating_add(1);
        }
        self.len = old.len;
        self.floor = old.floor;
        self.refused = old.refused;
        true
    }

    pub(crate) fn floor(&self) -> u32 {
        self.floor
    }

    pub(crate) fn refused(&self) -> u64 {
        self.refused
    }

    /// The address of word `w` of slot `i`, or `None` for a slot past the capacity or an address that wraps.
    fn word_pa(&self, i: usize, w: usize) -> Option<u64> {
        if i >= EPOCH_CAP || w >= EPOCH_SLOT_WORDS {
            return None;
        }
        let off = (i as u64).checked_mul(EPOCH_SLOT_BYTES as u64)?.checked_add((w as u64).checked_mul(8)?)?;
        self.base.checked_add(off)
    }

    fn rd(&self, ram: &ObjRam, i: usize, w: usize) -> u64 {
        match self.word_pa(i, w) {
            Some(pa) => ram.peek(pa),
            None => 0,
        }
    }

    fn wr(&self, ram: &mut ObjRam, i: usize, w: usize, v: u64) -> bool {
        match self.word_pa(i, w) {
            Some(pa) => ram.write(pa, v),
            None => false,
        }
    }

    /// The `(kind, id)` key of slot `i`, or `None` for an empty slot (its second word is zero).
    fn key_at(&self, ram: &ObjRam, i: usize) -> Option<(u8, u64)> {
        let w1 = self.rd(ram, i, 1);
        if w1 == 0 {
            return None;
        }
        // no `u8::try_from(..).ok()?`: a cast behind a range check, so the WCET table needs no TryFrom / Try::branch rows (F29, EPOCHS-WIRE-1)
        let kind = w1 / KIND_UNIT;
        if kind > 255 {
            return None;
        }
        Some((kind as u8, self.rd(ram, i, 0)))
    }

    /// The epoch of slot `i` (the low half of its second word); `None` for an empty slot.
    fn epoch_at(&self, ram: &ObjRam, i: usize) -> Option<u32> {
        let w1 = self.rd(ram, i, 1);
        if w1 == 0 {
            return None;
        }
        u32::try_from(w1 % KIND_UNIT).ok()
    }

    /// The whole slot `i`: `(kind, id, epoch)`.
    fn read_slot(&self, ram: &ObjRam, i: usize) -> Option<(u8, u64, u32)> {
        let (k, id) = match self.key_at(ram, i) {
            Some(x) => x,
            None => return None,
        };
        match self.epoch_at(ram, i) {
            Some(e) => Some((k, id, e)),
            None => None,
        }
    }

    /// Write slot `i` (`None` zeroes it). `false` when the memory refused a word (counted by `ObjRam`).
    fn write_slot(&self, ram: &mut ObjRam, i: usize, s: Option<(u8, u64, u32)>) -> bool {
        let (id, w1) = match s {
            Some((k, id, e)) => (id, u64::from(k).wrapping_mul(KIND_UNIT).wrapping_add(u64::from(e))),
            None => (0, 0),
        };
        let a = self.wr(ram, i, 0, id);
        let b = self.wr(ram, i, 1, w1);
        a && b
    }

    /// Binary search for `(kind, id)`. `Ok(i)`: it is in slot `i`. `Err(i)`: it would go in slot `i`. BOUND: at most [`EPOCH_PROBES`] iterations of a counted loop.
    fn find(&self, ram: &ObjRam, kind: u8, id: u64) -> Result<usize, usize> {
        let (mut lo, mut hi) = (0usize, self.len);
        for _ in 0..EPOCH_PROBES {
            if lo >= hi {
                break;
            }
            let mid = lo.saturating_add(hi.saturating_sub(lo) / 2);
            match self.key_at(ram, mid) {
                Some(k) if k < (kind, id) => lo = mid.saturating_add(1),
                Some(k) if k > (kind, id) => hi = mid,
                Some(_) => return Ok(mid),
                None => return Err(lo),
            }
        }
        Err(lo)
    }

    /// The epoch of `(kind, id)`'s slot, if it has one. BOUND: the search.
    pub(crate) fn slot_of(&self, ram: &ObjRam, kind: u8, id: u64) -> Option<u32> {
        match self.find(ram, kind, id) {
            Ok(i) => self.epoch_at(ram, i),
            Err(_) => None,
        }
    }

    /// The epoch of `(kind, id)`: its slot's, or the floor when it has none.
    pub(crate) fn epoch_of(&self, ram: &ObjRam, kind: u8, id: u64) -> u32 {
        match self.find(ram, kind, id) {
            Ok(i) => self.epoch_at(ram, i).unwrap_or(self.floor),
            Err(_) => self.floor,
        }
    }

    /// Give `(kind, id)` a slot at the floor if it has none. `true` when it has a slot afterwards. `false` (counted) when the table is full, the floor is exhausted, or the memory refused a
    /// word: the caller must then NOT hand out a capability that could verify. BOUND: the search plus a shift of at most [`EPOCH_CAP`] slots.
    pub(crate) fn reserve(&mut self, ram: &mut ObjRam, kind: u8, id: u64) -> bool {
        let pos = match self.find(ram, kind, id) {
            Ok(_) => return true,
            Err(p) => p,
        };
        if self.len >= EPOCH_CAP || self.floor >= EPOCH_MAX_LIVE {
            self.refused = self.refused.saturating_add(1);
            return false;
        }
        // PLANT (`plant_epochtab_insert_off_by_one`): the new key goes one slot past its sorted position, so the table is no longer sorted.
        #[cfg(feature = "plant_epochtab_insert_off_by_one")]
        let pos = if pos < self.len { pos.saturating_add(1) } else { pos };
        // open slot `pos`: shift pos..len up by one, last first (counted: at most EPOCH_CAP iterations)
        let mut i = self.len;
        for _ in 0..EPOCH_CAP {
            if i <= pos {
                break;
            }
            let prev = i.saturating_sub(1);
            let moved = self.read_slot(ram, prev);
            if !self.write_slot(ram, i, moved) {
                return false;
            }
            i = prev;
        }
        if !self.write_slot(ram, pos, Some((kind, id, self.floor))) {
            return false;
        }
        self.len = self.len.saturating_add(1);
        true
    }

    /// Bump `(kind, id)`'s epoch IN PLACE. A reserved key: the new epoch (saturating at the highest live epoch). An unreserved one: `None` and the table is untouched, so naming an id never costs a
    /// slot. INFALLIBLE for a reserved key: it never inserts. BOUND: the search.
    pub(crate) fn revoke(&mut self, ram: &mut ObjRam, kind: u8, id: u64) -> Option<u32> {
        // PLANT (`plant_epochtab_revoke_inserts`): a revoke of an unreserved key reserves it first (naming ids then exhausts the table).
        #[cfg(feature = "plant_epochtab_revoke_inserts")]
        let _ = self.reserve(ram, kind, id);
        let i = match self.find(ram, kind, id) {
            Ok(i) => i,
            Err(_) => return None,
        };
        let (k, sid, e) = match self.read_slot(ram, i) {
            Some(x) => x,
            None => return None,
        };
        let bumped = e.saturating_add(1).min(EPOCH_MAX_LIVE);
        if !self.write_slot(ram, i, Some((k, sid, bumped))) {
            return None;
        }
        Some(bumped)
    }

    /// The object is gone: free its slot and raise the floor past its epoch, so a REUSED key starts above every capability that named this life. A no-op for a key with no slot. The floor
    /// saturates at [`EPOCH_DEAD`], which makes every later reservation refuse (never a wrap). BOUND: the search plus a shift of at most [`EPOCH_CAP`] slots.
    pub(crate) fn release(&mut self, ram: &mut ObjRam, kind: u8, id: u64) {
        let Ok(pos) = self.find(ram, kind, id) else { return };
        let dead = self.epoch_at(ram, pos).unwrap_or(self.floor);
        let mut i = pos;
        for _ in 0..EPOCH_CAP {
            let next = i.saturating_add(1);
            if next >= self.len {
                break;
            }
            let moved = self.read_slot(ram, next);
            if !self.write_slot(ram, i, moved) {
                break;
            }
            i = next;
        }
        // the vacated last slot is zeroed
        let _ = self.write_slot(ram, i, None);
        self.len = self.len.saturating_sub(1);
        // PLANT (`plant_epochtab_release_no_floor`): the floor is not raised past the dead epoch, so a reused key can revive an old capability.
        #[cfg(not(feature = "plant_epochtab_release_no_floor"))]
        {
            self.floor = self.floor.max(dead).saturating_add(1);
        }
        #[cfg(feature = "plant_epochtab_release_no_floor")]
        {
            let _ = dead;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::epochs::EpochTableHeap as EpochTable;

    /// The frame table sits at an address the host emulation accepts (the sparse map keys on any 8-aligned address).
    const BASE: u64 = 0x2000_0000;

    /// xorshift: a fixed pseudo-random stream, so a failure replays.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    fn same(oracle: &EpochTable, t: &EpochFrames, ram: &ObjRam, keys: &[(u8, u64)], step: usize) {
        assert_eq!(oracle.len(), t.len(), "len diverged at step {step}");
        assert_eq!(oracle.floor(), t.floor(), "floor diverged at step {step}");
        assert_eq!(oracle.refused(), t.refused(), "refused diverged at step {step}");
        for &(k, id) in keys {
            assert_eq!(oracle.slot_of(k, id), t.slot_of(ram, k, id), "slot_of({k}, {id:#x}) diverged at step {step}");
            assert_eq!(oracle.epoch_of(k, id), t.epoch_of(ram, k, id), "epoch_of({k}, {id:#x}) diverged at step {step}");
        }
    }

    /// The ids the kernel really uses, beside plain counters: the pseudo-objects at the top of the id space, a reply id and a notification id.
    fn awkward_ids() -> alloc::vec::Vec<u64> {
        alloc::vec![0, 1, 2, 3, 1u64 << 57, u64::MAX, u64::MAX - 1, u64::MAX - 2, u64::MAX - 3, u64::MAX - 4, u64::MAX - 5, 0x8000_0000_0000_0001, 0x4000_0000_0000_0007]
    }

    /// **DIFFERENTIAL: one random operation stream against the heap table and the frame table**; every result and the whole observable state must agree after every step. Keys are drawn from
    /// the awkward ids and from a small counter range of all six kinds, so a key is reserved, revoked, released and reserved again many times (the floor rises), and the Dead reading
    /// (`epoch_of` of a released key) is compared too.
    #[test]
    fn the_frame_table_behaves_exactly_like_the_heap_table() {
        let mut ram = ObjRam::new();
        let mut t = EpochFrames::new(BASE);
        let mut oracle = EpochTable::new();
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let awk = awkward_ids();
        let mut keys: alloc::vec::Vec<(u8, u64)> = alloc::vec::Vec::new();
        for k in 1..=6u8 {
            for &id in &awk {
                keys.push((k, id));
            }
            for id in 10..40u64 {
                keys.push((k, id));
            }
        }
        let (mut reserved, mut refused_new, mut revoked, mut released) = (0u32, 0u32, 0u32, 0u32);
        for step in 0..6_000usize {
            let (k, id) = keys[(rng.next() as usize) % keys.len()];
            match rng.next() % 8 {
                0..=2 => {
                    let a = oracle.reserve(k, id);
                    let b = t.reserve(&mut ram, k, id);
                    assert_eq!(a, b, "reserve({k}, {id:#x}) diverged at step {step}");
                    reserved += u32::from(a);
                }
                3 | 4 => {
                    let a = oracle.revoke(k, id);
                    let b = t.revoke(&mut ram, k, id);
                    assert_eq!(a, b, "revoke({k}, {id:#x}) diverged at step {step}");
                    revoked += u32::from(a.is_some());
                }
                5 | 6 => {
                    let had = oracle.slot_of(k, id).is_some();
                    oracle.release(k, id);
                    t.release(&mut ram, k, id);
                    released += u32::from(had);
                }
                _ => {
                    assert_eq!(oracle.slot_of(k, id), t.slot_of(&ram, k, id), "slot_of diverged at step {step}");
                    assert_eq!(oracle.epoch_of(k, id), t.epoch_of(&ram, k, id), "epoch_of diverged at step {step}");
                }
            }
            if step % 13 == 0 || step < 300 {
                same(&oracle, &t, &ram, &keys, step);
            }
            let _ = &mut refused_new;
        }
        same(&oracle, &t, &ram, &keys, usize::MAX);
        assert!(reserved > 500 && revoked > 500 && released > 500, "the stream compared nothing: {reserved} reserves, {revoked} revokes, {released} releases");
        assert!(t.floor() > 100, "the floor rose through many deaths: {}", t.floor());
    }

    /// The same stream, but over a table pushed to its capacity in ASCENDING order (cheap in the host emulation: an append): full-table refusal, a revoke that still lands on a full table, a
    /// release freeing room, and the floor exhausted at the end of the epoch range.
    #[test]
    fn a_full_table_refuses_counted_and_a_revoke_still_lands() {
        let mut ram = ObjRam::new();
        let mut t = EpochFrames::new(BASE);
        let mut oracle = EpochTable::new();
        for id in 0..EPOCH_CAP as u64 {
            assert!(oracle.reserve(5, id));
            assert!(t.reserve(&mut ram, 5, id), "slot {id} of {EPOCH_CAP}");
        }
        assert_eq!(t.len(), EPOCH_CAP);
        let over = EPOCH_CAP as u64 + 5;
        assert_eq!((oracle.reserve(5, over), t.reserve(&mut ram, 5, over)), (false, false), "the next id is refused");
        assert_eq!(t.refused(), 1);
        assert_eq!((oracle.revoke(5, 10), t.revoke(&mut ram, 5, 10)), (Some(1), Some(1)), "a revoke lands on a full table");
        assert_eq!(t.len(), EPOCH_CAP, "and inserts nothing");
        oracle.release(5, 1);
        t.release(&mut ram, 5, 1);
        assert_eq!(t.len(), EPOCH_CAP - 1);
        assert_eq!((oracle.reserve(5, over), t.reserve(&mut ram, 5, over)), (true, true), "a released slot lets the next key in");
        let keys: alloc::vec::Vec<(u8, u64)> = [0u64, 1, 2, 10, 11, over, EPOCH_CAP as u64 - 1].iter().map(|&id| (5u8, id)).collect();
        same(&oracle, &t, &ram, &keys, 0);
    }

    /// The floor never wraps: at the end of the epoch range a reservation is REFUSED, and a release at the top stays at the top.
    #[test]
    fn the_floor_never_wraps_it_refuses() {
        let mut ram = ObjRam::new();
        let mut t = EpochFrames::new(BASE);
        t.floor = EPOCH_MAX_LIVE - 1;
        assert!(t.reserve(&mut ram, 5, 1));
        t.release(&mut ram, 5, 1);
        assert_eq!(t.floor(), EPOCH_MAX_LIVE, "floor reached the last live epoch");
        assert!(!t.reserve(&mut ram, 5, 2), "at the end of the epoch range a reservation is REFUSED");
        t.release(&mut ram, 5, 2); // no slot: a no-op
        assert_eq!(t.floor(), EPOCH_MAX_LIVE);
        t.floor = u32::MAX;
        assert!(!t.reserve(&mut ram, 5, 3));
        t.floor = EPOCH_MAX_LIVE - 1;
        assert!(t.reserve(&mut ram, 5, 3));
        t.release(&mut ram, 5, 3);
        t.release(&mut ram, 5, 3);
        assert!(t.floor() >= EPOCH_MAX_LIVE - 1, "never goes backwards: {}", t.floor());
    }

    /// Naming ids nobody reserved costs no slot and no word; a released slot leaves no word behind (the host emulation holds only non-zero words).
    #[test]
    fn a_revoke_of_an_unreserved_key_touches_nothing_and_a_vacated_slot_is_zero() {
        let mut ram = ObjRam::new();
        let mut t = EpochFrames::new(BASE);
        assert!(t.reserve(&mut ram, 5, 7));
        assert_eq!(t.revoke(&mut ram, 5, 7), Some(1));
        for id in 1000..1300u64 {
            assert_eq!(t.revoke(&mut ram, 5, id), None);
        }
        assert_eq!(t.len(), 1, "naming 300 unreserved ids must not grow the table (plant_epochtab_revoke_inserts: it does)");
        for id in 20..30u64 {
            assert!(t.reserve(&mut ram, 5, id));
        }
        while t.len() > 0 {
            let (k, id, _) = t.read_slot(&ram, 0).expect("slot 0");
            t.release(&mut ram, k, id);
        }
        for i in 0..40 {
            for w in 0..EPOCH_SLOT_WORDS {
                assert_eq!(t.rd(&ram, i, w), 0, "slot {i} word {w} must be zero once the table is empty");
            }
        }
    }

    /// The table is sorted by `(kind, id)` after any sequence (the property the binary search stands on), checked through the slots themselves, not through `find`.
    #[test]
    fn the_slots_stay_sorted_by_kind_then_id() {
        let mut ram = ObjRam::new();
        let mut t = EpochFrames::new(BASE);
        let mut rng = Rng(0x1234_5678_9ABC_DEF1);
        for _ in 0..2_000 {
            let (k, id) = (1 + (rng.next() % 6) as u8, rng.next() % 64);
            match rng.next() % 3 {
                0 | 1 => {
                    let _ = t.reserve(&mut ram, k, id);
                }
                _ => t.release(&mut ram, k, id),
            }
        }
        let keys: alloc::vec::Vec<(u8, u64)> = (0..t.len()).map(|i| t.key_at(&ram, i).expect("occupied")).collect();
        assert!(keys.len() > 20, "the stream left a table to check");
        assert!(keys.windows(2).all(|w| w[0] < w[1]), "slots are strictly ascending by (kind, id): {keys:?}");
    }

    /// The reservation is derived from the capacity, and the probe count from the capacity too.
    #[test]
    fn the_reservation_is_derived_from_the_capacity() {
        assert!(EPOCH_TABLE_FRAMES * 4096 >= EPOCH_CAP * EPOCH_SLOT_BYTES);
        assert!((EPOCH_TABLE_FRAMES - 1) * 4096 < EPOCH_CAP * EPOCH_SLOT_BYTES, "one frame fewer would not hold the table");
        assert_eq!(EPOCH_PROBES, crate::epochs::EPOCH_PROBES, "the same search bound as the heap table");
        assert_eq!(EPOCH_TABLE_FRAMES, 82);
    }
}

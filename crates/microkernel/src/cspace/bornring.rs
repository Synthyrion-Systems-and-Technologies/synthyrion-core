// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE REGION BOOKKEEPING AS A RING THROUGH THE CAPABILITY SLOTS** (HEAP-C unit 2b; `BornMap` is gone from the heap). "Which capabilities keep object `o` alive" used to be a heap
//! `BTreeMap<object, Vec<capability>>` with two copies of every list. It is now what seL4 does for its mapping database: the links live in the capability's own SLOT, in the memory of the
//! CNode that holds it. Each slot has a 16-byte SIDECAR CELL (after the CNode's journal block, see `framenodes.rs`) that holds the slot's place in a circular doubly linked ring of every slot whose
//! capability keeps the same object alive, and the object's HEADER holds one word, `born`: the place of the ring's first member (0 = no capability keeps it alive). No heap, no allocation: every
//! operation here reads every cell it will write BEFORE it writes the first, and a refused read refuses the whole operation with nothing changed.
//!
//! ```text
//!  cell word 0   bit 63 member flag | prev place (24 bits, from bit 24) | next place (24 bits)      (all zero = the slot is in no ring)
//!  cell word 1   low half: check word of word 0 at the slot's place | high half: the same under the second index (so a flip in either half of word 1 shows)
//! ```
//!
//! A PLACE is `(cn_idx << 8) | slot`, 22 bits, the same place the capability records use. A cell that fails its check words is a SEAL FAILURE: the operation is refused (counted), nothing trusts it,
//! and the scrubber REBUILDS the object's ring from the capability records, whose `obj` words are the mirror (`capheal.rs`).
//!
//! This file is the algorithm, written ONCE as the macro `ring_algorithms!` (the methods; each instantiation writes its own `impl` header) and instantiated for the frames (`KRing`, `RingRead` in `bornglue.rs`) and for a plain map in the differential test below.
use synthyrion_kheal::check_word;

/// Words and bytes of one sidecar cell.
pub(crate) const CELL_WORDS: usize = 2;
pub(crate) const CELL_BYTES: usize = CELL_WORDS * 8;
/// Bits of one place field in a cell, and the largest place a field holds.
const FIELD_BITS: u32 = 24;
const FIELD_MASK: u64 = (1u64 << FIELD_BITS) - 1;
const MEMBER_FLAG: u64 = 1u64 << 63;
/// The domain of a cell's check words ("BORN").
const DOM_CELL: u64 = 0x424F_524E;
/// A place is `cn_idx (14 bits) << 8 | slot (8 bits)`.
pub(crate) const PLACE_BITS: u32 = 22;
const _: () = assert!(PLACE_BITS <= FIELD_BITS, "a place fits a cell field");
const _: () = assert!(2 * FIELD_BITS < 63, "both fields sit below the member flag");
const _: () = assert!(CELL_BYTES == 16, "the CNode charge counts a 16-byte cell per slot (cspace::CNODE_SIDECAR_BYTES)");
const _: () = assert!(CELL_WORDS * 8 == CELL_BYTES, "a cell is two words");

/// How many steps a walk of a ring takes at most: the number of capability records the kernel can hold.
pub(crate) const WALK_MAX: usize = crate::limits::MAX_CAP_NODES;

/// What a cell holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BornCellState {
    /// All zero: the slot is in no ring.
    Free,
    /// In a ring: the places of the next and the previous member (a ring of one names itself twice).
    Member { next: u32, prev: u32 },
    /// The cell fails its check words (or is half set): a seal failure, never trusted.
    Bad,
}

/// The two words of a cell for `Member { next, prev }` at `place`.
pub(crate) fn encode(next: u32, prev: u32, place: u64) -> [u64; CELL_WORDS] {
    let w0 = MEMBER_FLAG | (u64::from(prev) & FIELD_MASK).wrapping_shl(FIELD_BITS) | (u64::from(next) & FIELD_MASK);
    [w0, sums(w0, place)]
}

fn sums(w0: u64, place: u64) -> u64 {
    let lo = u64::from(check_word(DOM_CELL, place, 0, w0));
    let hi = u64::from(check_word(DOM_CELL, place, 1, w0));
    lo | hi.wrapping_shl(32)
}

/// What the two words at `place` say. PLANT (feature `plant_born_cell_unchecked`): the check words are not looked at, so a flipped cell reads as whatever it now says.
pub(crate) fn decode(w: [u64; CELL_WORDS], place: u64) -> BornCellState {
    let [w0, w1] = w;
    if w0 == 0 && w1 == 0 {
        return BornCellState::Free;
    }
    #[cfg(not(feature = "plant_born_cell_unchecked"))]
    if w1 != sums(w0, place) {
        return BornCellState::Bad;
    }
    if w0 & MEMBER_FLAG == 0 {
        return BornCellState::Bad;
    }
    BornCellState::Member { next: (w0 & FIELD_MASK) as u32, prev: (w0.wrapping_shr(FIELD_BITS) & FIELD_MASK) as u32 }
}

/// How a walk of the ring from the header's first member ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Walk {
    /// Every cell checked, the ring closed after this many members.
    Closed(usize),
    /// A cell failed, a link disagreed with its neighbour, or the ring did not close within [`WALK_MAX`].
    Broken,
}

/// The ring algorithms, written ONCE and instantiated for each concrete memory (`impl T { ring_algorithms!(); }`): `T` supplies `ring_cell`, `ring_set_cell`, `ring_head`, `ring_set_head` (see the doc of
/// `KRing` in `bornglue.rs`). They are inherent methods on a concrete type, not a generic over a trait, so the WCET analysis reads every call it makes (a generic trait call is a missing callee row).
macro_rules! ring_algorithms {
    () => {
        // F29 ring_* (2026-11-21): the macro expands to the METHODS only; the `impl` header is written at each instantiation (`impl KRing<'_> { ring_algorithms!(); }`), so the WCET
        // analysis reads the owner type from a hand-written `impl` line (`KRing::ring_insert`) instead of the `$T` of a macro-expanded header (every instantiation was `$T::ring_insert`).
            pub(crate) fn ring_member(&self, place: u32) -> Option<(u32, u32)> {
                match self.ring_cell(place) {
                    $crate::cspace::bornring::BornCellState::Member { next, prev } => Some((next, prev)),
                    $crate::cspace::bornring::BornCellState::Free | $crate::cspace::bornring::BornCellState::Bad => None,
                }
            }

            /// Whether `self.ring_insert(place)` can be made: the slot is in no ring, the header reads and, if the ring has members, its first member and the last one read.
            pub(crate) fn ring_insert_ready(&self, place: u32) -> bool {
                if self.ring_cell(place) != $crate::cspace::bornring::BornCellState::Free {
                    return false;
                }
                match self.ring_head() {
                    None => false,
                    Some(None) => true,
                    Some(Some(h)) => match self.ring_member(h) {
                        None => false,
                        Some((_, last)) => last == h || self.ring_member(last).is_some(),
                    },
                }
            }

            /// Put the slot at `place` into the ring as the LAST member. `false`, nothing changed, when it is not ready (see [`insert_ready`]).
            pub(crate) fn ring_insert(&mut self, place: u32) -> bool {
                // PLANT (feature `plant_born_alloc`): the insert allocates (a map node or a Vec on the path, as the heap map did)
                #[cfg(feature = "plant_born_alloc")]
                {
                    let v: alloc::vec::Vec<u32> = alloc::vec![place; 4];
                    core::hint::black_box(&v);
                }
                if !self.ring_insert_ready(place) {
                    return false;
                }
                let Some(head) = self.ring_head() else { return false };
                let Some(h) = head else {
                    // the first member: a ring of one
                    return self.ring_set_cell(place, Some((place, place))) && self.ring_set_head(Some(place));
                };
                let Some((_, last)) = self.ring_member(h) else { return false };
                if last == h {
                    // a ring of one gets a second member: each names the other twice
                    return self.ring_set_cell(place, Some((h, h))) && self.ring_set_cell(h, Some((place, place)));
                }
                let Some((last_next, last_prev)) = self.ring_member(last) else { return false };
                let Some((h_next, _)) = self.ring_member(h) else { return false };
                #[cfg(feature = "plant_born_insert_half")]
                {
                    // PLANT: the new member is linked after the last but the first's `prev` is left naming the old last: the ring is broken
                    let _ = (last_next, h_next);
                    return self.ring_set_cell(place, Some((h, last))) && self.ring_set_cell(last, Some((place, last_prev)));
                }
                #[cfg(not(feature = "plant_born_insert_half"))]
                {
                    let _ = last_next;
                    self.ring_set_cell(place, Some((h, last))) && self.ring_set_cell(last, Some((place, last_prev))) && self.ring_set_cell(h, Some((h_next, place)))
                }
            }

            /// Whether `self.ring_remove(place)` can be made: the slot is in the ring, and the two neighbours (and the header, to move its first member) read. `Some(true)` when it is the only member.
            pub(crate) fn ring_remove_ready(&self, place: u32) -> Option<bool> {
                let (next, prev) = self.ring_member(place)?;
                if next == place {
                    return if prev == place && self.ring_head() == Some(Some(place)) { Some(true) } else { None };
                }
                self.ring_member(next)?;
                self.ring_member(prev)?;
                self.ring_head()?;
                Some(false)
            }

            /// Take the slot at `place` out of its ring: `Some(true)` when the ring is now EMPTY (the last capability to the object went), `Some(false)` when members remain, `None` (nothing changed) when
            /// the slot is in no ring or a cell it needs does not read.
            pub(crate) fn ring_remove(&mut self, place: u32) -> Option<bool> {
                let only = self.ring_remove_ready(place)?;
                let (next, prev) = self.ring_member(place)?;
                if only {
                    return if self.ring_set_head(None) && self.ring_set_cell(place, None) { Some(true) } else { None };
                }
                let (n_next, _) = self.ring_member(next)?;
                let (_, p_prev) = self.ring_member(prev)?;
                if next == prev {
                    // two members: the other becomes a ring of one
                    if !self.ring_set_cell(next, Some((next, next))) {
                        return None;
                    }
                } else if !(self.ring_set_cell(prev, Some((next, p_prev))) && self.ring_set_cell(next, Some((n_next, prev)))) {
                    return None;
                }
                if self.ring_head() == Some(Some(place)) && !self.ring_set_head(Some(next)) {
                    return None;
                }
                // PLANT (feature `plant_born_remove_keeps_cell`): the removed slot's own cell is left in the ring
                #[cfg(not(feature = "plant_born_remove_keeps_cell"))]
                if !self.ring_set_cell(place, None) {
                    return None;
                }
                Some(false)
            }

            /// Whether `self.ring_replace(from, to)` can be made: `from` is in the ring, `to` is in none, and the two neighbours (or, for a ring of one, the header) read.
            pub(crate) fn ring_replace_ready(&self, from: u32, to: u32) -> bool {
                if from == to || self.ring_cell(to) != $crate::cspace::bornring::BornCellState::Free || self.ring_head().is_none() {
                    return false;
                }
                let Some((next, prev)) = self.ring_member(from) else { return false };
                if next == from {
                    return prev == from && self.ring_head() == Some(Some(from));
                }
                prev != from && self.ring_member(next).is_some() && self.ring_member(prev).is_some()
            }

            /// A capability MOVES from the slot at `from` to the empty slot at `to` (a Move changes the slot): the new slot takes the old one's place in the ring, in ONE edit (the neighbours, and the header
            /// when `from` was its first member, now name `to`), then `from` is free. `false`, nothing changed, when it is not ready.
            pub(crate) fn ring_replace(&mut self, from: u32, to: u32) -> bool {
                if !self.ring_replace_ready(from, to) {
                    return false;
                }
                let Some((next, prev)) = self.ring_member(from) else { return false };
                if next == from {
                    return self.ring_set_cell(to, Some((to, to))) && self.ring_set_head(Some(to)) && self.ring_set_cell(from, None);
                }
                if !self.ring_set_cell(to, Some((next, prev))) {
                    return false;
                }
                if next == prev {
                    // two members: the other one names `to` on both sides
                    if !self.ring_set_cell(next, Some((to, to))) {
                        return false;
                    }
                } else {
                    let (Some((_, p_prev)), Some((n_next, _))) = (self.ring_member(prev), self.ring_member(next)) else { return false };
                    if !(self.ring_set_cell(prev, Some((to, p_prev))) && self.ring_set_cell(next, Some((n_next, to)))) {
                        return false;
                    }
                }
                if self.ring_head() == Some(Some(from)) && !self.ring_set_head(Some(to)) {
                    return false;
                }
                self.ring_set_cell(from, None)
            }

            /// Whether `self.ring_unlink(place)` can be made: the slot is in a ring and its two neighbours read. The HEADER is not looked at.
            pub(crate) fn ring_unlink_ready(&self, place: u32) -> bool {
                match self.ring_member(place) {
                    None => false,
                    Some((next, prev)) => next == place || (self.ring_member(next).is_some() && self.ring_member(prev).is_some()),
                }
            }

            /// Take the slot at `place` out of its ring through the CELLS ONLY, for an object whose header does not read (it is being condemned: nothing can say whether the ring is now empty, and the
            /// header's first member cannot be moved, but the neighbours must not keep naming a slot that is going). `false`, nothing changed, when it is not ready.
            pub(crate) fn ring_unlink(&mut self, place: u32) -> bool {
                if !self.ring_unlink_ready(place) {
                    return false;
                }
                let Some((next, prev)) = self.ring_member(place) else { return false };
                if next != place {
                    if next == prev {
                        if !self.ring_set_cell(next, Some((next, next))) {
                            return false;
                        }
                    } else {
                        let (Some((n_next, _)), Some((_, p_prev))) = (self.ring_member(next), self.ring_member(prev)) else { return false };
                        if !(self.ring_set_cell(prev, Some((next, p_prev))) && self.ring_set_cell(next, Some((n_next, prev)))) {
                            return false;
                        }
                    }
                }
                self.ring_set_cell(place, None)
            }

            /// Whether the slot at `place` is the ONLY member of its ring: `None` when it is in no ring or its cell does not read.
            /// PLANT (feature `plant_born_sole_wrong`): any member of a ring that has a neighbour other than itself on the next side OR the previous side still counts as sole when the ring has two.
            pub(crate) fn ring_is_sole(&self, place: u32) -> Option<bool> {
                let (next, prev) = self.ring_member(place)?;
                #[cfg(feature = "plant_born_sole_wrong")]
                {
                    return Some(next == place || prev == place || next == prev);
                }
                #[cfg(not(feature = "plant_born_sole_wrong"))]
                {
                    Some(next == place && prev == place)
                }
            }

            /// Walk the ring from the first member, calling `ok(place)` on each (the caller says whether the slot's record really keeps this object alive), checking that every `next.prev` and `prev.next` agree.
            pub(crate) fn ring_walk(&self, ok: &mut dyn FnMut(u32) -> bool) -> $crate::cspace::bornring::Walk {
                let Some(first) = self.ring_head() else { return $crate::cspace::bornring::Walk::Broken };
                let Some(first) = first else { return $crate::cspace::bornring::Walk::Closed(0) };
                let mut cur = first;
                let mut n = 0usize;
                for _ in 0..$crate::cspace::bornring::WALK_MAX {
                    let Some((next, prev)) = self.ring_member(cur) else { return $crate::cspace::bornring::Walk::Broken };
                    let Some((_, next_prev)) = self.ring_member(next) else { return $crate::cspace::bornring::Walk::Broken };
                    let Some((prev_next, _)) = self.ring_member(prev) else { return $crate::cspace::bornring::Walk::Broken };
                    if next_prev != cur || prev_next != cur || !ok(cur) {
                        return $crate::cspace::bornring::Walk::Broken;
                    }
                    n = n.saturating_add(1);
                    if next == first {
                        return $crate::cspace::bornring::Walk::Closed(n);
                    }
                    cur = next;
                }
                $crate::cspace::bornring::Walk::Broken
            }

            /// Rebuild the ring of the object from `places` (the slots whose records name it, any order): every cell rewritten, the header pointed at the first. `false` when a write was refused.
            pub(crate) fn ring_rebuild(&mut self, places: &[u32]) -> bool {
                let Some(&first) = places.first() else { return self.ring_set_head(None) };
                let last = places.last().copied().unwrap_or(first);
                let mut prev = last;
                let mut ok = true;
                for (i, &p) in places.iter().enumerate() {
                    let next = places.get(i.saturating_add(1)).copied().unwrap_or(first);
                    ok &= self.ring_set_cell(p, Some((next, prev)));
                    prev = p;
                }
                ok && self.ring_set_head(Some(first))
            }
    };
}
pub(crate) use ring_algorithms;

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[derive(Default)]
    struct Model {
        cells: BTreeMap<u32, BornCellState>,
        head: Option<u32>,
        bad_head: bool,
        refuse: Option<u32>,
    }

    impl Model {
        fn ring_cell(&self, place: u32) -> BornCellState {
            self.cells.get(&place).copied().unwrap_or(BornCellState::Free)
        }
        fn ring_set_cell(&mut self, place: u32, c: Option<(u32, u32)>) -> bool {
            if self.refuse == Some(place) {
                return false;
            }
            match c {
                Some((next, prev)) => self.cells.insert(place, BornCellState::Member { next, prev }),
                None => self.cells.remove(&place),
            };
            true
        }
        fn ring_head(&self) -> Option<Option<u32>> {
            if self.bad_head {
                None
            } else {
                Some(self.head)
            }
        }
        fn ring_set_head(&mut self, h: Option<u32>) -> bool {
            self.head = h;
            true
        }
    }

    #[allow(dead_code)]
    impl Model {
        ring_algorithms!();
    }

    fn members_in_order(m: &Model) -> Vec<u32> {
        let mut v = Vec::new();
        let mut ok = |p: u32| {
            v.push(p);
            true
        };
        assert!(matches!(m.ring_walk(&mut ok), Walk::Closed(_)), "the ring closes and every link agrees");
        v
    }

    /// **The ring answers exactly as the list it replaces** over 4,000 random inserts and removes of 40 places: after every step the walk from the header names the model's members in insertion order,
    /// `remove` says "emptied" exactly when the model's list became empty, and `is_sole` is "exactly one member".
    /// Planted faults: `plant_born_remove_keeps_cell`, `plant_born_insert_half`, `plant_born_sole_wrong` -> RED.
    #[test]
    fn the_ring_answers_exactly_as_the_list_it_replaces() {
        let mut m = Model::default();
        let mut list: Vec<u32> = Vec::new();
        let mut seed = 0x2545_F491_4F6C_DD1Du64;
        for _ in 0..4_000 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let p = (seed % 40) as u32;
            if list.contains(&p) {
                let emptied = m.ring_remove(p);
                list.retain(|x| *x != p);
                assert_eq!(emptied, Some(list.is_empty()), "remove of {p}");
            } else {
                assert!(m.ring_insert(p), "insert of {p}");
                list.push(p);
            }
            let walked = members_in_order(&m);
            // the ring starts at the header's first member; the list order is the insertion order, which the ring keeps from there
            let at = list.iter().position(|x| Some(*x) == m.head).unwrap_or(0);
            let mut expect = list.clone();
            expect.rotate_left(at);
            assert_eq!(walked, expect);
            for q in 0..40u32 {
                if list.contains(&q) {
                    assert_eq!(m.ring_is_sole(q), Some(list.len() == 1), "sole {q} of {list:?}");
                } else {
                    assert_eq!(m.ring_is_sole(q), None);
                    assert_eq!(m.ring_cell(q), BornCellState::Free, "a slot in no ring has a free cell");
                }
            }
        }
    }

    /// **A ring edit that cannot read what it needs changes NOTHING.** With the neighbour's cell bad, `insert` and `remove` answer refused and no cell, no header word moved.
    #[test]
    fn a_refused_edit_changes_nothing() {
        let mut m = Model::default();
        for p in [1u32, 2, 3] {
            assert!(m.ring_insert(p));
        }
        let before = (m.cells.clone(), m.head);
        m.cells.insert(3, BornCellState::Bad);
        let snap = (m.cells.clone(), m.head);
        assert!(!m.ring_insert(9), "the last member does not read: refused");
        assert_eq!(m.ring_remove(1), None, "a neighbour does not read: refused");
        assert_eq!((m.cells.clone(), m.head), snap, "nothing moved");
        m.cells = before.0;
        m.bad_head = true;
        assert!(!m.ring_insert(9), "a header that does not read refuses");
        assert_eq!(m.ring_remove(1), None);
    }

    /// **The cell codec: every single-bit flip of a sealed cell is a seal failure**, never another member; an all-zero cell is free.
    /// Planted fault: `plant_born_cell_unchecked` -> RED.
    #[test]
    fn every_bit_flip_of_a_cell_is_a_seal_failure() {
        let place = (5u64 << 8) | 7;
        let w = encode(0x1234, 0x2345, place);
        assert_eq!(decode(w, place), BornCellState::Member { next: 0x1234, prev: 0x2345 });
        assert_eq!(decode([0, 0], place), BornCellState::Free);
        assert_eq!(decode(w, place ^ 1), BornCellState::Bad, "a cell copied to another slot fails its check");
        for word in 0..2 {
            for bit in 0..64 {
                let mut x = w;
                if let Some(s) = x.get_mut(word) {
                    *s ^= 1u64 << bit;
                }
                assert_eq!(decode(x, place), BornCellState::Bad, "flip of word {word} bit {bit}");
            }
        }
    }

    /// **A Move puts the new slot where the old one was in the ring**, whatever the ring's size and wherever the header's first member is: after every random move the walk names the same
    /// members in the same order with `to` in place of `from`, and the old slot's cell is free.
    #[test]
    fn a_move_takes_the_old_slots_place_in_the_ring() {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        for round in 0..300u32 {
            let mut m = Model::default();
            let n = 1 + (round % 6);
            let mut list: Vec<u32> = (0..n).collect();
            for p in &list {
                assert!(m.ring_insert(*p));
            }
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let at = (seed % u64::from(n)) as usize;
            let (from, to) = (list[at], 100 + round);
            let order_before = members_in_order(&m);
            assert!(m.ring_replace(from, to), "round {round}");
            list[at] = to;
            let walked = members_in_order(&m);
            let expect: Vec<u32> = order_before.iter().map(|x| if *x == from { to } else { *x }).collect();
            assert_eq!(walked, expect, "round {round}");
            assert_eq!(m.ring_cell(from), BornCellState::Free);
            assert!(!m.ring_replace(to, to), "a move onto itself is refused");
        }
    }

    /// **`rebuild` makes a ring the walk accepts** from any order of places, and an empty list empties the header.
    #[test]
    fn rebuild_makes_a_ring_the_walk_accepts() {
        let mut m = Model::default();
        assert!(m.ring_rebuild(&[7, 3, 9, 1]));
        assert_eq!(members_in_order(&m), vec![7, 3, 9, 1]);
        assert!(m.ring_rebuild(&[4]));
        assert_eq!(m.ring_is_sole(4), Some(true));
        assert!(m.ring_rebuild(&[]));
        assert_eq!(m.head, None);
    }
}

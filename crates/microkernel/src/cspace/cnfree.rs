// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE CNODE INDEX FREE LIST WITHOUT ALLOCATION** (F29 CNFREE-1, coordinator 2026-11-23). The CNode table index allocator used to keep the indices given back by destroyed CNodes in a growing `Vec<u16>`
//! (`cn_free`): kernel heap state that grew with the number of CNodes destroyed together, and an allocating `push` the WCET analyser deliberately never costs. This is the replacement: an INTRUSIVE LIST
//! threaded through a table of `MAX_CNODES` links, one per table index, allocated ONCE at construction (as `cn_by_idx` is) and never grown.
//!
//! ```text
//!   head ──> i3 ──> i9 ──> i1 ──> NIL            next[i] = the index below i on the stack, NIL at the bottom, OUT when i is not on the list
//! ```
//!
//! * `push(i)` and `pop()` are O(1), no loop, no allocation. The list is a LIFO stack exactly as the `Vec` was, so the order in which indices are reused is unchanged (`tests/cn_free_churn.rs`, the
//!   differential against a model `Vec`).
//! * An index is on the list AT MOST ONCE: `next[i] == OUT` means "not on the list" and `push` refuses (returns `false`, counted by the caller if it cares) an index that is already on it or past
//!   the table. A double free would otherwise close a cycle; this makes it impossible. Nothing real is refused: an index is given back once per life of its CNode (`CNODE-HDR-1`: only when
//!   both halves of the CNode are gone).
//! * MEASURED MAXIMUM: the list holds at most `MAX_CNODES` indices (one link each), so a push never fails for want of room; `len` is exact.
//!
//! PLANT (feature `plant_cn_free_vec_push`): every push leaks one small allocation (the old growth back, with no heap FIELD for the inventory to see): `tests/cn_free_churn.rs` must go RED on heap growth.
use crate::limits::MAX_CNODES;
use alloc::vec::Vec;

/// The end of the list.
const NIL: u16 = u16::MAX;
/// The bottom of the dying chain (the same sentinel as the end of the free list).
pub(crate) const DYING_NIL: u16 = NIL;
/// "Not on the list" (an index that is live, never used, or already given back and taken again).
const OUT: u16 = u16::MAX - 1;
const _: () = assert!(MAX_CNODES < OUT as usize, "every table index is below the two sentinels");

/// The free list of CNode table indices.
#[derive(Clone, Debug)]
pub(crate) struct CnFree {
    next: Vec<u16>,
    head: u16,
    len: u32,
}

impl CnFree {
    /// The empty list: the link table is allocated here, ONCE, at its full size.
    pub(crate) fn new() -> Self {
        CnFree { next: alloc::vec![OUT; MAX_CNODES], head: NIL, len: 0 }
    }

    /// Give index `i` back. `false` (nothing changed) when `i` is past the table or already on the list.
    pub(crate) fn push(&mut self, i: u16) -> bool {
        let below = self.head;
        let Some(link) = self.next.get_mut(usize::from(i)) else { return false };
        if *link != OUT {
            return false;
        }
        *link = below;
        self.head = i;
        self.len = self.len.saturating_add(1);
        // PLANT (feature `plant_cn_free_vec_push`): the old growth, back: every index given back leaks one small allocation (heap that only grows with the churn)
        if cfg!(feature = "plant_cn_free_vec_push") {
            core::mem::forget(alloc::vec![i; 8]);
        }
        true
    }

    /// Take the most recently given-back index, or `None` when the list is empty.
    pub(crate) fn pop(&mut self) -> Option<u16> {
        if self.head == NIL {
            return None;
        }
        let top = self.head;
        let link = self.next.get_mut(usize::from(top))?;
        let below = *link;
        *link = OUT;
        self.head = below;
        self.len = self.len.saturating_sub(1);
        Some(top)
    }

    /// DQ-CNODE-LIST-1 (F29 U-B2b): the DYING CNodes are chained through THIS table too. A table index is FREE (on the list above), DYING (its link names the dying CNode below it, or `DYING_NIL`) or neither (`OUT`): never both, because
    /// a link is either `OUT` or in use. `dying_enter` therefore refuses an index that is free or already dying, and `push` (the free list) refuses an index that is dying, so an index leaves the dying chain BEFORE it can be
    /// freed (CNODE-HDR-1's one lifetime). Zero new bytes: the head and the length live in the destruction queue's guarded table.
    pub(crate) fn dying_enter(&mut self, i: u16, below: u16) -> bool {
        let Some(link) = self.next.get_mut(usize::from(i)) else { return false };
        if *link != OUT {
            return false;
        }
        *link = below;
        true
    }

    /// The index below the dying CNode `i` (`DYING_NIL` at the bottom); `None` when `i` is not dying (its link is `OUT`, or it is past the table).
    pub(crate) fn dying_below(&self, i: u16) -> Option<u16> {
        let link = *self.next.get(usize::from(i))?;
        if link == OUT {
            None
        } else {
            Some(link)
        }
    }

    /// REBUILD: chain the registered, dying CNode `i` above `below` WHATEVER its link says now (its old link belonged to a chain that was cut and may be corrupt). The caller has checked the dying predicate (registered,
    /// its object gone): a registered CNode's index is never on the free list, so this cannot touch a free index's link. `false` past the table.
    pub(crate) fn dying_relink(&mut self, i: u16, below: u16) -> bool {
        match self.next.get_mut(usize::from(i)) {
            Some(link) => {
                *link = below;
                true
            }
            None => false,
        }
    }

    /// `i` leaves the dying chain (its link is `OUT` again, so it may be freed). `false` when it was not dying.
    pub(crate) fn dying_leave(&mut self, i: u16) -> bool {
        match self.next.get_mut(usize::from(i)) {
            Some(link) if *link != OUT => {
                *link = OUT;
                true
            }
            _ => false,
        }
    }

    /// TEST HOOK: overwrite the link of index `i` (a corrupted dying link).
    #[cfg(all(test, feature = "fault_injection"))]
    pub(crate) fn inject_link(&mut self, i: u16, v: u16) -> bool {
        match self.next.get_mut(usize::from(i)) {
            Some(link) => {
                *link = v;
                true
            }
            None => false,
        }
    }

    /// How many indices are on the list.
    #[allow(dead_code)]
    pub(crate) fn len(&self) -> usize {
        self.len as usize
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn it_is_a_lifo_stack_like_the_vec_it_replaces() {
        let mut f = CnFree::new();
        assert_eq!(f.pop(), None);
        for i in [5u16, 2, 9, 0] {
            assert!(f.push(i));
        }
        assert_eq!(f.len(), 4);
        assert_eq!((f.pop(), f.pop(), f.pop(), f.pop(), f.pop()), (Some(0), Some(9), Some(2), Some(5), None));
        assert_eq!(f.len(), 0);
    }

    #[test]
    fn an_index_is_on_the_list_at_most_once_and_a_taken_index_can_come_back() {
        let mut f = CnFree::new();
        assert!(f.push(7));
        assert!(!f.push(7), "a double free would close a cycle: refused");
        assert_eq!(f.len(), 1);
        assert_eq!(f.pop(), Some(7));
        assert!(f.push(7), "once taken it may be given back again");
        assert!(!f.push(u16::try_from(MAX_CNODES).unwrap_or(u16::MAX)), "past the table: refused");
    }

    /// THE MEASURED MAXIMUM: every one of the `MAX_CNODES` indices fits, the list is exactly that long, and a push never fails for want of room.
    #[test]
    fn the_list_holds_every_index_of_the_table() {
        let mut f = CnFree::new();
        for i in 0..MAX_CNODES {
            assert!(f.push(u16::try_from(i).expect("below the sentinels")), "index {i}");
        }
        assert_eq!(f.len(), MAX_CNODES);
        for i in (0..MAX_CNODES).rev() {
            assert_eq!(f.pop(), Some(u16::try_from(i).expect("below the sentinels")));
        }
        assert_eq!(f.pop(), None);
    }

    /// DIFFERENTIAL against the `Vec` it replaces (with the one rule the list adds: an index on it is not pushed again): 20,000 random pushes and pops give the same answers, in the same order.
    #[test]
    fn it_agrees_with_a_model_vec_over_a_random_sequence() {
        let mut f = CnFree::new();
        let mut model: Vec<u16> = Vec::new();
        let mut x = 0x9E37_79B9_7F4A_7C15u64;
        for step in 0..20_000u32 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let i = (x % 64) as u16;
            if x & 0x100 == 0 {
                let accepted = f.push(i);
                let model_accepts = !model.contains(&i);
                if model_accepts {
                    model.push(i);
                }
                assert_eq!(accepted, model_accepts, "step {step}: push {i}");
            } else {
                assert_eq!(f.pop(), model.pop(), "step {step}: pop");
            }
            assert_eq!(f.len(), model.len(), "step {step}: len");
        }
    }
}

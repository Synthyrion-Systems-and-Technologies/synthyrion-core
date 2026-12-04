// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE IDENTITY OF A CAPABILITY RECORD** (F29, U2a/U2b of the capability-node move). A node id used to be a counter value that was never reused; the node-in-the-CNode-slot design (U2b) needs the
//! id to say WHERE the record is, and a location is reused when a slot is emptied and refilled, so a stale id must be told apart by something else. This is that definition, in ONE place:
//!
//! ```text
//!  63                      22 21        8 7      0
//!  +--------- stamp 42 -------+- cn_idx 14 -+- slot 8 -+
//! ```
//!
//! * **stamp**: a single GLOBAL install counter, never per slot. An id is unique among those minted in one purge epoch because no stamp is handed out twice; a stale id differs from whatever
//!   now occupies its location by its stamp. `stamp` is never 0, so a valid id is never 0 (0 is the empty slot word).
//! * **cn_idx** (14 bits = `MAX_CNODES` 16,384): the CNode's place in the CNode table. Its real table index, decoded from the CNode's id (`Kernel::cn_idx_of`). **slot** (8 bits): the slot, `0..256` (`CNODE_MAX_BITS` = 8).
//! * **When the stamp reaches its top** the kernel does NOT wrap quietly and does NOT retire anything: it PURGES. A purge bumps the purge epoch (a `u16`) and restarts the stamp at 1. Every
//!   holder of an id OUTSIDE the live graph (today the capability transfer lists in flight, `ipcx::XferList`) carries the epoch it was made in and is dead the moment the epoch moves, so a
//!   purge is O(1) and needs no walk and no list of holders. A transfer whose source is gone delivers nothing, exactly as for a deleted or revoked source. The live graph (the slots, the
//!   parent and child links, the born map) needs no purge: a live node keeps its place, and a restarted stamp can only coincide with a live node's stamp at a location that node occupies.
//! * **The purge is ON (U2b).** `cn_idx` is the CNode's REAL table index (the low 14 bits of its object id, handed out from a free list and given back when the CNode is destroyed, `cspace.rs`),
//!   so a location `(cn_idx, slot)` holds at most one live record and a restarted stamp can equal a live id only where that live record sits, which an install into an EMPTY slot never is. (U2a
//!   minted `cn_idx` as 0 and the top was a refusal; the differential test found the collision that made the restart unsafe then, and `plant_f29_cn_idx_zero` brings it back.)
//! * **How often**: 2^42 = 4.4e12 installs. At 1e6 installs a second on one core (each install is a derive or a transfer costing thousands of statements) a purge comes every 51 days, and at 8
//!   cores of that every 6.4 days; at a plausible 1e5 a second, every 509 days. It is counted (`Kernel::node_id_purges`) so a field system can see it ever happened. The epoch is 16 bits: 65,536
//!   purges at the 6.4-day maximum-rate interval is over a thousand years of nonstop maximum-rate churn.
use crate::limits::MAX_CNODES;

/// Bits of the stamp, the CNode table index and the slot (they add up to 64).
pub(crate) const STAMP_BITS: u32 = 42;
pub(crate) const CN_IDX_BITS: u32 = 14;
pub(crate) const SLOT_BITS: u32 = 8;
/// Bits below the stamp (the location). A named constant, so no addition of constants is left in a function body for the census to see as an overflow assert.
const LOC_BITS: u32 = CN_IDX_BITS + SLOT_BITS;
/// The highest stamp ever handed out in one epoch.
pub(crate) const CN_IDX_MASK: u64 = (1u64 << CN_IDX_BITS) - 1; // evaluated at compile time
pub(crate) const STAMP_TOP: u64 = (1u64 << STAMP_BITS) - 1; // a constant, evaluated at compile time

const _: () = assert!(STAMP_BITS + CN_IDX_BITS + SLOT_BITS == 64, "an id is exactly 64 bits");
const _: () = assert!(MAX_CNODES <= 1usize << CN_IDX_BITS, "every CNode table index fits the id");

/// A capability record's identity. `Copy`, ordered, and never 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct NodeId(u64);

impl NodeId {
    /// The id for `stamp` at `(cn_idx, slot)`; `None` for stamp 0 or past the top, or a `cn_idx` that does not fit.
    pub(crate) const fn new(stamp: u64, cn_idx: u16, slot: u8) -> Option<NodeId> {
        if stamp == 0 || stamp > STAMP_TOP || (cn_idx as u64) >= 1u64.wrapping_shl(CN_IDX_BITS) {
            return None;
        }
        Some(NodeId(stamp.wrapping_shl(LOC_BITS) | (cn_idx as u64).wrapping_shl(SLOT_BITS) | slot as u64))
    }

    /// The id a stored word names; `None` for the empty word 0.
    #[allow(dead_code)] // the id type's accessors are the layout's one definition: the tests read them and U2b decodes the location with them
    pub(crate) const fn from_raw(raw: u64) -> Option<NodeId> {
        if raw == 0 || raw.wrapping_shr(LOC_BITS) == 0 {
            None
        } else {
            Some(NodeId(raw))
        }
    }

    pub(crate) const fn raw(self) -> u64 {
        self.0
    }

    #[allow(dead_code)] // see `from_raw`
    pub(crate) const fn stamp(self) -> u64 {
        self.0.wrapping_shr(LOC_BITS)
    }

    #[allow(dead_code)] // see `from_raw`
    pub(crate) const fn cn_idx(self) -> u16 {
        (self.0.wrapping_shr(SLOT_BITS) & 1u64.wrapping_shl(CN_IDX_BITS).wrapping_sub(1)) as u16
    }

    #[allow(dead_code)] // see `from_raw`
    pub(crate) const fn slot_no(self) -> u8 {
        (self.0 & 1u64.wrapping_shl(SLOT_BITS).wrapping_sub(1)) as u8
    }
}

/// The id allocator: the next stamp, its top, the purge epoch and the purge count. Plain integers, not self-healed (like the counters they replace).
#[derive(Clone, Copy, Debug)]
pub(crate) struct NodeIds {
    next: u64,
    top: u64,
    epoch: u16,
    purges: u32,
    /// Whether the allocator may purge at the top. TRUE in the kernel since U2b (the id's location is real). False only in a unit test of the refusal path (`room`), the state U2a shipped.
    purge_ok: bool,
    /// TEST HOOK state: when non-zero, the top after every purge (so a test sees purge after purge). 0 in the kernel.
    lowered: u64,
}

impl Default for NodeIds {
    fn default() -> Self {
        NodeIds { next: 1, top: STAMP_TOP, epoch: 0, purges: 0, purge_ok: true, lowered: 0 }
    }
}

impl NodeIds {
    /// The epoch every holder outside the live graph must carry.
    pub(crate) fn epoch(&self) -> u16 {
        self.epoch
    }

    /// How many purges have happened since boot.
    pub(crate) fn purges(&self) -> u32 {
        self.purges
    }

    /// Whether `extra` more ids can be minted: always when the purge is on, otherwise only while they fit below the top. Asked BEFORE anything is changed (`node_room`).
    pub(crate) fn room(&self, extra: usize) -> bool {
        // PLANT (feature `plant_f29_stamp_wraps_unpurged`): the check is skipped
        cfg!(feature = "plant_f29_stamp_wraps_unpurged") || self.purge_ok || (extra as u64).checked_sub(1).and_then(|e| self.next.checked_add(e)).is_none_or(|last| last <= self.top)
    }

    /// Switch the purge on (U2b, once `cn_idx` is a real table index).
    pub(crate) fn enable_purge(&mut self) {
        self.purge_ok = true;
    }

    /// Mint the next id at `(cn_idx, slot)`. At the top of the stamp the allocator purges first (O(1)): the epoch moves and the stamp restarts at 1.
    pub(crate) fn alloc(&mut self, cn_idx: u16, slot: u8) -> NodeId {
        if self.next > self.top {
            // PLANT (feature `plant_f29_stamp_wraps_unpurged`): the allocator stays at the top and hands the same stamp out again, so two live nodes can share an id
            #[cfg(feature = "plant_f29_stamp_wraps_unpurged")]
            {
                self.next = self.top;
            }
            #[cfg(not(feature = "plant_f29_stamp_wraps_unpurged"))]
            if self.purge_ok {
                self.purge();
            } else {
                self.next = self.top; // unreachable through `room`; never restart where the location is not real
            }
        }
        let stamp = self.next;
        // `next` never exceeds `top` (<= STAMP_TOP) here, so the increment cannot overflow
        self.next = self.next.saturating_add(1);
        NodeId::new(stamp, cn_idx, slot).unwrap_or(NodeId(1u64.wrapping_shl(LOC_BITS)))
    }

    /// The purge: every holder outside the live graph is dead at once (it carries the old epoch), and the stamp restarts. Counted.
    pub(crate) fn purge(&mut self) {
        #[cfg(not(feature = "plant_f29_purge_skips_epoch"))]
        {
            self.epoch = self.epoch.wrapping_add(1); // a counter of events: 65,536 of them at the maximum-rate interval is over a thousand years
        }
        self.next = 1;
        if self.lowered > 0 {
            self.top = self.lowered;
        }
        self.purges = self.purges.saturating_add(1);
    }

    /// TEST HOOK: a purge that restarts the stamp at `next` instead of 1 (the state some time after a purge: the stamps 1..next are gone from this epoch but their old live records remain).
    pub(crate) fn purge_restart_at(&mut self, next: u64) {
        self.purge();
        self.next = next.clamp(1, self.top);
    }

    /// TEST HOOK: the top becomes `installs` stamps from now (`false` and unchanged for 0 or past the real top).
    pub(crate) fn set_top_in(&mut self, installs: u64) -> bool {
        match self.next.checked_add(installs).and_then(|n| n.checked_sub(1)) {
            Some(top) if installs > 0 => {
                self.lowered = installs;
                self.set_top(top)
            }
            _ => false,
        }
    }

    /// TEST HOOK: lower the top so a test reaches it in a few installs. Refused (`false`) for a top below the next stamp or above the real top.
    pub(crate) fn set_top(&mut self, top: u64) -> bool {
        if top < self.next || top > STAMP_TOP {
            return false;
        }
        self.top = top;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The layout is one definition: every field round-trips at its extremes, a valid id is never 0, and fields do not bleed into each other.
    #[test]
    fn an_id_round_trips_its_three_fields_at_their_extremes() {
        for (stamp, idx, slot) in [(1u64, 0u16, 0u8), (STAMP_TOP, 16_383, 255), (12_345, 7, 200), (STAMP_TOP, 0, 0), (1, 16_383, 255)] {
            let id = NodeId::new(stamp, idx, slot).expect("fits");
            assert_eq!((id.stamp(), id.cn_idx(), id.slot_no()), (stamp, idx, slot));
            assert_ne!(id.raw(), 0, "a valid id is never the empty word");
            assert_eq!(NodeId::from_raw(id.raw()), Some(id));
        }
        assert_eq!(NodeId::new(0, 1, 1), None, "stamp 0 is not an id");
        assert_eq!(NodeId::new(STAMP_TOP + 1, 1, 1), None, "past the top is not an id");
        assert_eq!(NodeId::new(1, 16_384, 0), None, "a CNode index that does not fit is refused");
        assert_eq!(NodeId::from_raw(0), None);
    }

    /// The allocator hands out strictly increasing stamps and at the top it PURGES: the epoch moves, the stamp restarts at 1, the purge is counted, and it never runs out.
    /// Planted faults: `plant_f29_purge_skips_epoch` (the epoch does not move) and `plant_f29_stamp_wraps_unpurged` (the stamp stays at the top) each turn this RED.
    #[test]
    fn the_allocator_purges_at_the_top_and_never_runs_out() {
        let mut a = NodeIds::default();
        a.enable_purge();
        assert!(a.set_top(5));
        let mut got = [(0u16, 0u64); 13];
        for g in got.iter_mut() {
            let id = a.alloc(0, 0);
            *g = (a.epoch(), id.stamp());
        }
        assert_eq!(a.purges(), 2, "13 ids with the top at 5 are three epochs: two purges");
        assert_eq!(got[4], (0, 5), "the fifth id is the last of epoch 0");
        assert_eq!(got[5], (1, 1), "the next restarts at stamp 1 in epoch 1");
        assert_eq!(got[12], (2, 3));
        for i in 1..got.len() {
            assert_ne!(got[i], got[i - 1], "no (epoch, stamp) pair is handed out twice in a row");
        }
        let mut sorted = got;
        sorted.sort();
        for w in sorted.windows(2) {
            assert_ne!(w[0], w[1], "every (epoch, stamp) pair is unique");
        }
        assert!(!a.set_top(0), "a top below the next stamp is refused");
        assert!(!a.set_top(STAMP_TOP + 1), "a top above the real top is refused");
    }

    /// With the purge off (the U2a state) the top is a refusal asked BEFORE anything changes: `room` is false for ids that do not fit, true while they do.
    #[test]
    fn with_the_purge_off_the_top_is_a_refusal() {
        let mut a = NodeIds::default();
        a.purge_ok = false;
        assert!(a.set_top(3));
        assert!(a.room(0) && a.room(3) && !a.room(4), "three stamps fit, four do not");
        assert!(!a.room(usize::MAX), "an overflowing request is refused");
        a.enable_purge();
        assert!(a.room(usize::MAX), "with the purge on there is always room");
    }

    /// Two ids differing in ONE field differ as words (no field aliases another).
    #[test]
    fn ids_that_differ_in_one_field_differ_as_words() {
        let base = NodeId::new(5, 9, 3).expect("fits").raw();
        for other in [NodeId::new(6, 9, 3), NodeId::new(5, 10, 3), NodeId::new(5, 9, 4)] {
            assert_ne!(other.expect("fits").raw(), base);
        }
    }
}

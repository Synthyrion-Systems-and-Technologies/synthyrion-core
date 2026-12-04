// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE PER-PARTITION VIRTUAL-TIME TABLE (F29 unit U1)**: partition root -> the pass of the task that partition most recently dispatched by stride (KERNEL-MATH-3, KM6-D5).
//!
//! It was a `BTreeMap<u64, u64>` built by `.map().collect()` from the schedule: a heap allocation whose size the caller chose, and a collection no WCET row could cost. A schedule has at most
//! [`MAX_PARTITION_WINDOWS`] windows (a longer one is refused and counted before anything else), so it names at most that many distinct partitions. The table is therefore a FIXED array of that
//! many `(partition, virtual time)` slots INSIDE the kernel: no heap, no allocation, never grown. A slot whose partition is 0 is EMPTY (a window's partition is never 0: the install refuses
//! it), so an all-zero table is the empty table and no length is kept.
//!
//! The array is built from a CONSTANT ([`PartVTime::EMPTY`]) so the kernel's struct literal writes it in place: no constructor copies 4 KiB through the stack. Nothing here takes the array by value:
//! every method is `&self` or `&mut self`. Every operation is a counted loop over the slots (`MAX_PARTITION_WINDOWS` iterations at most; the install is that many windows times that many slots).
use crate::limits::MAX_PARTITION_WINDOWS;
use crate::pure::Window;
use alloc::vec::Vec;

pub(crate) struct PartVTime {
    slots: [(u64, u64); MAX_PARTITION_WINDOWS],
}

impl PartVTime {
    /// The empty table, as a constant: a struct literal that names it is written in place.
    pub(crate) const EMPTY: PartVTime = PartVTime { slots: [(0u64, 0u64); MAX_PARTITION_WINDOWS] };

    /// Forget every partition (a reset, or the start of a new install): every slot back to empty.
    pub(crate) fn clear(&mut self) {
        let mut i = 0usize;
        while i < MAX_PARTITION_WINDOWS {
            if let Some(slot) = self.slots.get_mut(i) {
                *slot = (0, 0);
            }
            i = i.saturating_add(1);
        }
    }

    /// The virtual time of `partition`, if it has one (partition 0 never does).
    pub(crate) fn get(&self, partition: u64) -> Option<u64> {
        if partition == 0 {
            return None;
        }
        let mut i = 0usize;
        while i < MAX_PARTITION_WINDOWS {
            if let Some(&(p, v)) = self.slots.get(i) {
                if p == partition {
                    return Some(v);
                }
            }
            i = i.saturating_add(1);
        }
        None
    }

    /// Install a schedule: every DISTINCT partition of `schedule` starts at `vtime`, in the order it first appears. `schedule` has at most [`MAX_PARTITION_WINDOWS`] windows (the caller refused
    /// a longer one first); a window past that is ignored here as well. PLANT (`plant_f29_pvtime_not_recorded`): nothing is recorded.
    pub(crate) fn start(&mut self, schedule: &[Window], vtime: u64) {
        self.clear();
        if cfg!(feature = "plant_f29_pvtime_not_recorded") {
            return;
        }
        let mut used = 0usize;
        let mut w = 0usize;
        while w < schedule.len() && w < MAX_PARTITION_WINDOWS {
            if let Some(win) = schedule.get(w) {
                let mut seen = false;
                let mut j = 0usize;
                while j < used {
                    if self.slots.get(j).is_some_and(|s| s.0 == win.partition) {
                        seen = true;
                    }
                    j = j.saturating_add(1);
                }
                if !seen {
                    if let Some(slot) = self.slots.get_mut(used) {
                        *slot = (win.partition, vtime);
                        used = used.saturating_add(1);
                    }
                }
            }
            w = w.saturating_add(1);
        }
    }

    /// Raise `partition`'s virtual time to at least `pass`. A partition with no slot takes the first empty one at `pass` (the old `entry().or_insert(0)` then `max(pass)`); a full table leaves it
    /// out: only the owner of a window dispatches, and every owner has a slot from the install, so that case cannot arise today. Partition 0 is never recorded.
    pub(crate) fn raise(&mut self, partition: u64, pass: u64) {
        if partition == 0 {
            return;
        }
        let mut empty: Option<usize> = None;
        let mut i = 0usize;
        while i < MAX_PARTITION_WINDOWS {
            if let Some(slot) = self.slots.get_mut(i) {
                if slot.0 == partition {
                    slot.1 = slot.1.max(pass);
                    return;
                }
                if slot.0 == 0 && empty.is_none() {
                    empty = Some(i);
                }
            }
            i = i.saturating_add(1);
        }
        if let Some(slot) = empty.and_then(|e| self.slots.get_mut(e)) {
            *slot = (partition, pass);
        }
    }

    /// Every `(partition, virtual time)`, in partition order (the observation `stride_snapshot` reads: a test and refinement surface, not a kernel path).
    pub(crate) fn snapshot(&self) -> Vec<(u64, u64)> {
        let mut v: Vec<(u64, u64)> = self.slots.iter().filter(|s| s.0 != 0).copied().collect();
        v.sort_unstable();
        v
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn w(p: u64) -> Window {
        Window { partition: p, ticks: 1 }
    }

    /// The constant is the empty table; a lookup of anything is `None`, partition 0 included.
    #[test]
    fn the_constant_is_the_empty_table() {
        let t = PartVTime::EMPTY;
        assert_eq!(t.get(1), None);
        assert_eq!(t.get(0), None);
        assert!(t.snapshot().is_empty());
    }

    /// Starting a schedule records each distinct partition once, at the given time; a second start replaces the first.
    #[test]
    fn start_records_each_distinct_partition_once_and_replaces_the_old_table() {
        let mut t = PartVTime::EMPTY;
        t.start(&[w(7), w(3), w(7), w(9)], 40);
        assert_eq!(t.snapshot(), vec![(3, 40), (7, 40), (9, 40)]);
        t.start(&[w(5)], 41);
        assert_eq!(t.snapshot(), vec![(5, 41)]);
        assert_eq!(t.get(3), None);
    }

    /// `raise` only ever raises; an unknown partition is added and raised; a full table does not grow; partition 0 is never recorded.
    #[test]
    fn raise_only_raises_and_a_full_table_does_not_grow() {
        let mut t = PartVTime::EMPTY;
        t.start(&[w(1)], 10);
        t.raise(1, 5);
        assert_eq!(t.get(1), Some(10), "never lowered");
        t.raise(1, 12);
        assert_eq!(t.get(1), Some(12));
        t.raise(2, 3);
        assert_eq!(t.get(2), Some(3), "an unknown partition takes an empty slot");
        t.raise(0, 9);
        assert_eq!(t.get(0), None, "partition 0 is never recorded");
        let many: Vec<Window> = (1..=MAX_PARTITION_WINDOWS as u64).map(w).collect();
        t.start(&many, 0);
        assert_eq!(t.snapshot().len(), MAX_PARTITION_WINDOWS);
        t.raise(10_000, 9);
        assert_eq!(t.snapshot().len(), MAX_PARTITION_WINDOWS, "a full table does not grow");
        assert_eq!(t.get(10_000), None);
    }

    /// The loop row for `PartVTime::get` says MAX_PARTITION_WINDOWS iterations. This is the other half of that claim: the scan REACHES the last slot (a bound too small would leave
    /// a partition in slot MAX-1 invisible), and a partition absent from a full table is `None` after one pass, not a hang or a wrong hit.
    #[test]
    fn get_reaches_every_slot_and_an_absent_partition_ends_the_scan() {
        let mut t = PartVTime::EMPTY;
        let many: Vec<Window> = (1..=MAX_PARTITION_WINDOWS as u64).map(w).collect();
        t.start(&many, 7);
        for p in 1..=MAX_PARTITION_WINDOWS as u64 {
            assert_eq!(t.get(p), Some(7), "partition {p} must be found");
        }
        assert_eq!(t.get(MAX_PARTITION_WINDOWS as u64 + 1), None);
    }
}

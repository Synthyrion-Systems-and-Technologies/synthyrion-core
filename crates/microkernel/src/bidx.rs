// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE BOUNDED SORTED INDEX: ONE NON-ALLOCATING MAP FROM A KERNEL ID TO A SMALL COPY VALUE** (TASKSIDE-INDEX-1, DESTROY-HEAP-1 task side; the generalisation of `rootidx::RootTable`'s pattern).
//!
//! `TaskTable.m`, `KernelX.notifs` and `KernelO.rings` were `BTreeMap`s: an insert or a remove can split or merge nodes and ALLOCATE, so `wcet_collections.tsv` could never cost the create and destroy paths.
//! This type is the replacement: two boxed slices (the keys and the values) reserved ONCE, when the kernel is built, kept sorted by key, searched by a binary search of at most [`IDX_FIND_PROBES`]
//! halvings, changed by ONE counted shift over at most [`IDX_MAX_RECORDS`] records. There is no `Vec::push`, no `Vec::insert`, no growth: a record past the capacity is REFUSED (`false`), nothing changed.
//! The capacity of each table is derived STRUCTURALLY from the arena (see [`task_capacity`], [`notif_capacity`], [`RING_CAPACITY`]): every live task owns [`crate::taskframe::task_frames`] arena frames and
//! every notification owns one, so a table can never hold more entries than the arena has frames for.
use alloc::boxed::Box;
use alloc::vec;

/// The most records any index holds: `MAX_TASKS` (the largest of the three capacities; `MAX_NOTIFICATIONS` is the same number).
pub(crate) const IDX_MAX_RECORDS: usize = 4096;
const _: () = assert!(IDX_MAX_RECORDS == crate::limits::MAX_TASKS);
const _: () = assert!(crate::limits::MAX_NOTIFICATIONS <= IDX_MAX_RECORDS && RING_CAPACITY <= IDX_MAX_RECORDS);

/// The binary search's probes: `floor(log2 IDX_MAX_RECORDS) + 1` halvings (the WCET constants row `IDX_FIND_PROBES`). A search that fails to halve runs at most this many iterations and answers "not found".
pub(crate) const IDX_FIND_PROBES: usize = 13;
const _: () = assert!(IDX_FIND_PROBES == (usize::BITS - IDX_MAX_RECORDS.leading_zeros()) as usize);

/// Rings: the full cap, no arena-frame argument (a ring's frame is charged to its owner, but `MAX_RINGS` is small enough to keep whole).
pub(crate) const RING_CAPACITY: usize = crate::ring::MAX_RINGS;

/// How many tasks a kernel over `frames` arena frames can hold: each live task row owns `task_frames()` distinct arena frames (a boot-reserve slot or a retyped task object), so at most
/// `frames / task_frames()` of them exist, and never more than `MAX_TASKS`.
pub(crate) fn task_capacity(frames: usize) -> usize {
    crate::limits::MAX_TASKS.min(frames.checked_div(crate::taskframe::task_frames()).unwrap_or(0))
}

/// How many notifications a kernel over `frames` arena frames can hold: each owns one distinct arena frame, so at most `frames`, and never more than `MAX_NOTIFICATIONS`.
pub(crate) fn notif_capacity(frames: usize) -> usize {
    crate::limits::MAX_NOTIFICATIONS.min(frames)
}

/// How many EPT / IO-space paging-structure table records a kernel over `frames` arena frames can hold (F29-MAP, `KernelH.tables`): every record owns one DISTINCT arena frame (a retyped table is charged the frame
/// `hv_new_table` is given, a legacy table takes one from the allocator in `ept_provision_one` / `iot_provision_one`), so at most `frames` records exist, and never more than [`IDX_MAX_RECORDS`] (the index's own
/// search and shift bound). A table past it is REFUSED by name (`Exhausted`), nothing is linked.
pub(crate) fn table_capacity(frames: usize) -> usize {
    IDX_MAX_RECORDS.min(frames)
}

/// A sorted id -> value index with a fixed capacity.
pub(crate) struct BoundedIdx<V: Copy> {
    keys: Box<[u64]>,
    vals: Box<[V]>,
    /// The records in use: `keys[..n]` / `vals[..n]`, sorted by key, no two the same.
    n: usize,
}

impl<V: Copy> BoundedIdx<V> {
    /// An index with room for `cap` records (at most [`IDX_MAX_RECORDS`]), reserved now and never grown; `empty` fills the unused values.
    pub(crate) fn with_capacity(cap: usize, empty: V) -> Self {
        let c = cap.min(IDX_MAX_RECORDS);
        BoundedIdx { keys: vec![0u64; c].into_boxed_slice(), vals: vec![empty; c].into_boxed_slice(), n: 0 }
    }

    /// The most records this index holds.
    pub(crate) fn cap(&self) -> usize {
        self.keys.len()
    }

    /// The records in use.
    pub(crate) fn len(&self) -> usize {
        self.n
    }

    /// Whether one more NEW key would be refused.
    pub(crate) fn is_full(&self) -> bool {
        self.n >= self.keys.len()
    }

    /// The position of `key`, or where it would go: a binary search, at most [`IDX_FIND_PROBES`] halvings.
    fn find(&self, key: u64) -> Result<usize, usize> {
        let mut lo = 0usize;
        let mut hi = self.n;
        for _ in 0..IDX_FIND_PROBES {
            if lo >= hi {
                break;
            }
            let mid = lo.saturating_add(hi.saturating_sub(lo) / 2);
            match self.keys.get(mid) {
                Some(&k) if k == key => return Ok(mid),
                Some(&k) if k < key => lo = mid.saturating_add(1),
                Some(_) => hi = mid,
                None => break,
            }
        }
        Err(lo)
    }

    pub(crate) fn contains_key(&self, key: &u64) -> bool {
        self.find(*key).is_ok()
    }

    pub(crate) fn get(&self, key: &u64) -> Option<&V> {
        match self.find(*key) {
            Ok(i) => self.vals.get(i),
            Err(_) => None,
        }
    }

    pub(crate) fn get_mut(&mut self, key: &u64) -> Option<&mut V> {
        match self.find(*key) {
            Ok(i) => self.vals.get_mut(i),
            Err(_) => None,
        }
    }

    /// Make `key` a record with `val` (replacing an existing value). `false` when the index is full and `key` is new: nothing changed. ONE counted shift over at most `cap` records.
    pub(crate) fn insert(&mut self, key: u64, val: V) -> bool {
        let pos = match self.find(key) {
            Ok(i) => {
                if let Some(v) = self.vals.get_mut(i) {
                    *v = val;
                }
                return true;
            }
            Err(p) => p,
        };
        if self.n >= self.keys.len() {
            // PLANT `plant_bidx_cap_unchecked`: a full index aliases the newcomer onto the LAST record (an existing entry silently vanishes)
            #[cfg(feature = "plant_bidx_cap_unchecked")]
            {
                let last = self.n.saturating_sub(1);
                if let (Some(k), Some(v)) = (self.keys.get_mut(last), self.vals.get_mut(last)) {
                    *k = key;
                    *v = val;
                }
                return true;
            }
            #[cfg(not(feature = "plant_bidx_cap_unchecked"))]
            return false;
        }
        // shift `[pos..n]` up by one: at most `cap` steps
        for k in 0..self.n.saturating_sub(pos) {
            let i = self.n.saturating_sub(k);
            let (pk, pv) = (self.keys.get(i.saturating_sub(1)).copied(), self.vals.get(i.saturating_sub(1)).copied());
            if let (Some(pk), Some(pv)) = (pk, pv) {
                if let (Some(dk), Some(dv)) = (self.keys.get_mut(i), self.vals.get_mut(i)) {
                    *dk = pk;
                    *dv = pv;
                }
            }
        }
        if let (Some(dk), Some(dv)) = (self.keys.get_mut(pos), self.vals.get_mut(pos)) {
            *dk = key;
            *dv = val;
        }
        self.n = self.n.saturating_add(1);
        true
    }

    /// Drop `key`'s record and answer its value (shift `[pos + 1..n]` down by one: at most `cap` steps).
    pub(crate) fn remove(&mut self, key: &u64) -> Option<V> {
        let Ok(pos) = self.find(*key) else { return None };
        let old = self.vals.get(pos).copied();
        for i in pos..self.n.saturating_sub(1) {
            let nk = self.keys.get(i.saturating_add(1)).copied();
            let nv = self.vals.get(i.saturating_add(1)).copied();
            if let (Some(nk), Some(nv)) = (nk, nv) {
                if let (Some(dk), Some(dv)) = (self.keys.get_mut(i), self.vals.get_mut(i)) {
                    *dk = nk;
                    *dv = nv;
                }
            }
        }
        self.n = self.n.saturating_sub(1);
        old
    }

    /// The first record whose key is `>= from` (`BTreeMap::range(from..).next()`): a binary search, no walk.
    pub(crate) fn first_from(&self, from: u64) -> Option<(u64, V)> {
        let i = match self.find(from) {
            Ok(i) | Err(i) => i,
        };
        if i >= self.n {
            return None;
        }
        match (self.keys.get(i).copied(), self.vals.get(i).copied()) {
            (Some(k), Some(v)) => Some((k, v)),
            _ => None,
        }
    }

    /// The keys, ascending.
    pub(crate) fn keys(&self) -> impl DoubleEndedIterator<Item = &u64> {
        self.keys.iter().take(self.n)
    }

    /// The values, in key order.
    pub(crate) fn values(&self) -> impl DoubleEndedIterator<Item = &V> {
        self.vals.iter().take(self.n)
    }

    /// The values, in key order, to change in place.
    pub(crate) fn values_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut V> {
        self.vals.iter_mut().take(self.n)
    }

    /// The records, ascending by key.
    pub(crate) fn iter(&self) -> impl DoubleEndedIterator<Item = (&u64, &V)> {
        self.keys.iter().zip(self.vals.iter()).take(self.n)
    }
}

impl<V: Copy + Default> Default for BoundedIdx<V> {
    /// An index with NO room (capacity 0): the placeholder `Default` of a struct whose real capacity is set when the kernel is built.
    fn default() -> Self {
        BoundedIdx::with_capacity(0, V::default())
    }
}

#[cfg(test)]
#[path = "bidx_tests.rs"]
mod tests;

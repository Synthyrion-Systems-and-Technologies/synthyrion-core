// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `IdMap<V>` — the registry's three per-app records (`specs`, `loaded`, `admitted`), keyed by `u32` app
//! id, as two parallel vectors sorted by id instead of three `BTreeMap<u32, _>`.
//!
//! # Why this exists: bytes in the boot image, measured
//!
//! `BTreeMap` is monomorphized per `<K, V>`: every value type gets its own copy of the node, search,
//! split, merge and steal routines. On the default disk-slot kernel (`boot_legacy/kernel_legacy`, no
//! features, linked against a 0x85000 ceiling with a 4,096-byte floor), a `-C symbol-mangling-version=v0`
//! link map at 63701f522 put the registry's three instantiations at **7,211 B (`u32 => Loaded`),
//! 4,992 B (`u32 => AppSpec`) and 4,556 B (`u32 => Admitted`)** — 16,759 B of 98,219 B of btree code,
//! none of it shared with any other crate, in an image with 5,552 B spare. See
//! `proofs/SLOT_BUDGET_BASELINE.tsv` for the row that records what this change gave back.
//!
//! # The shape, and why it shares code across the three value types
//!
//! The ids live in their OWN `Vec<u32>`, searched by ONE non-generic function ([`search`]) — so the
//! search and the `Vec<u32>` insert/remove are emitted once for all three maps. Only `Vec<V>::insert`
//! and `Vec<V>::remove` are instantiated per value type. `ids[i]` is the key of `vals[i]`, and `ids`
//! is strictly ascending; every mutating method below preserves both, and nothing outside this module
//! can touch either vector.
//!
//! # What is the same as `BTreeMap`, and what is not
//!
//! THE SAME, and proven by the model test at the bottom of this file against a real `BTreeMap` on the
//! same operation sequences: `get`, `get_mut`, `contains_key`, `insert` (returning the displaced value),
//! `remove` (returning the removed value), `len`, and iteration in ascending key order — which the
//! registry's public API exposes (`AppRegistry::available` is documented "ascending by id", and the
//! order of `reconcile`'s returned ids is asserted by this crate's tests).
//!
//! NOT THE SAME, stated rather than left to be found: insert and remove are O(n) moves where a
//! `BTreeMap` is O(log n). `n` is the number of apps in one registry's manifest. Nothing here bounds
//! `n` — neither did the `BTreeMap` — so an unbounded manifest is an unbounded memory cost in both
//! designs; the new cost is time, a `memmove` of `n` ids plus `n` values per insert or remove. The
//! model test drives 4,096 ids in descending order (every insert at the front: the worst case) to
//! show the structure stays correct there; the time bound is a property of the caller's manifest.
//!
//! Allocation failure aborts, exactly as a `BTreeMap` node allocation does (`handle_alloc_error`), and
//! `panic = "abort"` in every kernel profile means a failure between the two parallel inserts cannot
//! leave a torn map that is later observed.
//!
//! `no_std` + `alloc`, `#![forbid(unsafe_code)]` inherited from the crate root.

use alloc::vec::Vec;

/// Where `id` is in the ascending `ids`, or where it would be inserted. Non-generic on purpose.
fn search(ids: &[u32], id: u32) -> Result<usize, usize> {
    ids.binary_search(&id)
}

/// A map from app id to `V`, iterated in ascending id order. See the module docs.
pub(crate) struct IdMap<V> {
    ids: Vec<u32>,
    vals: Vec<V>,
}

impl<V> IdMap<V> {
    pub(crate) const fn new() -> Self {
        IdMap { ids: Vec::new(), vals: Vec::new() }
    }

    pub(crate) fn get(&self, id: u32) -> Option<&V> {
        match search(&self.ids, id) {
            Ok(i) => self.vals.get(i),
            Err(_) => None,
        }
    }

    pub(crate) fn get_mut(&mut self, id: u32) -> Option<&mut V> {
        match search(&self.ids, id) {
            Ok(i) => self.vals.get_mut(i),
            Err(_) => None,
        }
    }

    pub(crate) fn contains_key(&self, id: u32) -> bool {
        search(&self.ids, id).is_ok()
    }

    /// Insert or replace. Returns the displaced value, as `BTreeMap::insert` does.
    pub(crate) fn insert(&mut self, id: u32, v: V) -> Option<V> {
        match search(&self.ids, id) {
            Ok(i) => self.vals.get_mut(i).map(|slot| core::mem::replace(slot, v)),
            Err(i) => {
                // `i <= len` by `binary_search`'s contract, for both vectors, which have equal length.
                self.ids.insert(i, id);
                self.vals.insert(i, v);
                None
            }
        }
    }

    /// Remove. Returns the removed value, as `BTreeMap::remove` does.
    pub(crate) fn remove(&mut self, id: u32) -> Option<V> {
        match search(&self.ids, id) {
            Ok(i) => {
                // `i < len` by `binary_search`'s `Ok` contract, for both vectors.
                self.ids.remove(i);
                Some(self.vals.remove(i))
            }
            Err(_) => None,
        }
    }

    /// Only the model test needs a count; the registry never asks, so this is not compiled into it.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.ids.len()
    }

    /// Ids in ascending order.
    pub(crate) fn keys(&self) -> impl Iterator<Item = u32> + '_ {
        self.ids.iter().copied()
    }

    /// Values in ascending id order.
    pub(crate) fn values(&self) -> impl Iterator<Item = &V> + '_ {
        self.vals.iter()
    }

    /// `(id, value)` pairs in ascending id order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (u32, &V)> + '_ {
        self.ids.iter().copied().zip(self.vals.iter())
    }
}

#[cfg(test)]
mod tests {
    use super::IdMap;
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    /// The invariant every method must preserve: equal lengths, strictly ascending ids.
    fn invariant<V>(m: &IdMap<V>) {
        assert_eq!(m.ids.len(), m.vals.len(), "parallel vectors diverged in length");
        assert!(m.ids.windows(2).all(|w| w[0] < w[1]), "ids not strictly ascending: {:?}", m.ids);
    }

    /// Compare EVERY observable of the two maps, not a sample: length, full ordered contents via all
    /// three iterators, and a point lookup of every key present plus the probe key.
    fn same(m: &IdMap<u64>, b: &BTreeMap<u32, u64>, probe: u32) {
        invariant(m);
        assert_eq!(m.len(), b.len());
        assert_eq!(m.keys().collect::<Vec<_>>(), b.keys().copied().collect::<Vec<_>>());
        assert_eq!(m.values().copied().collect::<Vec<_>>(), b.values().copied().collect::<Vec<_>>());
        assert_eq!(
            m.iter().map(|(k, v)| (k, *v)).collect::<Vec<_>>(),
            b.iter().map(|(k, v)| (*k, *v)).collect::<Vec<_>>()
        );
        for k in b.keys().copied().chain(core::iter::once(probe)) {
            assert_eq!(m.get(k), b.get(&k), "get({k})");
            assert_eq!(m.contains_key(k), b.contains_key(&k), "contains_key({k})");
        }
    }

    /// One operation applied to both, results compared. `op` picks the operation.
    fn step(m: &mut IdMap<u64>, b: &mut BTreeMap<u32, u64>, op: u8, k: u32, v: u64) {
        match op % 4 {
            0 | 1 => assert_eq!(m.insert(k, v), b.insert(k, v), "insert({k}, {v})"),
            2 => assert_eq!(m.remove(k), b.remove(&k), "remove({k})"),
            _ => {
                let (x, y) = (m.get_mut(k), b.get_mut(&k));
                assert_eq!(x.is_some(), y.is_some(), "get_mut({k}) presence");
                if let (Some(x), Some(y)) = (x, y) {
                    *x ^= v;
                    *y ^= v;
                }
            }
        }
        same(m, b, k);
    }

    /// A fixed xorshift so every run replays the same sequence; no `std`, no clock, no seed file.
    fn xorshift(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    #[test]
    fn random_sequences_over_a_small_key_space_agree_with_btreemap_after_every_operation() {
        // A SMALL key space (0..64) so inserts collide with existing keys, removes hit present keys,
        // and replace-in-place is exercised as often as insert-new.
        for seed in [1u64, 0x9E37_79B9_7F4A_7C15, 0xDEAD_BEEF, 42, u64::MAX] {
            let mut s = seed;
            let (mut m, mut b) = (IdMap::new(), BTreeMap::new());
            for _ in 0..4_000 {
                let r = xorshift(&mut s);
                step(&mut m, &mut b, (r >> 8) as u8, (r >> 16) as u32 % 64, r);
            }
        }
    }

    #[test]
    fn the_edges_of_the_key_space_are_ordinary_keys() {
        // 0 and u32::MAX are where an off-by-one in a sorted-insert would show: the front and the back.
        let (mut m, mut b) = (IdMap::new(), BTreeMap::new());
        for (op, k) in [(0, u32::MAX), (0, 0), (0, u32::MAX - 1), (0, 1), (0, 0), (2, u32::MAX), (3, 0), (2, 0), (2, 0), (0, u32::MAX)] {
            step(&mut m, &mut b, op, k, u64::from(k) ^ 0xA5A5);
        }
    }

    #[test]
    fn empty_map_answers_none_everywhere() {
        let (mut m, mut b) = (IdMap::<u64>::new(), BTreeMap::new());
        same(&m, &b, 7);
        step(&mut m, &mut b, 2, 7, 0); // remove from empty
        step(&mut m, &mut b, 3, 7, 1); // get_mut on empty
        assert_eq!(m.len(), 0);
    }

    #[test]
    fn worst_case_descending_inserts_then_ascending_removes_stay_correct() {
        // Every insert lands at index 0 (the longest move) and every remove takes index 0.
        const N: u32 = 4_096;
        let (mut m, mut b) = (IdMap::new(), BTreeMap::new());
        for k in (0..N).rev() {
            assert_eq!(m.insert(k, u64::from(k)), b.insert(k, u64::from(k)));
        }
        same(&m, &b, N);
        for k in 0..N {
            assert_eq!(m.remove(k), b.remove(&k));
            if k % 512 == 0 {
                same(&m, &b, k);
            }
        }
        same(&m, &b, 0);
        assert_eq!(m.len(), 0);
    }

    #[test]
    fn a_value_type_that_owns_heap_memory_is_moved_not_copied_or_leaked() {
        // `Loaded` owns a `Vec<Frame>`. Replacing and removing must hand the OLD owner back intact.
        let mut m: IdMap<Vec<u8>> = IdMap::new();
        assert_eq!(m.insert(5, alloc::vec![1, 2, 3]), None);
        assert_eq!(m.insert(5, alloc::vec![9]), Some(alloc::vec![1, 2, 3]));
        assert_eq!(m.insert(2, alloc::vec![]), None);
        m.get_mut(5).unwrap().push(10);
        assert_eq!(m.values().cloned().collect::<Vec<_>>(), alloc::vec![alloc::vec![], alloc::vec![9, 10]]);
        assert_eq!(m.remove(5), Some(alloc::vec![9, 10]));
        assert_eq!(m.remove(5), None);
        invariant(&m);
    }
}

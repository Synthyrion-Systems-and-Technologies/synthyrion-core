// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **`BTab` -- A FIXED-CAPACITY SORTED MAP WITH NO ALLOCATION AFTER CREATION** (F29 / WCET).
//!
//! The kernel's tables were `alloc::collections::BTreeMap`s: every insert may allocate (an allocation has no worst case the analyser can state), and a map that can grow without
//! limit has no bound on a lookup either. `BTab<K, V, N>` is the replacement with the opposite properties:
//!
//! * **Storage is an inline array** of `N` slots (`[Option<(K, V)>; N]`), sorted by key, the first `len` slots occupied. Nothing is allocated, ever.
//! * **Every operation has a stated bound**, written in its doc and in the loop it describes:
//!   [`BTab::find`] / [`BTab::get`] / [`BTab::get_mut`] / [`BTab::contains_key`] run a binary search of at most `floor(log2 N) + 1` probes (each a compare of two keys);
//!   [`BTab::insert`] and [`BTab::remove`] are that search plus a shift of at most `N - 1` slots; [`BTab::iter`] yields at most `N` items; [`BTab::retain`] and [`BTab::clear`]
//!   visit at most `N` slots.
//! * **Full is a named refusal**, [`Full`], returned BY VALUE with the key and the value that were refused, so nothing is silently dropped and the caller decides.
//! * **No panic path in a shipped method.** No `unwrap`, `expect`, `panic!` or unchecked index: the slot accesses are `get`/`get_mut`, and an impossible state (an empty slot inside
//!   `len`) is treated as "not found", never as a crash. `#![forbid(unsafe_code)]`.
//!
//! `K` must be `Copy + Ord` (a table key: an id). `V` is any type; values move by `swap`/`replace`/`take`, never by copy, so a value that owns a resource keeps one owner.
//!
//! # Why not a hash table
//!
//! A hash table's worst case is its probe chain or its rehash; a sorted array's worst case is its length, which is the capacity. The order is also the iteration order the kernel
//! relies on (a `BTreeMap` iterates in key order), so a table migrated to `BTab` keeps its observable behaviour.
#![no_std]
#![forbid(unsafe_code)]

use core::cmp::Ordering;

/// The capacity the WCET tables instantiate this generic crate at (`docs/kernel/wcet/wcet_constants.tsv` row `BTAB_REF_N`). The bounds in the generated table are for
/// `N = BTAB_REF_N`; each is a formula in `N` (see each method's BOUND line), so a table of another capacity is re-derived by changing the one constant.
pub const BTAB_REF_N: usize = 64;

/// `floor(log2 BTAB_REF_N) + 1`: the most probes `find` makes at the reference capacity (a test pins it to the formula).
pub const BTAB_FIND_PROBES: usize = 7;

/// The refusal of an insert into a full table. It OWNS what was refused: no key or value is lost.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Full<K, V> {
    pub key: K,
    pub value: V,
}

/// A fixed-capacity sorted map. See the crate documentation.
pub struct BTab<K, V, const N: usize> {
    len: usize,
    slots: [Option<(K, V)>; N],
}

impl<K: Copy + Ord, V, const N: usize> Default for BTab<K, V, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Copy + Ord, V, const N: usize> BTab<K, V, N> {
    /// The capacity: the most entries the table ever holds.
    pub const CAP: usize = N;

    /// The empty table as a CONSTANT. A whole-table const (not a loop, not a `[x; N]` written inside a function) is what lets the compiler write the table straight into its final
    /// place with one memset and no stack temporary: a `from_fn` or in-function array built the table in a frame of its own (48 KB at N = 1024) and then copied it. Measured; see
    /// `microkernel/tests/stack_frames.rs`.
    const EMPTY: Self = BTab { len: 0, slots: [const { None }; N] };

    /// An empty table. Allocates nothing. Writing the `N` slots is one memset of the whole table, which the MIR statement count does not show: this runs once, at creation, never in a kernel entry.
    pub fn new() -> Self {
        Self::EMPTY
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn is_full(&self) -> bool {
        self.len >= N
    }

    /// The key stored in slot `i`, or `None` when the slot is empty or out of range (an impossible state inside `len`, treated as absent).
    fn key_at(&self, i: usize) -> Option<K> {
        match self.slots.get(i) {
            Some(Some((k, _))) => Some(*k),
            _ => None,
        }
    }

    /// The most probes [`BTab::find`] may make: `floor(log2 N) + 1` (0 for `N = 0`). A COUNTED loop of exactly this many iterations at most, so the bound holds BY CONSTRUCTION: a
    /// search that fails to halve (a defect in the loop body) runs out of iterations and returns a WRONG ANSWER that the tests catch, instead of looping forever.
    pub const MAX_PROBES: usize = (usize::BITS - N.leading_zeros()) as usize;

    /// **Binary search.** `Ok(i)`: the key is in slot `i`. `Err(i)`: it is absent and would go in slot `i`. BOUND: at most [`BTab::MAX_PROBES`] `= floor(log2 N) + 1` iterations of a
    /// `for` loop (the interval `[lo, hi)` starts with `len <= N` slots and halves each time, so the loop never needs more; the count is a hard cap, not a hope).
    pub fn find(&self, key: &K) -> Result<usize, usize> {
        let (mut lo, mut hi) = (0usize, self.len);
        for _ in 0..Self::MAX_PROBES {
            if lo >= hi {
                break;
            }
            let mid = lo + (hi - lo) / 2;
            match self.key_at(mid) {
                Some(k) => match k.cmp(key) {
                    Ordering::Less => lo = mid + 1,
                    Ordering::Greater => hi = mid,
                    Ordering::Equal => return Ok(mid),
                },
                // an empty slot inside `len` cannot happen; stop rather than loop or crash
                None => return Err(lo),
            }
        }
        Err(lo)
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        match self.find(key) {
            Ok(i) => match self.slots.get(i) {
                Some(Some((_, v))) => Some(v),
                _ => None,
            },
            Err(_) => None,
        }
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        match self.find(key) {
            Ok(i) => match self.slots.get_mut(i) {
                Some(Some((_, v))) => Some(v),
                _ => None,
            },
            Err(_) => None,
        }
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.find(key).is_ok()
    }

    /// **Insert.** An existing key has its value REPLACED and the old value returned (`Ok(Some(old))`). A new key goes in sorted position (`Ok(None)`). A NEW key into a FULL table is
    /// refused: `Err(Full { key, value })`, the table unchanged. BOUND: the search plus a shift of at most `N - 1` slots.
    pub fn insert(&mut self, key: K, value: V) -> Result<Option<V>, Full<K, V>> {
        match self.find(&key) {
            Ok(i) => match self.slots.get_mut(i) {
                Some(slot) => match slot.replace((key, value)) {
                    Some((_, old)) => Ok(Some(old)),
                    None => Ok(None),
                },
                None => Err(Full { key, value }),
            },
            Err(pos) => {
                if self.len >= N {
                    return Err(Full { key, value });
                }
                // the free slot is `len`; bubble it down to `pos` (at most N - 1 swaps)
                let mut i = self.len;
                while i > pos {
                    self.slots.swap(i, i - 1);
                    i -= 1;
                }
                match self.slots.get_mut(pos) {
                    Some(slot) => {
                        *slot = Some((key, value));
                        self.len += 1;
                        Ok(None)
                    }
                    None => Err(Full { key, value }),
                }
            }
        }
    }

    /// **Remove.** The value of the key, or `None`. BOUND: the search plus a shift of at most `N - 1` slots.
    pub fn remove(&mut self, key: &K) -> Option<V> {
        let pos = self.find(key).ok()?;
        let taken = self.slots.get_mut(pos).and_then(|s| s.take());
        let mut i = pos;
        while i + 1 < self.len {
            self.slots.swap(i, i + 1);
            i += 1;
        }
        self.len = self.len.saturating_sub(1);
        taken.map(|(_, v)| v)
    }

    /// The entry with the smallest key.
    pub fn first(&self) -> Option<(&K, &V)> {
        match self.slots.first() {
            Some(Some((k, v))) if self.len > 0 => Some((k, v)),
            _ => None,
        }
    }

    /// The entry with the largest key.
    pub fn last(&self) -> Option<(&K, &V)> {
        let i = self.len.checked_sub(1)?;
        match self.slots.get(i) {
            Some(Some((k, v))) => Some((k, v)),
            _ => None,
        }
    }

    /// Entries in key order. BOUND: at most `N` items.
    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter { slots: &self.slots, i: 0, len: self.len.min(N) }
    }

    /// Keep only the entries `f` accepts (in key order), compacting in place. BOUND: one pass over at most `N` slots; the order is preserved.
    pub fn retain<F: FnMut(&K, &mut V) -> bool>(&mut self, mut f: F) {
        let mut w = 0usize;
        let mut r = 0usize;
        while r < self.len {
            let keep = match self.slots.get_mut(r) {
                Some(Some((k, v))) => f(k, v),
                _ => false,
            };
            if keep {
                if w != r {
                    self.slots.swap(w, r);
                }
                w += 1;
            } else if let Some(s) = self.slots.get_mut(r) {
                *s = None;
            }
            r += 1;
        }
        self.len = w;
    }

    /// Remove everything. BOUND: at most `N` slots visited.
    pub fn clear(&mut self) {
        let mut i = 0usize;
        while i < self.len {
            if let Some(s) = self.slots.get_mut(i) {
                *s = None;
            }
            i += 1;
        }
        self.len = 0;
    }
}

/// The iterator of [`BTab::iter`].
pub struct Iter<'a, K, V> {
    slots: &'a [Option<(K, V)>],
    i: usize,
    len: usize,
}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);
    fn next(&mut self) -> Option<Self::Item> {
        if self.i >= self.len {
            return None;
        }
        let r = match self.slots.get(self.i) {
            Some(Some((k, v))) => Some((k, v)),
            _ => None,
        };
        self.i += 1;
        r
    }
}

/// A fixed-capacity sorted set: a [`BTab`] with no value.
pub struct BSet<K, const N: usize> {
    inner: BTab<K, (), N>,
}

impl<K: Copy + Ord, const N: usize> Default for BSet<K, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Copy + Ord, const N: usize> BSet<K, N> {
    pub const CAP: usize = N;

    pub fn new() -> Self {
        BSet { inner: BTab::new() }
    }

    pub fn len(&self) -> usize {
        self.inner.len()
    }

    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    pub fn is_full(&self) -> bool {
        self.inner.is_full()
    }

    pub fn contains(&self, key: &K) -> bool {
        self.inner.contains_key(key)
    }

    /// `Ok(true)` when the key was new, `Ok(false)` when it was already there, `Err(Full)` when it is new and the set is full.
    pub fn insert(&mut self, key: K) -> Result<bool, Full<K, ()>> {
        self.inner.insert(key, ()).map(|old| old.is_none())
    }

    pub fn remove(&mut self, key: &K) -> bool {
        self.inner.remove(key).is_some()
    }

    pub fn iter(&self) -> impl Iterator<Item = &K> {
        self.inner.iter().map(|(k, _)| k)
    }

    pub fn clear(&mut self) {
        self.inner.clear();
    }
}

/// **The `u64 -> u64` instance with an Option-free, scalar-shaped surface** (for the translation-validation lane, which lifts scalar code first). The semantics are exactly [`BTab::find`]'s,
/// written with a counted loop, ONE exit, direct `<` / `==` on `u64` and no `Result`/`Option` in the signatures.
impl<const N: usize> BTab<u64, u64, N> {
    /// The slot holding `key`, or `len()` when it is absent. BOUND: the same `MAX_PROBES` iterations as [`BTab::find`].
    pub fn find_index(&self, key: u64) -> usize {
        let (mut lo, mut hi) = (0usize, self.len);
        let mut hit = self.len;
        for _ in 0..Self::MAX_PROBES {
            if lo < hi {
                let mid = lo + (hi - lo) / 2;
                let k = self.slot_key(mid);
                if k < key {
                    lo = mid + 1;
                } else if k == key {
                    hit = mid;
                    lo = hi;
                } else {
                    hi = mid;
                }
            }
        }
        hit
    }

    /// The key in slot `i`; 0 when `i >= len()` (a defined value, not an error: ask [`BTab::len`] first).
    pub fn slot_key(&self, i: usize) -> u64 {
        if i < self.len {
            match self.slots.get(i) {
                Some(Some((k, _))) => *k,
                _ => 0,
            }
        } else {
            0
        }
    }

    /// The value in slot `i`; 0 when `i >= len()`.
    pub fn slot_val(&self, i: usize) -> u64 {
        if i < self.len {
            match self.slots.get(i) {
                Some(Some((_, v))) => *v,
                _ => 0,
            }
        } else {
            0
        }
    }
}

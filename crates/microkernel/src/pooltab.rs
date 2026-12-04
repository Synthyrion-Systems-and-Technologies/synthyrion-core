// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE POOL TABLE: ONE BOUNDED, NON-ALLOCATING STORE OF THE FRAME POOLS' HEADS** (F29 R7c, 2026-11-28). `FrameLinks.pools` was a `BTreeMap<u64, PoolHead>`: every `insert` allocates, so the one place a pool
//! record is made (`pool_push`) could not be costed and the retype / dispose entries stayed PENDING in the WCET table. This is the `rootidx.rs` `RootTable` pattern for the same kind of key: a boxed slice
//! reserved ONCE, when the kernel is built, kept sorted by key; a lookup is a binary search of at most [`ROOT_FIND_PROBES`] halvings, an insert or a remove ONE counted shift over at most `cap` records,
//! and a record past the capacity is REFUSED (`false`, nothing changed), never made room for.
//!
//! **THE CAPACITY IS NOT A NEW ONE** (TABLES-PER-SPACE-1, ARENA-BOUND-1). A record's key is one of TWO things, and only two code paths make a record (`tests/pool_table_keys.rs` holds that list): a space ROOT
//! (`Kernel::dispose_with` pushes the dying tree's table frames on the pool of its `root` and, in the same call, returns them all and forgets the record: `Spaces::return_pool`), or a COLOUR DOMAIN
//! (`Kernel::donate_colour_frames`, which refuses a domain the colour policy does not define, so at most `MAX_COLOUR_DOMAINS` of them). A root has one record in the root table (`rootidx::RootTable`), so the
//! live records are at most `rootidx::root_capacity(frames)` (= `min(MAX_TASKS, frames) + 1`) plus `MAX_COLOUR_DOMAINS`: that is [`pool_capacity`], at most [`POOL_MAX_RECORDS`], and the bound of every loop here is
//! a formula in the constants the root table already has (the probe count is the same 13: the assert below). `tests/pool_domains_limit.rs` and `framelink.rs`'s cap test reach the refusal; the plant `plant_f29_pool_cap_unchecked` makes a
//! full table alias the newcomer onto its LAST record (a live pool silently vanishes).
use crate::rootidx::{root_capacity, ROOT_FIND_PROBES, ROOT_MAX_RECORDS};
use alloc::boxed::Box;
use alloc::vec;
use synthyrion_smp::colour::MAX_COLOUR_DOMAINS;

/// The most pool records any kernel holds: a root's, plus a colour domain's. Every loop of this module runs over at most this many records.
// a LITERAL (the WCET constants table checks it); the assertion on the next line keeps it the derived value
pub(crate) const POOL_MAX_RECORDS: usize = 4161;
const _: () = assert!(POOL_MAX_RECORDS == ROOT_MAX_RECORDS + MAX_COLOUR_DOMAINS, "POOL_MAX_RECORDS is the roots plus the colour domains");
const _: () = assert!(ROOT_FIND_PROBES == (usize::BITS - POOL_MAX_RECORDS.leading_zeros()) as usize, "a binary search of POOL_MAX_RECORDS records takes ROOT_FIND_PROBES halvings");

/// How many pool records a kernel over `frames` arena frames can hold: the roots it can hold records for, plus the colour domains the policy can define.
pub(crate) fn pool_capacity(frames: usize) -> usize {
    root_capacity(frames).saturating_add(MAX_COLOUR_DOMAINS)
}

/// One domain's free pool: the top of its stack (frame index + 1) and how many frames it holds.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PoolHead {
    pub(crate) top: u32,
    pub(crate) len: u32,
}

#[derive(Clone, Copy, Debug)]
struct PoolRec {
    domain: u64,
    head: PoolHead,
}

impl PoolRec {
    const EMPTY: PoolRec = PoolRec { domain: 0, head: PoolHead { top: 0, len: 0 } };
}

#[derive(Debug)]
pub(crate) struct PoolTable {
    recs: Box<[PoolRec]>,
    /// The records in use: `recs[..n]`, sorted by `domain`, no two the same.
    n: usize,
}

impl PoolTable {
    /// A table with room for `cap` pool records (at most [`POOL_MAX_RECORDS`]), reserved now and never grown.
    pub(crate) fn with_capacity(cap: usize) -> Self {
        PoolTable { recs: vec![PoolRec::EMPTY; cap.min(POOL_MAX_RECORDS)].into_boxed_slice(), n: 0 }
    }

    /// The most pool records this table holds.
    #[cfg(test)]
    pub(crate) fn cap(&self) -> usize {
        self.recs.len()
    }

    /// The records in use.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.n
    }

    /// The position of `domain`'s record, or where it would go: a binary search, at most [`ROOT_FIND_PROBES`] halvings.
    fn find(&self, domain: u64) -> Result<usize, usize> {
        let mut lo = 0usize;
        let mut hi = self.n;
        for _ in 0..ROOT_FIND_PROBES {
            if lo >= hi {
                break;
            }
            let mid = lo.saturating_add(hi.saturating_sub(lo) / 2);
            match self.recs.get(mid) {
                Some(r) if r.domain == domain => return Ok(mid),
                Some(r) if r.domain < domain => lo = mid.saturating_add(1),
                Some(_) => hi = mid,
                None => break,
            }
        }
        Err(lo)
    }

    /// Whether `domain` has a record.
    pub(crate) fn contains(&self, domain: u64) -> bool {
        self.find(domain).is_ok()
    }

    /// `domain`'s head (a copy), if it has a record.
    pub(crate) fn get(&self, domain: u64) -> Option<PoolHead> {
        let i = self.find(domain).ok()?;
        self.recs.get(i).map(|r| r.head)
    }

    /// Replace the head of `domain`'s EXISTING record, in place. `false` (nothing changed) when it has none.
    pub(crate) fn set(&mut self, domain: u64, head: PoolHead) -> bool {
        let Ok(i) = self.find(domain) else { return false };
        match self.recs.get_mut(i) {
            Some(r) => {
                r.head = head;
                true
            }
            None => false,
        }
    }

    /// Whether a push for `domain` can be served: it has a record, or the table has room to make one. (The fail-closed question of a caller that must not lose the frame it is about to push.)
    pub(crate) fn has_room_for(&self, domain: u64) -> bool {
        self.contains(domain) || self.n < self.recs.len()
    }

    /// Make `domain`'s record with `head` at its sorted place (a domain that has one keeps it: `true`, unchanged). `false`, NOTHING changed, when the table is full. ONE counted shift over at most `cap` records.
    pub(crate) fn insert_new(&mut self, domain: u64, head: PoolHead) -> bool {
        let pos = match self.find(domain) {
            Ok(_) => return true,
            Err(p) => p,
        };
        if self.n >= self.recs.len() {
            // PLANT `plant_f29_pool_cap_unchecked`: a full table aliases the newcomer onto the LAST record (a live pool silently vanishes)
            #[cfg(feature = "plant_f29_pool_cap_unchecked")]
            {
                return match self.n.checked_sub(1).and_then(|last| self.recs.get_mut(last)) {
                    Some(r) => {
                        *r = PoolRec { domain, head };
                        true
                    }
                    None => false,
                };
            }
            #[cfg(not(feature = "plant_f29_pool_cap_unchecked"))]
            return false;
        }
        // shift `recs[pos..n]` up by one: at most `cap` steps
        for k in 0..self.n.saturating_sub(pos) {
            let i = self.n.saturating_sub(k);
            let prev = self.recs.get(i.saturating_sub(1)).copied().unwrap_or(PoolRec::EMPTY);
            if let Some(dst) = self.recs.get_mut(i) {
                *dst = prev;
            }
        }
        if let Some(dst) = self.recs.get_mut(pos) {
            *dst = PoolRec { domain, head };
        }
        self.n = self.n.saturating_add(1);
        true
    }

    /// Drop `domain`'s record (shift `recs[pos + 1..n]` down by one: at most `cap` steps). A domain with none: nothing happens.
    pub(crate) fn remove(&mut self, domain: u64) {
        let Ok(pos) = self.find(domain) else { return };
        for i in pos..self.n.saturating_sub(1) {
            let next = self.recs.get(i.saturating_add(1)).copied().unwrap_or(PoolRec::EMPTY);
            if let Some(dst) = self.recs.get_mut(i) {
                *dst = next;
            }
        }
        self.n = self.n.saturating_sub(1);
        if let Some(last) = self.recs.get_mut(self.n) {
            *last = PoolRec::EMPTY;
        }
    }

    /// The domains that have a record, ascending (a test reads it).
    #[cfg(test)]
    pub(crate) fn keys(&self) -> alloc::vec::Vec<u64> {
        self.recs.iter().take(self.n).map(|r| r.domain).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeMap;

    /// A tiny deterministic generator (xorshift), so the sequence is the same on every run.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    /// **R7c (behaviour inherited, not changed): the table is the `BTreeMap<u64, PoolHead>` it replaced, key for key.** A colour domain's id and a space root's id are NOT disjoint (both are arbitrary `u64`s the
    /// callers choose: `place_authorized(aspace_root)`, the schedule authority's colour policy), so a domain whose id equals a root's shares ONE pool record with it, exactly as the one map did. This runs the same
    /// ten thousand operations (make, update, read, remove, over only 40 distinct keys, so keys collide constantly) on the table and on a `BTreeMap` model and requires the same answer to every one, the same
    /// records at the end, and in the same order; the capacity (room for all 40) is the only difference and is never reached.
    #[test]
    fn the_table_answers_exactly_as_the_btreemap_did_including_for_colliding_keys() {
        let mut t = PoolTable::with_capacity(64);
        let mut m: BTreeMap<u64, PoolHead> = BTreeMap::new();
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for step in 0..10_000u32 {
            let key = rng.next() % 40; // a root id and a colour-domain id can be the same number: keys collide
            let head = PoolHead { top: (rng.next() % 1000) as u32, len: (rng.next() % 50) as u32 };
            match rng.next() % 4 {
                0 => {
                    // make (a key that has a record keeps it, unchanged)
                    let made = t.insert_new(key, PoolHead { top: 0, len: 0 });
                    m.entry(key).or_insert(PoolHead { top: 0, len: 0 });
                    assert!(made, "step {step}: room for every key");
                }
                1 => {
                    let set = t.set(key, head);
                    let model = match m.get_mut(&key) {
                        Some(h) => {
                            *h = head;
                            true
                        }
                        None => false,
                    };
                    assert_eq!(set, model, "step {step}: set");
                }
                2 => {
                    t.remove(key);
                    m.remove(&key);
                }
                _ => {
                    let got = t.get(key).map(|h| (h.top, h.len));
                    let want = m.get(&key).map(|h| (h.top, h.len));
                    assert_eq!(got, want, "step {step}: get");
                    assert_eq!(t.contains(key), m.contains_key(&key), "step {step}: contains");
                }
            }
            assert_eq!(t.len(), m.len(), "step {step}: the record count");
        }
        assert_eq!(t.keys(), m.keys().copied().collect::<alloc::vec::Vec<u64>>(), "the same keys in the same order");
        // two users of one id share the record: a "root" push and a "colour domain" push on id 7 are one record
        let mut t = PoolTable::with_capacity(4);
        assert!(t.insert_new(7, PoolHead { top: 0, len: 0 }) && t.insert_new(7, PoolHead { top: 5, len: 9 }));
        assert_eq!((t.len(), t.get(7).map(|h| (h.top, h.len))), (1, Some((0, 0))), "the second maker finds the first's record and leaves it as it is");
    }
}

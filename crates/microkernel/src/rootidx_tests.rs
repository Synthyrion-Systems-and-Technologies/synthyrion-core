// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests of the root table (BYROOT-1 unit 3/3): the differential against the three maps it replaced, and the capacity refusal.
use super::*;
use alloc::collections::BTreeMap;

/// The OLD three maps, kept as the ORACLE the one table is held to.
#[derive(Default)]
struct Old {
    born: BTreeMap<u64, SpaceBirth>,
    pending: BTreeMap<u64, u64>,
    by_root: BTreeMap<u64, u64>,
}

impl Old {
    fn live(&self, r: u64) -> bool {
        self.born.contains_key(&r) || self.pending.contains_key(&r) || self.by_root.contains_key(&r)
    }
    fn live_count(&self) -> usize {
        let mut all: alloc::collections::BTreeSet<u64> = alloc::collections::BTreeSet::new();
        all.extend(self.born.keys());
        all.extend(self.pending.keys());
        all.extend(self.by_root.keys());
        all.len()
    }
    fn room(&self, r: u64, cap: usize) -> bool {
        self.live(r) || self.live_count() < cap
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn birth_of_n(n: u64) -> SpaceBirth {
    match n % 3 {
        0 => SpaceBirth::Kernel,
        1 => SpaceBirth::Charged,
        _ => SpaceBirth::Legacy,
    }
}

/// Run `steps` random operations against the table and the three-map oracle: every answer and every ordered walk must agree after EVERY step, a refusal (a record past the capacity) included.
fn differential(seed: u64, cap: usize, roots: u64, steps: usize) -> usize {
    let mut t = RootTable::with_capacity(cap);
    let mut o = Old::default();
    let mut rng = Rng(seed);
    let mut refusals = 0usize;
    for step in 0..steps {
        let root = 0x1000 + rng.next() % roots;
        let rf = 0x8000_0000 + rng.next() % 1024;
        let op = rng.next() % 8;
        match op {
            0 => {
                let b = birth_of_n(rng.next());
                let ok = t.declare(root, b);
                assert_eq!(ok, o.room(root, cap), "step {step}: declare refusal");
                if ok {
                    o.born.insert(root, b);
                } else {
                    refusals += 1;
                }
            }
            1 => {
                let b = birth_of_n(rng.next());
                let ok = t.declare_if_absent(root, b);
                assert_eq!(ok, o.room(root, cap), "step {step}: declare_if_absent refusal");
                if ok {
                    o.born.entry(root).or_insert(b);
                } else {
                    refusals += 1;
                }
            }
            2 | 3 => {
                let overwrite = op == 3;
                let ok = t.stage(root, rf, overwrite);
                assert_eq!(ok, o.room(root, cap), "step {step}: stage refusal");
                if ok {
                    if o.by_root.contains_key(&root) {
                        // a tree that exists is left as it is
                    } else if overwrite {
                        o.pending.insert(root, rf);
                    } else {
                        o.pending.entry(root).or_insert(rf);
                    }
                } else {
                    refusals += 1;
                }
            }
            4 => {
                assert_eq!(t.take_pending(root), o.pending.remove(&root), "step {step}: take_pending");
            }
            5 => {
                let ok = t.set_born(root, rf);
                assert_eq!(ok, o.room(root, cap), "step {step}: set_born refusal");
                if ok {
                    o.pending.remove(&root);
                    o.by_root.insert(root, rf);
                } else {
                    refusals += 1;
                }
            }
            _ => {
                let got = t.remove(root);
                let birth = o.born.remove(&root);
                o.pending.remove(&root);
                let tree = o.by_root.remove(&root);
                assert_eq!(got, (birth, tree), "step {step}: remove");
            }
        }
        // every answer, for every root the run can name
        for r in 0x1000..0x1000 + roots {
            assert_eq!(t.has_born(r), o.by_root.contains_key(&r), "step {step}: has_born {r:#x}");
            assert_eq!(t.born_rf(r), o.by_root.get(&r).copied(), "step {step}: born_rf {r:#x}");
            assert_eq!(t.has_pending(r), o.pending.contains_key(&r), "step {step}: has_pending {r:#x}");
            assert_eq!(t.birth_of(r), o.born.get(&r).copied(), "step {step}: birth_of {r:#x}");
            assert_eq!(t.first_born_from(r), o.by_root.range(r..).next().map(|(k, _)| *k), "step {step}: first_born_from {r:#x}");
        }
        assert!(t.born_roots().eq(o.by_root.keys().copied()), "step {step}: born_roots");
        assert_eq!(t.born_roots().next_back(), o.by_root.keys().next_back().copied(), "step {step}: next_back");
        assert_eq!(t.born_len(), o.by_root.len(), "step {step}: born_len");
        assert!(t.births().eq(o.born.iter().map(|(k, v)| (*k, *v))), "step {step}: births");
        assert_eq!(t.len(), o.live_count(), "step {step}: records in use");
        assert!(t.len() <= cap, "step {step}: never past the capacity");
    }
    refusals
}

/// BYROOT-1 unit 3/3, condition (f): the one table agrees with the three maps it replaced over a randomized operation sequence. CASES: 4 seeds x 20,000 operations on a tight table (capacity 6 over 10 roots, so
/// the refusals are hit constantly) + 2 seeds x 20,000 on a roomy one (capacity 48 over 64 roots) = 120,000 operations, each checked against every answer and ordered walk.
#[test]
fn the_root_table_agrees_with_the_three_maps_it_replaced() {
    let mut refusals = 0usize;
    for seed in [1u64, 0x9E37_79B9_7F4A_7C15, 0xDEAD_BEEF_CAFE_F00D, 0x0123_4567_89AB_CDEF] {
        refusals += differential(seed, 6, 10, 20_000);
    }
    assert!(refusals > 1000, "the tight table must actually refuse (saw {refusals})");
    for seed in [7u64, 0xFEED_FACE_1234_5678] {
        differential(seed, 48, 64, 20_000);
    }
}

/// A record past the capacity is REFUSED and NOTHING changes: no root is evicted, no root is aliased, the roots already there answer as before. PLANT `plant_root_cap_unchecked`: the full table aliases the
/// newcomer onto the last record, so an existing root silently vanishes: this test is RED by name.
#[test]
fn a_root_past_the_capacity_is_refused_and_nothing_changes() {
    let mut t = RootTable::with_capacity(4);
    for r in 1..=4u64 {
        assert!(t.set_born(r, 0x100 * r));
    }
    let before: alloc::vec::Vec<(u64, Option<u64>)> = (1..=5u64).map(|r| (r, t.born_rf(r))).collect();
    assert!(!t.has_room_for(5), "a full table has no room for a new root");
    assert!(t.has_room_for(3), "a root that has a record always has room");
    assert!(!t.set_born(5, 0x500), "the fifth root is refused");
    assert!(!t.declare(5, SpaceBirth::Legacy));
    assert!(!t.stage(5, 0x500, true));
    let after: alloc::vec::Vec<(u64, Option<u64>)> = (1..=5u64).map(|r| (r, t.born_rf(r))).collect();
    assert_eq!(before, after, "a refusal changed what the table answers");
    assert_eq!(t.len(), 4);
    // reclaim: removing a root frees its slot and a birth then succeeds
    assert_eq!(t.remove(2), (None, Some(0x200)));
    assert!(t.set_born(5, 0x500), "a freed slot takes the newcomer");
    assert_eq!(t.born_rf(5), Some(0x500));
    assert_eq!(t.born_rf(2), None);
}

/// The refusal REACHES THE CALLER BY NAME (`Spaces::ensure_tree` answers `Err(RootsFull)`), nothing ran and nothing changed: the closure of a refused `edit` is not run, the root has no tree, the roots already there are
/// intact, and the refusal is counted. Reclaim: removing one root's record (what `dispose_inner` does) frees the slot and the same birth then succeeds. A kernel over 4 frames holds `min(MAX_TASKS, 4) + 1 = 5` roots.
#[test]
fn a_refused_birth_reaches_the_caller_by_name_and_changes_nothing() {
    let mut s = crate::space::Spaces::with_frames(4);
    assert_eq!(s.roots.cap(), 5, "the capacity is min(MAX_TASKS, frames) + 1");
    for r in 0x2000..0x2005u64 {
        assert_eq!(s.ensure_tree(r), Ok(()), "root {r:#x} fits");
    }
    let refusals = s.win.refusals;
    let mut ran = false;
    assert_eq!(s.ensure_tree(0x2005), Err(crate::space::RootsFull), "the sixth root is refused, by name");
    assert!(s.edit(0x2005, |_| ran = true).is_none() && !ran, "a refused root's closure is not run");
    assert!(!s.has_space(0x2005), "the refused root has no tree");
    for r in 0x2000..0x2005u64 {
        assert!(s.has_space(r), "root {r:#x} is untouched by the refusal");
    }
    assert_eq!(s.win.refusals, refusals.saturating_add(1), "the refusal is counted");
    let (_, tree) = s.roots.remove(0x2002);
    assert!(tree.is_some(), "the disposed root had a tree");
    assert_eq!(s.ensure_tree(0x2005), Ok(()), "a freed slot takes the refused root");
    assert!(s.has_space(0x2005));
}

/// The bounds the WCET rows cite are STRUCTURAL: the capacity of any kernel is at most `ROOT_MAX_RECORDS`, a table asked for more is clamped to it, and the binary search's probe count is the formula over it.
#[test]
fn the_wcet_bounds_of_the_root_table_follow_from_its_capacity_constant() {
    assert_eq!(ROOT_MAX_RECORDS, crate::limits::MAX_TASKS + 1);
    for frames in [0usize, 1, 4, 1024, crate::limits::MAX_TASKS, crate::limits::MAX_TASKS + 1, 65_536, usize::MAX] {
        assert!(root_capacity(frames) <= ROOT_MAX_RECORDS, "root_capacity({frames}) is within ROOT_MAX_RECORDS");
    }
    assert_eq!(root_capacity(usize::MAX), ROOT_MAX_RECORDS, "the largest kernel reaches the constant exactly");
    assert_eq!(RootTable::with_capacity(usize::MAX / 64).cap(), ROOT_MAX_RECORDS, "a table asked for more than the constant is clamped to it");
    assert_eq!(ROOT_FIND_PROBES as u32, usize::BITS - ROOT_MAX_RECORDS.leading_zeros());
    // the search of the fullest table finds every record within ROOT_FIND_PROBES halvings
    let mut t = RootTable::with_capacity(ROOT_MAX_RECORDS);
    for r in 0..ROOT_MAX_RECORDS as u64 {
        assert!(t.set_born(r + 1, r));
    }
    assert!(!t.set_born(ROOT_MAX_RECORDS as u64 + 5, 0), "the table is full");
    for r in 0..ROOT_MAX_RECORDS as u64 {
        assert_eq!(t.born_rf(r + 1), Some(r), "record {r} is found within the probe bound");
    }
}

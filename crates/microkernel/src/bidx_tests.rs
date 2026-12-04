// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! TASKSIDE-INDEX-1: the bounded sorted index against `BTreeMap`, the capacity refusal, and the derived capacities.
use super::*;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

fn xs(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}

/// **Differential: every operation answers what `BTreeMap` answers.** 40 random sequences of 2,000 operations each (insert, replace, remove, get, contains, first_from, ordered walks) over keys drawn from a small
/// range (so keys collide, are removed and come back) = 80,000 operations, at capacities 1, 7, 64 and 300; an insert the index refuses (full, new key) is skipped on the model too. The ordered walks (`keys`, `values`,
/// `iter`) and `len` are compared after every operation. Planted fault `plant_bidx_cap_unchecked` (a full index overwrites its last record) -> RED.
#[test]
fn the_bounded_index_answers_what_a_btreemap_answers_over_80000_operations() {
    let mut ops = 0usize;
    for (seq, cap) in [(1u64, 1usize), (2, 7), (3, 64), (4, 300)].into_iter().flat_map(|(s, c)| (0..10).map(move |i| (s * 100 + i, c))) {
        let mut idx: BoundedIdx<u64> = BoundedIdx::with_capacity(cap, 0);
        let mut model: BTreeMap<u64, u64> = BTreeMap::new();
        let mut s = 0x9E37_79B9_7F4A_7C15u64 ^ seq;
        for _ in 0..2000 {
            let r = xs(&mut s);
            let key = (r >> 8) % 400 + 1;
            let val = xs(&mut s);
            match r % 6 {
                0 | 1 => {
                    let full = model.len() >= cap && !model.contains_key(&key);
                    let placed = idx.insert(key, val);
                    assert_eq!(placed, !full, "insert({key}) at cap {cap}: placed iff not (full and new)");
                    if placed {
                        model.insert(key, val);
                    }
                }
                2 => assert_eq!(idx.remove(&key), model.remove(&key), "remove({key})"),
                3 => assert_eq!(idx.get(&key).copied(), model.get(&key).copied(), "get({key})"),
                4 => assert_eq!(idx.contains_key(&key), model.contains_key(&key)),
                _ => assert_eq!(idx.first_from(key), model.range(key..).next().map(|(&k, &v)| (k, v)), "first_from({key})"),
            }
            ops += 1;
            assert_eq!(idx.len(), model.len());
            assert!(idx.keys().copied().eq(model.keys().copied()), "ordered keys");
            assert!(idx.values().copied().eq(model.values().copied()), "values in key order");
            assert!(idx.iter().map(|(&k, &v)| (k, v)).eq(model.iter().map(|(&k, &v)| (k, v))), "ordered records");
        }
    }
    assert_eq!(ops, 80_000);
}

/// **A full index REFUSES a new key by name and changes nothing; a known key is still replaceable.**
#[test]
fn a_full_index_refuses_a_new_key_and_changes_nothing() {
    let mut idx: BoundedIdx<u64> = BoundedIdx::with_capacity(3, 0);
    assert!(idx.insert(30, 3) && idx.insert(10, 1) && idx.insert(20, 2));
    assert!(idx.is_full());
    let before: Vec<(u64, u64)> = idx.iter().map(|(&k, &v)| (k, v)).collect();
    assert!(!idx.insert(15, 9), "a fourth key is refused");
    assert_eq!(idx.iter().map(|(&k, &v)| (k, v)).collect::<Vec<_>>(), before, "nothing changed");
    assert!(idx.insert(20, 22), "a known key is replaced even when full");
    assert_eq!(idx.get(&20), Some(&22));
    assert_eq!(idx.remove(&10), Some(1));
    assert!(idx.insert(15, 9), "room again after a remove");
}

/// **The capacities are structural.** A kernel of `frames` arena frames holds at most `frames / task_frames()` tasks and `frames` notifications, never more than the limits; the largest index is `IDX_MAX_RECORDS`.
#[test]
fn the_derived_capacities_follow_the_arena() {
    let tf = crate::taskframe::task_frames();
    for frames in [0usize, 1, tf - 1, tf, 100, 1024, 65_536, usize::MAX] {
        assert!(task_capacity(frames) <= crate::limits::MAX_TASKS && task_capacity(frames) <= frames / tf.max(1));
        assert!(notif_capacity(frames) <= crate::limits::MAX_NOTIFICATIONS && notif_capacity(frames) <= frames);
        assert!(task_capacity(frames) <= IDX_MAX_RECORDS && notif_capacity(frames) <= IDX_MAX_RECORDS);
    }
    assert_eq!(task_capacity(1024), 1024 / tf, "a node kernel (1024 frames) holds 1024 / task_frames tasks");
    assert_eq!(task_capacity(usize::MAX), crate::limits::MAX_TASKS);
    assert_eq!(notif_capacity(1024), 1024);
    assert_eq!(notif_capacity(usize::MAX), crate::limits::MAX_NOTIFICATIONS);
    assert_eq!(BoundedIdx::<u64>::with_capacity(usize::MAX, 0).cap(), IDX_MAX_RECORDS, "the constructor clamps to the constant: the bound is structural, not a promise of the callers");
}

/// **The default index owns NO heap memory** (the premise of `core::mem::forget` in `KernelX::sized` and `KernelO::sized`, which move the default out and forget it so no destructor runs there: a census BLOCKED row otherwise). Both
/// boxed slices have length 0 (a zero-length `Box<[T]>` never allocates) and the capacity is 0, for the value types the kernel uses. A future default that reserved room would leak through that forget: this turns RED first.
#[test]
fn the_default_index_owns_no_heap_memory_so_forgetting_it_leaks_nothing() {
    let a: BoundedIdx<u64> = BoundedIdx::default();
    assert_eq!((a.cap(), a.len(), a.keys.len(), a.vals.len()), (0, 0, 0, 0), "a default index has no room and no allocation");
    assert_eq!(core::mem::size_of_val(&*a.keys) + core::mem::size_of_val(&*a.vals), 0, "both boxed slices are zero bytes");
}

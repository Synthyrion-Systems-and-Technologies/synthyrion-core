// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! BTab and BSet against `alloc`'s BTreeMap/BTreeSet as the MODEL, and the invariants after EVERY operation: keys strictly increasing, the first `len` slots occupied, `len <= N`.
//! The comparison runs over every operation sequence up to a length at tiny capacities (so FULL is reached constantly) and over a long pseudo-random run at a larger one.
extern crate alloc;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use synthyrion_btab::{BSet, BTab, Full};

#[derive(Clone, Copy, Debug)]
enum Op {
    Insert(u8, u32),
    Remove(u8),
    Get(u8),
    RetainEven,
    Clear,
}

fn check_invariants<const N: usize>(t: &BTab<u8, u32, N>) {
    assert!(t.len() <= N, "len {} exceeds capacity {N}", t.len());
    let keys: Vec<u8> = t.iter().map(|(k, _)| *k).collect();
    assert_eq!(keys.len(), t.len(), "iter must yield exactly len items");
    assert!(keys.windows(2).all(|w| w[0] < w[1]), "keys must be strictly increasing: {keys:?}");
}

fn apply<const N: usize>(t: &mut BTab<u8, u32, N>, m: &mut BTreeMap<u8, u32>, op: Op) {
    match op {
        Op::Insert(k, v) => {
            let model_full = !m.contains_key(&k) && m.len() >= N;
            let got = t.insert(k, v);
            if model_full {
                assert_eq!(got, Err(Full { key: k, value: v }), "a new key into a full table must be refused, handing the pair back");
            } else {
                assert_eq!(got, Ok(m.insert(k, v)), "insert must replace or add exactly like the model");
            }
        }
        Op::Remove(k) => assert_eq!(t.remove(&k), m.remove(&k)),
        Op::Get(k) => {
            assert_eq!(t.get(&k), m.get(&k));
            assert_eq!(t.contains_key(&k), m.contains_key(&k));
            if let Some(v) = m.get_mut(&k) {
                *v = v.wrapping_add(1);
                *t.get_mut(&k).expect("present in the model, so present in the table") = *v;
            } else {
                assert!(t.get_mut(&k).is_none());
            }
        }
        Op::RetainEven => {
            t.retain(|k, _| k % 2 == 0);
            m.retain(|k, _| k % 2 == 0);
        }
        Op::Clear => {
            t.clear();
            m.clear();
        }
    }
    check_invariants(t);
    assert_eq!(t.len(), m.len());
    assert!(t.iter().map(|(k, v)| (*k, *v)).eq(m.iter().map(|(k, v)| (*k, *v))), "iteration must equal the model's, in order");
    assert_eq!(t.first().map(|(k, v)| (*k, *v)), m.iter().next().map(|(k, v)| (*k, *v)));
    assert_eq!(t.last().map(|(k, v)| (*k, *v)), m.iter().next_back().map(|(k, v)| (*k, *v)));
    assert_eq!(t.is_full(), m.len() >= N);
}

fn alphabet(keys: u8) -> Vec<Op> {
    let mut a = Vec::new();
    for k in 0..keys {
        a.push(Op::Insert(k, 10 + k as u32));
        a.push(Op::Remove(k));
        a.push(Op::Get(k));
    }
    a.push(Op::RetainEven);
    a.push(Op::Clear);
    a
}

/// EVERY sequence of `depth` operations over `keys` distinct keys at capacity `N`.
fn exhaustive<const N: usize>(keys: u8, depth: usize) -> usize {
    let a = alphabet(keys);
    let mut count = 0usize;
    let mut idx = alloc::vec![0usize; depth];
    loop {
        let (mut t, mut m) = (BTab::<u8, u32, N>::new(), BTreeMap::new());
        for &i in &idx {
            apply(&mut t, &mut m, a[i]);
        }
        count += 1;
        // odometer
        let mut p = 0;
        loop {
            if p == depth {
                return count;
            }
            idx[p] += 1;
            if idx[p] < a.len() {
                break;
            }
            idx[p] = 0;
            p += 1;
        }
    }
}

#[test]
fn every_operation_sequence_matches_the_model_at_capacity_two() {
    // 3 keys over a capacity of 2: the table is full or nearly in most sequences. 11 ops, depth 6 = 1.77M sequences.
    let n = exhaustive::<2>(3, 6);
    assert!(n > 1_000_000, "the exhaustive run must be the size it claims, got {n}");
}

#[test]
fn every_operation_sequence_matches_the_model_at_capacity_one_and_three() {
    assert!(exhaustive::<1>(3, 6) > 1_000_000);
    assert!(exhaustive::<3>(4, 5) > 100_000);
}

#[test]
fn a_zero_capacity_table_refuses_everything_and_never_panics() {
    let mut t = BTab::<u8, u32, 0>::new();
    assert!(t.is_full() && t.is_empty());
    assert_eq!(t.insert(1, 2), Err(Full { key: 1, value: 2 }));
    assert_eq!(t.get(&1), None);
    assert_eq!(t.remove(&1), None);
    assert!(t.first().is_none() && t.last().is_none());
    t.retain(|_, _| true);
    t.clear();
}

#[test]
fn a_long_pseudorandom_run_at_capacity_64_matches_the_model() {
    let (mut t, mut m) = (BTab::<u8, u32, 64>::new(), BTreeMap::new());
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    for _ in 0..200_000 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let k = (x >> 8) as u8;
        let op = match x % 9 {
            0..=3 => Op::Insert(k, (x >> 32) as u32),
            4 | 5 => Op::Remove(k),
            6 | 7 => Op::Get(k),
            _ if x % 97 == 0 => Op::Clear,
            _ => Op::RetainEven,
        };
        apply(&mut t, &mut m, op);
    }
}

#[test]
fn a_full_table_refusal_changes_nothing_and_returns_the_pair() {
    let mut t = BTab::<u8, alloc::string::String, 2>::new();
    t.insert(5, "five".into()).unwrap();
    t.insert(7, "seven".into()).unwrap();
    let refused = t.insert(6, "six".into()).unwrap_err();
    assert_eq!((refused.key, refused.value.as_str()), (6, "six"), "the refused value is handed back, not dropped");
    assert_eq!(t.len(), 2);
    assert_eq!(t.get(&5).map(|s| s.as_str()), Some("five"));
    // replacing an existing key at capacity is NOT a refusal
    assert_eq!(t.insert(5, "FIVE".into()).unwrap().as_deref(), Some("five"));
}

#[test]
fn values_keep_one_owner_a_drop_counter_proves_no_value_is_leaked_or_duplicated() {
    use core::cell::Cell;
    struct D<'a>(&'a Cell<usize>);
    impl Drop for D<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }
    let drops = Cell::new(0usize);
    {
        let mut t = BTab::<u8, D, 4>::new();
        for k in [3u8, 1, 2, 0] {
            t.insert(k, D(&drops)).ok().unwrap();
        }
        assert!(t.insert(9, D(&drops)).is_err(), "full");
        // the refused D came back inside Err and was dropped there: 1
        assert_eq!(drops.get(), 1);
        drop(t.remove(&2));
        assert_eq!(drops.get(), 2);
        t.retain(|k, _| *k != 0);
        assert_eq!(drops.get(), 3);
        // replacing returns the old value, which drops here
        drop(t.insert(1, D(&drops)).ok().unwrap());
        assert_eq!(drops.get(), 4);
    }
    // 4 inserted + 1 refused + 1 replacement = 6 values created; every one dropped exactly once by the end of the scope
    assert_eq!(drops.get(), 6);
}

#[test]
fn bset_matches_the_model_set() {
    let (mut s, mut m) = (BSet::<u8, 5>::new(), BTreeSet::new());
    let mut x: u64 = 42;
    for _ in 0..50_000 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let k = (x >> 8) as u8 % 9;
        if x % 3 == 0 {
            assert_eq!(s.remove(&k), m.remove(&k));
        } else if !m.contains(&k) && m.len() >= 5 {
            assert!(s.insert(k).is_err());
        } else {
            assert_eq!(s.insert(k).unwrap(), m.insert(k));
        }
        assert_eq!(s.len(), m.len());
        assert!(s.iter().copied().eq(m.iter().copied()));
        assert_eq!(s.contains(&k), m.contains(&k));
    }
}

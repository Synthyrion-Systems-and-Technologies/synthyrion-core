// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The BOUNDS the doc and the WCET table state, MEASURED: a key type whose `Ord::cmp` counts its calls proves the binary search never makes more than `floor(log2 N) + 1` probes,
//! for every present key and every absent key, at every fill level of a capacity-64 table. The WCET table's loop row for `BTab::find` is `BTAB_FIND_PROBES` and this is what makes it true.
use synthyrion_btab::{BTab, BTAB_FIND_PROBES, BTAB_REF_N};
use core::cell::Cell;
use core::cmp::Ordering;

thread_local! {
    static CMPS: Cell<usize> = const { Cell::new(0) };
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct K(u16);

impl PartialOrd for K {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for K {
    fn cmp(&self, o: &Self) -> Ordering {
        CMPS.with(|c| c.set(c.get() + 1));
        self.0.cmp(&o.0)
    }
}

fn floor_log2(n: usize) -> usize {
    (usize::BITS - 1 - n.leading_zeros()) as usize
}

#[test]
fn the_reference_constants_are_what_their_formulas_say() {
    assert_eq!(BTAB_REF_N, 64);
    assert_eq!(BTAB_FIND_PROBES, floor_log2(BTAB_REF_N) + 1, "the loop row of the WCET table is floor(log2 N) + 1");
}

/// At every fill level 0..=N and for every key in and around the stored range, `find` makes at most floor(log2 N) + 1 comparisons.
#[test]
fn find_never_exceeds_the_stated_probe_bound() {
    let mut worst = 0usize;
    for fill in 0..=BTAB_REF_N {
        let mut t = BTab::<K, u8, BTAB_REF_N>::new();
        for i in 0..fill {
            t.insert(K((i as u16) * 2 + 1), 0).ok().unwrap();
        }
        for probe in 0..(2 * BTAB_REF_N as u16 + 3) {
            CMPS.with(|c| c.set(0));
            let _ = t.find(&K(probe));
            let n = CMPS.with(|c| c.get());
            worst = worst.max(n);
            assert!(n <= BTAB_FIND_PROBES, "fill {fill}, key {probe}: {n} comparisons exceed the stated {BTAB_FIND_PROBES}");
        }
    }
    assert_eq!(worst, BTAB_FIND_PROBES, "the bound must be ATTAINED (a bound nothing reaches is a looser claim than the code)");
}

/// An insert/remove into a full table never does more than N comparisons in total (the search) plus N - 1 swaps; the swap count is observable through the final order, so check the
/// ends: inserting the smallest key into a full-minus-one table shifts every slot, and the table stays sorted.
#[test]
fn the_worst_shift_keeps_the_table_sorted() {
    let mut t = BTab::<K, u8, BTAB_REF_N>::new();
    for i in 1..BTAB_REF_N {
        t.insert(K(i as u16 + 10), 0).ok().unwrap();
    }
    assert!(t.insert(K(0), 7).is_ok(), "one free slot: the smallest key shifts all N - 1 others");
    assert_eq!(t.first().map(|(k, _)| k.0), Some(0));
    assert!(t.is_full());
    assert!(t.insert(K(1), 9).is_err(), "full now");
    assert_eq!(t.remove(&K(0)), Some(7));
    assert_eq!(t.first().map(|(k, _)| k.0), Some(11));
    assert_eq!(t.len(), BTAB_REF_N - 1);
}

/// The probe cap is the bound itself: `MAX_PROBES` equals `floor(log2 N) + 1` for every capacity (0 for N = 0), and at the reference capacity it is the number the WCET row carries.
#[test]
fn max_probes_is_floor_log2_plus_one_for_every_capacity() {
    assert_eq!(BTab::<u8, u8, 0>::MAX_PROBES, 0);
    assert_eq!(BTab::<u8, u8, 1>::MAX_PROBES, 1);
    assert_eq!(BTab::<u8, u8, 2>::MAX_PROBES, 2);
    assert_eq!(BTab::<u8, u8, 3>::MAX_PROBES, 2);
    assert_eq!(BTab::<u8, u8, 4>::MAX_PROBES, 3);
    assert_eq!(BTab::<u8, u8, 63>::MAX_PROBES, 6);
    assert_eq!(BTab::<u8, u8, 64>::MAX_PROBES, 7);
    assert_eq!(BTab::<u8, u8, 4096>::MAX_PROBES, 13);
    assert_eq!(BTab::<u8, u8, BTAB_REF_N>::MAX_PROBES, BTAB_FIND_PROBES);
}

/// The Option-free surface agrees with `find`/`get` for every key at every fill level of a capacity-64 table, including absent keys and an empty table.
#[test]
fn the_scalar_surface_agrees_with_find_and_get() {
    for fill in 0..=BTAB_REF_N {
        let mut t = BTab::<u64, u64, BTAB_REF_N>::new();
        for i in 0..fill {
            t.insert((i as u64) * 3 + 1, (i as u64) * 7).ok().unwrap();
        }
        for probe in 0..(3 * BTAB_REF_N as u64 + 4) {
            let idx = t.find_index(probe);
            match t.find(&probe) {
                Ok(i) => {
                    assert_eq!(idx, i);
                    assert_eq!(t.slot_key(i), probe);
                    assert_eq!(Some(&t.slot_val(i)), t.get(&probe));
                }
                Err(_) => assert_eq!(idx, t.len(), "absent keys answer len()"),
            }
        }
        assert_eq!((t.slot_key(t.len()), t.slot_val(t.len() + 5)), (0, 0), "out of range reads are defined as 0");
    }
}

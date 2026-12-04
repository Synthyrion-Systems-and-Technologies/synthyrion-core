// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `GuardedArr<N>` / `Guarded<N>::reload_as` (F29-GUARD, GUARDEDVEC-CAP-1): a guarded child list in FIXED storage. It must (1) answer exactly as `GuardedVec` does for every list it can hold,
//! (2) REFUSE a longer list before anything changes (never drop, truncate or saturate), and (3) never allocate on the reload path, measured with the workspace's counting allocator.
//!
//! Planted faults (each turns a test below RED; the plant is a source edit or a feature, restored afterwards):
//! * feature `plant_reload_allocs`: the reload takes a heap copy of the list -> `reload_never_allocates` goes RED;
//! * the refusal removed (`words.len() > N` check) -> `an_overfull_list_is_refused_and_the_table_is_unchanged` and the differential go RED;
//! * the loop stops at the list length (the tail is not re-zeroed) -> `a_shorter_list_zeroes_and_seals_the_tail` goes RED.
use synthyrion_kheal::*;

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const N: usize = 16;
const DOM: u64 = 0x4348;
const KEY: u64 = 0x1000;

fn list(len: usize, salt: u64) -> Vec<u64> {
    (0..len as u64).map(|i| salt.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (i + 1).wrapping_mul(0xD6E8_FEB8_6659_FD93)).collect()
}

/// **One answer for both guards**: for every length 0..=N, and starting from every other length, a `GuardedArr` re-sealed to a list reads exactly as a `GuardedVec` built from it
/// (length, every word, `word_ok`, parity), and a flip in each word is repaired to the same value.
#[test]
fn a_guarded_arr_answers_exactly_as_a_guarded_vec_for_every_list_it_can_hold() {
    let mut compared = 0u32;
    for from in 0..=N {
        for to in 0..=N {
            let mut a = GuardedArr::<N>::new(DOM, KEY);
            a.reload(&list(from, 1)).expect("fits");
            let words = list(to, 2);
            a.reload_as(DOM ^ 1, KEY + 1, &words).expect("fits");
            let v = GuardedVec::<{ u64::MAX }>::from_words(DOM ^ 1, KEY + 1, words.clone());
            assert_eq!(a.len(), v.len(), "length ({from} -> {to})");
            assert_eq!(a.raw_words(), v.raw_words(), "words ({from} -> {to})");
            assert_eq!(a.capacity(), N);
            for i in 0..=N {
                assert_eq!(a.raw(i), v.raw(i), "raw {i} ({from} -> {to})");
                assert_eq!(a.word_ok(i), v.word_ok(i), "word_ok {i} ({from} -> {to})");
                assert_eq!(a.get(i).ok(), v.get(i).ok(), "get {i} ({from} -> {to})");
            }
            assert!(a.parity_ok() && v.parity_ok());
            assert_eq!(a.scrub_all().repaired, 0, "nothing to repair after a re-seal ({from} -> {to})");
            compared += 1;
        }
    }
    assert_eq!(compared as usize, (N + 1) * (N + 1));
    // a flip in any word of the list is caught and repaired to the value sealed, as the vector's is
    for len in [1usize, 5, N] {
        for w in 0..len {
            let words = list(len, 3);
            let mut a = GuardedArr::<N>::new(DOM, KEY);
            a.reload(&words).expect("fits");
            let mut v = GuardedVec::<{ u64::MAX }>::from_words(DOM, KEY, words.clone());
            assert!(a.inject(Target::Word(w), 9) && v.inject(Target::Word(w), 9));
            assert!(a.get(w).is_err() && v.get(w).is_err(), "the flip is caught (len {len}, word {w})");
            assert_eq!(a.scrub_all().repaired, v.scrub_all().repaired);
            assert_eq!(a.get(w), Ok(words[w]), "repaired (len {len}, word {w})");
            assert_eq!(a.get(w), v.get(w));
        }
    }
}

/// **A list longer than `N` is REFUSED and the table is exactly as it was**: no word dropped, truncated or saturated, no length change, every check still verifies. The refusal names the lengths.
#[test]
fn an_overfull_list_is_refused_and_the_table_is_unchanged() {
    let held = list(N - 3, 4);
    let mut a = GuardedArr::<N>::new(DOM, KEY);
    a.reload(&held).expect("fits");
    for over in [N + 1, N + 2, 4 * N] {
        let r = a.reload_as(DOM ^ 7, KEY ^ 7, &list(over, 5));
        assert_eq!(r, Err(ReloadRefused { len: over, cap: N }), "{over} words do not fit {N}");
        assert_eq!(a.len(), held.len(), "the length did not change (over = {over})");
        assert_eq!(a.raw_words(), &held[..], "no word changed (over = {over})");
        assert!(a.parity_ok() && (0..held.len()).all(|i| a.word_ok(i)), "and every check still verifies under the OLD domain and key (over = {over})");
        assert_eq!(a.scrub_all().repaired, 0);
    }
    // the bound itself fits
    a.reload_as(DOM, KEY, &list(N, 6)).expect("exactly N fits");
    assert_eq!(a.len(), N);
    // the plain fixed table refuses too
    let mut g = Guarded::<N>::new(DOM, KEY);
    assert_eq!(g.reload_as(DOM, KEY, &list(N + 1, 7)), Err(ReloadRefused { len: N + 1, cap: N }));
    assert!(g.reload_as(DOM, KEY, &list(N, 7)).is_ok());
}

/// A shorter list re-zeroes and re-seals the tail: no word of an earlier, longer list survives, and a flip in the (zero) tail is caught by the scrub.
#[test]
fn a_shorter_list_zeroes_and_seals_the_tail() {
    let mut g = Guarded::<N>::new(DOM, KEY);
    g.reload_as(DOM, KEY, &list(N, 8)).expect("fits");
    g.reload_as(DOM, KEY, &list(2, 9)).expect("fits");
    for i in 2..N {
        assert_eq!(g.raw(i), Some(0), "tail word {i} is zero");
        assert_eq!(g.get(i), Ok(0), "and verifies");
    }
    assert!(g.parity_ok());
    let fresh = Guarded::<N>::from_words(DOM, KEY, {
        let mut w = [0u64; N];
        w[..2].copy_from_slice(&list(2, 9));
        w
    });
    for i in 0..N {
        assert_eq!(g.raw(i), fresh.raw(i));
        assert_eq!(g.word_ok(i), fresh.word_ok(i));
    }
    assert!(g.inject(Target::Word(9), 3));
    assert!(g.get(9).is_err(), "a flip in the tail is caught");
    assert_eq!(g.scrub_all().repaired, 1);
}

/// **The reload path allocates NOTHING**: every start length x every list length 0..=N, the refused path, `Guarded` and `GuardedArr`, all in measured scopes with zero allocations. A control
/// allocation in a measured scope IS counted, so the measurement can fail. Planted fault: feature `plant_reload_allocs` (a heap copy of the list in the reload) -> RED.
#[test]
fn reload_never_allocates() {
    let ((), control) = synthyrion_testalloc::measure(|| drop(std::hint::black_box(Vec::<u64>::with_capacity(4))));
    assert!(control.allocs >= 1, "the measurement sees an allocation ({control})");
    // the lists are built OUTSIDE the measured scope
    let lists: Vec<Vec<u64>> = (0..=N + 2).map(|n| list(n, 10 + n as u64)).collect();
    let mut a = GuardedArr::<N>::new(DOM, KEY);
    let mut g = Guarded::<N>::new(DOM, KEY);
    let ((), c) = synthyrion_testalloc::measure(|| {
        for from in &lists {
            for to in &lists {
                let _ = a.reload(from);
                let _ = a.reload_as(DOM ^ 3, KEY ^ 3, to);
                let _ = g.reload_as(DOM, KEY, from);
                let _ = g.reload_as(DOM ^ 3, KEY ^ 3, to);
            }
        }
    });
    assert_eq!(c.allocs, 0, "the reload path allocated: {c}");
    assert!(a.parity_ok() && g.parity_ok());
}

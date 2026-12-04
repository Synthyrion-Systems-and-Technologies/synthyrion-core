// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `GuardedVec::reload` re-seals a table in place (F6/F7-h): the result must be indistinguishable from a table built fresh with `from_words`, and every protected field of it must
//! still be guarded. Planted fault: `reload` forgets the parity word's check -> `a_reloaded_table_is_exactly_a_fresh_one` goes RED.
use synthyrion_kheal::*;

#[test]
fn a_reloaded_table_is_exactly_a_fresh_one() {
    for (from, to) in [(vec![1u64, 2, 3], vec![9u64, 8]), (vec![], vec![5, 6, 7, 8]), (vec![4, 4], vec![]), (vec![1], vec![1])] {
        let mut g = GuardedVec::<{ u64::MAX }>::from_words(7, 0x1000, from);
        g.reload(&to);
        let fresh = GuardedVec::<{ u64::MAX }>::from_words(7, 0x1000, to.clone());
        assert_eq!(g.len(), fresh.len());
        for i in 0..to.len() {
            assert_eq!(g.raw(i), fresh.raw(i));
            assert!(g.word_ok(i), "word {i} verifies after the reload");
        }
        assert!(g.parity_ok(), "the parity word verifies after the reload");
        assert_eq!(g.scrub_all().repaired, 0, "nothing to repair in a freshly re-sealed table");
    }
}

#[test]
fn a_reloaded_table_still_catches_and_repairs_a_flip() {
    let mut g = GuardedVec::<{ u64::MAX }>::from_words(7, 0x1000, vec![1, 2, 3, 4]);
    g.reload(&[10, 20, 30]);
    assert!(g.inject(Target::Word(1), 5));
    assert!(g.get(1).is_err(), "a flipped word fails its check");
    assert_eq!(g.scrub_all().repaired, 1);
    assert_eq!(g.get(1), Ok(20));
}

/// A table created with `with_capacity(n)` re-seals any list of up to `n` words WITHOUT allocating: its buffers keep their capacity through any sequence of reloads (the guards of the
/// frame-held tables are created once and reloaded for the life of the kernel).
#[test]
fn a_table_created_for_n_words_never_reallocates_while_reloaded_with_at_most_n() {
    let mut g = GuardedVec::<{ u64::MAX }>::with_capacity(16, 7, 0x1000);
    assert!(g.is_empty());
    let cap = g.capacity();
    assert!(cap >= 16);
    let mut seed = 99u64;
    for _ in 0..2000 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let n = (seed >> 33) as usize % 17;
        let words: Vec<u64> = (0..n as u64).map(|i| seed ^ i).collect();
        g.reload(&words);
        assert_eq!(g.capacity(), cap, "a list of {n} words did not grow the buffers");
        assert_eq!(g.len(), n);
        assert!(g.parity_ok());
        assert!((0..n).all(|i| g.word_ok(i)));
    }
}

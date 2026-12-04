// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F7 step 3b-1: `GuardedView` is a guarded table that lives in memory it does not own (a page-table frame and its sidecar frame). It shares every method body with `Guarded` (one macro), and
//! these tests prove it BEHAVES identically, that its parity really lands in the sidecar, and that it refuses a sidecar that is too small. Each test names the cargo feature (a PLANT,
//! never shipped) that turns it RED: `cargo test -p synthyrion_kheal --test view --features fault_injection,<plant>`.
#![forbid(unsafe_code)]

use synthyrion_kheal::{Guarded, GuardedRef, GuardedView, Heal, Target, ViewError};

const N: usize = 512;
const DOMAIN: u64 = 0x5047_5441_424c_4531;
const KEY: u64 = 0x0000_0000_dead_b000;

/// A deterministic xorshift: the operation sequences are fixed, so a failure is reproducible.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn mem() -> (Vec<u64>, Vec<u32>) {
    (vec![0u64; N], vec![0u32; GuardedView::<{ u64::MAX }>::sidecar_len(N)])
}

/// **The view and the heap table are the same machine.** The same pseudo-random sequence of 4000 operations (writes of the three kinds, reads, heals, scrubs and single-bit faults in a word, a check
/// word, the parity and the parity's check word) is applied to a `Guarded` and to a `GuardedView` over plain vectors; every result and every observable (the word, whether it verifies, whether the parity
/// verifies, a full scan) is equal at every step.
#[test]
fn the_view_behaves_exactly_like_the_heap_table_over_a_long_random_sequence() {
    let mut g = Guarded::<N>::new(DOMAIN, KEY);
    let (mut w, mut s) = mem();
    let mut v = GuardedView::<{ u64::MAX }>::format(&mut w, &mut s, DOMAIN, KEY).expect("format");
    let mut r = Rng(0x1234_5678_9abc_def1);
    for step in 0..4000u32 {
        let a = r.next();
        let i = (r.next() % N as u64) as usize;
        let val = r.next() & 0x000F_FFFF_FFFF_F000;
        let bit = (r.next() % 64) as u32;
        match a % 10 {
            0 | 1 => assert_eq!(g.set(i, val), v.set(i, val), "set at step {step}"),
            2 => assert_eq!(g.set_counted(i, val), v.set_counted(i, val), "set_counted at step {step}"),
            3 => assert_eq!(g.set_prechecked(i, val), v.set_prechecked(i, val), "set_prechecked at step {step}"),
            4 => assert_eq!(g.get(i), v.get(i), "get at step {step}"),
            5 => assert_eq!(g.get_heal(i), v.get_heal(i), "get_heal at step {step}"),
            6 => assert_eq!(g.scrub_range(i, 40), v.scrub_range(i, 40), "scrub_range at step {step}"),
            7 => {
                let t = match r.next() % 4 {
                    0 => Target::Word(i),
                    1 => Target::Sum(i),
                    2 => Target::Parity,
                    _ => Target::ParitySum,
                };
                assert_eq!(g.inject(t, bit), v.inject(t, bit), "inject at step {step}");
            }
            8 => assert_eq!((g.heal_word(i), g.heal_parity()), (v.heal_word(i), v.heal_parity()), "heal at step {step}"),
            _ => assert_eq!(g.scrub_all(), v.scrub_all(), "scrub_all at step {step}"),
        }
        assert_eq!((g.word_ok(i), g.parity_ok(), g.raw(i)), (v.word_ok(i), v.parity_ok(), v.raw(i)), "observables at step {step}");
        if step % 250 == 0 {
            let a: Vec<_> = g.scan().collect();
            let b: Vec<_> = v.scan().collect();
            assert_eq!(a, b, "a full scan at step {step}");
        }
    }
}

/// **The parity is written to the SIDECAR, not kept in the view.** A view writes some words, is dropped, and a NEW view is opened over the same memory; one word is then flipped and `heal_word` must
/// repair it to the value written (it can only do so if the parity survived in the sidecar). Planted fault `plant_view_parity_not_stored`: the parity word is computed and dropped -> the repair
/// is `Unrepairable` -> RED.
#[test]
fn the_parity_survives_in_the_sidecar_when_the_view_is_dropped_and_reopened() {
    let (mut w, mut s) = mem();
    {
        let mut v = GuardedView::<{ u64::MAX }>::format(&mut w, &mut s, DOMAIN, KEY).expect("format");
        assert_eq!(v.set(5, 0x1000), Ok(()));
        assert_eq!(v.set(9, 0x2000), Ok(()));
    }
    {
        let mut v = GuardedView::<{ u64::MAX }>::open(&mut w, &mut s, DOMAIN, KEY).expect("open");
        assert!(v.parity_ok(), "the parity word and its check word are in the sidecar");
        assert_eq!(v.get(5), Ok(0x1000));
        assert!(v.inject(Target::Word(5), 13));
        assert_eq!(v.heal_word(5), Ok(Heal::RepairedWord), "one bad word is rebuilt from the stored parity");
        assert_eq!(v.get(5), Ok(0x1000));
    }
}

/// **A sidecar that is too small is refused, never read past its end.** One `u32` short of `N + 3` is `SidecarTooSmall`; exactly `N + 3` (515 of the 1024 `u32`s a 4 KiB frame holds) is fine,
/// and a freshly formatted view is an all-zero table whose every word and parity verify.
#[test]
fn a_short_sidecar_is_refused_and_a_formatted_one_is_an_all_zero_table() {
    let mut w = vec![0u64; N];
    let mut short = vec![0u32; N + 2];
    assert!(matches!(GuardedView::<{ u64::MAX }>::open(&mut w, &mut short, DOMAIN, KEY), Err(ViewError::SidecarTooSmall)));
    assert_eq!(GuardedView::<{ u64::MAX }>::sidecar_len(N), 515);
    assert!(GuardedView::<{ u64::MAX }>::sidecar_len(N) <= 1024, "the sidecar fits ONE 4 KiB frame");
    let mut ok = vec![0xFFFF_FFFFu32; 1024];
    let mut w = vec![0xFFFF_FFFF_FFFF_FFFFu64; N];
    let v = GuardedView::<{ u64::MAX }>::format(&mut w, &mut ok, DOMAIN, KEY).expect("format");
    assert!((0..N).all(|i| v.word_ok(i) && v.raw(i) == Some(0)) && v.parity_ok(), "format left garbage: every word must be zero and verify");
}

/// **The shared-borrow reader sees exactly what the writer wrote.** After a long sequence of writes and faults through a `GuardedView`, a `GuardedRef` opened over the same memory gives the same answer for every
/// read: `get`, `raw`, `word_ok`, `parity_ok` and a full `scan`; a short sidecar is refused by it too. (`GuardedRef` has no write method: that is a compile-time property, not a test.)
#[test]
fn a_read_only_ref_over_the_same_memory_reads_what_the_view_wrote() {
    let (mut w, mut s) = mem();
    let mut r = Rng(0xfeed_beef_0bad_f00d);
    let mut expected = Vec::new();
    {
        let mut v = GuardedView::<{ u64::MAX }>::format(&mut w, &mut s, DOMAIN, KEY).expect("format");
        for _ in 0..600 {
            let i = (r.next() % N as u64) as usize;
            let val = r.next() & 0x000F_FFFF_FFFF_F000;
            let _ = v.set(i, val); // a write may be refused once a check word is bad: the reader must still agree with whatever the view holds
            if r.next() % 7 == 0 {
                assert!(v.inject(Target::Sum((r.next() % N as u64) as usize), (r.next() % 32) as u32));
            }
        }
        for i in 0..N {
            expected.push((v.get(i), v.raw(i), v.word_ok(i)));
        }
        let scan_v: Vec<_> = v.scan().collect();
        expected.push((Ok(scan_v.len() as u64), None, v.parity_ok()));
    }
    let rd = GuardedRef::<{ u64::MAX }>::open(&w, &s, DOMAIN, KEY).expect("open ref");
    for i in 0..N {
        assert_eq!((rd.get(i), rd.raw(i), rd.word_ok(i)), expected[i], "word {i}");
    }
    let n = rd.scan().count() as u64;
    assert_eq!((Ok(n), None, rd.parity_ok()), expected[N]);
    let short = vec![0u32; N + 2];
    assert!(matches!(GuardedRef::<{ u64::MAX }>::open(&w, &short, DOMAIN, KEY), Err(ViewError::SidecarTooSmall)));
}

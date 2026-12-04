// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! **SPORADIC-SERVER BUDGET ACCOUNTING, PROVED OVER A BOUNDED EXHAUSTIVE DOMAIN** (F10 MCS remainder, lane B0-FS, 2026-10-20).
//!
//! Every dispatch pattern over a horizon is enumerated (bit `t` of the pattern = "the task asks to run at tick `t`"; it runs only if the context has a tick
//! available), for a grid of `(budget, period)` including one that overflows the refill list. At every state:
//!   S1 SLIDING WINDOW   in ANY `period` consecutive ticks the context ran at most `budget` of them (the guarantee the aligned window did not give);
//!   S2 CONSERVATION     the amounts always sum to `budget`: nothing created, nothing lost;
//!   S3 SHAPE            at most MAX_REFILLS entries, releases non-decreasing, every amount positive;
//!   S4 NO EARLY GRANT   a tick spent at `t` is not available again before `t + period` unless it came from another entry (checked through S1 and through
//!                       the single-tick drain below).
//! And the defect it replaces is MEASURED: the aligned-window model runs `2 * budget` ticks in a span of `period` ticks.
//!
//! Planted faults (each carries `SYNTHYRION-PROBE-PLANTED`; `90_support/parity/sel4test/plants_b0fs.py` runs them): the spent time returns at once; the spent
//! time is lost; a full list merges into an EARLIER release; unreleased entries count as available.

use synthyrion_sched_rt::sporadic::{Refills, MAX_REFILLS};

fn run(budget: u64, period: u64, horizon: u32, pattern: u32) -> Vec<bool> {
    let mut r = Refills::new(budget, period, 0).expect("valid");
    let mut ran = Vec::new();
    for t in 0..horizon as u64 {
        let want = pattern >> t & 1 == 1;
        let did = want && r.charge(t, 1);
        ran.push(did);
        // S2 / S3 at every state
        assert_eq!(r.total(), budget, "S2 conservation: budget={budget} period={period} pattern={pattern:#b} t={t}");
        assert!(r.len() <= MAX_REFILLS && !r.is_empty(), "S3 length");
        let e = r.entries();
        assert!(e.windows(2).all(|w| w[0].0 <= w[1].0), "S3 order: {e:?}");
        assert!(e.iter().all(|(_, a)| *a > 0), "S3 amounts: {e:?}");
    }
    ran
}

fn max_in_any_window(ran: &[bool], period: u64) -> u64 {
    let p = period as usize;
    (0..ran.len()).map(|s| ran[s..(s + p).min(ran.len())].iter().filter(|b| **b).count() as u64).max().unwrap_or(0)
}

#[test]
fn s1_s2_s3_in_any_period_the_context_runs_at_most_its_budget_and_nothing_is_created_or_lost() {
    let mut states = 0u64;
    // (budget, period, horizon): the small grid, plus two that overflow the 8-entry list so the merge path is exercised.
    let mut grid: Vec<(u64, u64, u32)> = Vec::new();
    for b in 1..=3u64 {
        for p in b..=5u64 {
            grid.push((b, p, 12));
        }
    }
    grid.push((10, 12, 14));
    grid.push((9, 9, 13));
    for (b, p, h) in grid {
        for pattern in 0..(1u32 << h) {
            let ran = run(b, p, h, pattern);
            states += 1;
            assert!(max_in_any_window(&ran, p) <= b, "S1: budget={b} period={p} pattern={pattern:#b} ran={ran:?}");
        }
    }
    assert!(states > 50_000, "the sweep covered only {states} dispatch patterns");
}

#[test]
fn s4_a_spent_tick_is_not_available_again_before_a_period_has_passed() {
    for p in 1..=6u64 {
        let mut r = Refills::new(1, p, 0).unwrap();
        assert!(r.charge(0, 1));
        for t in 1..p {
            assert_eq!(r.available(t), 0, "period {p}: the tick spent at 0 came back at {t}");
            assert!(!r.charge(t, 1));
        }
        assert_eq!(r.available(p), 1, "and it is back exactly one period later");
    }
}

#[test]
fn the_aligned_window_the_kernel_used_to_meter_runs_twice_the_budget_in_one_period() {
    // MEASURED, not asserted from memory: the old rule. Budget 2, period 4: spend 2 at ticks 2,3 (window 0) and 2 at ticks 4,5 (window 1).
    let (budget, period) = (2u64, 4u64);
    let (mut window, mut remaining) = (0u64, budget);
    let mut ran = Vec::new();
    for t in 0..8u64 {
        if t / period > window {
            window = t / period;
            remaining = budget;
        }
        let want = (2..=5).contains(&t);
        let did = want && remaining > 0;
        if did {
            remaining -= 1;
        }
        ran.push(did);
    }
    assert_eq!(max_in_any_window(&ran, period), 4, "the aligned window ran 4 ticks inside a span of 4 (twice the budget)");
    // the same pattern under the sporadic rule
    let mut r = Refills::new(budget, period, 0).unwrap();
    let ran2: Vec<bool> = (0..8u64).map(|t| (2..=5).contains(&t) && r.charge(t, 1)).collect();
    assert!(max_in_any_window(&ran2, period) <= budget, "the sporadic rule holds the budget: {ran2:?}");
}

#[test]
fn bad_parameters_and_overdrafts_are_refused_without_changing_anything() {
    assert!(Refills::new(0, 4, 0).is_none() && Refills::new(1, 0, 0).is_none() && Refills::new(5, 4, 0).is_none());
    let mut r = Refills::new(2, 4, 10).unwrap();
    let before = r;
    assert!(!r.charge(10, 0) && !r.charge(10, 3) && !r.charge(9, 1), "zero, more than available, and before the first release are all refused");
    assert_eq!(r, before);
    assert_eq!(r.next_release(5), 10);
}

#[test]
fn s5_a_multi_tick_charge_conserves_the_budget_and_returns_it_one_period_later() {
    // Two charges in the SAME tick merge into one returning entry; a plant that forgets the amount is convicted by the total.
    for (b, p) in [(4u64, 6u64), (3, 3), (8, 20)] {
        let mut r = Refills::new(b, p, 0).unwrap();
        assert!(r.charge(0, 2) && r.charge(0, 1), "two charges in one tick");
        assert_eq!(r.total(), b, "conserved after a multi-tick charge");
        assert_eq!(r.available(p - 1), b - 3, "the three spent ticks are not back before the period");
        assert_eq!(r.available(p), b, "and are all back exactly at now + period");
    }
}

/// A small deterministic generator (SplitMix64) so the long sweep is reproducible without any dependency.
fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[test]
fn s6_a_full_refill_list_merges_later_never_earlier_over_long_random_dispatch_patterns() {
    // Budgets above MAX_REFILLS so the list fills and merges; dense dispatch (70% ask-to-run) over a long horizon; every window of `period` checked.
    let mut seed = 0x5EED_0F10u64;
    let mut hit_full = false;
    for (b, p) in [(10u64, 12u64), (12, 12), (9, 16), (16, 40), (20, 24)] {
        for _ in 0..4000 {
            let horizon = 4 * p as usize;
            let mut r = Refills::new(b, p, 0).unwrap();
            let mut ran = Vec::with_capacity(horizon);
            for t in 0..horizon as u64 {
                let want = next(&mut seed) % 10 < 7;
                let did = want && r.charge(t, 1);
                hit_full |= r.len() == MAX_REFILLS;
                assert_eq!(r.total(), b, "conservation");
                ran.push(did);
            }
            assert!(max_in_any_window(&ran, p) <= b, "S1 over a long horizon: budget={b} period={p} ran={ran:?}");
        }
    }
    assert!(hit_full, "the sweep never filled the refill list, so the merge path was not exercised");
}

/// **A queue rebuilt from its stored entries is the same queue, and a corrupt one is refused** (F10 MCS 3/n: the kernel keeps the entries in a guarded record and rebuilds the
/// queue to charge it). Over long random dispatch patterns every reachable state round-trips through `from_parts` unchanged; every violation of the shape (an empty list, too many
/// entries, a zero amount, releases out of order, a sum that is not the budget, an overflowing sum, bad parameters) is refused. Planted fault: the sum check is dropped, so a
/// queue that owes more or less than its budget is accepted.
#[test]
fn s7_a_queue_rebuilt_from_its_stored_entries_is_the_same_queue_and_a_corrupt_one_is_refused() {
    let mut seed = 0x0F10_3A11u64;
    for (b, p) in [(2u64, 5u64), (3, 3), (8, 20), (10, 12), (16, 40)] {
        for _ in 0..500 {
            let mut r = Refills::new(b, p, 0).unwrap();
            for t in 0..(3 * p) {
                if next(&mut seed) % 10 < 7 {
                    r.charge(t, 1);
                }
                let back = Refills::from_parts(b, p, r.entries()).expect("a reachable state is a valid shape");
                assert_eq!(back, r, "round trip, budget={b} period={p} t={t}");
            }
        }
    }
    let ok = [(0u64, 1u64), (5, 1)];
    assert!(Refills::from_parts(2, 5, &ok).is_some());
    assert!(Refills::from_parts(2, 5, &[]).is_none(), "an empty list");
    assert!(Refills::from_parts(9, 20, &[(0, 1); MAX_REFILLS + 1]).is_none(), "more than MAX_REFILLS entries");
    assert!(Refills::from_parts(2, 5, &[(0, 2), (5, 0)]).is_none(), "a zero amount");
    assert!(Refills::from_parts(2, 5, &[(5, 1), (0, 1)]).is_none(), "releases out of order");
    assert!(Refills::from_parts(2, 5, &[(0, 1), (5, 2)]).is_none(), "amounts summing to more than the budget");
    assert!(Refills::from_parts(3, 5, &[(0, 1), (5, 1)]).is_none(), "amounts summing to less than the budget");
    assert!(Refills::from_parts(u64::MAX, u64::MAX, &[(0, u64::MAX), (1, 1)]).is_none(), "an overflowing sum");
    assert!(Refills::from_parts(0, 5, &ok).is_none() && Refills::from_parts(2, 0, &ok).is_none() && Refills::from_parts(6, 5, &ok).is_none(), "bad parameters");
}

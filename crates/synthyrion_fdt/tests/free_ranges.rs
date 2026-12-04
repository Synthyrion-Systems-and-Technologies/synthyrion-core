// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F24: `synthyrion_fdt::free_ranges`, the usable-RAM carve the ARM images build their kernel memory from. Each test names the planted fault that turns it RED.
#![forbid(unsafe_code)]
use synthyrion_fdt::{free_ranges, CarveError, MAX_RESERVED};

fn carve(ram: (u64, u64), reserved: &[(u64, u64)], floor: u64, align: u64) -> Result<Vec<(u64, u64)>, CarveError> {
    let mut out = [(0u64, 0u64); 32];
    free_ranges(ram, reserved, floor, align, &mut out).map(|n| out[..n].to_vec())
}

#[test]
fn a_reservation_in_the_middle_splits_the_ram_in_two_and_the_ends_are_exact() {
    assert_eq!(carve((0x4000_0000, 0x1000_0000), &[(0x4008_0000, 0x200_0000)], 0x10_0000, 4096), Ok(vec![(0x4000_0000, 0x8_0000), (0x4208_0000, 0x0DF8_0000)]));
}

#[test]
fn reservations_in_any_order_overlapping_or_outside_the_ram_give_the_same_answer() {
    let a = carve((0x1000, 0x10000), &[(0x8000, 0x1000), (0x4000, 0x1000), (0x4800, 0x1800), (0x0, 0x800), (0x20000, 0x1000)], 0, 0x1000);
    let b = carve((0x1000, 0x10000), &[(0x4000, 0x2000), (0x8000, 0x1000)], 0, 0x1000);
    assert_eq!(a, b);
    assert_eq!(a, Ok(vec![(0x1000, 0x3000), (0x6000, 0x2000), (0x9000, 0x8000)]));
}

#[test]
fn the_floor_and_the_inward_alignment_only_ever_remove_memory() {
    assert_eq!(carve((0x800, 0x3000), &[], 0, 0x1000), Ok(vec![(0x1000, 0x2000)]), "start up, end down");
    assert_eq!(carve((0, 0x10000), &[], 0x4800, 0x1000), Ok(vec![(0x5000, 0xB000)]), "below the floor is not offered");
    assert_eq!(carve((0x1100, 0x600), &[], 0, 0x1000), Ok(vec![]), "a piece smaller than a frame vanishes");
}

#[test]
fn a_reservation_that_covers_everything_leaves_nothing() {
    assert_eq!(carve((0x1000, 0x4000), &[(0, 0x10000)], 0, 0x1000), Ok(vec![]));
}

#[test]
fn refusals_are_named_and_nothing_is_clamped() {
    assert_eq!(carve((0, 0x1000), &[], 0, 0), Err(CarveError::BadAlign));
    assert_eq!(carve((0, 0x1000), &[], 0, 3), Err(CarveError::BadAlign));
    assert_eq!(carve((u64::MAX - 10, 100), &[], 0, 1), Err(CarveError::Overflow), "RAM whose end wraps");
    assert_eq!(carve((0, 0x1000), &[(u64::MAX - 1, 5)], 0, 1), Err(CarveError::Overflow), "a reservation whose end wraps is refused, not saturated to the top of memory");
    assert_eq!(carve((0, 0x100000), &vec![(0, 1); MAX_RESERVED + 1], 0, 1), Err(CarveError::TooManyReserved));
    let mut out = [(0u64, 0u64); 1];
    assert_eq!(free_ranges((0, 0x10000), &[(0x4000, 0x1000)], 0, 0x1000, &mut out), Err(CarveError::TooManyPieces), "two pieces into room for one");
}

/// **Bounded-exhaustive against a model**: for every RAM `(start, len)` and every pair of reserved ranges over a 24-unit space (align 1, floor 0), the pieces are exactly the maximal runs of
/// units that are in the RAM and in no reservation. Planted fault: a piece end is not clipped at the next reservation's start / the cursor does not advance past an overlapping reservation -> RED.
#[test]
fn the_pieces_are_exactly_the_maximal_runs_of_units_in_the_ram_and_in_no_reservation() {
    const N: u64 = 24;
    let mut cases = 0u64;
    for rs in 0..N {
        for rl in 0..=(N - rs) {
            for a0 in 0..N {
                for al in 0..=4 {
                    for b0 in 0..N {
                        for bl in 0..=4 {
                            let resv = [(a0, al), (b0, bl)];
                            let got = carve((rs, rl), &resv, 0, 1).expect("small");
                            let inram = |u: u64| u >= rs && u < rs + rl;
                            let reserved = |u: u64| resv.iter().any(|&(s, l)| u >= s && u < s + l);
                            let mut want = vec![];
                            let mut u = 0;
                            while u < N + 8 {
                                if inram(u) && !reserved(u) {
                                    let s = u;
                                    while u < N + 8 && inram(u) && !reserved(u) {
                                        u += 1;
                                    }
                                    want.push((s, u - s));
                                } else {
                                    u += 1;
                                }
                            }
                            assert_eq!(got, want, "ram ({rs},{rl}) reserved {resv:?}");
                            cases += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(cases > 100_000, "{cases} cases");
}

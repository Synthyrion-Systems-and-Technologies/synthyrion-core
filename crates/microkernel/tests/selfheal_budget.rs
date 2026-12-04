// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! PREEMPTIBLE-LONG-OPS-1 (F29B group B3): `selfheal_step` is a timer-tick call, so its cost needs a source-constant ceiling. A caller's budget is a runtime argument; it is clamped to
//! `MAX_SCRUB_UNITS`, shared over the eight tables, and the round-robin keeps its place so repeated calls still visit every table. Plant: `plant_f29b_scrub_budget_unclamped`.
use microkernel::selfheal::{selfheal_units, CLASSES, MAX_SCRUB_UNITS};

#[test]
fn a_step_budget_is_clamped_to_the_constant_and_the_round_robin_keeps_its_place() {
    // a budget past the ceiling spends exactly the ceiling
    let (units, rr) = selfheal_units(0, MAX_SCRUB_UNITS * 256);
    assert_eq!(units.iter().sum::<usize>(), MAX_SCRUB_UNITS, "a step spent more than MAX_SCRUB_UNITS units");
    assert!(rr < CLASSES);
    // from every starting position, an oversize budget spends the ceiling and the cursor stays in range
    for start in 0..CLASSES {
        let (u, r) = selfheal_units(start, MAX_SCRUB_UNITS + 5);
        assert_eq!(u.iter().sum::<usize>(), MAX_SCRUB_UNITS);
        assert_eq!(r, (start + MAX_SCRUB_UNITS) % CLASSES);
    }
    // a small budget is untouched: 3 units from position 6 go to tables 6, 7, 0
    let (u, r) = selfheal_units(6, 3);
    assert_eq!(u, [1, 0, 0, 0, 0, 0, 1, 1]);
    assert_eq!(r, 1);
    // oracle: the original one-unit-at-a-time round-robin, for every start and every budget up to the ceiling's neighbourhood
    for start in 0..CLASSES {
        for budget in (0..200).chain([MAX_SCRUB_UNITS - 1, MAX_SCRUB_UNITS]) {
            let mut want = [0usize; CLASSES];
            for u in 0..budget {
                want[(start + u) % CLASSES] += 1;
            }
            assert_eq!(selfheal_units(start, budget), (want, (start + budget) % CLASSES), "start {start} budget {budget}");
        }
    }
    // the largest budget a caller can pass terminates at once (no loop over the budget)
    let (u, _) = selfheal_units(3, usize::MAX);
    assert_eq!(u.iter().sum::<usize>(), MAX_SCRUB_UNITS);
}

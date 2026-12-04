// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! F29: `Refills::available` is a plain loop over at most `MAX_REFILLS` entries (the bound analysis reads loops, not iterator adaptors with closures). It must equal the iterator form it replaced,
//! EXACTLY, on every queue shape and at every `now` around each release (the boundary `release == now` included). Planted fault `plant_f29_available_strict` (an entry released exactly at `now` is not
//! usable): `cargo test -p synthyrion_sched_rt --test available_loop --features plant_f29_available_strict` goes RED.

use synthyrion_sched_rt::sporadic::{Refills, MAX_REFILLS};

/// The form `available` had before F29 (a filter and a fold), kept as the REFERENCE.
fn old_available(r: &Refills, now: u64) -> u64 {
    r.entries().iter().filter(|(release, _)| *release <= now).fold(0u64, |s, (_, a)| s.saturating_add(*a))
}

#[test]
fn the_loop_equals_the_old_filter_fold_on_every_queue_and_every_boundary() {
    let mut checked = 0u64;
    for budget in [1u64, 2, 5, 9, 40] {
        for period in [budget, budget + 1, 3 * budget, 100] {
            let mut r = Refills::new(budget, period, 0).expect("valid");
            // spend ticks one at a time at increasing times so the queue grows to its full MAX_REFILLS and merges after
            for step in 0..(3 * MAX_REFILLS as u64) {
                let now = step * 2;
                let _ = r.charge(now, 1);
                for probe in 0..=(now + period + 2) {
                    assert_eq!(r.available(probe), old_available(&r, probe), "budget={budget} period={period} step={step} probe={probe} entries={:?}", r.entries());
                    checked += 1;
                }
            }
            assert!(r.len() <= MAX_REFILLS);
        }
    }
    assert!(checked > 5000, "{checked}");
    // the boundary by itself: an entry released exactly at `now` IS usable
    let r = Refills::new(7, 10, 5).expect("valid");
    assert_eq!(r.available(4), 0);
    assert_eq!(r.available(5), 7, "released exactly at now counts");
}

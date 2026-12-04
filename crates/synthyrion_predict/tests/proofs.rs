// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_predict` (the online prediction faculty) via `synthyrion_verify`.
//!   P1 LinearTrend learns the per-step slope of a ramp and forecasts the next value close to truth.
//!   P2 a stable (constant) signal drives AdaptiveEwma's forecast to the constant and its self-grade to ~0.
//!   P3 predict() is a pure query — it never mutates the model (calling it twice changes nothing).

use synthyrion_predict::{AdaptiveEwma, LinearTrend, Predictor};
use synthyrion_verify::for_all_in;

#[test]
fn proof_linear_trend_learns_the_slope() {
    // Over several ramp slopes, feed y = base + step*x for long enough to converge, then check the
    // learned slope and one-ahead forecast track truth. Holt's integer (Q8) math tolerates ±1.
    let v = for_all_in(1, 12, |step| {
        let step = step as i64;
        let mut t = LinearTrend::new();
        for x in 0..80i64 {
            t.observe(1000 + step * x);
        }
        let slope_ok = (t.slope() - step).abs() <= 1;
        let forecast_ok = (t.predict() - (1000 + step * 80)).abs() <= 2 * step + 2;
        slope_ok && forecast_ok
    });
    assert!(v.is_proven_nonvacuous(), "slope tracking wrong at step={:?}", v.counterexample());
    assert_eq!(v.cases(), 12);
}

#[test]
fn proof_stable_signal_is_forecast_perfectly_and_graded_high() {
    let mut e = AdaptiveEwma::new();
    for _ in 0..60 {
        e.observe(777);
    }
    assert!((e.predict() - 777).abs() <= 1, "a constant signal is forecast as the constant");
    assert!(e.mae() <= 2, "a stable signal grades near-perfect (low error)");
}

#[test]
fn proof_predict_is_a_pure_query() {
    // predict() forecasts without folding anything in — two reads in a row are identical, and an
    // interleaved predict() does not change the trajectory the model would take.
    let mut a = LinearTrend::new();
    let mut b = LinearTrend::new();
    for x in 0..20i64 {
        a.observe(x * 3 + 5);
        let _ = a.predict(); // extra reads on `a` only
        let _ = a.predict();
        b.observe(x * 3 + 5);
    }
    assert_eq!(a.predict(), b.predict(), "reading the forecast never perturbed the model");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — a general online prediction faculty.
//!
//! The reusable **forecast → grade → learn** loop, domain-agnostic: the same code refines a network
//! congestion estimate, a market series, a queue depth, or a resource load. It is the sovereign Rust
//! core the onion relay planner, the (migrating) finance forecaster, and schedulers all plug into via
//! the [`Predictor`] trait.
//!
//! Design choices that make it wireable *everywhere*:
//!   * **Fixed-point `i64`** (caller picks the unit — ms, milli-dollars, bytes) so it runs `no_std`
//!     with no float dependency, including inside the kernel/relay hot path.
//!   * **Online** — O(1) per observation, constant memory. No batch, no allocation.
//!   * **Self-grading** — every model tracks its own recent error ([`Predictor::mae`]) so a caller can
//!     tell *how much to trust* a forecast (and fall back to a floor when trust is low).
//!
//! Migration note: this is the Rust target for the Python prediction engine
//! (`20_modules/finance/finance/predict/`). Heavy model *fitting* (the migrating solver's job) is done
//! offline and distilled into these lightweight online models — the train-Python/solve-offline,
//! run-Rust pattern.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod model;
pub mod sequence;

/// A general online predictor: forecast the next value, then observe the actual to grade and learn.
pub trait Predictor {
    /// Forecast the next value (no state change).
    fn predict(&self) -> i64;
    /// Fold in the actual observed value: grade the last forecast and update the model.
    fn observe(&mut self, actual: i64);
    /// Recent forecast quality: an exponentially-weighted mean absolute error (lower = better).
    fn mae(&self) -> i64;
}

/// Update an EWMA of |error| (weight 1/8 on the newest) — the self-grade every model keeps.
fn update_mae(prev: i64, err: i64) -> i64 {
    (prev * 7 + err.abs()) / 8
}

/// Adaptive EWMA: a level estimate whose smoothing factor **tightens when recent error is high** (track
/// a regime change fast) and **relaxes when stable** (smooth out noise). Good for a noisy level signal
/// like RTT or queue depth.
#[derive(Clone, Debug)]
pub struct AdaptiveEwma {
    est: i64,
    mae: i64,
    seeded: bool,
    // smoothing factor in Q8 fixed point (alpha = a_q8 / 256), bounded to [MIN, MAX]
    a_q8: i64,
}

const A_MIN: i64 = 16; // ~0.06: heavy smoothing when stable
const A_MAX: i64 = 205; // ~0.80: fast tracking when the error is large

impl Default for AdaptiveEwma {
    fn default() -> Self {
        AdaptiveEwma { est: 0, mae: 0, seeded: false, a_q8: 64 }
    }
}

impl AdaptiveEwma {
    pub fn new() -> Self {
        Self::default()
    }
}

impl Predictor for AdaptiveEwma {
    fn predict(&self) -> i64 {
        self.est
    }
    fn observe(&mut self, actual: i64) {
        if !self.seeded {
            self.est = actual;
            self.seeded = true;
            return;
        }
        let err = actual - self.est;
        self.mae = update_mae(self.mae, err);
        // adapt alpha: scale it toward A_MAX as the error grows relative to the level.
        let scale = self.est.abs().max(1);
        let ratio = (err.abs() * 256) / scale; // Q8 of |err|/level
        self.a_q8 = (A_MIN + ratio).clamp(A_MIN, A_MAX);
        self.est += (self.a_q8 * err) / 256;
    }
    fn mae(&self) -> i64 {
        self.mae
    }
}

/// Online linear trend via Holt's method: tracks a `level` and a `slope`, each an EWMA, so it forecasts
/// `level + slope`. Good when the signal has direction (a rising load, a draining queue), which a plain
/// EWMA lags behind. The slope is kept in Q8 fixed point so a small per-step change isn't truncated to
/// zero by integer division.
#[derive(Clone, Debug, Default)]
pub struct LinearTrend {
    level: i64,       // current level estimate
    slope_q8: i64,    // slope * 256 (Q8), so sub-unit trends survive integer math
    mae: i64,
    seeded: bool,
}

const HOLT_ALPHA: i64 = 128; // 0.5 — level smoothing
const HOLT_BETA: i64 = 96; //  ~0.375 — slope smoothing

impl LinearTrend {
    pub fn new() -> Self {
        Self::default()
    }
    /// The learned per-step slope (direction of the signal).
    pub fn slope(&self) -> i64 {
        self.slope_q8 / 256
    }
}

impl Predictor for LinearTrend {
    fn predict(&self) -> i64 {
        self.level + self.slope()
    }
    fn observe(&mut self, actual: i64) {
        if !self.seeded {
            self.level = actual;
            self.seeded = true;
            return;
        }
        let prev_level = self.level;
        let err = actual - self.predict();
        self.mae = update_mae(self.mae, err);
        // level_t = alpha*actual + (1-alpha)*(level + slope)
        self.level = (HOLT_ALPHA * actual + (256 - HOLT_ALPHA) * (prev_level + self.slope())) / 256;
        // slope_t = beta*(level_t - level_{t-1}) + (1-beta)*slope, kept in Q8
        let diff_q8 = (self.level - prev_level) * 256;
        self.slope_q8 = (HOLT_BETA * diff_q8 + (256 - HOLT_BETA) * self.slope_q8) / 256;
    }
    fn mae(&self) -> i64 {
        self.mae
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ewma_converges_on_a_constant_and_grades_itself_low_error() {
        let mut p = AdaptiveEwma::new();
        for _ in 0..30 {
            p.observe(500);
        }
        assert!((p.predict() - 500).abs() <= 2, "converged to ~500, got {}", p.predict());
        assert!(p.mae() <= 2, "steady signal -> near-zero grade error");
    }

    #[test]
    fn ewma_adapts_fast_after_a_regime_change() {
        let mut p = AdaptiveEwma::new();
        for _ in 0..30 {
            p.observe(50); // stable low
        }
        for _ in 0..20 {
            p.observe(400); // step up (congestion onset)
        }
        assert!(p.predict() > 350, "tracked the step up, got {}", p.predict());
    }

    #[test]
    fn linear_trend_tracks_a_ramp_a_plain_average_would_lag() {
        let mut p = LinearTrend::new();
        // a rising signal: 100, 110, 120, ...
        for k in 0..40 {
            p.observe(100 + k * 10);
        }
        // after learning slope ~10, the one-step forecast should lead near the next value
        let next_actual = 100 + 40 * 10;
        assert!((p.predict() - next_actual).abs() <= 25, "forecast {} vs next {}", p.predict(), next_actual);
        assert!(p.slope() > 5, "learned an upward slope, got {}", p.slope());
    }

    #[test]
    fn mae_reflects_forecast_quality() {
        // a wildly noisy signal grades worse than a steady one.
        let mut steady = AdaptiveEwma::new();
        let mut noisy = AdaptiveEwma::new();
        for k in 0..40 {
            steady.observe(200);
            noisy.observe(if k % 2 == 0 { 50 } else { 350 });
        }
        assert!(noisy.mae() > steady.mae(), "noisy {} should grade worse than steady {}", noisy.mae(), steady.mae());
    }
}

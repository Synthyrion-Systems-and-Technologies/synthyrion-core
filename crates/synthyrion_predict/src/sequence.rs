// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Discrete next-symbol prediction — the complement to the numeric [`Predictor`](crate::Predictor).
//!
//! Where `Predictor` forecasts *a value* (RTT, queue depth, price), this forecasts *which of a set of
//! discrete events happens next* given the one that just happened — a first-order **Markov frequency**
//! model. It counts `from -> to` transitions online (O(1) per observation, integer-only, `no_std`) and
//! answers "most likely next symbol" plus a **confidence** so a caller can act only when the guess is
//! strong. The app registry (`synthyrion_appreg`) uses it to decide which app to *predictively preload*.

use alloc::collections::BTreeMap;

/// First-order Markov next-symbol predictor over `u32` symbol ids (e.g. app ids).
#[derive(Clone, Debug, Default)]
pub struct Transition {
    counts: BTreeMap<(u32, u32), u32>, // (from, to) -> times observed
    totals: BTreeMap<u32, u32>,        // from -> total transitions out of `from`
    last: Option<u32>,
    seen: u64,
}

impl Transition {
    pub fn new() -> Self {
        Transition::default()
    }

    /// Observe that `symbol` just occurred, learning the `last -> symbol` transition.
    pub fn observe(&mut self, symbol: u32) {
        if let Some(prev) = self.last {
            *self.counts.entry((prev, symbol)).or_insert(0) += 1;
            *self.totals.entry(prev).or_insert(0) += 1;
            self.seen += 1;
        }
        self.last = Some(symbol);
    }

    /// The most likely successor of `from` (argmax of the transition counts; ties break to the lowest id
    /// for determinism), or `None` if `from` has never been seen leaving.
    pub fn predict_from(&self, from: u32) -> Option<u32> {
        let mut best: Option<(u32, u32)> = None; // (to, count)
        for (&(f, to), &c) in self.counts.range((from, 0)..=(from, u32::MAX)) {
            debug_assert_eq!(f, from);
            if best.map(|(_, bc)| c > bc).unwrap_or(true) {
                best = Some((to, c));
            }
        }
        best.map(|(to, _)| to)
    }

    /// The most likely next symbol given the last observed one.
    pub fn predict_next(&self) -> Option<u32> {
        self.predict_from(self.last?)
    }

    /// Confidence in [`predict_next`](Self::predict_next), as P(best | last) in per-mille (0..=1000).
    /// 0 when there is no history to go on — the caller's cue *not* to act on a weak guess.
    pub fn confidence(&self) -> i64 {
        let Some(from) = self.last else { return 0 };
        let Some(best) = self.predict_from(from) else { return 0 };
        let c = *self.counts.get(&(from, best)).unwrap_or(&0) as i64;
        let t = *self.totals.get(&from).unwrap_or(&0) as i64;
        if t == 0 { 0 } else { c * 1000 / t }
    }

    /// Total transitions learned so far.
    pub fn observed(&self) -> u64 {
        self.seen
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn learns_the_dominant_successor_and_its_confidence() {
        let mut t = Transition::new();
        assert_eq!(t.predict_next(), None, "no history -> no guess");
        // Workflow: editor(1) is usually followed by compiler(2), occasionally by browser(3).
        for _ in 0..4 {
            t.observe(1);
            t.observe(2);
        }
        t.observe(1);
        t.observe(3);
        // From the editor, the compiler is the odds-on next app.
        assert_eq!(t.predict_from(1), Some(2));
        // 4 of 5 transitions out of 1 went to 2 -> 800 per-mille.
        t.observe(1);
        assert_eq!(t.predict_next(), Some(2));
        assert_eq!(t.confidence(), 800);
    }

    #[test]
    fn cold_symbol_yields_no_prediction() {
        let mut t = Transition::new();
        t.observe(10);
        t.observe(11);
        assert_eq!(t.predict_from(99), None, "unseen source has no successor");
        assert_eq!(t.predict_from(11), None, "11 has been entered but never left");
    }
}

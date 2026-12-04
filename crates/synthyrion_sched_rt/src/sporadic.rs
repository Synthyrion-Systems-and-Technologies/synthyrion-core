// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **SPORADIC-SERVER BUDGET ACCOUNTING** (F10 MCS remainder, lane B0-FS, 2026-10-20).
//!
//! The kernel's scheduling contexts used to meter an ALIGNED window: `budget` dispatches in each window `[k*period, (k+1)*period)`, the whole budget back
//! when the window number changes. That is cheap and it is wrong at a boundary: a task that spends its whole budget at the end of window `k` and again
//! at the start of window `k+1` runs `2 * budget` ticks inside a span of about one `period`. A real-time analysis that assumed "at most `budget` in
//! any `period`" is void on that task.
//!
//! [`Refills`] is the sporadic-server rule in its refill-queue form: the budget is a list of `(release, amount)` pairs whose amounts sum to `budget`.
//! Time spent comes back **one `period` after it was spent**, not at the next window boundary. The guarantee, proved over a bounded exhaustive domain
//! in `tests/sporadic.rs`, is the one the analysis needs: **in ANY interval of `period` ticks the context consumes at most `budget`** (a sliding
//! window, not an aligned one), the amounts always sum to `budget` (nothing is created or lost), and the list never exceeds [`MAX_REFILLS`]
//! (when it would, the new amount is merged into the LAST entry, whose release can only move later, so the merge never grants time early).
//!
//! Pure integer arithmetic over a fixed-size array: no allocation, no clock, no panic path. The kernel owns the clock and the object; this owns the rule.

/// The most refill entries a context holds. A charge that would exceed it merges into the last entry (later, never earlier).
pub const MAX_REFILLS: usize = 8;

/// A budget as a refill queue. `entries[..len]` are `(release, amount)` in non-decreasing release order, every `amount > 0`, and the amounts sum to `budget`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refills {
    budget: u64,
    period: u64,
    len: usize,
    entries: [(u64, u64); MAX_REFILLS],
}

impl Refills {
    /// A full budget available from `now`. `None` for `budget == 0`, `period == 0` or `budget > period` (a context cannot be owed more than every tick).
    pub fn new(budget: u64, period: u64, now: u64) -> Option<Self> {
        if budget == 0 || period == 0 || budget > period {
            return None;
        }
        let mut entries = [(0u64, 0u64); MAX_REFILLS];
        entries[0] = (now, budget);
        Some(Self { budget, period, len: 1, entries })
    }

    /// Rebuild a queue from the entries it was stored as (a kernel keeps them in a guarded record: F10 MCS 3/n). `None` unless the parameters are valid (as for [`Refills::new`])
    /// AND the entries have exactly the shape every reachable queue has: at least one and at most [`MAX_REFILLS`], every amount positive, releases non-decreasing, and the
    /// amounts summing to `budget`. A queue that fails this is corrupt, and the caller must not grant time from it.
    pub fn from_parts(budget: u64, period: u64, parts: &[(u64, u64)]) -> Option<Self> {
        if budget == 0 || period == 0 || budget > period || parts.is_empty() || parts.len() > MAX_REFILLS {
            return None;
        }
        let mut entries = [(0u64, 0u64); MAX_REFILLS];
        let mut sum = 0u64;
        let mut last_release = 0u64;
        for (i, &(release, amount)) in parts.iter().enumerate() {
            if amount == 0 || (i > 0 && release < last_release) {
                return None;
            }
            sum = sum.checked_add(amount)?;
            last_release = release;
            entries[i] = (release, amount);
        }
        if sum != budget {
            return None;
        }
        Some(Self { budget, period, len: parts.len(), entries })
    }

    /// The configured budget.
    pub fn budget(&self) -> u64 {
        self.budget
    }

    /// The configured period.
    pub fn period(&self) -> u64 {
        self.period
    }

    /// How many refill entries are held.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Never empty (the amounts always sum to a positive budget).
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The entries in order, `(release, amount)`.
    pub fn entries(&self) -> &[(u64, u64)] {
        &self.entries[..self.len]
    }

    /// Ticks usable at `now`: the sum of the amounts already released.
    pub fn available(&self, now: u64) -> u64 {
        // a plain loop over the entries (F29: the bound analysis reads loops, not iterator adaptors with closures): at most MAX_REFILLS iterations
        let mut sum = 0u64;
        for &(release, amount) in self.entries() {
            // PLANT (feature `plant_f29_available_strict`): an entry released exactly at `now` is not yet usable
            #[cfg(feature = "plant_f29_available_strict")]
            let released = release < now;
            #[cfg(not(feature = "plant_f29_available_strict"))]
            let released = release <= now;
            if released {
                sum = sum.saturating_add(amount);
            }
        }
        sum
    }

    /// The sum of every amount, released or not. Equal to the budget at all times (conservation).
    pub fn total(&self) -> u64 {
        self.entries().iter().fold(0u64, |s, (_, a)| s.saturating_add(*a))
    }

    /// Spend `used` ticks at `now`. Refused (nothing changes, `false`) when `used` is 0 or more than is available. Each tick comes from the earliest
    /// released entries and comes BACK at `now + period`, as one new entry (merged into the last entry when the list is full).
    pub fn charge(&mut self, now: u64, used: u64) -> bool {
        if used == 0 || used > self.available(now) {
            return false;
        }
        // take `used` from the front, earliest first
        let mut need = used;
        let mut i = 0usize;
        while need > 0 && i < self.len {
            if self.entries[i].0 <= now {
                let take = need.min(self.entries[i].1);
                self.entries[i].1 -= take;
                need -= take;
            }
            i += 1;
        }
        // drop emptied entries, keeping order
        let mut w = 0usize;
        for r in 0..self.len {
            if self.entries[r].1 > 0 {
                self.entries[w] = self.entries[r];
                w += 1;
            }
        }
        self.len = w;
        // the spent time returns one period after it was spent
        let back = now.saturating_add(self.period);
        if let Some(last) = self.entries[..self.len].last_mut().filter(|(release, _)| *release >= back) {
            // an entry already releases at or after `back`: merge into it (its release is not earlier than `back`, so this never grants early)
            last.1 += used;
        } else if self.len < MAX_REFILLS {
            self.entries[self.len] = (back, used);
            self.len += 1;
        } else {
            // full: merge into the last entry and move its release LATER if needed (never earlier)
            let last = &mut self.entries[self.len - 1];
            last.0 = last.0.max(back);
            last.1 += used;
        }
        true
    }

    /// The earliest time at which any ticks become usable, or `now` if some already are. Used to tell a timer when a throttled context wakes.
    pub fn next_release(&self, now: u64) -> u64 {
        match self.entries().iter().map(|(release, _)| *release).min() {
            Some(r) => r.max(now),
            None => now,
        }
    }
}

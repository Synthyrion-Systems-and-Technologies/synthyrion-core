// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Trusted wall-clock time** — three independent sources, accepted only when at least two agree.
//!
//! # The owner's ruling this implements (decision #33, 2026-09-16 17:50)
//!
//! > *"we should do your recommended answer but we should also have a time server on the test server … and
//! > double checking forge may help as confirmation."*
//!
//! Replay protection on an onion relay (`synthyrion_onion`'s setup freshness) needs **Unix seconds** — a
//! setup is refused when its sealed epoch is more than 300 s old or 60 s ahead. A station that takes
//! its clock from ONE source hands whoever controls that source the power to re-open a captured
//! setup (wind the clock back) or to refuse every honest one (wind it forward). So the clock comes
//! from three sources that do not share a failure, named by [`Source`]:
//!
//! 1. [`Source::TestsrvNtp`] — the test server's NTP server (`198.18.6.16`, CT 100 `synthyrion-dns`).
//! 2. [`Source::IndependentNtp`] — an NTP server **not on the test server** (the a router firewall). The
//!    independence is the point: `.6.14` and `.6.16` went down together on 2026-09-03.
//! 3. [`Source::ForgeSigned`] — a timestamp Forge signs with ML-DSA-87 over a nonce this station
//!    chose (`crate::forge_stamp`, feature `forge_stamp`).
//!
//! [`TrustedClock::decide`] accepts a time only when **at least two** of those readings agree within
//! [`AGREE_WINDOW_MS`]. Anything else is a [`TimeRefusal`], by name, and the caller logs it. There is
//! no path through this module that yields a time without two agreeing sources, and no flag that
//! turns the check off.
//!
//! # Why the agreement window is 2 s (and not the 120 s HMAC window)
//!
//! The mesh's HMAC freshness window is 120 s and the onion setup windows are 300 s past / 60 s
//! future. The agreement window is none of those, on purpose:
//!
//! * **It bounds how far an attacker holding ONE source can move the accepted time.** An accepted
//!   time lies within the window of an honest reading (with at most one faulty source, every
//!   agreeing set contains an honest member). At 2 s the worst case moves the clock 2 s: 1/30 of the
//!   60 s future skew and 1/60 of the 120 s HMAC window, so neither door can be opened by it. A window
//!   equal to the HMAC window would let one lying source plus one honest one shift the station by a
//!   full HMAC window — exactly the replay the ruling exists to stop.
//! * **It is wide enough that honest sources never spuriously disagree.** Each reading carries its
//!   own uncertainty (half the round trip plus the server's own error), and a reading is refused
//!   outright above [`MAX_UNCERTAINTY_MS`] = 1 s. Two honest readings within their uncertainty of the
//!   truth are therefore within 2 × 1 s = 2 s of each other — the window is exactly that sum. A LAN
//!   NTP reply is typically good to single milliseconds; Forge's stamp is millisecond-resolution.
//!
//! # The monotonic guard: never backwards, never a leap, between checks
//!
//! After the first acceptance, [`TrustedClock`] remembers `(unix_ms, mono_ms)`. The next agreement is
//! checked against what the station's **own monotonic clock** says must have elapsed, with a
//! tolerance of the window plus [`DRIFT_PPM`] of the elapsed time. Behind it is [`TimeRefusal::Rewound`];
//! ahead of it is [`TimeRefusal::Leapt`]. Two colluding sources therefore cannot walk a running
//! station's clock anywhere its own oscillator disagrees with. A monotonic reading that went
//! backwards is [`TimeRefusal::MonotonicWentBackwards`]. And [`TrustedClock::now_unix_secs`] never
//! returns a smaller value than it returned before.
//!
//! # Stated limits
//!
//! * **At most one faulty source.** Two colluding sources at FIRST acceptance (no history yet) win.
//!   That is the ruling's threat model (≥2 of 3), stated rather than implied.
//! * **A refusal is sticky until the sources agree with the oscillator again.** If a first acceptance
//!   was wrong, the guard refuses the truth as `Rewound`/`Leapt` forever; the recovery is a station
//!   restart ([`TrustedClock::forget`] is that door, named). Failing closed was chosen over a clock an
//!   attacker can walk.
//! * **No persistence.** A restarted station has no history; the onion relay's restart floor
//!   (`require_fresh_setups`) is what covers the restart, not this module.

use core::fmt;

/// Readings further apart than this do not agree. Justified in the module note.
pub const AGREE_WINDOW_MS: u64 = 2_000;
/// A reading whose own uncertainty exceeds this is refused before agreement is tried.
pub const MAX_UNCERTAINTY_MS: u64 = 1_000;
/// A reading taken longer ago than this (on the station's monotonic clock) is refused as stale.
pub const MAX_READING_AGE_MS: u64 = 30_000;
/// The oscillator drift the monotonic guard tolerates, in parts per million. 500 ppm is ten times a
/// commodity crystal's rating; the guard is for attacks, not for thermal drift.
pub const DRIFT_PPM: u64 = 500;
/// How long an agreement may be extrapolated by the monotonic clock before a fresh check is required.
/// 15 minutes × 500 ppm = 450 ms of worst-case drift, inside the window.
pub const RECHECK_AFTER_MS: u64 = 15 * 60 * 1_000;

/// The three independent time sources the owner named. Fixed: a fourth kind would change the
/// ruling's quorum arithmetic, so it is a code change, not a configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Source {
    /// NTP on the test server (CT 100, `198.18.6.16`).
    TestsrvNtp,
    /// NTP not on the test server (the a router firewall).
    IndependentNtp,
    /// Forge's ML-DSA-87-signed timestamp over this station's nonce.
    ForgeSigned,
}

impl Source {
    /// Every source, in a fixed order.
    pub const ALL: [Source; 3] = [Source::TestsrvNtp, Source::IndependentNtp, Source::ForgeSigned];

    /// This source's index in [`Source::ALL`]. Exhaustive, so a new variant is a compile error here.
    const fn slot(self) -> usize {
        match self {
            Source::TestsrvNtp => 0,
            Source::IndependentNtp => 1,
            Source::ForgeSigned => 2,
        }
    }

    /// The name a log line uses.
    pub const fn name(self) -> &'static str {
        match self {
            Source::TestsrvNtp => "test server-ntp",
            Source::IndependentNtp => "independent-ntp",
            Source::ForgeSigned => "forge-signed",
        }
    }
}

impl fmt::Display for Source {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// One source's answer: "at local monotonic instant `mono_ms`, Unix time was `unix_ms` ± `uncertainty_ms`".
///
/// Produced by `crate::sntp::Reply::reading` and `crate::forge_stamp::verify_response`, or by a
/// caller's own transport. The monotonic scale is the caller's (any millisecond clock that never
/// runs backwards); it only has to be the same scale for every reading and for `now_mono_ms`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reading {
    pub source: Source,
    pub unix_ms: u64,
    pub uncertainty_ms: u64,
    pub mono_ms: u64,
}

/// An agreed Unix time. Only [`TrustedClock::decide`] makes one, so holding one is proof that two
/// independent sources agreed and the monotonic guard passed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Agreed {
    unix_ms: u64,
    mono_ms: u64,
    agreeing: [Option<Source>; 3],
    outlier: Option<(Source, i64)>,
    missing: [Option<Source>; 3],
    excluded: [Option<TimeRefusal>; 3],
}

impl Agreed {
    /// The agreed Unix time in milliseconds, as of [`Agreed::mono_ms`].
    pub fn unix_ms(&self) -> u64 {
        self.unix_ms
    }
    /// The agreed Unix time in whole seconds, as of [`Agreed::mono_ms`].
    pub fn unix_secs(&self) -> u64 {
        self.unix_ms / 1_000
    }
    /// The monotonic instant the agreement refers to.
    pub fn mono_ms(&self) -> u64 {
        self.mono_ms
    }
    /// The sources that agreed (two or three).
    pub fn agreeing(&self) -> impl Iterator<Item = Source> + '_ {
        self.agreeing.iter().flatten().copied()
    }
    /// A source that answered and did NOT agree, with its offset from the agreed time in ms. A
    /// planted or broken source shows up here — the caller logs it.
    pub fn outlier(&self) -> Option<(Source, i64)> {
        self.outlier
    }
    /// Sources that gave no reading this round.
    pub fn missing(&self) -> impl Iterator<Item = Source> + '_ {
        self.missing.iter().flatten().copied()
    }
    /// Readings that answered but were unusable (imprecise, stale, stamped after now), each with its
    /// named reason. They did not vote; the caller logs them.
    pub fn excluded(&self) -> impl Iterator<Item = TimeRefusal> + '_ {
        self.excluded.iter().flatten().copied()
    }
}

/// A Unix-seconds value derived from an [`Agreed`] time by the monotonic clock. Only
/// [`TrustedClock::now_unix`] makes one: a relay that takes this type cannot be fed an uptime counter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct TrustedUnix(u64);

impl TrustedUnix {
    pub fn secs(self) -> u64 {
        self.0
    }
}

/// Why no time was accepted. Every variant is a named refusal a station logs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimeRefusal {
    /// Two readings claimed the same source. One source cannot vote twice.
    DuplicateSource(Source),
    /// A reading's uncertainty is above [`MAX_UNCERTAINTY_MS`].
    Imprecise { source: Source, uncertainty_ms: u64 },
    /// A reading is older than [`MAX_READING_AGE_MS`] on the monotonic clock.
    StaleReading { source: Source, age_ms: u64 },
    /// A reading's monotonic instant is after `now` — the caller mixed clocks.
    ReadingFromTheFuture { source: Source },
    /// Fewer than two usable readings. `have` is how many there were.
    TooFewSources { have: usize },
    /// Two or more readings, and no two agree within [`AGREE_WINDOW_MS`]. `spread_ms` is the
    /// smallest pairwise distance found.
    NoAgreement { readings: usize, spread_ms: u64 },
    /// The monotonic clock is behind the instant of the last acceptance.
    MonotonicWentBackwards { last_mono_ms: u64, now_mono_ms: u64 },
    /// The sources agree on a time BEHIND what the station's own clock says must be true.
    Rewound { by_ms: u64, tolerance_ms: u64 },
    /// The sources agree on a time AHEAD of what the station's own clock allows.
    Leapt { by_ms: u64, tolerance_ms: u64 },
    /// [`TrustedClock::now_unix`] was asked with no agreement yet.
    NeverAgreed,
    /// [`TrustedClock::now_unix`] was asked more than [`RECHECK_AFTER_MS`] after the last agreement.
    RecheckDue { since_ms: u64 },
}

impl fmt::Display for TimeRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TimeRefusal::DuplicateSource(s) => write!(f, "time refused: source {s} answered twice"),
            TimeRefusal::Imprecise { source, uncertainty_ms } => write!(
                f,
                "time refused: {source} is uncertain by {uncertainty_ms} ms (limit {MAX_UNCERTAINTY_MS} ms)"
            ),
            TimeRefusal::StaleReading { source, age_ms } => write!(
                f,
                "time refused: {source}'s reading is {age_ms} ms old (limit {MAX_READING_AGE_MS} ms)"
            ),
            TimeRefusal::ReadingFromTheFuture { source } => {
                write!(f, "time refused: {source}'s reading is stamped after now on the monotonic clock")
            }
            TimeRefusal::TooFewSources { have } => write!(
                f,
                "time refused: {have} of 3 sources answered; at least 2 must agree (test server-ntp, independent-ntp, forge-signed)"
            ),
            TimeRefusal::NoAgreement { readings, spread_ms } => write!(
                f,
                "time refused: {readings} sources answered and no two agree within {AGREE_WINDOW_MS} ms (closest pair {spread_ms} ms apart)"
            ),
            TimeRefusal::MonotonicWentBackwards { last_mono_ms, now_mono_ms } => write!(
                f,
                "time refused: the monotonic clock went backwards ({now_mono_ms} ms < last agreement at {last_mono_ms} ms)"
            ),
            TimeRefusal::Rewound { by_ms, tolerance_ms } => write!(
                f,
                "time refused: the sources agree on a time {by_ms} ms BEHIND this station's monotonic clock (tolerance {tolerance_ms} ms) — a rewound clock"
            ),
            TimeRefusal::Leapt { by_ms, tolerance_ms } => write!(
                f,
                "time refused: the sources agree on a time {by_ms} ms AHEAD of this station's monotonic clock (tolerance {tolerance_ms} ms)"
            ),
            TimeRefusal::NeverAgreed => write!(f, "time refused: no two sources have agreed yet"),
            TimeRefusal::RecheckDue { since_ms } => write!(
                f,
                "time refused: last agreement was {since_ms} ms ago (recheck every {RECHECK_AFTER_MS} ms)"
            ),
        }
    }
}

/// The station's trusted clock: the agreement rule plus the monotonic guard. See the module note.
#[derive(Clone, Debug, Default)]
pub struct TrustedClock {
    /// `(unix_ms, mono_ms)` of the last accepted agreement.
    last: Option<(u64, u64)>,
    /// The largest value [`TrustedClock::now_unix`] has returned — its output never goes down.
    high_water: u64,
}

/// `a - b` as a signed distance, without overflow.
fn signed_diff(a: u64, b: u64) -> i128 {
    a as i128 - b as i128
}

fn abs_diff(a: u64, b: u64) -> u64 {
    a.abs_diff(b)
}

impl TrustedClock {
    pub const fn new() -> Self {
        TrustedClock { last: None, high_water: 0 }
    }

    /// Whether any agreement has ever been accepted.
    pub fn has_agreed(&self) -> bool {
        self.last.is_some()
    }

    /// Drop the history — the named door for an operator restart after a sticky refusal.
    pub fn forget(&mut self) {
        self.last = None;
        self.high_water = 0;
    }

    /// Decide a time from this round's readings, as of monotonic instant `now_mono_ms`.
    ///
    /// On success the agreement is remembered (it becomes the guard's reference). On refusal
    /// NOTHING changes.
    pub fn decide(&mut self, readings: &[Reading], now_mono_ms: u64) -> Result<Agreed, TimeRefusal> {
        // Monotonic guard, part 1 — before looking at any source.
        if let Some((_, last_mono)) = self.last {
            if now_mono_ms < last_mono {
                return Err(TimeRefusal::MonotonicWentBackwards { last_mono_ms: last_mono, now_mono_ms });
            }
        }
        // Validate every reading and project it onto `now_mono_ms`.
        let mut seen = [false; 3];
        let mut at_now: [Option<(Source, u64)>; 3] = [None; 3];
        let mut n = 0usize;
        // An unusable reading is EXCLUDED, not fatal: one broken source must be outvoted, never able to
        // block two good ones (measured 2026-09-16: a freshly started chrony reported 13.5 s dispersion
        // and, before this, refused a round the firewall and Forge could have carried).
        let mut excluded: [Option<TimeRefusal>; 3] = [None; 3];
        let mut e = 0usize;
        for r in readings {
            let slot = r.source.slot();
            if seen[slot] {
                return Err(TimeRefusal::DuplicateSource(r.source));
            }
            seen[slot] = true;
            let unusable = if r.uncertainty_ms > MAX_UNCERTAINTY_MS {
                Some(TimeRefusal::Imprecise { source: r.source, uncertainty_ms: r.uncertainty_ms })
            } else if r.mono_ms > now_mono_ms {
                Some(TimeRefusal::ReadingFromTheFuture { source: r.source })
            } else if now_mono_ms - r.mono_ms > MAX_READING_AGE_MS {
                Some(TimeRefusal::StaleReading { source: r.source, age_ms: now_mono_ms - r.mono_ms })
            } else {
                None
            };
            // `age` <= 30 000 past the checks, so this only overflows for a unix_ms within 30 s of u64::MAX.
            let projected = match unusable {
                Some(why) => Err(why),
                None => r
                    .unix_ms
                    .checked_add(now_mono_ms - r.mono_ms)
                    .ok_or(TimeRefusal::Imprecise { source: r.source, uncertainty_ms: u64::MAX }),
            };
            let projected = match projected {
                Ok(p) => p,
                Err(why) => {
                    excluded[e] = Some(why);
                    e += 1;
                    continue;
                }
            };
            at_now[n] = Some((r.source, projected));
            n += 1;
        }
        if n < 2 {
            // Name the exclusion if one is why there are too few; otherwise the count.
            return Err(excluded[0].unwrap_or(TimeRefusal::TooFewSources { have: n }));
        }
        let vals: [(Source, u64); 3] = {
            let mut v = [(Source::TestsrvNtp, 0u64); 3];
            for (i, x) in at_now.iter().enumerate() {
                if let Some(p) = x {
                    v[i] = *p;
                }
            }
            v
        };

        // The agreement rule. Pairs that agree, and the closest distance for the refusal message.
        let pairs: &[(usize, usize)] = if n == 2 { &[(0, 1)] } else { &[(0, 1), (0, 2), (1, 2)] };
        let mut closest = u64::MAX;
        let mut agreeing_pairs = 0usize;
        let mut best: Option<(usize, usize, u64)> = None;
        for &(i, j) in pairs {
            let d = abs_diff(vals[i].1, vals[j].1);
            closest = closest.min(d);
            if d <= AGREE_WINDOW_MS {
                agreeing_pairs += 1;
                if best.is_none_or(|(_, _, bd)| d < bd) {
                    best = Some((i, j, d));
                }
            }
        }
        let Some((bi, bj, _)) = best else {
            return Err(TimeRefusal::NoAgreement { readings: n, spread_ms: closest });
        };

        let (unix_ms, agreeing, outlier) = if n == 3 && agreeing_pairs == 3 {
            // Unanimous: the median.
            let mut s = [vals[0].1, vals[1].1, vals[2].1];
            s.sort_unstable();
            (s[1], [Some(vals[0].0), Some(vals[1].0), Some(vals[2].0)], None)
        } else {
            // One agreeing pair (the closest, if the three form a chain): its midpoint, and the third
            // reading, if any, is the outlier.
            let lo = vals[bi].1.min(vals[bj].1);
            let mid = lo + abs_diff(vals[bi].1, vals[bj].1) / 2;
            let outlier = if n == 3 {
                let k = 3 - bi - bj;
                let off = signed_diff(vals[k].1, mid).clamp(i64::MIN as i128, i64::MAX as i128) as i64;
                Some((vals[k].0, off))
            } else {
                None
            };
            (mid, [Some(vals[bi].0), Some(vals[bj].0), None], outlier)
        };

        // Monotonic guard, part 2 — the agreement against the station's own oscillator.
        if let Some((last_unix, last_mono)) = self.last {
            let elapsed = now_mono_ms - last_mono;
            let expected = last_unix.saturating_add(elapsed);
            let tolerance = AGREE_WINDOW_MS.saturating_add(elapsed.saturating_mul(DRIFT_PPM) / 1_000_000);
            if unix_ms < expected && expected - unix_ms > tolerance {
                return Err(TimeRefusal::Rewound { by_ms: expected - unix_ms, tolerance_ms: tolerance });
            }
            if unix_ms > expected && unix_ms - expected > tolerance {
                return Err(TimeRefusal::Leapt { by_ms: unix_ms - expected, tolerance_ms: tolerance });
            }
        }

        let mut missing = [None; 3];
        let mut m = 0;
        for s in Source::ALL.iter() {
            if !seen[s.slot()] {
                missing[m] = Some(*s);
                m += 1;
            }
        }
        self.last = Some((unix_ms, now_mono_ms));
        Ok(Agreed { unix_ms, mono_ms: now_mono_ms, agreeing, outlier, missing, excluded })
    }

    /// The trusted Unix time at monotonic instant `now_mono_ms`: the last agreement extrapolated by
    /// the monotonic clock. Refused before any agreement, when the monotonic clock went backwards,
    /// and after [`RECHECK_AFTER_MS`]. Never returns less than it returned before.
    pub fn now_unix(&mut self, now_mono_ms: u64) -> Result<TrustedUnix, TimeRefusal> {
        let Some((unix, mono)) = self.last else {
            return Err(TimeRefusal::NeverAgreed);
        };
        if now_mono_ms < mono {
            return Err(TimeRefusal::MonotonicWentBackwards { last_mono_ms: mono, now_mono_ms });
        }
        let since = now_mono_ms - mono;
        if since > RECHECK_AFTER_MS {
            return Err(TimeRefusal::RecheckDue { since_ms: since });
        }
        let secs = unix.saturating_add(since) / 1_000;
        self.high_water = self.high_water.max(secs);
        Ok(TrustedUnix(self.high_water))
    }

    /// [`TrustedClock::now_unix`] in whole seconds.
    pub fn now_unix_secs(&mut self, now_mono_ms: u64) -> Result<u64, TimeRefusal> {
        self.now_unix(now_mono_ms).map(TrustedUnix::secs)
    }
}

#[cfg(test)]
#[path = "wallclock_tests.rs"]
mod tests;

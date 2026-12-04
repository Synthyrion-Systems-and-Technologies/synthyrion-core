// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Proofs for [`super`] — the 2-of-3 agreement rule and the monotonic guard.
//!
//! Every refusal is driven to its named variant, and every acceptance is paired with the nearest
//! input that must be refused, so no check here can pass by the rule being absent.

use super::*;

/// A plausible Unix instant (2026-09-16T00:00:00Z) in ms.
const T: u64 = 1_789_516_800_000;

fn r(source: Source, unix_ms: u64, mono_ms: u64) -> Reading {
    Reading { source, unix_ms, uncertainty_ms: 5, mono_ms }
}

fn three(a: u64, b: u64, c: u64, mono: u64) -> [Reading; 3] {
    [
        r(Source::TestsrvNtp, a, mono),
        r(Source::IndependentNtp, b, mono),
        r(Source::ForgeSigned, c, mono),
    ]
}

#[test]
fn three_agreeing_sources_yield_their_median_and_no_outlier() {
    let mut c = TrustedClock::new();
    let a = c.decide(&three(T, T + 40, T - 30, 1_000), 1_000).expect("unanimous");
    assert_eq!(a.unix_ms(), T, "the median of T-30, T, T+40");
    assert_eq!(a.agreeing().count(), 3);
    assert_eq!(a.outlier(), None);
    assert_eq!(a.missing().count(), 0);
    assert!(c.has_agreed());
}

/// THE PLANTED BAD SOURCE. Each of the three, in turn, lies by an hour; the time is still right and
/// the liar is named with its offset.
#[test]
fn a_planted_single_bad_source_still_yields_the_correct_time_and_is_named() {
    for liar in Source::ALL {
        let mut c = TrustedClock::new();
        let mut rs = three(T, T + 100, T + 100, 0);
        for x in rs.iter_mut() {
            x.unix_ms = if x.source == liar { T - 3_600_000 } else { T + 100 };
        }
        let a = c.decide(&rs, 0).unwrap_or_else(|e| panic!("liar {liar}: {e}"));
        assert_eq!(a.unix_ms(), T + 100, "liar {liar} moved the time");
        assert_eq!(a.outlier(), Some((liar, -3_600_100)), "liar {liar} not named");
        assert!(a.agreeing().all(|s| s != liar));
    }
}

/// A sweep, not an example: honest readings anywhere within their uncertainty of the truth, one
/// source lying by anything from -10 days to +10 days. The accepted time is ALWAYS within the window
/// of the truth. (Deterministic LCG; no randomness crate.)
#[test]
fn with_one_faulty_source_the_accepted_time_is_always_within_the_window_of_the_truth() {
    let mut s: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = || {
        s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        s >> 11
    };
    let mut accepted = 0u32;
    for _ in 0..20_000 {
        let truth = T + next() % 1_000_000_000;
        let jitter = |n: u64| truth - MAX_UNCERTAINTY_MS + n % (2 * MAX_UNCERTAINTY_MS + 1);
        let liar = Source::ALL[(next() % 3) as usize];
        let lie = (next() % (20 * 86_400_000)) as i64 - 10 * 86_400_000;
        let mut rs = [r(Source::TestsrvNtp, 0, 0), r(Source::IndependentNtp, 0, 0), r(Source::ForgeSigned, 0, 0)];
        for x in rs.iter_mut() {
            x.uncertainty_ms = MAX_UNCERTAINTY_MS;
            x.unix_ms = if x.source == liar { (truth as i64 + lie) as u64 } else { jitter(next()) };
        }
        match TrustedClock::new().decide(&rs, 0) {
            Ok(a) => {
                accepted += 1;
                assert!(
                    a.unix_ms().abs_diff(truth) <= AGREE_WINDOW_MS,
                    "accepted {} for truth {truth} with {liar} lying by {lie}",
                    a.unix_ms()
                );
            }
            Err(e) => panic!("two honest sources must always agree: {e}"),
        }
    }
    assert_eq!(accepted, 20_000, "every trial reached an assertion");
}

#[test]
fn two_disagreeing_sources_refuse_by_name() {
    let mut c = TrustedClock::new();
    let rs = [r(Source::TestsrvNtp, T, 0), r(Source::ForgeSigned, T + AGREE_WINDOW_MS + 1, 0)];
    assert_eq!(
        c.decide(&rs, 0),
        Err(TimeRefusal::NoAgreement { readings: 2, spread_ms: AGREE_WINDOW_MS + 1 })
    );
    assert!(!c.has_agreed(), "a refusal leaves no history");
    // The boundary: exactly the window agrees.
    let edge = [r(Source::TestsrvNtp, T, 0), r(Source::ForgeSigned, T + AGREE_WINDOW_MS, 0)];
    let a = c.decide(&edge, 0).expect("the window edge is inclusive");
    assert_eq!(a.unix_ms(), T + AGREE_WINDOW_MS / 2);
    assert_eq!(a.missing().collect::<alloc::vec::Vec<_>>(), alloc::vec![Source::IndependentNtp]);
}

#[test]
fn three_mutually_disagreeing_sources_refuse_by_name() {
    let rs = three(T, T + 10_000, T + 30_000, 0);
    assert_eq!(
        TrustedClock::new().decide(&rs, 0),
        Err(TimeRefusal::NoAgreement { readings: 3, spread_ms: 10_000 })
    );
}

#[test]
fn fewer_than_two_sources_refuse_by_name() {
    assert_eq!(TrustedClock::new().decide(&[], 0), Err(TimeRefusal::TooFewSources { have: 0 }));
    assert_eq!(
        TrustedClock::new().decide(&[r(Source::TestsrvNtp, T, 0)], 0),
        Err(TimeRefusal::TooFewSources { have: 1 })
    );
}

#[test]
fn one_source_cannot_vote_twice() {
    let rs = [r(Source::TestsrvNtp, T, 0), r(Source::TestsrvNtp, T, 0)];
    assert_eq!(TrustedClock::new().decide(&rs, 0), Err(TimeRefusal::DuplicateSource(Source::TestsrvNtp)));
}

#[test]
fn imprecise_stale_and_future_readings_are_refused_by_name() {
    // With only two readings, an imprecise one leaves too few, and the refusal names it.
    let rs = [
        r(Source::TestsrvNtp, T, 0),
        Reading { source: Source::IndependentNtp, unix_ms: T, uncertainty_ms: MAX_UNCERTAINTY_MS + 1, mono_ms: 0 },
    ];
    assert_eq!(
        TrustedClock::new().decide(&rs, 0),
        Err(TimeRefusal::Imprecise { source: Source::IndependentNtp, uncertainty_ms: MAX_UNCERTAINTY_MS + 1 })
    );
    let mut rs3 = three(T, T, T, 0);
    rs3[1].uncertainty_ms = MAX_UNCERTAINTY_MS;
    assert!(TrustedClock::new().decide(&rs3, 0).is_ok(), "CONTROL: at the limit is accepted");

    let old = three(T, T, T, 0);
    assert_eq!(
        TrustedClock::new().decide(&old, MAX_READING_AGE_MS + 1),
        Err(TimeRefusal::StaleReading { source: Source::TestsrvNtp, age_ms: MAX_READING_AGE_MS + 1 })
    );
    let ok = TrustedClock::new().decide(&old, MAX_READING_AGE_MS).expect("CONTROL: at the age limit");
    assert_eq!(ok.unix_ms(), T + MAX_READING_AGE_MS, "a reading is projected to now by the monotonic clock");

    let ahead = three(T, T, T, 10);
    assert_eq!(
        TrustedClock::new().decide(&ahead, 9),
        Err(TimeRefusal::ReadingFromTheFuture { source: Source::TestsrvNtp })
    );
}

/// THE REWOUND CLOCK. Accepted at T; a minute later on the station's own oscillator, all three
/// sources agree it is T again. Refused as `Rewound`, the state is unchanged, and the true time
/// is still accepted after.
#[test]
fn a_rewound_clock_is_refused_even_when_every_source_agrees() {
    let mut c = TrustedClock::new();
    c.decide(&three(T, T, T, 0), 0).unwrap();
    let rewound = three(T, T, T, 60_000);
    let tol = AGREE_WINDOW_MS + 60_000 * DRIFT_PPM / 1_000_000;
    assert_eq!(c.decide(&rewound, 60_000), Err(TimeRefusal::Rewound { by_ms: 60_000, tolerance_ms: tol }));
    // Inside the tolerance is NOT a rewind.
    let slightly = T + 60_000 - tol;
    assert!(c.clone().decide(&three(slightly, slightly, slightly, 60_000), 60_000).is_ok(), "CONTROL: at the tolerance");
    let past = slightly - 1;
    assert!(matches!(
        c.clone().decide(&three(past, past, past, 60_000), 60_000),
        Err(TimeRefusal::Rewound { by_ms, .. }) if by_ms == tol + 1
    ));
    // Refusal changed nothing: the true time is accepted.
    let a = c.decide(&three(T + 60_000, T + 60_000, T + 60_000, 60_000), 60_000).unwrap();
    assert_eq!(a.unix_secs(), (T + 60_000) / 1_000);
}

#[test]
fn a_leap_forward_is_refused_and_named() {
    let mut c = TrustedClock::new();
    c.decide(&three(T, T, T, 0), 0).unwrap();
    let ahead = T + 1_000 + 3_600_000;
    assert!(matches!(
        c.decide(&three(ahead, ahead, ahead, 1_000), 1_000),
        Err(TimeRefusal::Leapt { by_ms: 3_600_000, .. })
    ));
}

#[test]
fn a_monotonic_clock_that_went_backwards_is_refused() {
    let mut c = TrustedClock::new();
    c.decide(&three(T, T, T, 5_000), 5_000).unwrap();
    assert_eq!(
        c.decide(&three(T, T, T, 4_000), 4_000),
        Err(TimeRefusal::MonotonicWentBackwards { last_mono_ms: 5_000, now_mono_ms: 4_000 })
    );
    assert_eq!(
        c.now_unix(4_999),
        Err(TimeRefusal::MonotonicWentBackwards { last_mono_ms: 5_000, now_mono_ms: 4_999 })
    );
}

#[test]
fn now_unix_extrapolates_never_goes_down_and_demands_a_recheck() {
    let mut c = TrustedClock::new();
    assert_eq!(c.now_unix(0), Err(TimeRefusal::NeverAgreed));
    c.decide(&three(T, T, T, 0), 0).unwrap();
    assert_eq!(c.now_unix_secs(0), Ok(T / 1_000));
    assert_eq!(c.now_unix_secs(2_500), Ok(T / 1_000 + 2));
    // A new agreement 1.9 s behind the extrapolation is inside the tolerance and accepted — but the
    // clock the relay reads does not step back.
    let behind = T + 3_000 - 1_900;
    c.decide(&three(behind, behind, behind, 3_000), 3_000).unwrap();
    assert_eq!(c.now_unix_secs(3_000), Ok(T / 1_000 + 2), "high-water: never lower than before");
    assert_eq!(
        c.now_unix(3_000 + RECHECK_AFTER_MS + 1),
        Err(TimeRefusal::RecheckDue { since_ms: RECHECK_AFTER_MS + 1 })
    );
    c.forget();
    assert_eq!(c.now_unix(0), Err(TimeRefusal::NeverAgreed), "forget is the named restart door");
}

#[test]
fn every_refusal_names_itself_in_its_log_line() {
    let lines = [
        (TimeRefusal::DuplicateSource(Source::ForgeSigned), "forge-signed"),
        (TimeRefusal::TooFewSources { have: 1 }, "1 of 3 sources"),
        (TimeRefusal::NoAgreement { readings: 2, spread_ms: 9 }, "no two agree"),
        (TimeRefusal::Rewound { by_ms: 1, tolerance_ms: 2 }, "rewound"),
        (TimeRefusal::Leapt { by_ms: 1, tolerance_ms: 2 }, "AHEAD"),
        (TimeRefusal::NeverAgreed, "no two sources"),
    ];
    for (e, needle) in lines {
        let s = alloc::format!("{e}");
        assert!(s.starts_with("time refused:") && s.contains(needle), "{s}");
    }
}

/// ONE BROKEN SOURCE CANNOT BLOCK TWO GOOD ONES. Measured live 2026-09-16: a chrony that had just started
/// answered with 13.5 s of dispersion. Each unusable kind (imprecise, stale, stamped in the future) in
/// each slot is excluded and named, and the other two still agree.
#[test]
fn an_unusable_reading_is_excluded_by_name_and_the_other_two_still_agree() {
    for slot in 0..3 {
        for kind in 0..3 {
            let mut rs = three(T, T + 10, T + 20, 1_000);
            match kind {
                0 => rs[slot].uncertainty_ms = 13_551,
                1 => rs[slot].mono_ms = 0,
                _ => rs[slot].mono_ms = 5_000,
            }
            let now = if kind == 1 { MAX_READING_AGE_MS + 1 } else { 1_000 };
            if kind == 1 {
                for (i, x) in rs.iter_mut().enumerate() {
                    if i != slot {
                        x.mono_ms = now;
                    }
                }
            }
            let a = TrustedClock::new()
                .decide(&rs, now)
                .unwrap_or_else(|e| panic!("slot {slot} kind {kind}: one unusable reading blocked two good ones: {e}"));
            assert_eq!(a.agreeing().count(), 2, "slot {slot} kind {kind}");
            let ex: alloc::vec::Vec<TimeRefusal> = a.excluded().collect();
            assert_eq!(ex.len(), 1, "slot {slot} kind {kind}: {ex:?}");
            let named = match ex[0] {
                TimeRefusal::Imprecise { source, .. }
                | TimeRefusal::StaleReading { source, .. }
                | TimeRefusal::ReadingFromTheFuture { source } => source,
                other => panic!("unexpected {other:?}"),
            };
            assert_eq!(named, rs[slot].source, "slot {slot} kind {kind}: the excluded source is named");
        }
    }
}

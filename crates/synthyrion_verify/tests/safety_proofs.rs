// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs of the AUTOMATIC-SAFETY half of the engine (`synthyrion_verify::safety`).
//!
//! # Why this file exists
//!
//! `safety` is the module that finds the properties nobody wrote a predicate for — index out of
//! bounds, arithmetic overflow, `unwrap` on `None`, division by zero, explicit `panic!`. It is the
//! part of this crate a caller is most likely to trust without reading, because its whole promise is
//! that you do not have to state what you are looking for.
//!
//! It had **no `proofs.rs` of any kind**. `proofs.rs` covers the enumerating combinators;
//! `tier5_proofs.rs` and `tier5_abstraction_proofs.rs` cover the symbolic engine and the crypto.
//! Everything in this module — six public functions and eight `Safety` methods — was reached only by
//! unit tests inside `src/safety.rs`, which is the weaker class: they assert single cases, and a
//! defect that shows up at the second failing input, or at a domain position they do not sample,
//! passes all of them.
//!
//! # This target only builds with the `std` feature
//!
//! `catch_unwind` needs `std`, so the module does not exist without it, and the target declares
//! `required-features = ["std"]` in `Cargo.toml` rather than wrapping the file in `#![cfg(...)]`.
//! The difference matters: a `cfg`-gated file compiles to **zero tests and reports `ok`**, which is
//! the vacuity defect this suite exists to catch, wearing a build-configuration hat. With
//! `required-features` the target is either built and run, or not built at all.
//!
//! `cargo test --workspace` — what `validate.sh` runs — enables it, because `synthyrion_suitectl` depends
//! on `synthyrion_verify` with `features = ["std"]` and cargo unifies features across a workspace build.
//! Verified rather than assumed: `cfg!(feature = "std")` is `false` under `cargo test -p synthyrion_verify`
//! and `true` under `cargo test --workspace`.
//!
//!   V1 THE FAILING INPUT IS THE FIRST ONE, AND `checked` COUNTS THE PASSES BEFORE IT — at every
//!      position in the domain, against arithmetic. Reporting a later failure, or an off-by-one
//!      count, misdirects every investigation that starts from the number.
//!   V2 EVERY AUTOMATIC PROPERTY IS ACTUALLY FOUND — the five the module names, each at a domain
//!      position that varies, so none of them is passing on a fixed happy case.
//!   V3 A CRASH IS NOT A FALSE PREDICATE — `for_all_safe` keeps `Panicked` and `Refuted` apart at
//!      every position. Collapsing them hides a latent crash inside a stated invariant.
//!   V4 THE VACUITY SURFACE IS THE SAME ONE `Verdict` HAS — `is_safe` / `is_vacuous` /
//!      `is_safe_nonvacuous` against independently written expressions over every case count, and an
//!      empty domain is vacuous rather than safe.
//!   V5 THE PROCESS SURVIVES — the global panic hook is restored after every run, including runs
//!      that panicked, so a verification pass cannot silence the rest of the program.
//!   V6 THE CONVENIENCE WRAPPERS ARE THEIR BASE COMBINATOR — three public one-liners nothing had
//!      called, where a swapped `lo`/`hi` or a dropped predicate is invisible by inspection.
//!   V7 A PANIC IN THE PREDICATE IS NOT A PROOF — `for_all_safe` on a predicate that panics before
//!      it can return must never report `Safe`, at any position.
//!   V8 EVERY COMBINATOR IN THIS MODULE IS IN THE HARVEST FUNNEL — each one's recorded figure equals
//!      its own verdict's `cases`, asserted per combinator against the harvest FILE. This is the
//!      property that was false: all five built a count and dropped it.

use synthyrion_verify::for_all_in;
use synthyrion_verify::safety::{
    for_all_safe, for_all_safe_in, verify_no_panic, verify_no_panic_in, verify_no_panic_u8, Safety,
};

// ── V1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_v1_the_reported_input_is_the_first_failing_one_and_checked_counts_the_passes() {
    // Two independent things, both of which a reader acts on directly.
    //
    // A "last failure wins" implementation would report the same class of bug at the wrong input and
    // send the reader to a place where the code is fine. An off-by-one `checked` is worse, because it
    // is plausible: 41 passes before a failure at index 41 reads as correct until someone counts.
    //
    // Quantified over EVERY position at which the first failure can occur, including both ends.
    let v = for_all_in(0, 200, |k| {
        // Panics at k and at every input after it, so "first" and "last" are different answers.
        let s = verify_no_panic(0u64..=200, |&x| {
            assert!(x < k, "boom");
        });
        match s {
            Safety::Panicked { input, checked, ref message } => {
                input == k && checked == k && message.contains("boom")
            }
            _ => false,
        }
    });
    assert!(
        v.is_proven_nonvacuous(),
        "V1 FAILED — the wrong input or the wrong count was reported: {v:?}"
    );

    // The domain with NO failure must report every input as a case — the other half of the count,
    // and the one an off-by-one in the success path lives in.
    let clean = verify_no_panic(0u64..=200, |_| ());
    assert_eq!(clean.cases(), 201, "every input must be counted on a clean run");
    assert!(clean.failing_input().is_none() && clean.message().is_none());
}

// ── V2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_v2_every_automatic_property_the_module_names_is_actually_found() {
    // The module's promise, item by item. Each is quantified over a moving boundary rather than
    // asserted at one fixed input, so a check that happens to pass on the sample it was written
    // against is not enough.

    // Index out of bounds. The table's length moves, so the failing index moves with it.
    let v = for_all_in(1, 60, |n| {
        let table: Vec<u32> = (0..n as u32).collect();
        let s = verify_no_panic(0usize..=(n as usize + 3), |&i| table[i]);
        s.panicked()
            && s.failing_input() == Some(&(n as usize))
            && s.message().unwrap().contains("index out of bounds")
    });
    assert!(v.is_proven_nonvacuous(), "V2 FAILED — index out of bounds: {v:?}");

    // Division by zero, with the zero placed at a moving offset.
    let v = for_all_in(0, 60, |z| {
        let s = verify_no_panic(0u64..=60, |&x| 100u64 / (x.wrapping_sub(z)));
        s.panicked() && s.failing_input() == Some(&z)
    });
    assert!(v.is_proven_nonvacuous(), "V2 FAILED — division by zero: {v:?}");

    // `unwrap` on `None`.
    let v = for_all_in(0, 60, |k| {
        let s = verify_no_panic(0u64..=60, |&x| if x < k { Some(x) } else { None }.unwrap());
        s.panicked() && s.failing_input() == Some(&k)
    });
    assert!(v.is_proven_nonvacuous(), "V2 FAILED — unwrap on None: {v:?}");

    // Arithmetic overflow. A panic ONLY under `debug-assertions`.
    //
    // # The caveat this comment described was not enforced, and the test failed on it
    //
    // The note here said `cargo test` sets `debug-assertions`, so overflow panics. That holds for
    // `cargo test` and NOT for `cargo test --release`: this workspace's `[profile.release]` sets
    // `opt-level`, `lto` and `strip` and never `debug-assertions`, so `200u8 + add` WRAPS in a
    // release run and no panic exists to detect. The assertion below then failed with its own
    // message correctly naming the first of its two possible causes.
    //
    // The two cases are now separated, because they are genuinely different claims and only one of
    // them is about this crate:
    //
    //  * debug-assertions ON  — the module's overflow claim IS in force, and `verify_no_panic` must
    //    catch it. Unchanged from what was written.
    //  * debug-assertions OFF — u8 addition wraps, the language produces no panic, and there is
    //    nothing for any checker to find. Asserting a panic here asserts a property of the build
    //    profile rather than of the code. The honest assertion is the opposite one, and it still has
    //    content: it pins that `verify_no_panic` does not INVENT a panic for arithmetic that merely
    //    wrapped, which would be a false positive.
    //
    // Deliberately not `#[cfg(debug_assertions)]` around the block: that compiles the check to
    // nothing in exactly the configuration where it was failing, which is how a check stops being
    // able to fail.
    let v = for_all_in(1, 100, |add| {
        let s = verify_no_panic(200u8..=255, |&x| {
            if cfg!(debug_assertions) {
                x + add as u8
            } else {
                x.wrapping_add(add as u8)
            }
        });
        if cfg!(debug_assertions) {
            s.panicked() && s.message().unwrap().contains("overflow")
        } else {
            !s.panicked() && s.message().is_none()
        }
    });
    assert!(
        v.is_proven_nonvacuous(),
        "V2 FAILED — the overflow case did not behave as this profile requires. With \
         debug-assertions ON the overflow must be caught; with it OFF the wrap must NOT be reported \
         as a panic: {v:?}"
    );

    // Explicit `panic!`, with its payload recovered.
    let v = for_all_in(0, 60, |k| {
        let s = verify_no_panic(0u64..=60, |&x| {
            if x == k {
                panic!("explicit at {x}")
            }
        });
        s.panicked() && s.message().unwrap() == format!("explicit at {k}")
    });
    assert!(v.is_proven_nonvacuous(), "V2 FAILED — explicit panic payload: {v:?}");
}

// ── V3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_v3_a_crash_is_never_reported_as_a_merely_false_predicate() {
    // The reason `Safety` has three variants instead of two. A `Panicked` result is a latent crash in
    // the code under test; a `Refuted` is an invariant that does not hold. Collapsing the first into
    // the second buries a crash inside a routine "property failed" line, and nobody reads those twice.
    //
    // Both shapes at every position, so the distinction is a property of the mechanism.
    let v = for_all_in(0, 150, |k| {
        let refuted = for_all_safe(0u64..=150, |&x| x != k);
        let panicked = for_all_safe(0u64..=150, |&x| {
            assert!(x != k, "crash at {x}");
            true
        });
        refuted.failing_input() == Some(&k)
            && !refuted.panicked()
            && refuted.message().is_none()
            && refuted.cases() == k
            && panicked.failing_input() == Some(&k)
            && panicked.panicked()
            && panicked.message().unwrap().contains(&format!("crash at {k}"))
            && panicked.cases() == k
            // ...and neither is safe, which is the part both share.
            && !refuted.is_safe()
            && !panicked.is_safe()
    });
    assert!(v.is_proven_nonvacuous(), "V3 FAILED: {v:?}");
}

// ── V4 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_v4_the_vacuity_surface_matches_the_one_verdict_has() {
    // `Safety` carries its own copy of the vacuity predicates, and a copy is exactly where a rule
    // drifts. `Verdict::is_proven_nonvacuous` is asserted on by every tier-4 proof in the tree;
    // `Safety::is_safe_nonvacuous` is asserted on by nothing yet, which is how it would stay wrong.
    //
    // Checked against independently written expressions over every case count including both
    // boundaries — the same shape as `proofs.rs` P5, for the type P5 does not cover.
    let v = for_all_in(0, 300, |n| {
        let safe: Safety<u64> = Safety::Safe { cases: n };
        let panicked: Safety<u64> = Safety::Panicked {
            input: n,
            message: format!("m{n}"),
            checked: n,
        };
        let refuted: Safety<u64> = Safety::Refuted { input: n, checked: n };

        let independent_nonvacuous = matches!(safe, Safety::Safe { cases } if cases > 0);

        safe.is_safe()
            && safe.is_safe_nonvacuous() == independent_nonvacuous
            && safe.is_vacuous() == (n == 0)
            && safe.cases() == n
            && !safe.panicked()
            && safe.failing_input().is_none()
            && safe.message().is_none()
            // A panicked result is never safe, never vacuous, carries its input and its message.
            && !panicked.is_safe()
            && !panicked.is_vacuous()
            && !panicked.is_safe_nonvacuous()
            && panicked.panicked()
            && panicked.cases() == n
            && panicked.failing_input() == Some(&n)
            && panicked.message() == Some(format!("m{n}").as_str())
            // A refuted result is never safe and is NOT a panic — the distinction V3 rests on.
            && !refuted.is_safe()
            && !refuted.is_vacuous()
            && !refuted.is_safe_nonvacuous()
            && !refuted.panicked()
            && refuted.cases() == n
            && refuted.failing_input() == Some(&n)
            && refuted.message().is_none()
    });
    assert!(v.is_proven_nonvacuous(), "V4 FAILED — the Safety predicates disagree: {v:?}");

    // An empty domain is vacuous, not safe. The reversed-range typo again, in the module where the
    // consequence is "we proved this code cannot crash" rather than "we proved a predicate".
    let v = for_all_in(1, 200, |d| {
        let s: Safety<u64> = verify_no_panic_in(1000, 1000 - d, |_| panic!("never reached"));
        s.is_safe() && s.is_vacuous() && !s.is_safe_nonvacuous() && s.cases() == 0
    });
    assert!(v.is_proven_nonvacuous(), "V4 FAILED — a reversed range read as a safety proof: {v:?}");
}

// ── V5 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_v5_the_process_still_unwinds_after_a_verification_run() {
    // `QuietPanics` replaces the process-global panic hook and restores it on drop. If the restore
    // were ever skipped on the normal path, every later panic in the process would be silent — a
    // verification run would leave the program unable to report its own crashes, and the symptom
    // would appear far away from the cause.
    //
    // Quantified over repeated runs, alternating clean and panicking, because a leak shows up after
    // the second one and not the first.
    let v = for_all_in(0, 40, |k| {
        let crashed = verify_no_panic(0u64..=20, |&x| {
            if x == k % 21 {
                panic!("run {k}")
            }
        });
        let clean = verify_no_panic(0u64..=20, |_| ());
        // An ordinary panic outside the engine must still unwind and still be catchable.
        let outside = std::panic::catch_unwind(|| panic!("outside {k}"));
        crashed.panicked() && clean.is_safe_nonvacuous() && outside.is_err()
    });
    assert!(v.is_proven_nonvacuous(), "V5 FAILED — the process was left in a broken state: {v:?}");

    // A panic raised by the ITERATOR, outside the caught closure, unwinds past the guard while the
    // thread is already panicking. Restoring the hook there would be a panic during unwind, which
    // aborts the process — so the guard must decline. Asserted here because an abort cannot be caught
    // and would take the whole test run with it.
    let caught = std::panic::catch_unwind(|| {
        let hostile = (0u32..10).inspect(|&x| assert!(x < 4, "iterator blew up at {x}"));
        verify_no_panic(hostile, |_| ())
    });
    assert!(caught.is_err(), "the iterator's panic must unwind as a normal panic, not abort");
    assert!(verify_no_panic(0u32..=3, |_| ()).is_safe_nonvacuous(), "and the process is still healthy");
}

// ── V6 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_v6_the_convenience_wrappers_are_exactly_their_base_combinator() {
    // Three public one-liners nothing in this workspace had called. Each forwards to a base
    // combinator, and each is the shape where a swapped `lo`/`hi`, a dropped predicate or an
    // exclusive range reads as obviously correct — a one-line function invites being skimmed.
    //
    // `verify_no_panic_in` against the range it claims to cover:
    let v = for_all_in(0, 80, |lo| {
        for_all_in(0, 40, |span| {
            let hi = lo + span;
            let wrapped = verify_no_panic_in(lo, hi, |_| ());
            let base = verify_no_panic(lo..=hi, |_| ());
            wrapped.cases() == span + 1 && wrapped.cases() == base.cases() && wrapped.is_safe()
        })
        .is_proven_nonvacuous()
    });
    assert!(v.is_proven_nonvacuous(), "V6 FAILED — verify_no_panic_in: {v:?}");

    // ...and that both endpoints are genuinely visited, proven by a closure that panics only at one.
    let v = for_all_in(0, 80, |lo| {
        let hi = lo + 17;
        let at_lo = verify_no_panic_in(lo, hi, |&x| assert!(x != lo, "lo"));
        let at_hi = verify_no_panic_in(lo, hi, |&x| assert!(x != hi, "hi"));
        at_lo.failing_input() == Some(&lo) && at_hi.failing_input() == Some(&hi)
    });
    assert!(v.is_proven_nonvacuous(), "V6 FAILED — an endpoint was not visited: {v:?}");

    // `verify_no_panic_u8` covers all 256 values, and the last one is really reached.
    assert_eq!(verify_no_panic_u8(|_| ()).cases(), 256);
    assert_eq!(
        verify_no_panic_u8(|&x| assert!(x != 255, "top")).failing_input(),
        Some(&255u8),
        "V6: the u8 wrapper must reach 255"
    );
    assert_eq!(
        verify_no_panic_u8(|&x| assert!(x != 0, "bottom")).failing_input(),
        Some(&0u8),
        "V6: and 0"
    );

    // `for_all_safe_in` — a predicate wrapper, so it has one more thing to get wrong: it must carry
    // the predicate's verdict as well as the range.
    let v = for_all_in(0, 80, |lo| {
        let hi = lo + 23;
        let all_true = for_all_safe_in(lo, hi, |_| true);
        let fails_at_hi = for_all_safe_in(lo, hi, |&x| x != hi);
        all_true.cases() == 24
            && all_true.is_safe_nonvacuous()
            && fails_at_hi.failing_input() == Some(&hi)
            && !fails_at_hi.panicked()
    });
    assert!(v.is_proven_nonvacuous(), "V6 FAILED — for_all_safe_in: {v:?}");
}

// ── V7 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_v7_a_predicate_that_crashes_is_never_a_safety_proof() {
    // `for_all_safe` is the combinator the module recommends by default, and its distinguishing
    // feature over `for_all` is that a panicking predicate becomes a verdict rather than crashing the
    // test. The failure mode that would make it useless is the mirror image: a panic swallowed into
    // `Safe`, so a crash reads as a proof.
    //
    // Every position, both shapes of failure, and the count that goes with them.
    let v = for_all_in(0, 150, |k| {
        let s = for_all_safe(0u64..=150, |&x| {
            if x == k {
                panic!("predicate crash at {x}");
            }
            true
        });
        !s.is_safe() && !s.is_safe_nonvacuous() && s.panicked() && s.cases() == k
    });
    assert!(
        v.is_proven_nonvacuous(),
        "V7 FAILED — a panicking predicate was reported as safe: {v:?}"
    );

    // And the control that makes the above mean something: the same combinator over a predicate that
    // neither crashes nor fails must report `Safe` for the whole domain. Without it, a `for_all_safe`
    // that returned `Panicked` unconditionally would satisfy every assertion above.
    let clean = for_all_safe(0u64..=150, |&x| x <= 150);
    assert!(clean.is_safe_nonvacuous() && clean.cases() == 151 && !clean.panicked());
}

// ── V8 ───────────────────────────────────────────────────────────────────────────────────────────

/// The harvest file's format, restated from `harvest`'s own module prose rather than from its code:
/// *"One record per line, `name<TAB>cases`"*, and *"Duplicate names are expected and correct: a proof
/// that calls three combinators emits three lines, and the reader sums them."*
///
/// This is an **independent decoder**. It is deliberately not a call into `synthyrion_verify`, and not a
/// call into `synthyrion_suitectl`'s reader either: an oracle built from the shipped reader proves only that
/// writer and reader agree with each other, which they would continue to do after any matched change
/// to both. The figure returned here is the one `synthyrion_cover` ultimately divides on.
fn harvested_for(text: &str, test_name: &str) -> u64 {
    let mut total = 0u64;
    for line in text.lines() {
        let Some((name, cases)) = line.split_once('\t') else {
            continue;
        };
        if name == test_name {
            total += cases.parse::<u64>().unwrap_or(0);
        }
    }
    total
}

#[test]
fn proof_v8_every_safety_combinator_reaches_the_harvest_with_its_own_case_count() {
    // `harvest.rs` states the design as a fact about the whole workspace: "Every tier-4 proof in this
    // workspace goes through one of the five combinators in the crate root. They are the funnel, so
    // the count is recorded there." The five in the root do call `harvested`. The five in THIS module
    // built an identical `cases` figure and threw it away, and nothing held the two against each
    // other, so the gap was invisible: every proof here also calls a root combinator, so each still
    // appeared in the harvest under the right name with a plausible number — merely short.
    //
    // The error runs in the understating direction, which is the harmful one. A proof built only from
    // `for_all_safe` harvested ZERO, and a zero-case proof is exactly what `synthyrion_cover` reports as
    // vacuous. A real proof reported as proving nothing invites someone to weaken the vacuity check
    // that was telling the truth.
    //
    // # Why this proof asserts per combinator and not on a total
    //
    // A total is the measurement this defect would survive. Every one of these calls happens inside a
    // single test, so a sum over the whole file stays green as long as SOME combinator reports — and
    // that is precisely the state the crate was in. Each combinator below is therefore given a case
    // count no other one in this test shares, and each is looked up on its own. A combinator dropped
    // from the funnel leaves an identifiable figure missing, not a total merely low.
    //
    // # Why it self-skips when harvesting is off
    //
    // Recording only happens when `SYNTHYRION_COVER_OUT` names a file — that is the whole point of the
    // module, and an ordinary `cargo test` must stay unaffected. So under a plain run there is
    // nothing to read and the property is not checked here. It is NOT silently passed: the assertion
    // that the module is inert in that case is `harvest`'s own unit test, and this test states the
    // dependency out loud rather than returning a bare `true` — the early-exit shape this crate
    // spent a pass eliminating from 23 files.
    let Some(path) = std::env::var(synthyrion_verify::harvest::OUT_VAR)
        .ok()
        .filter(|p| !p.is_empty())
    else {
        // Assert the inertness that makes skipping legitimate, so this branch still checks something.
        let s = for_all_safe(0u64..=9, |&x| x <= 9);
        assert_eq!(
            s.cases(),
            10,
            "the combinator must still count correctly with harvesting off"
        );
        return;
    };

    // Distinct, non-overlapping case counts — no two combinators below can be confused for one
    // another, and none of them collides with a figure this test produces elsewhere.
    let a = verify_no_panic(0u64..=1_000, |_| ());
    let b = verify_no_panic_in(0, 1_100, |_| ());
    let c = verify_no_panic_u8(|_| ());
    let d = for_all_safe(0u64..=1_200, |&x| x <= 1_200);
    let e = for_all_safe_in(0, 1_300, |x| *x <= 1_300);

    // The verdicts themselves must be real proofs first; a combinator that examined nothing would
    // trivially satisfy "recorded == cases" at zero.
    for (label, s) in [
        ("verify_no_panic", a.cases()),
        ("verify_no_panic_in", b.cases()),
        ("verify_no_panic_u8", c.cases()),
        ("for_all_safe", d.cases()),
        ("for_all_safe_in", e.cases()),
    ] {
        assert!(s > 0, "{label} decided nothing — V8 would be vacuous");
    }
    assert_eq!(a.cases(), 1_001);
    assert_eq!(b.cases(), 1_101);
    assert_eq!(c.cases(), 256);
    assert_eq!(d.cases(), 1_201);
    assert_eq!(e.cases(), 1_301);

    let text = std::fs::read_to_string(&path).unwrap_or_default();
    let me = "proof_v8_every_safety_combinator_reaches_the_harvest_with_its_own_case_count";
    let recorded = harvested_for(&text, me);

    // Each combinator's own figure must be present as a line of its own. `harvested_for` sums, so
    // this checks the sum contains each addend by rebuilding the expected total from the parts and
    // ALSO requiring each part to appear individually below.
    let expected: u64 = a.cases() + b.cases() + c.cases() + d.cases() + e.cases();
    assert_eq!(
        recorded, expected,
        "V8 FAILED — the harvest recorded {recorded} for this test but its combinators examined \
         {expected}. A safety combinator is outside the funnel, so proofs built from it harvest as \
         vacuous."
    );

    // The per-combinator half: every one of the five figures must appear verbatim as its own record.
    // Without this clause the equality above could be satisfied by one combinator over-reporting
    // while another reported nothing — a total that happens to add up is not evidence that each
    // addend is there.
    let lines: Vec<u64> = text
        .lines()
        .filter_map(|l| l.split_once('\t'))
        .filter(|(n, _)| *n == me)
        .filter_map(|(_, c)| c.parse::<u64>().ok())
        .collect();
    for (label, want) in [
        ("verify_no_panic", a.cases()),
        ("verify_no_panic_in", b.cases()),
        ("verify_no_panic_u8", c.cases()),
        ("for_all_safe", d.cases()),
        ("for_all_safe_in", e.cases()),
    ] {
        assert!(
            lines.contains(&want),
            "V8 FAILED — no harvest record of {want} cases for {label}; recorded figures were \
             {lines:?}. That combinator is outside the funnel."
        );
    }
}

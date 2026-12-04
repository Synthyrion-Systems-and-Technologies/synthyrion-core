// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Driven tests for [`super::concurrency`].
//!
//! # What every test in this file has to survive
//!
//! **Delete the target and an assertion must move.** Every test below reaches its claim through
//! [`super::concurrency`] or [`super::verdict`] — not through a struct a test filled in itself — so
//! a `concurrency` that returned `Report::default()` fails all of them and a `verdict` rewired to
//! one arm fails four.
//!
//! The three findings are asserted BY NAME with the headline fragment that distinguishes them, never
//! with a bare "is it empty". An empty race list is the state this module exists to disambiguate:
//! [`Finding::ProvedAbsentInModel`] and [`Finding::NotFound`] both produce one and mean opposite
//! things.

use super::*;
use alloc::string::ToString;
use alloc::vec;

/// A straight-line function that takes `first`, then `second`, then releases both.
fn ordered(name: &str, first: LockId, second: LockId) -> LockCfg {
    LockCfg {
        name: name.to_string(),
        blocks: vec![Block {
            id: 0,
            events: vec![
                Event::Acquire(first),
                Event::Acquire(second),
                Event::Release(second),
                Event::Release(first),
            ],
            succs: Vec::new(),
        }],
        unmodelled: Vec::new(),
    }
}

/// THE ROW'S TEST (V-176). An inversion across two paths must be REPORTED, named with BOTH orders;
/// remove the inversion and the same call must go silent — and the silence must be the PROVEN one.
///
/// The pair is the whole gate. Either half alone is satisfiable by a stub: a `concurrency` that
/// always reports passes the first, a `concurrency` that never reports passes the second, and only
/// running both against inputs that differ in one edge can tell them apart.
#[test]
fn a_lock_order_inversion_across_two_paths_is_reported() {
    // RED — `writer` takes 1 then 2; `reaper` takes 2 then 1.
    let inverted = [ordered("writer", 1, 2), ordered("reaper", 2, 1)];
    let r = concurrency(&inverted);

    assert_eq!(
        r.finding,
        Finding::Candidates,
        "an inversion between two functions must be reported as a candidate, not as a clean run; \
         facts were {:?}",
        r.facts
    );
    assert_eq!(r.races().len(), 1, "one cycle over two locks is ONE inversion, not two: {:?}", r.races());

    let line = r.races()[0].describe();
    assert!(
        line.contains("LOCK-ORDER INVERSION"),
        "the finding must announce what it is: {line}"
    );
    // BOTH ORDERS, named, with the function that takes each. An inversion reported as "locks 1 and
    // 2 conflict" is one nobody can act on.
    assert!(
        line.contains("`writer` takes lock 1 -> lock 2"),
        "the report must name the first order and who takes it: {line}"
    );
    assert!(
        line.contains("`reaper` takes lock 2 -> lock 1"),
        "the report must name the OPPOSING order and who takes it: {line}"
    );
    assert!(
        !r.finding.is_proof(),
        "a control-flow-only model may never call a found candidate a proof"
    );

    // GREEN — the same two functions, one edge changed so both take 1 before 2. Nothing else about
    // the input moves: same names, same locks, same block count.
    let agreed = [ordered("writer", 1, 2), ordered("reaper", 1, 2)];
    let r2 = concurrency(&agreed);
    assert!(
        r2.races().is_empty(),
        "removing the inversion must silence the report, or the finding was not about the order: {:?}",
        r2.races()
    );
    assert_eq!(
        r2.finding,
        Finding::ProvedAbsentInModel,
        "both projections are complete, so the silence is a PROOF about the model and must say so \
         rather than reading as NotFound; facts were {:?}, refused {:?}",
        r2.facts, r2.refused
    );
}

/// The vacuity guard, and the reason [`Finding`] has four variants rather than a `bool`.
///
/// A projection carrying anything in `unmodelled` describes FEWER paths than the program. Fewer
/// paths are easier to clear, so an incomplete model presents itself as a STRONGER result than an
/// intact one. This asserts the two silences are told apart on a pair of inputs whose only
/// difference is one line of disclosure.
#[test]
fn an_incomplete_model_reports_not_found_and_never_proves_absence() {
    let clean = [ordered("writer", 1, 2), ordered("reaper", 1, 2)];
    let base = concurrency(&clean);
    assert_eq!(base.finding, Finding::ProvedAbsentInModel, "control: {:?}", base.facts);

    let mut blind = clean.clone();
    blind[1].unmodelled.push("call _4 = <unknown>()".to_string());
    let r = concurrency(&blind);

    assert!(r.races().is_empty(), "no inversion exists in either input: {:?}", r.races());
    assert_eq!(
        r.finding,
        Finding::NotFound,
        "one unmodelled statement must downgrade the proof to NOT FOUND — the race list is empty in \
         both runs, so the list is not what distinguishes them; facts were {:?}",
        r.facts
    );
    assert!(!r.finding.is_proof(), "NotFound must never answer `is_proof`");
    assert_eq!(r.facts.unmodelled, 1, "the denominator of what was missed must be DISCLOSED");
    assert!(
        r.refused.iter().any(|w| w.contains("did not model") && w.contains("reaper")),
        "the refusal must name the function it could not read: {:?}",
        r.refused
    );
}

/// `cyclic-cfg` is 31.8% of everything this stack refuses, so the loop case is not an edge case.
///
/// A simple-path walk enters each block once, so the SECOND iteration of a loop — where a lock held
/// from the first pass meets one taken on the next — is never examined. That is a real blindness and
/// it must cost the proof rather than being absorbed silently.
#[test]
fn a_loop_whose_back_edge_was_cut_cannot_be_proved_clean() {
    let looping = [LockCfg {
        name: "drain".to_string(),
        blocks: vec![
            Block { id: 0, events: vec![Event::Acquire(1)], succs: vec![1] },
            // Back to 0: the walk refuses it, so the second acquire of lock 1 is never seen.
            Block { id: 1, events: vec![Event::Release(1)], succs: vec![0, 2] },
            Block::plain(2, Vec::new()),
        ],
        unmodelled: Vec::new(),
    }];
    let r = concurrency(&looping);

    assert!(r.races().is_empty(), "there is no inversion to find here: {:?}", r.races());
    assert_eq!(
        r.finding,
        Finding::NotFound,
        "a cut back edge means a loop iteration was never walked, so absence is NOT proven; facts \
         were {:?}",
        r.facts
    );
    assert_eq!(r.facts.cycles_cut, 1, "the cut must be COUNTED, not merely survived");
    assert!(
        r.refused.iter().any(|w| w.contains("back edge") && w.contains("drain")),
        "the refusal must name the function whose loop was cut: {:?}",
        r.refused
    );
}

/// `DidNotRun` is its own case, and it BLOCKS.
///
/// Nothing to analyse must never render as "analysed and clean". This is the state the whole module
/// is in today for real kernel code — there is no lifter from `synthyrion_vmir::Cfg` yet — so the variant
/// is not hypothetical, it is the current answer.
#[test]
fn nothing_to_analyse_is_did_not_run_rather_than_absence() {
    let none = concurrency(&[]);
    assert_eq!(
        none.finding,
        Finding::DidNotRun,
        "an empty population must BLOCK; facts were {:?}",
        none.facts
    );
    assert!(!none.finding.is_proof(), "DidNotRun must never answer `is_proof`");
    assert_eq!(none.facts.functions, 0, "the denominator must be reported even when it is zero");

    // ...and a projection with no entry block is the same fact wearing a fuller costume: one
    // function was handed in, and NOTHING was walked through it.
    let headless = [LockCfg {
        name: "orphan".to_string(),
        blocks: vec![Block { id: 7, events: vec![Event::Acquire(1)], succs: Vec::new() }],
        unmodelled: Vec::new(),
    }];
    let r = concurrency(&headless);
    assert_eq!(
        r.finding,
        Finding::DidNotRun,
        "one projection with no entry block yields no paths, and no paths is not a clean bill of \
         health; facts were {:?}",
        r.facts
    );
    assert_eq!(r.facts.functions, 1, "the function WAS counted — the denominator does not shrink");
    assert_eq!(r.facts.paths, 0, "...and the numerator says nothing was walked");
    assert!(
        r.refused.iter().any(|w| w.contains("no entry block") && w.contains("orphan")),
        "the refusal must name it: {:?}",
        r.refused
    );
}

/// One path taking the same lock twice is a self-deadlock with any non-reentrant lock.
///
/// Reported, not judged: reentrancy is a property of the lock, which a control-flow model does not
/// have. It is therefore a CANDIDATE like every other finding here.
#[test]
fn a_lock_acquired_twice_on_one_path_is_reported_as_a_self_deadlock() {
    let doubled = [LockCfg {
        name: "reenter".to_string(),
        blocks: vec![Block {
            id: 0,
            events: vec![Event::Acquire(3), Event::Acquire(3), Event::Release(3), Event::Release(3)],
            succs: Vec::new(),
        }],
        unmodelled: Vec::new(),
    }];
    let r = concurrency(&doubled);
    assert_eq!(r.finding, Finding::Candidates, "facts were {:?}", r.facts);
    let line = r.races()[0].describe();
    assert!(
        line.contains("SELF-DEADLOCK") && line.contains("`reenter`") && line.contains("lock 3"),
        "the finding must name the function and the lock: {line}"
    );

    // Take a DIFFERENT lock the second time and the same call must go silent, or the finding was
    // about "two acquires" rather than "the same lock twice".
    let distinct = [ordered("reenter", 3, 4)];
    assert_eq!(
        concurrency(&distinct).finding,
        Finding::ProvedAbsentInModel,
        "two distinct locks in one order are not a self-deadlock"
    );
}

/// A release with no acquire is OUR defect, not the program's, and the distinction is the whole
/// reason it is a refusal rather than a `Race`.
#[test]
fn a_release_without_an_acquire_is_a_refusal_and_never_a_race() {
    let broken = [LockCfg {
        name: "half_lifted".to_string(),
        blocks: vec![Block { id: 0, events: vec![Event::Release(9)], succs: Vec::new() }],
        unmodelled: Vec::new(),
    }];
    let r = concurrency(&broken);
    assert!(
        r.races().is_empty(),
        "a translation gap must never be published as a defect in the program: {:?}",
        r.races()
    );
    assert!(
        r.refused.iter().any(|w| w.contains("never acquired it") && w.contains("half_lifted")),
        "...but it MUST be said, by name: {:?}",
        r.refused
    );
}

/// The rule itself, over facts and nothing else — three arms, driven one at a time.
///
/// `verdict` is extracted precisely so these are reachable. Provoking `paths_capped` through
/// [`concurrency`] would need a projection with over four thousand paths in it; asserting the RULE
/// needs one struct. Both matter, and this is the half that would otherwise be untestable.
#[test]
fn the_verdict_rule_gates_absence_on_completeness_and_nothing_else() {
    let complete = Facts { functions: 2, paths: 4, ..Facts::default() };
    assert_eq!(verdict(&complete), Finding::ProvedAbsentInModel);

    // Each incompleteness channel ALONE must be enough to withdraw the proof. Summing them into one
    // number would let a reader satisfy the gate by improving a different channel.
    for (label, f) in [
        ("unmodelled", Facts { unmodelled: 1, ..complete.clone() }),
        ("cycles_cut", Facts { cycles_cut: 1, ..complete.clone() }),
        ("paths_capped", Facts { paths_capped: 1, ..complete.clone() }),
        ("dangling", Facts { dangling: 1, ..complete.clone() }),
        ("search_capped", Facts { search_capped: 1, ..complete.clone() }),
    ] {
        assert_eq!(
            verdict(&f),
            Finding::NotFound,
            "`{label}` alone must withdraw the absence proof"
        );
    }

    // A candidate outranks incompleteness: hiding can only lose defects, never invent them, so a
    // race found over a partial model is still a race.
    assert_eq!(
        verdict(&Facts { races: 1, unmodelled: 99, ..complete.clone() }),
        Finding::Candidates,
        "a candidate found over an incomplete model is still a candidate"
    );

    // And an empty population is DidNotRun even when every other field looks healthy.
    assert_eq!(verdict(&Facts { functions: 0, paths: 9, ..Facts::default() }), Finding::DidNotRun);
    assert_eq!(verdict(&Facts { functions: 3, paths: 0, ..Facts::default() }), Finding::DidNotRun);
}

/// The denominator is a DISCLOSURE. A run that examined two functions over three paths must say so,
/// because "no inversion found" over an unstated population is a number nobody can weigh.
#[test]
fn the_population_walked_is_reported_and_moves_with_the_input() {
    let one = concurrency(&[ordered("a", 1, 2)]);
    assert_eq!((one.facts.functions, one.facts.paths), (1, 1));

    let branchy = [LockCfg {
        name: "fork".to_string(),
        blocks: vec![
            Block { id: 0, events: vec![Event::Acquire(1)], succs: vec![1, 2] },
            Block { id: 1, events: vec![Event::Release(1)], succs: Vec::new() },
            Block { id: 2, events: vec![Event::Release(1)], succs: Vec::new() },
        ],
        unmodelled: Vec::new(),
    }];
    let two = concurrency(&branchy);
    assert_eq!(
        (two.facts.functions, two.facts.paths),
        (1, 2),
        "a two-way branch is two paths; a walker that reported one would be halving its own \
         denominator silently"
    );
}

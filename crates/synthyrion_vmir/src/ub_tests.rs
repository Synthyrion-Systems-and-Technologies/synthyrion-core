// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Proofs for [`crate::ub`] — the interpreter, and the distinction it exists to keep.
//!
//! # The two halves that have to be tested together
//!
//! A detector that reports UB on everything satisfies "the fixture is detected" and is worthless; a
//! detector that reports nothing satisfies "the fixed fixture is silent" and is worse than
//! worthless. So the row's own test does BOTH directions over the SAME function — break it, require
//! the finding by name; repair it, require the finding gone — and the fixtures below differ from
//! each other by the minimum that makes the UB real.
//!
//! # And a third half the row does not name but the pipeline demands
//!
//! Over a model that encodes control flow only, "no finding" is the common answer and it is not a
//! proof. Every test that requires silence therefore also requires the verdict to say WHICH silence
//! it is — [`UbVerdict::ProvedAbsent`] or [`UbVerdict::NotFound`] — because a test that accepted
//! either would pass just as happily over an interpreter that had gone blind.

use super::*;

// ── the fixtures ──────────────────────────────────────────────────────────────────────────────────

/// **THE BROKEN ONE.** `_4` borrows `_1`, `_1`'s storage is killed, and `_4` is then dereferenced.
///
/// Straight-line and single-block on purpose: with no branch and no call there is nothing for the
/// interpreter to disclose, so the result is the finding and NOTHING ELSE. A fixture with a call in
/// it would produce an `Unproven` too, and the silence half of this row's proof could then be
/// satisfied by a vector that was merely non-empty for an unrelated reason.
const USE_AFTER_FREE: &str = "\
fn broken() -> u32 {
    let mut _0: u32;
    let mut _1: u32;
    let mut _4: &u32;
    bb0: {
        StorageLive(_1);
        _1 = const 7_u32;
        StorageLive(_4);
        _4 = &_1;
        StorageDead(_1);
        _0 = copy (*_4);
        StorageDead(_4);
        return;
    }
}
";

/// **THE REPAIRED ONE — one line moved, nothing else.**
///
/// `StorageDead(_1)` now comes AFTER the deref. Every other byte is identical to
/// [`USE_AFTER_FREE`], so a difference in the result is attributable to the defect and not to the
/// fixture being a different program.
const REPAIRED: &str = "\
fn broken() -> u32 {
    let mut _0: u32;
    let mut _1: u32;
    let mut _4: &u32;
    bb0: {
        StorageLive(_1);
        _1 = const 7_u32;
        StorageLive(_4);
        _4 = &_1;
        _0 = copy (*_4);
        StorageDead(_1);
        StorageDead(_4);
        return;
    }
}
";

/// The defect one MOVE further away: the dangling pointer is copied into another local first, and
/// the use is through the copy. Without borrow propagation the witness is lost here and the
/// interpreter reports a clean function.
const LAUNDERED: &str = "\
fn laundered() -> u32 {
    let mut _0: u32;
    let mut _1: u32;
    let mut _4: &u32;
    let mut _5: &u32;
    bb0: {
        StorageLive(_1);
        _1 = const 7_u32;
        StorageLive(_4);
        _4 = &_1;
        StorageLive(_5);
        _5 = copy _4;
        StorageDead(_1);
        _0 = copy (*_5);
        return;
    }
}
";

/// Two blocks, a `switchInt`, and the use-after-free on ONE arm only. This is what makes the
/// interpreter an interpreter: which arm runs is chosen by the input, and the arm not taken is
/// disclosed rather than assumed clean.
const BRANCHED: &str = "\
fn branched(_1: bool) -> u32 {
    let mut _0: u32;
    let mut _2: u32;
    let mut _4: &u32;
    bb0: {
        StorageLive(_2);
        _2 = const 7_u32;
        StorageLive(_4);
        _4 = &_2;
        switchInt(copy _1) -> [0: bb1, otherwise: bb2];
    }
    bb1: {
        StorageDead(_2);
        _0 = copy (*_4);
        return;
    }
    bb2: {
        _0 = copy _2;
        return;
    }
}
";

fn findings(out: &[Ub]) -> Vec<&Ub> {
    out.iter().filter(|u| u.is_finding()).collect()
}

// ── the row's own test ────────────────────────────────────────────────────────────────────────────

/// **V-170.** A use-after-free in a fixture is detected BY EXECUTION — and the repaired fixture is
/// silent, with the silence identified as a PROOF rather than as an absence of evidence.
///
/// The row's proof, verbatim: *"construct a use-after-free, require detection, fix it, require
/// silence."*
#[test]
fn a_use_after_free_in_a_fixture_is_detected_by_execution() {
    // ── CONSTRUCT IT, AND REQUIRE DETECTION ──────────────────────────────────────────────────────
    let out = ub_interp(USE_AFTER_FREE, &[]);
    let f = findings(&out);
    assert_eq!(
        f.len(),
        1,
        "exactly one finding was expected over a single-block fixture with one defect in it; got \
         {out:#?}"
    );
    match f[0] {
        Ub::UseAfterFree { function, block, place, through, referent, killed_at } => {
            // BY NAME, and every field of the witness checked. `assert!(!out.is_empty())` would
            // survive the interpreter being replaced by one that reports a double-free on every
            // function, and would still be green.
            assert_eq!(function, "broken");
            assert_eq!(*block, 0, "the use is in bb0");
            assert_eq!(*through, 4, "the use went through the borrow _4");
            assert_eq!(*referent, 1, "the storage that died is _1's");
            assert_eq!(*killed_at, 0, "StorageDead(_1) is in bb0 too");
            assert!(place.contains("(*_4)"), "the witness carries the place verbatim: {place:?}");
        }
        other => panic!("expected a use-after-free, got {other:?}"),
    }
    assert_eq!(
        verdict(&out),
        UbVerdict::Found(1),
        "a witnessed use-after-free must read as Found, never as an unproven absence"
    );

    // ── FIX IT, AND REQUIRE SILENCE ──────────────────────────────────────────────────────────────
    let out = ub_interp(REPAIRED, &[]);
    assert!(
        findings(&out).is_empty(),
        "moving StorageDead(_1) after the deref removes the defect; the detector still reported \
         {out:#?}"
    );

    // AND THE SILENCE IS IDENTIFIED. This fixture is straight-line, fully modelled and branchless,
    // so there is genuinely nothing the interpreter could not see — which makes it one of the rare
    // cases where an absence claim is available at all. Asserting only `findings.is_empty()` here
    // would pass equally over an interpreter that had stopped looking.
    assert_eq!(
        verdict(&out),
        UbVerdict::ProvedAbsent,
        "over a branchless, fully-modelled fixture the silence is a PROOF, and reporting it as \
         NotFound would waste the one state this pipeline can rarely reach: {out:#?}"
    );
    assert!(verdict(&out).proves_absence());
}

// ── the controls that stop the two halves above being cheap ───────────────────────────────────────

/// **THE COLLAPSE THIS MODULE EXISTS TO PREVENT.**
///
/// A function whose effects the interpreter cannot see produces no findings, and `is_empty()` on
/// that result is `true` exactly as it is for the repaired fixture. The two must not read the same.
#[test]
fn nothing_found_over_a_blind_walk_is_not_the_same_as_proved_absent() {
    // A call: the callee may free anything, and none of it is in this function's MIR. This is where
    // every heap allocation and deallocation in the language actually arrives.
    let with_call = "\
fn opaque() -> u32 {
    let mut _0: u32;
    let mut _1: u32;
    bb0: {
        StorageLive(_1);
        _1 = some_callee() -> [return: bb1, unwind continue];
    }
    bb1: {
        _0 = copy _1;
        return;
    }
}
";
    let out = ub_interp(with_call, &[]);
    assert!(findings(&out).is_empty(), "no UB is witnessed here, and none is claimed: {out:#?}");
    match verdict(&out) {
        UbVerdict::NotFound { unseen } => assert!(
            unseen >= 1,
            "a walk that stepped over a call must disclose at least that call"
        ),
        other => panic!(
            "a function containing a call must NEVER read as {other:?} — the callee's effect on \
             storage is invisible from here, so absence cannot be proven: {out:#?}"
        ),
    }
    assert!(!verdict(&out).proves_absence());
    assert!(
        out.iter().any(|u| matches!(u, Ub::Unproven { reason, .. } if reason.contains("calls another function"))),
        "the disclosure must name WHY it could not see: {out:#?}"
    );

    // And the ordinary empty-input case: text that parses into nothing must not read as a proof
    // about a program nobody read.
    let out = ub_interp("", &[]);
    assert!(findings(&out).is_empty());
    assert_eq!(verdict(&out), UbVerdict::NotFound { unseen: 1 });
    assert!(!verdict(&out).proves_absence(), "an empty text is not a clean program");
}

/// The verdict function itself, driven from hand-built vectors — because every case above reaches it
/// through a real interpreter run, and a verdict only ever reachable behind an interpreter is one
/// whose three states cannot be put side by side.
#[test]
fn the_three_verdict_states_are_distinct_and_findings_outrank_disclosures() {
    let finding = Ub::DoubleFree {
        function: "f".into(),
        block: 3,
        local: 2,
        killed_at: 1,
    };
    let disclosure = Ub::Unproven { function: "f".into(), reason: "a loop".into() };

    assert_eq!(verdict(&[]), UbVerdict::ProvedAbsent);
    assert_eq!(verdict(core::slice::from_ref(&disclosure)), UbVerdict::NotFound { unseen: 1 });
    assert_eq!(verdict(core::slice::from_ref(&finding)), UbVerdict::Found(1));

    // A finding alongside blind spots is still a finding: the blind spots do not make the witness
    // less true, and downgrading it would let an imprecise run bury a real defect.
    assert_eq!(
        verdict(&[finding.clone(), disclosure.clone(), disclosure.clone()]),
        UbVerdict::Found(1),
        "disclosures must not inflate or suppress the finding count"
    );
    assert!(!verdict(&[disclosure]).proves_absence());
    assert!(!verdict(&[finding]).proves_absence());
}

/// A pointer copied into another local carries its referent with it. Without this the defect is
/// laundered by one `copy` and the interpreter reports a clean function — a silent false negative,
/// which over this pipeline is the failure mode that matters.
#[test]
fn a_dangling_pointer_survives_being_copied_into_another_local() {
    let out = ub_interp(LAUNDERED, &[]);
    let f = findings(&out);
    assert_eq!(f.len(), 1, "the use through the COPY must still be found: {out:#?}");
    match f[0] {
        Ub::UseAfterFree { through, referent, .. } => {
            assert_eq!(*through, 5, "the use went through _5, the copy");
            assert_eq!(*referent, 1, "and _5 still points at _1's storage");
        }
        other => panic!("expected a use-after-free through the copy, got {other:?}"),
    }
}

/// **THE INPUT REALLY DRIVES THE WALK.** One arm of the branch holds the defect and the other does
/// not, and which one runs is chosen by `input`. A scan over the text would report the same thing
/// for both inputs, which is exactly the difference between a scan and an execution.
#[test]
fn the_input_selects_the_path_and_the_arm_not_taken_is_disclosed() {
    // Byte 0 -> arm index 0 -> the `0: bb1` target, which is the arm holding the defect.
    let broken_path = ub_interp(BRANCHED, &[0]);
    assert_eq!(
        findings(&broken_path).len(),
        1,
        "the arm holding the use-after-free must report it: {broken_path:#?}"
    );

    // Byte 1 -> arm index 1 -> `otherwise` -> bb2, which reads _2 while it is still live.
    let clean_path = ub_interp(BRANCHED, &[1]);
    assert!(
        findings(&clean_path).is_empty(),
        "the other arm has no defect on it: {clean_path:#?}"
    );

    // AND THAT SILENCE IS NOT A PROOF. One path of two was walked, and saying otherwise would let a
    // single lucky input clear a function.
    match verdict(&clean_path) {
        UbVerdict::NotFound { unseen } => assert!(unseen >= 1),
        other => panic!(
            "one arm of a two-arm switch was walked; that can never be {other:?}: {clean_path:#?}"
        ),
    }
    assert!(
        clean_path.iter().any(|u| matches!(u, Ub::Unproven { reason, .. } if reason.contains("branch(es) were not taken"))),
        "the disclosure must name the paths not taken: {clean_path:#?}"
    );

    // An input that runs out is not a licence to default silently either.
    let starved = ub_interp(BRANCHED, &[]);
    assert!(
        starved.iter().any(|u| matches!(u, Ub::Unproven { reason, .. } if reason.contains("input ran out"))),
        "a switch reached with no input left must say the arm was taken by default: {starved:#?}"
    );
}

/// A loop ends the walk with a disclosure rather than a chosen trip count. Unrolling needs a value
/// layer this module does not have, and an interpreter that picked a bound would report a clean
/// sweep over the iterations it declined to run.
#[test]
fn a_loop_stops_the_walk_and_says_so_rather_than_choosing_a_trip_count() {
    let looping = "\
fn spins() -> u32 {
    let mut _0: u32;
    let mut _1: u32;
    bb0: {
        StorageLive(_1);
        _1 = const 0_u32;
        goto -> bb1;
    }
    bb1: {
        goto -> bb0;
    }
}
";
    let out = ub_interp(looping, &[]);
    assert!(findings(&out).is_empty());
    assert!(
        out.iter().any(|u| matches!(u, Ub::Unproven { reason, .. } if reason.contains("contains a loop"))),
        "the walk must disclose the loop it stopped at: {out:#?}"
    );
    assert!(
        !verdict(&out).proves_absence(),
        "a walk that stopped at the second block cannot prove anything about the function"
    );
}

/// A double free on one path, found by walking it. The `drop` terminator is the language's own
/// deallocation point, so this is the one UB kind here that does not need a borrow to witness.
#[test]
fn a_local_dropped_twice_on_one_path_is_reported_with_both_sites() {
    let twice = "\
fn twice() -> () {
    let mut _0: ();
    let mut _1: Thing;
    bb0: {
        StorageLive(_1);
        drop(_1) -> [return: bb1, unwind continue];
    }
    bb1: {
        drop(_1) -> [return: bb2, unwind continue];
    }
    bb2: {
        return;
    }
}
";
    let out = ub_interp(twice, &[]);
    let f = findings(&out);
    assert_eq!(f.len(), 1, "one double-free, reported once: {out:#?}");
    match f[0] {
        Ub::DoubleFree { local, block, killed_at, .. } => {
            assert_eq!(*local, 1);
            assert_eq!(*block, 1, "the second drop is in bb1");
            assert_eq!(*killed_at, 0, "and the first was in bb0 — both halves of the witness");
        }
        other => panic!("expected a double-free, got {other:?}"),
    }
    assert_eq!(verdict(&out), UbVerdict::Found(1));
}

/// **THE FALSE-POSITIVE CONTROL.** A local whose storage is killed and then made live again is
/// fresh storage, and reading it is not UB. A detector that reported here would fire on ordinary
/// generated MIR — every `if` in a debug build reuses locals this way — and would be switched off
/// within a day.
#[test]
fn storage_made_live_again_is_fresh_and_reading_it_is_not_a_finding() {
    let reused = "\
fn reused() -> u32 {
    let mut _0: u32;
    let mut _1: u32;
    let mut _4: &u32;
    bb0: {
        StorageLive(_1);
        _1 = const 1_u32;
        StorageDead(_1);
        StorageLive(_1);
        _1 = const 2_u32;
        StorageLive(_4);
        _4 = &_1;
        _0 = copy (*_4);
        StorageDead(_4);
        StorageDead(_1);
        return;
    }
}
";
    let out = ub_interp(reused, &[]);
    assert!(
        findings(&out).is_empty(),
        "reviving storage before reading it is the normal shape of generated MIR, not a defect: \
         {out:#?}"
    );
    assert_eq!(
        verdict(&out),
        UbVerdict::ProvedAbsent,
        "branchless and fully modelled, so this one is genuinely provable: {out:#?}"
    );
}

/// Findings carry the function they belong to, and a text holding two functions reports against the
/// right one. `memory_model` refuses more than one function because choosing would be a guess; there
/// is nothing to choose here, so both are walked and only the broken one is named.
#[test]
fn two_functions_in_one_text_report_against_the_one_that_is_broken() {
    let both = alloc::format!("{USE_AFTER_FREE}{REPAIRED}");
    // The repaired copy has the same name, so give the second one a different one to tell them apart.
    let both = both.replacen("fn broken() -> u32 {\n    let mut _0: u32;\n    let mut _1: u32;\n    let mut _4: &u32;\n    bb0: {\n        StorageLive(_1);\n        _1 = const 7_u32;\n        StorageLive(_4);\n        _4 = &_1;\n        _0 = copy (*_4);", "fn sound() -> u32 {\n    let mut _0: u32;\n    let mut _1: u32;\n    let mut _4: &u32;\n    bb0: {\n        StorageLive(_1);\n        _1 = const 7_u32;\n        StorageLive(_4);\n        _4 = &_1;\n        _0 = copy (*_4);", 1);
    let out = ub_interp(&both, &[]);
    let f = findings(&out);
    assert_eq!(f.len(), 1, "only one of the two functions is broken: {out:#?}");
    assert_eq!(
        f[0].function(),
        "broken",
        "the finding must name the function it is about, or a report over a whole crate is \
         unactionable: {out:#?}"
    );
    assert_eq!(f[0].label(), "use-after-free");
}

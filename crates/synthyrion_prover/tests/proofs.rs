// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs for the driver, where a verdict acquires its polarity and a session acquires its
//! arithmetic.
//!
//! # What the driver can get wrong that the layers below cannot
//!
//! `synthyrion_prover` computes nothing. It asks `synthyrion_vcompile` a question and translates the answer, and
//! every defect available to it is a **translation** defect:
//!
//! * the polarity inverts, and "no path to a panic" is reported as "a panic was found" or vice versa;
//! * an `Unknown` is folded into a verdict, so a limit that was hit becomes a fact that was
//!   established;
//! * a session's arithmetic loses a check, so a run reports fewer problems than it found;
//! * the check that ran is not the check that was asked for.
//!
//! None of those crashes and none produces a wrong number. Each produces a **confident sentence about
//! something other than what was asked**, which is the one failure mode a verifier cannot survive.
//!
//! # The reference, and why it is not the implementation restated
//!
//! [`reachable_from`] is a breadth-first search written in this file over `Terminator::successors`.
//! The expected verdict for every generated graph is derived from it — from the shape of the graph,
//! not from what `synthyrion_vcompile` said about the graph. Comparing the driver to the layer it drives
//! would prove they agree, which they do by construction.
//!
//! # What these proofs do NOT establish
//!
//! * **Nothing about feasibility.** `Possible` stays a candidate; these proofs only pin which
//!   candidate is reported and that it is never called a proof.
//! * **Nothing about `run`, by default.** The source-reading entry points live behind the `std`
//!   feature, so P9 compiles away under a plain `cargo test -p synthyrion_prover`. It is run explicitly
//!   with `--features std`; a proof that silently does not run is the vacuity trap in person, so it
//!   is called out here rather than left to be discovered.
//! * **Not scale.** Six-block graphs, and the session properties are arithmetic that does not care
//!   about size.

use synthyrion_prover::{Check, Property, Session, Verdict};
use synthyrion_vcompile::{Bound, Target};
use synthyrion_vmir::{parse, Block, BlockId, Cfg, Terminator};
use synthyrion_verify::{for_all_deciding, for_all_in, for_all_in_deciding};

const N: u32 = 6;
const SEEDS: u64 = 300;

fn block(id: BlockId, t: Terminator) -> Block {
    Block { id, statements: Vec::new(), terminator: t }
}

/// Deterministically derive a well-formed CFG from a seed, using a splitmix-style mix so that
/// consecutive seeds are uncorrelated — a weak generator would make a wide sweep explore a narrow
/// set of shapes while looking thorough.
fn cfg_from(seed: u64) -> Cfg {
    let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0xABCD_EF01);
    let mut next = || {
        x ^= x >> 30;
        x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
        x ^= x >> 31;
        x
    };
    let blocks: Vec<Block> = (0..N)
        .map(|i| {
            let t = match next() % 5 {
                0 => Terminator::Return,
                1 => Terminator::Diverge("panic"),
                2 => Terminator::Goto((next() % N as u64) as BlockId),
                3 => Terminator::SwitchInt {
                    on: 1,
                    on_place: synthyrion_vmir::SwitchOn::PlainLocal,
                    targets: vec![(0, (next() % N as u64) as BlockId)],
                    otherwise: (next() % N as u64) as BlockId,
                },
                _ => Terminator::Call {
                    func: String::from("f"),
                    args: vec![Some(1)],
                    dest: Some(2),
                    target: Some((next() % N as u64) as BlockId),
                },
            };
            block(i, t)
        })
        .collect();
    Cfg {
        name: alloc_name(seed),
        params: Vec::new(),
        blocks,
        decls: Vec::new(),
        unparsed: Vec::new(),
    }
}

/// Distinct names per seed, so a session holding several functions can be checked for cross-talk.
fn alloc_name(seed: u64) -> String {
    format!("fn_{seed}")
}

/// THE ORACLE — breadth-first reachability, written here and sharing no code with the encoder or the
/// solver, so a disagreement is evidence rather than a symptom of a mistake made in both places.
fn reachable_from(c: &Cfg, start: BlockId) -> Vec<BlockId> {
    let mut seen: Vec<BlockId> = Vec::new();
    let mut frontier = vec![start];
    while let Some(id) = frontier.pop() {
        if seen.contains(&id) || c.block(id).is_none() {
            continue;
        }
        seen.push(id);
        if let Some(b) = c.block(id) {
            frontier.extend(b.terminator.successors());
        }
    }
    seen.sort_unstable();
    seen
}

#[test]
fn proof_p1_panic_freedom_is_never_proven_while_a_traversal_walks_into_a_panic() {
    // The polarity, in the direction that costs something. For panic-freedom, UNREACHABLE is the
    // good news, and getting the inversion backwards here would report every function with a panic
    // as safe — silently, because the number of checks and the shape of the report are unchanged.
    let v = for_all_in(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        let live = reachable_from(&c, 0);
        let panic_is_live = c
            .blocks
            .iter()
            .any(|b| b.terminator.is_divergent() && live.contains(&b.id));
        match Check::run(&c, Property::PanicFree, Bound::default(), Target::UNSTATED).verdict {
            Verdict::Proven => !panic_is_live,
            _ => true,
        }
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P1 FAILED — a function was reported panic-free while a plain traversal reaches a divergent \
         block: {v:?}"
    );

    // Both outcomes must occur across the sweep. A run in which nothing was ever proven satisfies P1
    // without testing it.
    let proven = (0..=SEEDS)
        .filter(|&s| Check::run(&cfg_from(s), Property::PanicFree, Bound::default(), Target::UNSTATED).verdict.is_proof())
        .count();
    assert!(
        proven > 20 && proven < SEEDS as usize - 20,
        "{proven} of {SEEDS} proven — one branch of P1 is barely exercised"
    );
}

#[test]
fn proof_p2_dead_block_detection_matches_an_independent_traversal_exactly() {
    // Unlike panic-freedom, this one admits an EXACT reference: a block is dead iff the traversal
    // never arrives at it. So the property is an equality rather than an implication, and it catches
    // under-reporting — a driver that lost a dead block would report a cleaner crate than it has.
    let v = for_all_in(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        let live = reachable_from(&c, 0);
        let all_live = (0..N).all(|b| live.contains(&b));
        match Check::run(&c, Property::NoDeadBlocks, Bound::default(), Target::UNSTATED).verdict {
            Verdict::Proven => all_live,
            // The detail is what a reader acts on, so it must name the blocks the traversal agrees
            // are dead — reporting the right verdict with the wrong list sends someone to the wrong
            // function.
            Verdict::Possible { detail } => {
                !all_live && (0..N).filter(|b| !live.contains(b)).all(|b| detail.contains(&format!("{b}")))
            }
            // A trustworthy graph gives no reason for an undecided answer here.
            Verdict::Unknown { .. } => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "P2 failed — dead-block detection disagrees with a traversal: {v:?}");
}

#[test]
fn proof_p3_no_property_returns_a_verdict_from_a_function_the_parser_did_not_finish() {
    // A partially-parsed CFG has FEWER paths, and fewer paths are easier to refute — so a parse
    // failure presents itself as a stronger proof. Nothing above re-derives the graph, so this is
    // the last place it can be refused.
    //
    // A garbage line is injected at every position of a good dump, and every property is asked.
    const GOOD: &str = r#"
fn clamp(_1: i32) -> i32 {
    let mut _0: i32;
    bb0: {
        _2 = Lt(copy _1, const 0_i32);
        switchInt(move _2) -> [0: bb2, otherwise: bb1];
    }
    bb1: {
        _0 = const 0_i32;
        goto -> bb3;
    }
    bb2: {
        _0 = copy _1;
        goto -> bb3;
    }
    bb3: {
        return;
    }
}
"#;
    let lines: Vec<&str> = GOOD.lines().collect();
    let v = for_all_in_deciding(0, lines.len() as u64 - 1, |i| {
        let mut junked = lines.clone();
        junked.insert(i as usize, "    _9 = SomeUnrecognisedRvalue(%%%);");
        let cfgs = parse(&junked.join("\n"));
        // The skip is DECLARED to the engine rather than returned as a pass. An injection the parser
        // understood after all hides nothing, so there is no property to check — and an injection
        // position at which that is true of EVERY cfg contributed nothing at all, which the enumerated
        // count could not distinguish from work.
        if cfgs.iter().all(|c| c.is_trustworthy()) {
            return None;
        }
        // The inner skip is declared too: a cfg the parser understood after all hides nothing, so no
        // property is owed on it. Counted as a pass it was identical to a cfg that really was forced
        // to answer `Unknown` on all three properties.
        let inner = for_all_deciding(cfgs.iter(), |c| {
            (!c.is_trustworthy()).then(|| {
                [Property::PanicFree, Property::NoDeadBlocks, Property::Unreachable(1)]
                    .into_iter()
                    .all(|p| {
                        matches!(Check::run(c, p, Bound::default(), Target::UNSTATED).verdict, Verdict::Unknown { .. })
                    })
            })
        });
        Some(inner.is_proven_nonvacuous())
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P3 FAILED — a property returned a verdict from an untrustworthy CFG: {v:?}"
    );

    // The base dump must be trustworthy and provable, or P3 passes because nothing was ever provable.
    let good = parse(GOOD);
    assert!(good[0].is_trustworthy());
    assert!(Check::run(&good[0], Property::PanicFree, Bound::default(), Target::UNSTATED).verdict.is_proof());
}

#[test]
fn proof_p4_undecided_is_never_a_proof_and_always_needs_a_human() {
    // `Unknown` exists so a limit that was hit cannot masquerade as a fact that was established.
    // Collapsing it into either verdict is a one-line change, so it is asserted rather than trusted.
    //
    // The partition is exhaustive and total across every generated graph and property: a verdict is
    // a proof or it needs attention, never both and never neither. A verdict that were neither would
    // vanish from the report entirely.
    let v = for_all_in(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        [Property::PanicFree, Property::NoDeadBlocks, Property::Unreachable(2)]
            .into_iter()
            .all(|p| {
                let verdict = Check::run(&c, p, Bound::default(), Target::UNSTATED).verdict;
                let proof = verdict.is_proof();
                let attention = verdict.needs_attention();
                proof != attention
                    && (!matches!(verdict, Verdict::Unknown { .. }) || !proof)
                    && (!matches!(verdict, Verdict::Possible { .. }) || !proof)
            })
    });
    assert!(v.is_proven_nonvacuous(), "P4 failed — a verdict escaped the proof/attention partition: {v:?}");

    assert!(!Verdict::Unknown { reason: String::from("limit") }.is_proof());
    assert!(Verdict::Unknown { reason: String::from("limit") }.needs_attention());
    assert!(!Verdict::Possible { detail: String::from("path") }.is_proof());
    assert!(Verdict::Proven.is_proof() && !Verdict::Proven.needs_attention());
}

#[test]
fn proof_p5_a_session_never_loses_a_check_and_never_double_counts_one() {
    // The report's arithmetic. A session that lost a check would report fewer problems than it
    // found, which is the same defect as a scanner that skips a file — and the totals would still
    // add up, because they would be computed from the shrunken list.
    let v = for_all_in(1, 60, |n| {
        let cfgs: Vec<Cfg> = (0..n).map(cfg_from).collect();
        let mut s = Session::new(Bound::default());
        let added = s.check_everything(&cfgs);
        // Two properties per function, every function, nothing merged.
        added == cfgs.len() * 2
            && s.checks.len() == added
            // The partition holds over the whole session, so no check is invisible in the totals.
            && s.proven() + s.needing_attention().len() == s.checks.len()
            // ...and every function is represented, so nothing was filtered out on the way in.
            && cfgs.iter().all(|c| s.checks.iter().filter(|k| k.function == c.name).count() == 2)
    });
    assert!(v.is_proven_nonvacuous(), "P5 failed — a session lost or duplicated a check: {v:?}");
}

#[test]
fn proof_p6_running_one_check_alone_gives_the_same_verdict_as_running_all_of_them() {
    // the owner's requirement, mechanically: what is necessary at any given time is not necessarily
    // everything. That is only usable if a subset run and a full run AGREE — otherwise the answer
    // depends on what else you happened to ask, and a fast local check could contradict CI.
    //
    // This also catches state leaking between checks, which is the failure a shared session invites.
    let v = for_all_in(0, SEEDS, |seed| {
        let cfgs: Vec<Cfg> = (seed..seed + 3).map(cfg_from).collect();
        let mut all = Session::new(Bound::default());
        all.check_everything(&cfgs);
        cfgs.iter().all(|c| {
            [Property::PanicFree, Property::NoDeadBlocks].into_iter().all(|p| {
                let alone = Check::run(c, p, Bound::default(), Target::UNSTATED);
                let mut solo = Session::new(Bound::default());
                let in_session = solo.check(c, p).clone();
                let in_crowd = all
                    .checks
                    .iter()
                    .find(|k| k.function == c.name && k.property == p)
                    .expect("check_everything covers both properties of every function");
                alone == in_session && &alone == in_crowd
            })
        })
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P6 failed — a check's verdict depends on what else was run alongside it: {v:?}"
    );
}

#[test]
fn proof_p7_a_session_that_checked_nothing_is_never_green() {
    // The most likely way a verifier silently stops working: a filter that matches nothing, and a
    // run that established nothing reporting success. `all_proven` over an empty list is `true` for
    // the same reason `Proven { cases: 0 }` is — which is exactly the vacuity this suite refuses.
    let empty = Session::new(Bound::default());
    assert!(!empty.all_proven(), "an empty session must not be green");
    assert!(empty.summary().contains("nothing was established"), "{}", empty.summary());
    assert_eq!(empty.proven(), 0);

    // And on non-empty sessions, `all_proven` really is the conjunction — asserted over generated
    // sessions rather than assumed, because the empty-guard is the kind of clause a refactor drops.
    let v = for_all_in(1, 60, |n| {
        let cfgs: Vec<Cfg> = (0..n).map(cfg_from).collect();
        let mut s = Session::new(Bound::default());
        s.check_everything(&cfgs);
        !s.checks.is_empty()
            && s.all_proven() == s.checks.iter().all(|c| c.verdict.is_proof())
            && s.all_proven() == (s.needing_attention().is_empty())
    });
    assert!(v.is_proven_nonvacuous(), "P7 failed: {v:?}");

    // A session with at least one non-proof must never read as green, and the sweep must contain
    // one — otherwise P7's interesting case never occurred.
    let mut mixed = Session::new(Bound::default());
    mixed.check_everything(&(0..60).map(cfg_from).collect::<Vec<_>>());
    assert!(!mixed.needing_attention().is_empty(), "the generator produced no failing check");
    assert!(!mixed.all_proven());
}

#[test]
fn proof_p8_the_summary_reports_undecided_separately_from_unproven() {
    // Folding `Unknown` into "not proven" hides whether the CHECKER failed or the PROGRAM did, and
    // those need opposite responses: one is a bound to raise, the other is a bug to fix. A summary
    // that cannot tell them apart trains its reader to treat both as noise.
    //
    // Built from a mixture of trustworthy graphs (which decide) and truncated ones (which cannot),
    // so both counts are non-zero by construction rather than by luck.
    let truncated = &parse("fn broken() -> () {\n    bb0: {\n        goto -> bb1;\n")[0];
    assert!(!truncated.is_trustworthy(), "precondition: this dump really is truncated");

    let v = for_all_in(1, 40, |n| {
        let mut cfgs: Vec<Cfg> = (0..n).map(cfg_from).collect();
        cfgs.push(truncated.clone());
        let mut s = Session::new(Bound::default());
        s.check_everything(&cfgs);
        let undecided = s
            .checks
            .iter()
            .filter(|c| matches!(c.verdict, Verdict::Unknown { .. }))
            .count();
        // At least the truncated function's two checks are undecided...
        undecided >= 2
            // ...the summary states that count rather than absorbing it...
            && s.summary().contains(&format!("({undecided} undecided)"))
            // ...and undecided checks are counted as needing attention, not as passes.
            && s.needing_attention().len() >= undecided
            && s.proven() + s.needing_attention().len() == s.checks.len()
    });
    assert!(v.is_proven_nonvacuous(), "P8 failed — the summary conflates undecided with unproven: {v:?}");
}

/// P9 lives behind the `std` feature because the entry points it proves do.
///
/// **It therefore does not run under a plain `cargo test -p synthyrion_prover`** — which is the vacuity
/// trap in its purest form, a proof that is green because it was never compiled. Run it with
/// `cargo test -p synthyrion_prover --features std`.
#[cfg(feature = "std")]
mod with_a_toolchain {
    use super::*;
    use synthyrion_prover::run::check_source;

    /// Two functions whose names are suffixes of nothing and prefixes of nothing, plus a pair where
    /// one name ENDS WITH the other — `helper` and `my_helper`. That pair is the whole point: a
    /// suffix match intended for module paths (`module::helper` matched by `helper`) also matches an
    /// unrelated function whose name merely ends the same way.
    const TWO: &str = "fn my_helper(_1: i32) -> i32 {\n    bb0: {\n        unreachable;\n    }\n}\n\
fn helper(_1: i32) -> i32 {\n    bb0: {\n        return;\n    }\n}\n\
fn mod::helper(_1: i32) -> i32 {\n    bb0: {\n        return;\n    }\n}\n";

    #[test]
    fn proof_p9_a_check_answers_about_the_function_that_was_asked_for() {
        // The substitution defect: you ask whether `helper` is panic-free, a DIFFERENT function is
        // checked, and its verdict comes back. Nothing errors, the report names a function, and the
        // sentence is confidently about something nobody asked about.
        //
        // Here `my_helper` is declared first and diverges; `helper` returns cleanly. A search that
        // accepts any name ending in `helper` finds `my_helper` first and reports a reachable panic
        // for a function that has none — or, with the two swapped, proves a panicking function safe.
        let got = check_source(TWO, "helper", Property::PanicFree, Bound::default(), Target::UNSTATED)
            .expect("`helper` is present in the dump");
        assert_eq!(
            got.function, "helper",
            "P9 FAILED — asked about `helper`, got a check for `{}`. A caller reads the verdict as an \
             answer about the function it named.",
            got.function
        );
        assert!(got.verdict.is_proof(), "`helper` returns cleanly and has nothing to reach");

        // A path-qualified name must still be findable by its last segment — that is the behaviour
        // the suffix match existed for, and removing it entirely would be a different regression.
        let qualified = check_source(TWO, "mod::helper", Property::PanicFree, Bound::default(), Target::UNSTATED);
        assert!(qualified.is_some(), "an exactly-named function must be findable");

        // And a name matching nothing is None — "no such function" is a question that was never
        // asked, which is not the same as one that was answered badly.
        assert!(check_source(TWO, "absent", Property::PanicFree, Bound::default(), Target::UNSTATED).is_none());
    }
}

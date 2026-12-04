// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs for the CFG-to-CNF encoder, judged against an independent graph traversal.
//!
//! # What this layer can get wrong, and which direction is fatal
//!
//! `synthyrion_vcompile` turns "can control reach block T" into clauses. The encoding is an
//! **over-approximation** — branch conditions are not modelled — and over-approximation is sound in
//! exactly one direction:
//!
//! ```text
//!   UNSAT -> Unreachable    a genuine proof; the real program's paths are a subset of these
//!   SAT   -> Possible       a candidate; feasibility depends on data this layer does not model
//! ```
//!
//! A wrong `Possible` costs a reader an afternoon. A wrong `Unreachable` is a **false proof of
//! panic-freedom**, and nothing above re-derives the graph, so nothing above can catch it. Every
//! property below is aimed at that one direction.
//!
//! # The oracle, and why it is a different algorithm
//!
//! [`reachable_from`] is a breadth-first search written in this file over `Terminator::successors`.
//! It shares no code with the SAT encoding: no variables, no clauses, no solver. Comparing the
//! encoder to a second copy of the encoder would prove self-consistency, which is not the question.
//!
//! # What these proofs do NOT establish
//!
//! * **Not exactness.** P2 demonstrates, with a counted witness set, that the encoding reports
//!   `Possible` for blocks the traversal cannot reach at all — a disconnected cycle satisfies the
//!   clauses. That gap is by design and is measured here rather than assumed away.
//! * **Not feasibility.** Nothing here says a `Possible` path can actually be taken; the data that
//!   would decide is an unlowered rvalue string one crate down.
//! * **Not scale.** Six-block graphs. A defect that only appears at industrial size is out of reach,
//!   and soundness defects live in the clause shapes rather than in the size.
//! * **Not the parser.** P5 is the only property that runs real MIR text through `synthyrion_vmir`; the
//!   rest build graphs directly, so a parser bug would not be caught here.

use synthyrion_vcompile::{can_reach, lower, panic_free, Bound, Reachability};
use synthyrion_vmir::{parse, Block, BlockId, Cfg, Terminator};
use synthyrion_verify::{for_all_deciding, for_all_in, for_all_in_deciding};

/// Blocks per generated graph. Six is small enough that the truth table behind each solve is
/// trivial and large enough to contain a branch, a join, a cycle and an unreachable component at
/// the same time — which is where the interesting disagreements live.
const N: u32 = 6;

/// Seeds swept. 400 graphs times 6 targets is 2,400 independent reachability questions, each
/// cross-checked against the traversal.
const SEEDS: u64 = 400;

fn block(id: BlockId, t: Terminator) -> Block {
    Block { id, statements: Vec::new(), terminator: t }
}

/// Deterministically derive a well-formed CFG from a seed.
///
/// A splitmix-style mix rather than a linear step: consecutive seeds from a weak generator produce
/// correlated graphs, which would make an exhaustive sweep over seeds look thorough while exploring
/// a handful of shapes.
///
/// Every successor is taken modulo `N`, so `edges_resolve()` holds by construction and `lower` is
/// exercised on the accepting path. The refusing path is P4's job, and mixing the two would leave
/// P1 unable to tell "proven unreachable" from "refused to encode".
fn cfg_from(seed: u64) -> Cfg {
    let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x1234_5678);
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
        name: String::from("generated"),
        params: Vec::new(),
        blocks,
        decls: Vec::new(),
        unparsed: Vec::new(),
    }
}

/// THE ORACLE — breadth-first reachability, written here rather than reused.
///
/// Deliberately naive and obviously correct by inspection: start at `start`, follow every successor,
/// stop when nothing new appears. No variables, no clauses, no solver — so a disagreement with the
/// encoder is evidence about the encoder rather than about a shared mistake.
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

/// Whether `s` can be re-entered in one or more steps — i.e. `s` lies on a cycle.
///
/// Computed from the successors of `s` rather than from `s` itself, which is what makes it "at least
/// one step" and therefore able to see a self-loop as a cycle.
fn on_a_cycle(c: &Cfg, s: BlockId) -> bool {
    let Some(b) = c.block(s) else { return false };
    b.terminator
        .successors()
        .iter()
        .any(|&n| n == s || reachable_from(c, n).contains(&s))
}

#[test]
fn proof_p1_unreachable_is_never_claimed_for_a_block_the_traversal_can_reach() {
    // **THE property.** `Unreachable` is the only verdict this crate calls a proof, and a wrong one
    // is a false proof of panic-freedom that nothing downstream re-derives. Checked against a
    // breadth-first search that shares no code with the encoding.
    //
    // Both targets and seeds are swept, so the domain is every block of every generated graph.
    let v = for_all_in(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        let live = reachable_from(&c, 0);
        (0..N).all(|t| match can_reach(&c, t, Bound::default()) {
            Reachability::Unreachable => !live.contains(&t),
            _ => true,
        })
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P1 FAILED — the encoder proved a block unreachable that a plain traversal reaches. Every \
         panic-freedom proof built on this encoding is void: {v:?}"
    );

    // Non-vacuity of the interesting branch. P1 holds trivially for a run in which nothing was ever
    // proven unreachable, so the count of actual proofs is asserted — a property whose interesting
    // case never occurred is the vacuity trap wearing a different hat.
    let proofs = (0..=SEEDS)
        .map(|s| {
            let c = cfg_from(s);
            (0..N)
                .filter(|&t| matches!(can_reach(&c, t, Bound::default()), Reachability::Unreachable))
                .count()
        })
        .sum::<usize>();
    assert!(
        proofs > 100,
        "only {proofs} unreachability proofs across {SEEDS} graphs — P1 barely exercised"
    );
}

#[test]
fn proof_p2_the_over_approximation_is_measured_rather_than_assumed_away() {
    // The gap in the OTHER direction, stated as a number instead of a caveat. The clauses say
    // "reaching a block implies reaching a successor" and "reaching a non-entry block implies
    // reaching a predecessor" — which a disconnected cycle satisfies, because each of its blocks
    // vouches for the next. So a component the traversal cannot enter is still `Possible`.
    //
    // This is sound (it never claims a proof it has not got) and it is the reason the variant is
    // named `Possible` rather than `Reachable`. Counted here so that if a later change made the
    // encoding exact, this proof fails and someone has to decide deliberately whether the extra
    // precision is real or is an under-approximation — which would be the unsound direction.
    let mut gap = 0usize;
    let v = for_all_in(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        let live = reachable_from(&c, 0);
        (0..N).all(|t| match can_reach(&c, t, Bound::default()) {
            // A candidate for a block the traversal cannot reach is the over-approximation showing.
            // Permitted, and only permitted because `Possible` is not a proof.
            Reachability::Possible { .. } => true,
            Reachability::Unreachable => !live.contains(&t),
            Reachability::Unknown { .. } => true,
        })
    });
    assert!(v.is_proven_nonvacuous(), "P2 failed: {v:?}");

    for seed in 0..=SEEDS {
        let c = cfg_from(seed);
        let live = reachable_from(&c, 0);
        for t in 0..N {
            if !live.contains(&t)
                && matches!(can_reach(&c, t, Bound::default()), Reachability::Possible { .. })
            {
                gap += 1;
            }
        }
    }
    assert!(
        gap > 0,
        "the over-approximation gap was never observed, so P2 proves nothing about it — either the \
         generator stopped producing disconnected components or the encoding changed"
    );

    // And whatever else it is, a candidate must never present itself as a proof.
    assert!(!Reachability::Possible { path: vec![0] }.is_proof());
    assert!(!Reachability::Unknown { reason: String::from("x") }.is_proof());
    assert!(Reachability::Unreachable.is_proof());
}

#[test]
fn proof_p3_an_exceeded_unwind_bound_can_never_produce_a_proof() {
    // The unwinding assertion, which is how a bounded model checker stays honest. Unroll a loop
    // twice when it runs eleven times and the checker examines a prefix of the program, finds
    // nothing, and reports SUCCESS — having never looked at the iteration that breaks.
    //
    // Swept over four bounds INCLUDING zero, because zero is where every loop exceeds and therefore
    // where the property is under the most pressure.
    let v = for_all_in_deciding(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        // The decline is DECLARED: a seed for which no bound in the sweep produced an exceeded
        // lowering exercised the property zero times, and the enumerated count could not say so. The
        // hand-written non-vacuity census below counts the same thing across the whole sweep; this
        // makes it structural and per-input.
        if !(0..=3u32).any(|unwind| lower(&c, Bound { unwind }).is_ok_and(|l| l.unwind_exceeded)) {
            return None;
        }
        // The inner sweep goes through the engine as well. A bound whose lowering failed, or whose
        // lowering did not exceed, has nothing to say — but as bare `return true`s inside `.all()`
        // those two skips were indistinguishable from a bound that was checked, and a seed for which
        // only one of the four bounds exceeded looked identical to one where all four did.
        let inner = for_all_deciding(0..=3u32, |&unwind| {
            let bound = Bound { unwind };
            let l = lower(&c, bound).ok()?;
            if !l.unwind_exceeded {
                return None;
            }
            // An unsound lowering must never yield the one verdict that counts as evidence.
            Some(!l.is_sound() && (0..N).all(|t| !can_reach(&c, t, bound).is_proof()))
        });
        // The outer decline above established that SOME bound exceeded, so the inner sweep must have
        // decided at least one. Asserting it makes the outer guard and the inner sweep agree by
        // construction rather than by the reader believing they do.
        Some(inner.is_proven_nonvacuous())
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P3 FAILED — a lowering whose unwind bound was exceeded still produced a proof. The checker \
         examined a prefix of a loop and called it the program: {v:?}"
    );

    // Non-vacuity: the exceeded path has to actually be taken, or P3 is a proof about nothing.
    let exceeded = (0..=SEEDS)
        .filter(|&s| {
            lower(&cfg_from(s), Bound { unwind: 0 }).is_ok_and(|l| l.unwind_exceeded)
        })
        .count();
    assert!(exceeded > 50, "only {exceeded} of {SEEDS} graphs exceeded a zero bound — P3 barely exercised");
}

#[test]
fn proof_p4_a_graph_missing_a_block_is_refused_rather_than_encoded() {
    // THE truncation case, one crate down from where it is detected. A terminator naming a block
    // that is not in the graph means the graph is missing a block, so the program has a path the
    // encoding does not — and FEWER paths make unreachability EASIER to prove. A truncated graph
    // therefore presents itself as a stronger proof than an intact one.
    //
    // From `N`, not from 0: blocks 0..N exist in this graph, so a `Goto` into that range resolves
    // perfectly well and would refute a property that is not actually false.
    let v = for_all_in(N as u64, 200, |missing| {
        let mut blocks: Vec<Block> = (0..N).map(|i| block(i, Terminator::Return)).collect();
        blocks[0] = block(0, Terminator::Goto(missing as BlockId));
        let c = Cfg {
            name: String::from("dangling"),
            params: Vec::new(),
            blocks,
            decls: Vec::new(),
            unparsed: Vec::new(),
        };
        // The graph reports the problem...
        !c.edges_resolve()
            // ...the encoder refuses to encode it rather than encoding a graph with a hole...
            && lower(&c, Bound::default()).is_err()
            // ...and no target, including ones that plainly exist, gets a verdict from it.
            && (0..N).all(|t| !can_reach(&c, t, Bound::default()).is_proof())
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P4 FAILED — a CFG with a dangling edge was encoded. The missing block's paths are absent, \
         and their absence would be reported as a proof: {v:?}"
    );
}

#[test]
fn proof_p5_a_partially_parsed_function_can_never_be_proven_panic_free() {
    // The worst bug this pipeline can have, and it was live once: a truncated dump parses with NO
    // divergent blocks — because the blocks containing them were never read — so the "nothing to
    // reach" shortcut fired and reported PROVEN PANIC-FREE. A parse failure became a safety proof.
    //
    // A garbage line is injected at every line position of a good dump. Wherever it lands, either
    // the parser understood it after all, or the CFG is untrustworthy and NO verdict may follow.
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
        // Declared to the engine rather than returned as a pass: an injection position where every
        // cfg came back trustworthy hid nothing, so nothing was checked there.
        if cfgs.iter().all(|c| c.is_trustworthy()) {
            return None;
        }
        // Declared inner sweep: a cfg the parser understood after all lost nothing, so there is no
        // claim to check on it. As a bare `true` it was counted the same as an untrustworthy cfg that
        // was actually forced to decline every property.
        let inner = for_all_deciding(cfgs.iter(), |c| {
            (!c.is_trustworthy()).then(|| {
                // Untrustworthy: every property must decline, panic-freedom above all.
                !panic_free(c, Bound::default()).is_proof()
                    && (0..8).all(|t| !can_reach(c, t, Bound::default()).is_proof())
            })
        });
        Some(inner.is_proven_nonvacuous())
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P5 FAILED — a function the parser did not fully understand was proven panic-free: {v:?}"
    );

    // ...and the base dump really is trustworthy and really is proven, or P5 passes by nothing ever
    // being provable in the first place.
    let good = parse(GOOD);
    assert!(good[0].is_trustworthy(), "unparsed={:?}", good[0].unparsed);
    assert!(panic_free(&good[0], Bound::default()).is_proof(), "clamp has no panic to reach");
}

#[test]
fn proof_p6_panic_freedom_agrees_with_an_independent_search_for_a_divergence() {
    // Panic-freedom is one query — "can control reach any divergent block" — and this checks the
    // whole composition, not the pieces: the target list, the loop over targets, and the rule that
    // the FIRST non-proof answer decides. Continuing past one would let a later `Unreachable`
    // overwrite an earlier `Unknown` and manufacture a proof out of a gap.
    //
    // The reference is computed from the traversal: the set of blocks whose terminator diverges,
    // intersected with the set the traversal reaches.
    let v = for_all_in(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        let live = reachable_from(&c, 0);
        let reachable_panic = c
            .blocks
            .iter()
            .any(|b| b.terminator.is_divergent() && live.contains(&b.id));
        match panic_free(&c, Bound::default()) {
            // A proof of panic-freedom is only allowed when the traversal agrees no divergence is
            // reachable. This is the direction that matters.
            Reachability::Unreachable => !reachable_panic,
            _ => true,
        }
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P6 FAILED — a function was proven panic-free while a plain traversal walks into a panic: {v:?}"
    );

    // Both outcomes must occur, or the sweep is only testing one of them.
    let (mut proven, mut not) = (0usize, 0usize);
    for s in 0..=SEEDS {
        if panic_free(&cfg_from(s), Bound::default()).is_proof() {
            proven += 1;
        } else {
            not += 1;
        }
    }
    assert!(proven > 20 && not > 20, "{proven} proven / {not} not — one branch is barely exercised");
}

#[test]
fn proof_p7_every_reported_loop_head_is_genuinely_on_a_cycle() {
    // Loop detection decides whether the unwinding assertion fires, so a phantom loop makes the
    // checker refuse to prove sound programs, and a missed loop lets it prove unsound ones. The
    // second is the dangerous half.
    //
    // Checked both ways against [`on_a_cycle`], which is written from the traversal and knows
    // nothing about depth-first search or back edges:
    //
    // * soundness — every head reported really can be re-entered;
    // * non-blindness — a graph with any reachable cycle reports at least one head. Deliberately
    //   NOT "reports exactly the right head": the depth-first search cuts at the first repeat on a
    //   path, so which member of an entangled pair of cycles it names is an implementation detail,
    //   and asserting one would be asserting the implementation rather than the property.
    let v = for_all_in(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        let Ok(l) = lower(&c, Bound { unwind: 64 }) else { return true };
        let live = reachable_from(&c, 0);
        let cyclic = live.iter().any(|&s| on_a_cycle(&c, s));
        l.loops.iter().all(|&h| on_a_cycle(&c, h)) && (!cyclic || !l.loops.is_empty())
    });
    assert!(v.is_proven_nonvacuous(), "P7 failed — loop detection disagrees with the traversal: {v:?}");

    // An acyclic graph must report no loops at all, and must therefore be soundly encodable at ANY
    // bound including zero — otherwise every straight-line function would be undecidable.
    let straight = Cfg {
        name: String::from("straight"),
        params: Vec::new(),
        blocks: (0..N)
            .map(|i| {
                if i + 1 < N {
                    block(i, Terminator::Goto(i + 1))
                } else {
                    block(i, Terminator::Return)
                }
            })
            .collect(),
        decls: Vec::new(),
        unparsed: Vec::new(),
    };
    let l = lower(&straight, Bound { unwind: 0 }).expect("a straight line must encode");
    assert!(l.loops.is_empty(), "no cycle, no loop heads: {:?}", l.loops);
    assert!(l.is_sound(), "an acyclic graph needs no unrolling, so no bound can be exceeded");
}

#[test]
fn proof_p8_raising_the_bound_never_takes_a_proof_away() {
    // A bound is a limit on the CHECKER, not a fact about the program, so relaxing it must only ever
    // let more be established. If a larger bound could withdraw a proof, "verified" would depend on
    // a knob, and the honest response to any result would be to try every setting.
    //
    // Two halves, both compared across every adjacent pair of bounds:
    //   * an exceedance at a larger bound implies an exceedance at every smaller one;
    //   * a target proven unreachable at a smaller bound stays proven at a larger one.
    let v = for_all_in(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        (0..=6u32).all(|b| {
            let (lo, hi) = (Bound { unwind: b }, Bound { unwind: b + 1 });
            let (Ok(a), Ok(z)) = (lower(&c, lo), lower(&c, hi)) else { return true };
            if z.unwind_exceeded && !a.unwind_exceeded {
                return false; // a larger bound invented an exceedance
            }
            (0..N).all(|t| !can_reach(&c, t, lo).is_proof() || can_reach(&c, t, hi).is_proof())
        })
    });
    assert!(v.is_proven_nonvacuous(), "P8 failed — a larger unwind bound withdrew a proof: {v:?}");

    // And the encoder is deterministic: the same graph and bound give the same answer every time, or
    // a CI failure that does not reproduce locally is a failure nobody fixes.
    let w = for_all_in(0, SEEDS, |seed| {
        let c = cfg_from(seed);
        (0..N).all(|t| can_reach(&c, t, Bound::default()) == can_reach(&c, t, Bound::default()))
    });
    assert!(w.is_proven_nonvacuous(), "P8 failed — the encoder is not deterministic: {w:?}");
}

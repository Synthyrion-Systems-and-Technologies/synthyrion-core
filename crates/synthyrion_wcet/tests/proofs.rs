// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — exhaustive PROOFS of the WCET bound, via `synthyrion_verify`.
//!
//! # The oracle ENUMERATES PATHS; the implementation contracts cycles and relaxes a DP
//!
//! `analyse` never walks a path. It builds a reachability closure, collapses cycles into components,
//! weights each component, and relaxes a longest-path DP over the condensation. The referee below does
//! the opposite and the obvious: it **walks every path from the entry and adds up the costs**, which is
//! hopeless for real graphs and exactly right for a 4-block one. Nothing is shared between them.
//!
//! The direction of the comparison is the whole point. For acyclic graphs the two must be **equal** —
//! an over-approximation that is loose on straight-line code is useless. Once a loop exists the
//! requirement weakens to `reported >= any real path`, and it is stated as an inequality rather than
//! quietly relaxed to equality, because a WCET that is sometimes too small certifies a schedule that
//! misses its deadlines.
//!
//!   P1 EXACT ON ACYCLIC GRAPHS — over all 64 DAG wirings x 3 cost assignments, the bound equals the
//!      enumerated longest path. Not "close to": equal.
//!   P2 SOUND UNDER LOOPS — over every cyclic graph with a declared bound, no enumerated execution
//!      respecting that bound costs more than the reported number.
//!   P3 AN UNBOUNDED LOOP NEVER GETS A NUMBER — over every cyclic graph with NO declared bound, the
//!      answer is `Unbounded`. A guess here is a guess the scheduler would believe.
//!   P4 A TRUNCATED GRAPH IS NEVER REWARDED — an edge leaving the graph yields `Unbounded`, never a
//!      smaller number. The trap that makes an incomplete analysis look like a better result.
//!   P5 MONOTONE IN COST — raising any block's cost never lowers the bound. The direction a soundness
//!      bug would violate first.
//!   P6 MONOTONE IN ITERATIONS — raising a declared loop bound never lowers the result.
//!   P7 UNREACHABLE CODE DOES NOT INFLATE — a block the entry cannot reach changes nothing, including
//!      an unreachable UNBOUNDED loop, which must not produce a false refusal.
//!   P8 ADMISSION IS EXACT — `UnderDeclared` exactly when the declared WCET is below the bound, and
//!      `Unverified` whenever there is no bound. Never silently `Sound`.
//!   P9 NOTHING ANALYSED IS NOT A PASS — an empty graph is `Unbounded(NoEntry)`, never `Cycles(0)`.

use synthyrion_verify::{for_all, for_all_in};
use synthyrion_wcet::{admits, analyse, Admission, Block, Bound, Graph, Reason, Report};

const N: usize = 4;

/// Build a 4-block graph. Bits 0..5 are the six forward edges `i->j` for `i<j`; bits 6..9 are the
/// four back-edges `j->i` used only where a cycle is wanted.
fn build(mask: u64, costs: [u64; N], back: bool) -> Graph {
    let mut g = Graph::new("g");
    let mut blocks: Vec<Block> = (0..N).map(|i| Block::new(i as u32, costs[i])).collect();
    let mut bit = 0;
    // The index IS the block id here: `blocks[i].succs.push(j)` writes through one index while using the
// other as a VALUE in the graph being built. An iterator would have to borrow `blocks` mutably and
// still produce `j`, which is the thing that cannot be expressed.
    #[allow(clippy::needless_range_loop)]
    for i in 0..N {
        for j in (i + 1)..N {
            if mask & (1 << bit) != 0 {
                blocks[i].succs.push(j as u32);
            }
            bit += 1;
        }
    }
    if back {
        // One back-edge 3 -> 1, which makes {1,2,3} a cycle whenever 1->2->3 exists.
        blocks[3].succs.push(1);
    }
    for b in blocks {
        g.block(b);
    }
    g
}

// ── the independent oracle: walk every path ──────────────────────────────────────────────────────

/// Longest simple path cost from block 0, by enumeration. Only valid on acyclic graphs.
fn longest_path(g: &Graph) -> u64 {
    fn walk(g: &Graph, at: u32, acc: u64) -> u64 {
        let b = g.blocks.iter().find(|b| b.id == at).expect("block");
        let here = acc + b.cost;
        let mut best = here;
        for s in &b.succs {
            let sub = walk(g, *s, here);
            if sub > best {
                best = sub;
            }
        }
        best
    }
    walk(g, 0, 0)
}

/// Every execution of a cyclic graph, bounded by `max_visits` visits per block. Returns the most
/// expensive one found. A different question from the crate's, deliberately: this is what actually
/// happens, and the crate's answer must never be below it.
fn worst_execution(g: &Graph, max_visits: u64) -> u64 {
    fn walk(g: &Graph, at: u32, acc: u64, visits: &mut [u64; N], max: u64) -> u64 {
        let idx = at as usize;
        if visits[idx] >= max {
            return acc;
        }
        visits[idx] += 1;
        let b = g.blocks.iter().find(|b| b.id == at).expect("block");
        let here = acc + b.cost;
        let mut best = here;
        for s in &b.succs {
            let sub = walk(g, *s, here, visits, max);
            if sub > best {
                best = sub;
            }
        }
        visits[idx] -= 1;
        best
    }
    let mut visits = [0u64; N];
    walk(g, 0, 0, &mut visits, max_visits)
}

const COSTS: [[u64; N]; 3] = [[1, 1, 1, 1], [5, 3, 9, 2], [0, 7, 0, 4]];

/// Row `i` is a bitmask of `i`'s successors, built from the same mask layout as [`build`].
fn adjacency(mask: u64, back: bool) -> [u8; N] {
    let mut m = [0u8; N];
    let mut bit = 0;
    // Pairwise over one matrix — `m[i][j]` reads two positions per step, so a single iterator cannot
// supply both coordinates.
    #[allow(clippy::needless_range_loop)]
    for i in 0..N {
        for j in (i + 1)..N {
            if mask & (1 << bit) != 0 {
                m[i] |= 1 << j;
            }
            bit += 1;
        }
    }
    if back {
        m[3] |= 1 << 1;
    }
    m
}

/// Warshall transitive closure — a different construction from the crate's component comparison.
fn closure(mut m: [u8; N]) -> [u8; N] {
    for k in 0..N {
        for i in 0..N {
            if m[i] & (1 << k) != 0 {
                m[i] |= m[k];
            }
        }
    }
    m
}

// ── P1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p1_exact_on_acyclic_graphs() {
    let v = for_all_in(0, 63, |mask| {
        COSTS.iter().all(|c| {
            let g = build(mask, *c, false);
            analyse(&g) == Bound::Cycles(longest_path(&g))
        })
    });
    assert!(v.is_proven_nonvacuous(), "P1 failed: {v:?}");
}

// ── P2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p2_sound_under_loops() {
    // Only masks that actually close a cycle with the 3->1 back-edge are interesting; the rest are
    // covered by P1. `for_all_in` still visits them, and for those the claim degenerates to P1's.
    let v = for_all_in(0, 63, |mask| {
        COSTS.iter().all(|c| {
            for iters in [1u64, 2, 3] {
                let mut g = build(mask, *c, true);
                for id in 0..N as u32 {
                    g.bound(id, iters);
                }
                let Some(reported) = analyse(&g).cycles() else { return false };
                if worst_execution(&g, iters) > reported {
                    return false;
                }
            }
            true
        })
    });
    assert!(v.is_proven_nonvacuous(), "P2 failed: {v:?}");
}

// ── P3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p3_an_unbounded_loop_never_gets_a_number() {
    let v = for_all_in(0, 63, |mask| {
        let g = build(mask, [1, 1, 1, 1], true);
        // Independently: a REACHABLE cycle exists iff some block the entry can reach can reach itself.
        // Computed from a bitmask adjacency and a Warshall closure written here — the crate answers the
        // same question by comparing component membership, which is a different construction entirely.
        let c = closure(adjacency(mask, true));
        let reachable_cycle =
            (0..N).any(|i| (i == 0 || c[0] & (1 << i) != 0) && c[i] & (1 << i) != 0);
        match analyse(&g) {
            Bound::Unbounded(Reason::UnboundedLoop { .. }) => reachable_cycle,
            Bound::Cycles(_) => !reachable_cycle,
            _ => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "P3 failed: {v:?}");
    // Both outcomes must actually occur across the domain, or the property above is satisfied by a
    // constant answer. 63 wires everything, so a cycle exists; 0 wires nothing, so none does.
    assert!(matches!(analyse(&build(63, [1; N], true)), Bound::Unbounded(_)));
    assert!(analyse(&build(0, [1; N], true)).is_bounded());
}

// ── P4 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p4_a_truncated_graph_is_never_rewarded() {
    let v = for_all_in(0, 63, |mask| {
        let mut g = build(mask, [3, 3, 3, 3], false);
        // Add an edge to a block that does not exist — the shape a partial MIR extraction produces.
        g.blocks[0].succs.push(99);
        matches!(analyse(&g), Bound::Unbounded(Reason::MissingBlock { to: 99, .. }))
    });
    assert!(v.is_proven_nonvacuous(), "P4 failed: {v:?}");
    // And the point of it: the truncated graph would otherwise have produced a SMALLER number than
    // the complete one, so silence here reads as a better result.
    let complete = build(0b111111, [3, 3, 3, 3], false);
    assert!(analyse(&complete).is_bounded());
}

// ── P5 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p5_monotone_in_cost() {
    let v = for_all_in(0, 63, |mask| {
        (0..N).all(|k| {
            let base = [2u64; N];
            let mut raised = base;
            raised[k] = 9;
            let a = analyse(&build(mask, base, false)).cycles().unwrap_or(0);
            let b = analyse(&build(mask, raised, false)).cycles().unwrap_or(0);
            b >= a
        })
    });
    assert!(v.is_proven_nonvacuous(), "P5 failed: {v:?}");
}

// ── P6 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p6_monotone_in_iterations() {
    let v = for_all_in(1, 20, |iters| {
        let mk = |k: u64| {
            let mut g = build(0b111111, [1, 2, 3, 4], true);
            for id in 0..N as u32 {
                g.bound(id, k);
            }
            analyse(&g).cycles().unwrap_or(0)
        };
        mk(iters) >= mk(iters - 1)
    });
    assert!(v.is_proven_nonvacuous(), "P6 failed: {v:?}");
}

// ── P7 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p7_unreachable_code_does_not_inflate_or_refuse() {
    // A straight line 0->1, plus an island: two blocks that only reach each other, unboundedly, and
    // that the entry cannot get to.
    let mut g = Graph::new("island");
    g.block(Block::new(0, 10).to(1));
    g.block(Block::new(1, 20));
    g.block(Block::new(2, 1000).to(3));
    g.block(Block::new(3, 1000).to(2));
    assert_eq!(analyse(&g), Bound::Cycles(30), "P7: unreachable blocks must not contribute");

    // And the control: make the island reachable and the answer must change to a refusal.
    let mut reachable = Graph::new("reachable");
    reachable.block(Block::new(0, 10).to(1).to(2));
    reachable.block(Block::new(1, 20));
    reachable.block(Block::new(2, 1000).to(3));
    reachable.block(Block::new(3, 1000).to(2));
    assert!(
        matches!(analyse(&reachable), Bound::Unbounded(Reason::UnboundedLoop { .. })),
        "P7 control: a REACHABLE unbounded loop must refuse"
    );
}

// ── P8 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p8_admission_is_exact() {
    let v = for_all_in(0, 40, |declared| {
        let bounded = Bound::Cycles(20);
        let ok = match admits(declared, &bounded) {
            Admission::Sound { .. } => declared >= 20,
            Admission::UnderDeclared { .. } => declared < 20,
            // `admits` compares one declared number against one bound. It resolves no names and
            // sees no units, so these three cannot arise here — and saying so with `false` rather
            // than a wildcard is what makes the compiler report the next variant somebody adds.
            Admission::Unverified { .. }
            | Admission::Unresolved { .. }
            | Admission::Ambiguous { .. }
            | Admission::UnitMismatch { .. } => false,
        };
        // With no bound at all the answer must be `Unverified` for EVERY declared value — including
        // very large ones, which are the ones most likely to look safe.
        let unbounded = Bound::Unbounded(Reason::NoEntry);
        ok && matches!(admits(declared, &unbounded), Admission::Unverified { .. })
    });
    assert!(v.is_proven_nonvacuous(), "P8 failed: {v:?}");

    // A CONTRADICTION blocks; an ABSENCE OF EVIDENCE does not. `Unverified` is the only absence:
    // the named function was found and has no bound, which is a true and honestly-labelled gap.
    // Everything else here is a claim that is either refuted or unfalsifiable, and an unfalsifiable
    // claim reads as backed on every report it appears in — which is why it must stop a build.
    let cases = [
        Admission::Sound { declared: 5, bound: 4 },
        Admission::UnderDeclared { declared: 3, bound: 4 },
        Admission::Unverified { declared: 3, reason: Reason::NoEntry },
        Admission::Unresolved { declared: 3, function: "nope".into() },
        Admission::Ambiguous { function: "twice".into(), matches: 2 },
        Admission::UnitMismatch { declared_unit: "us".into(), bound_unit: "mir-statement".into() },
    ];
    let v2 = for_all(cases.iter(), |a| {
        let expected = !matches!(a, Admission::Sound { .. } | Admission::Unverified { .. });
        a.blocking() == expected
    });
    assert!(v2.is_proven_nonvacuous(), "P8 blocking failed: {v2:?}");
    // Both outcomes occur, or the property above is satisfied by a constant answer.
    assert!(cases.iter().any(|a| a.blocking()) && cases.iter().any(|a| !a.blocking()));
    // Every variant prints a DISTINCT label. Two different findings sharing one word is how a report
    // stops distinguishing "we checked and it failed" from "we could not check".
    let mut labels: Vec<&str> = cases.iter().map(|a| a.label()).collect();
    labels.sort_unstable();
    let n = labels.len();
    labels.dedup();
    assert_eq!(labels.len(), n, "two admissions share a label");
}

// ── P10 ──────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p10_an_uncosted_call_is_never_silently_free() {
    // The defect this was written after: `analyse` walked `succs` only, and a `Call` terminator's
    // successor is the RETURN block in the same function — so every callee's cost was omitted and the
    // result was an UNDER-approximation wearing the shape of a tight bound. Over the whole wiring
    // domain: a reachable block that calls something uncosted must refuse.
    let v = for_all_in(0, 63, |mask| {
        let mut g = build(mask, [3; N], false);
        g.blocks[0].calls.push(String::from("mystery"));
        matches!(analyse(&g), Bound::Unbounded(Reason::UncostedCall { from: 0, .. }))
    });
    assert!(v.is_proven_nonvacuous(), "P10 failed: {v:?}");

    // And the arithmetic half, which is the part that could pass vacuously: once the cost IS
    // declared, it must actually land in the total. Checked DIFFERENTIALLY — a graph where block k
    // calls a function costing c must bound identically to a graph where block k's own cost is c
    // higher. Those are two separate paths through the implementation (the callee table versus the
    // block weight), so agreement is evidence rather than a restatement.
    let v2 = for_all_in(0, 63, |mask| {
        (0..N).all(|k| {
            for c in [0u64, 1, 17] {
                let mut called = build(mask, [2; N], false);
                called.blocks[k].calls.push(String::from("f"));
                called.callee("f", c);
                let mut raised = [2u64; N];
                raised[k] += c;
                if analyse(&called) != analyse(&build(mask, raised, false)) {
                    return false;
                }
            }
            true
        })
    });
    assert!(v2.is_proven_nonvacuous(), "P10 differential failed: {v2:?}");

    // A call on a block the entry cannot reach costs nothing on any execution, so it must NOT refuse
    // — the same rule P7 states for unreachable loops. Without this the analysis would produce false
    // refusals, and a false refusal trains the reader to ignore the real ones.
    let mut island = Graph::new("island");
    island.block(Block::new(0, 10).to(1));
    island.block(Block::new(1, 20));
    let mut orphan = Block::new(2, 5);
    orphan.calls.push(String::from("mystery"));
    island.block(orphan);
    assert_eq!(analyse(&island), Bound::Cycles(30), "P10: an unreachable call must not refuse");
}

// ── P11 ──────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p11_a_named_claim_resolves_or_refuses_and_never_crosses_units() {
    use synthyrion_wcet::admits_named;
    const U: &str = "mir-statement";
    let table = vec![
        (String::from("alpha"), Bound::Cycles(10)),
        (String::from("beta"), Bound::Unbounded(Reason::NoEntry)),
        (String::from("dup"), Bound::Cycles(1)),
        (String::from("dup"), Bound::Cycles(99)),
    ];

    // Resolution is EXACT. `alpha` must not be found by `alph`, `alphabet`, or `Alpha` — a prefix or
    // case-insensitive match would let a declaration silently bound a different function, which is
    // the failure the name was introduced to prevent.
    let v = for_all(["alph", "alphabet", "Alpha", "", "gamma"].iter(), |n| {
        matches!(admits_named(999, U, n, &table, U), Admission::Unresolved { .. })
    });
    assert!(v.is_proven_nonvacuous(), "P11 exactness failed: {v:?}");

    // A resolved name behaves exactly as `admits` does, over the whole comparison boundary.
    let v2 = for_all_in(0, 20, |declared| {
        match admits_named(declared, U, "alpha", &table, U) {
            Admission::Sound { bound: 10, .. } => declared >= 10,
            Admission::UnderDeclared { bound: 10, .. } => declared < 10,
            _ => false,
        }
    });
    assert!(v2.is_proven_nonvacuous(), "P11 comparison failed: {v2:?}");

    // A name that resolves to something with no bound is UNVERIFIED — an honest gap, not a refutation.
    assert!(matches!(
        admits_named(5, U, "beta", &table, U),
        Admission::Unverified { .. }
    ));
    // Two matches is AMBIGUOUS, never resolved to the first. Picking the first would have bounded
    // this claim at 1 while a 99 sat in the same table.
    assert!(matches!(
        admits_named(5, U, "dup", &table, U),
        Admission::Ambiguous { matches: 2, .. }
    ));

    // ── the method fallback ──────────────────────────────────────────────────────────────────────
    //
    // A method's analysed name carries rustc's `<impl at path:line:col>` marker, which no declaration
    // can be written against. A bare method name therefore resolves against the last path segment —
    // but ONLY when it is unique, and only after the exact pass has failed.
    let methods = vec![
        (String::from("<impl at <drive>:\\a\\src\\lib.rs:123:1: 123:12>::bounding"), Bound::Cycles(3)),
        (String::from("<impl at <drive>:\\a\\src\\lib.rs:82:1: 82:15>::unit"), Bound::Cycles(7)),
        (String::from("<impl at <drive>:\\a\\src\\lib.rs:82:1: 82:15>::new"), Bound::Cycles(4)),
        (String::from("<impl at <drive>:\\a\\src\\lib.rs:341:1: 341:25>::new"), Bound::Cycles(50)),
        (String::from("check_completion"), Bound::Cycles(9)),
    ];
    // Resolves, and to the right bound — the boundary is swept, not sampled, so a fallback that
    // resolved to the wrong entry would have to agree with the right one on all 21 values.
    let v3 = for_all_in(0, 20, |declared| {
        match admits_named(declared, U, "bounding", &methods, U) {
            Admission::Sound { bound: 3, .. } => declared >= 3,
            Admission::UnderDeclared { bound: 3, .. } => declared < 3,
            _ => false,
        }
    });
    assert!(v3.is_proven_nonvacuous(), "P11 method fallback failed: {v3:?}");

    // TWO methods named `new` must refuse. Resolving to the first would have bounded a claim at 4
    // while a 50 sat in the same table — the identical failure the exact-match `Ambiguous` arm
    // exists for, reachable only through the fallback.
    assert!(
        matches!(admits_named(5, U, "new", &methods, U), Admission::Ambiguous { matches: 2, .. }),
        "an ambiguous method name must refuse, not pick one"
    );

    // The fallback never fires when the exact pass succeeded: `check_completion` is in the table
    // verbatim and stays resolved at 9, not merged with anything sharing its last segment.
    assert!(matches!(
        admits_named(9, U, "check_completion", &methods, U),
        Admission::Sound { bound: 9, .. }
    ));

    // And it is still EXACT on the segment: a prefix of a method name resolves to nothing.
    let v4 = for_all(["bound", "boundingg", "Bounding", "unit_", "::unit"].iter(), |n| {
        matches!(admits_named(999, U, n, &methods, U), Admission::Unresolved { .. })
    });
    assert!(v4.is_proven_nonvacuous(), "P11 fallback exactness failed: {v4:?}");

    // UNITS ARE NEVER CROSSED, and the case that matters is the one where the numbers would have
    // agreed: 1000 microseconds against a 10-statement bound satisfies `declared >= bound` and would
    // have printed `Sound`. It must refuse instead.
    let crossed = admits_named(1000, "microsecond", "alpha", &table, U);
    assert!(matches!(crossed, Admission::UnitMismatch { .. }), "got {crossed:?}");
    assert!(crossed.blocking());
    // The control: the identical number in the matching unit is Sound, so the refusal above is
    // attributable to the unit and nothing else.
    assert!(matches!(admits_named(1000, U, "alpha", &table, U), Admission::Sound { .. }));
}

// ── P9 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_p9_nothing_analysed_is_not_a_pass() {
    assert_eq!(
        analyse(&Graph::new("empty")),
        Bound::Unbounded(Reason::NoEntry),
        "P9: an empty graph must refuse, not report a bound of zero"
    );
    let r = Report::default();
    assert!(r.is_vacuous(), "P9: a report over nothing established nothing");
    assert_eq!(r.blocking(), 0);
    let mut one = Report::default();
    one.add("f", &Bound::Cycles(7));
    assert!(!one.is_vacuous());
}

// ── P12 — the label roster, because a caller has to be able to take a label back off ──────────────

/// Every `Reason` variant's label must appear in [`Reason::LABELS`].
///
/// `synthyrion_suitectl`'s wcet baseline records `"{function} {label}"` and strips the label back off to
/// compare two recordings by function. A variant whose label is missing from the roster is a suffix
/// that never comes off: the function reads as a different key, and an unchanged function is reported
/// as a brand-new unbounded one. That happened for real — `shed_to_fit` was reported NEW on the day
/// its reason changed from `MissingBlock` to `UncostedCall`, having changed in no other way.
#[test]
fn proof_p12_every_label_is_in_the_roster() {
    let all = [
        Reason::UnboundedLoop { blocks: alloc_vec() },
        Reason::MissingBlock { from: 0, to: 1 },
        Reason::NoEntry,
        Reason::UncostedCall { from: 0, callee: String::from("f") },
        Reason::Overflow,
    ];
    for r in &all {
        assert!(
            Reason::LABELS.contains(&r.label()),
            "P12: `{}` is a label no caller can strip — it is not in Reason::LABELS",
            r.label()
        );
    }
    assert_eq!(all.len(), Reason::LABELS.len(), "P12: the roster has entries no variant produces");
}

/// No label may be a suffix of another, or stripping one is ambiguous.
///
/// A caller strips the roster by `strip_suffix`. If `"loop"` and `"unbounded loop"` were both labels,
/// the shorter would match inside the longer and the recovered function name would keep a fragment —
/// a silently wrong key, which is the same defect one level down.
#[test]
fn proof_p12_a_label_is_never_a_suffix_of_another_label() {
    for a in Reason::LABELS {
        for b in Reason::LABELS {
            if a != b {
                assert!(!a.ends_with(*b), "P12: `{a}` ends with `{b}` — stripping is ambiguous");
            }
        }
    }
}

fn alloc_vec() -> Vec<u32> {
    Vec::new()
}

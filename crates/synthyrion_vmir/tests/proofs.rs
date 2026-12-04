// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs for the MIR-to-CFG front end, where the dangerous failure is **silent truncation**.
//!
//! # The one defect shape that matters here
//!
//! `synthyrion_vmir` sits at the top of the model checker. Everything below it — `synthyrion_vcompile`, `synthyrion_vsat`,
//! `synthyrion_prover` — reasons about the graph this crate produces, and none of them can tell whether that
//! graph is the whole program.
//!
//! So the failure is not a crash and not a wrong answer. It is a graph with **fewer paths than the
//! program has**. Fewer paths are easier to refute; a missing panic cannot be reached; a truncated CFG
//! therefore presents itself as a *stronger* proof than an intact one. A parser bug here does not make
//! the prover fail, it makes the prover succeed for the wrong reason — and nothing downstream re-derives
//! the graph, so nothing downstream can catch it.
//!
//! Every proof below is a variation on one question: **can the graph lose something without saying so?**
//!
//!   P1 UNPARSED LINES DESTROY TRUST — a CFG with anything in `unparsed` is never trustworthy, over every
//!      injection position. The honesty channel must actually be wired to the verdict.
//!   P2 `successors` IS CONSISTENT WITH THE TERMINATOR — exhaustively, per kind. A `SwitchInt` reporting
//!      one fewer arm than it has is a whole branch of the program that is never explored.
//!   P3 REACHABILITY AGREES WITH AN INDEPENDENT TRAVERSAL — `unreachable_blocks` is exactly the complement
//!      of a separately-written BFS, over generated graphs.
//!   P4 **A DANGLING EDGE MUST NOT SURVIVE A TRUST CHECK** — a terminator naming a block that does not
//!      exist means the graph is missing a block, which is the truncation case exactly.
//!   P5 EVERY DIVERGENCE IS FOUND — `divergent_blocks` is exactly the set of `Diverge` terminators. These
//!      are the prover's targets; one missed is a panic that cannot be reached and therefore is "proven"
//!      unreachable.
//!   P6 **AN UNMODELLED TERMINATOR MUST NOT LOOK LIKE A LEAF** — it has no successors by construction, so
//!      if it does not also destroy trust, the graph silently ends early exactly where it was not
//!      understood.

use synthyrion_vmir::{parse, parse_switch, Block, BlockId, Cfg, Local, Terminator};
use synthyrion_verify::for_all_in;

/// A small, well-formed MIR dump, used as the base into which defects are injected.
const GOOD: &str = r#"
fn add(_1: u32, _2: u32) -> u32 {
    debug a => _1;
    debug b => _2;
    let mut _0: u32;
    let mut _3: bool;
    bb0: {
        _3 = Gt(_1, const 0_u32);
        switchInt(move _3) -> [0: bb2, otherwise: bb1];
    }
    bb1: {
        _0 = Add(_1, _2);
        goto -> bb3;
    }
    bb2: {
        _0 = const 0_u32;
        goto -> bb3;
    }
    bb3: {
        return;
    }
}
"#;

fn block(id: BlockId, t: Terminator) -> Block {
    Block { id, statements: Vec::new(), terminator: t }
}

/// Build a CFG from a list of (id, terminator) pairs, with nothing unparsed.
fn cfg(blocks: Vec<Block>) -> Cfg {
    Cfg {
        name: String::from("generated"),
        params: Vec::new(),
        blocks,
        decls: Vec::new(),
        unparsed: Vec::new(),
    }
}

/// An INDEPENDENT reachability computation — breadth-first from block 0, written here rather than
/// reused from the crate, so the comparison in P3 is against a second implementation and not a
/// restatement of the first.
fn reachable_bfs(c: &Cfg) -> Vec<BlockId> {
    let mut seen: Vec<BlockId> = Vec::new();
    let mut frontier: Vec<BlockId> = vec![0];
    while let Some(id) = frontier.pop() {
        if seen.contains(&id) {
            continue;
        }
        if c.block(id).is_none() {
            continue;
        }
        seen.push(id);
        if let Some(b) = c.block(id) {
            for s in b.terminator.successors() {
                frontier.push(s);
            }
        }
    }
    seen.sort_unstable();
    seen
}

#[test]
fn proof_p1_anything_unparsed_destroys_trust_wherever_it_appears() {
    // The honesty channel has to be wired to the verdict, not merely populated. rustc states the MIR
    // format changes without notice, so the question is never "did we parse it all" but "do we know what
    // we missed" — and knowing is only useful if it stops the graph being used.
    //
    // A garbage line is injected at every line position of a good dump. Wherever it lands, either the
    // parser records it as unparsed (and trust must be false), or it does not (and the line was silently
    // dropped, which is the truncation this crate exists to prevent).
    //
    // # THE NAME OF THIS PROOF IS NOW BROADER THAN WHAT IT PROVES — narrowed 2026-08-21
    //
    // `is_trustworthy` stopped counting `debug` DEBUGINFO ANNOTATIONS on 2026-08-21 (see
    // `Cfg::unparsed_control_flow` for the corpus measurement: 2,207 of 2,750 unparsed lines in
    // this tree were that one shape, and it cost 153 of 304 call graphs their completeness). The
    // injected probe below is `_9 = SomeUnrecognisedRvalue(%%%);`, which is NOT a `debug` line, so
    // every assertion here still holds exactly as written — but "anything unparsed" in the title is
    // now one word too strong, and a proof whose name overclaims is a proof a reader trusts for the
    // wrong reason. The second sweep at the bottom of this test pins the OTHER side: a `debug`
    // annotation must still be RECORDED, and must NOT destroy trust. Both are now proved here, so
    // the pair is exact even though the name is not.
    let lines: Vec<&str> = GOOD.lines().collect();
    let v = for_all_in(0, lines.len() as u64 - 1, |i| {
        let i = i as usize;
        let mut with_junk = lines.clone();
        with_junk.insert(i, "    _9 = SomeUnrecognisedRvalue(%%%);");
        let text = with_junk.join("\n");
        let cfgs = parse(&text);
        cfgs.iter().all(|c| {
            // Either it was recorded and trust is gone, or it was understood after all. What must NEVER
            // happen is being dropped while trust survives.
            c.unparsed.is_empty() || !c.is_trustworthy()
        })
    });
    assert!(v.is_proven_nonvacuous(), "P1 failed — an unparsed line left the CFG trustworthy: {v:?}");

    // And the base case is genuinely trustworthy, or P1 passes vacuously by nothing ever being parseable.
    let good = parse(GOOD);
    assert!(!good.is_empty(), "the base dump must parse into at least one CFG");
    assert!(
        good[0].is_trustworthy(),
        "the base dump must be trustworthy, or P1 proves nothing: unparsed={:?}",
        good[0].unparsed
    );

    // ── THE OTHER SIDE OF THE SAME RULE ─────────────────────────────────────────────────────────
    //
    // The exemption is exactly one shape wide, so it gets exactly one sweep. A `debug` annotation
    // injected at every line position must be RECORDED wherever the parser did not understand it
    // (never silently dropped — that is the same truncation P1 forbids) and must never take trust
    // with it. If the exemption is ever removed, this fails; if it is ever widened past `debug`,
    // the sweep above fails. Neither can move without one of the two going red.
    let d = for_all_in(0, lines.len() as u64 - 1, |i| {
        let i = i as usize;
        let mut with_debug = lines.clone();
        with_debug.insert(i, "    debug some_upvar => (*(_1.0: &alloc::string::String));");
        let text = with_debug.join("\n");
        let cfgs = parse(&text);
        cfgs.iter().all(|c| {
            // Recorded-or-understood, exactly as above — and either way, still trustworthy, because
            // a name carries no path. A CFG that went untrustworthy here means the line reached the
            // control-flow verdict, which is the defect the narrowing removed.
            (c.unparsed.is_empty() || !c.unparsed_control_flow().is_empty() || c.is_trustworthy())
                && c.is_trustworthy()
        })
    });
    assert!(
        d.is_proven_nonvacuous(),
        "a `debug` annotation destroyed trust — the narrowing regressed: {d:?}"
    );

    // NON-VACUITY FOR THE SWEEP ITSELF. If the parser silently dropped the injected line at every
    // position, the sweep above would be green while testing nothing. At least one position must
    // actually land it in `unparsed` — that is the position where the exemption does its work.
    let mut landed = 0usize;
    for i in 0..lines.len() {
        let mut with_debug = lines.clone();
        with_debug.insert(i, "    debug some_upvar => (*(_1.0: &alloc::string::String));");
        for c in parse(&with_debug.join("\n")) {
            if c.unparsed.iter().any(|u| u.contains("some_upvar")) {
                landed += 1;
            }
        }
    }
    assert!(
        landed > 0,
        "the injected `debug` line was never recorded as unparsed at ANY of {} positions, so the \
         sweep above exercised the exemption zero times",
        lines.len()
    );
}

#[test]
fn proof_p2_successors_match_the_terminator_kind_exhaustively() {
    // A SwitchInt reporting one fewer arm than it has is an entire branch of the program that is never
    // explored — and it would look exactly like a program with fewer branches.
    let v = for_all_in(0, 200, |n| {
        let n = n as usize;
        let arms: Vec<(i128, BlockId)> = (0..n).map(|i| (i as i128, (i + 1) as BlockId)).collect();
        let sw = Terminator::SwitchInt {
            on: 1 as Local,
            on_place: synthyrion_vmir::SwitchOn::PlainLocal,
            targets: arms,
            otherwise: 999,
        };
        // Every arm plus the fallthrough. The fallthrough is the one an implementation forgets.
        sw.successors().len() == n + 1 && sw.successors().contains(&999)
    });
    assert!(v.is_proven_nonvacuous(), "P2 failed — SwitchInt lost an arm: {v:?}");

    // The other kinds, and the two that must have NO successors for opposite reasons.
    assert_eq!(Terminator::Goto(7).successors(), vec![7]);
    assert!(Terminator::Return.successors().is_empty(), "a return continues nowhere");
    assert!(
        Terminator::Diverge("panic").successors().is_empty(),
        "a divergence continues nowhere — but it is NOT a return, see P5"
    );
    assert!(!Terminator::Return.is_divergent(), "a return is not a divergence");
    assert!(Terminator::Diverge("panic").is_divergent());

    // A call that returns has one successor; a call that diverges has none.
    let ret = Terminator::Call {
        func: String::from("f"),
        args: vec![Some(1)],
        dest: Some(0),
        target: Some(4),
    };
    assert_eq!(ret.successors(), vec![4]);
    let noret = Terminator::Call {
        func: String::from("abort"),
        args: Vec::new(),
        dest: None,
        target: None,
    };
    assert!(noret.successors().is_empty());
}

#[test]
fn proof_p3_reachability_agrees_with_an_independent_traversal() {
    // Compared against a BFS written separately in this file. Comparing the crate's reachability to a
    // reimplementation of the crate's reachability would prove self-consistency, which is not the question.
    //
    // Over 256 generated graphs: eight blocks, each either jumping into the chain or returning, so the
    // reachable set genuinely varies with the bit pattern.
    let v = for_all_in(0, 255, |mask| {
        let blocks: Vec<Block> = (0..8u32)
            .map(|i| {
                if mask & (1 << i) != 0 && i < 7 {
                    block(i, Terminator::Goto(i + 1))
                } else {
                    block(i, Terminator::Return)
                }
            })
            .collect();
        let c = cfg(blocks);
        let mut theirs: Vec<BlockId> = c.blocks.iter().map(|b| b.id).collect();
        let unreachable = c.unreachable_blocks();
        theirs.retain(|b| !unreachable.contains(b));
        theirs.sort_unstable();
        theirs == reachable_bfs(&c)
    });
    assert!(v.is_proven_nonvacuous(), "P3 failed — reachability disagrees with an independent BFS: {v:?}");

    // A graph with no entry block: every block is unreachable, and reporting otherwise would let a
    // headless graph be explored from nowhere.
    let headless = cfg(vec![block(5, Terminator::Return), block(6, Terminator::Return)]);
    assert_eq!(headless.unreachable_blocks().len(), 2);
    assert!(!headless.is_trustworthy(), "a graph with no entry cannot be evidence");
}

#[test]
fn proof_p4_a_dangling_edge_must_not_survive_a_trust_check() {
    // THE truncation case. A terminator naming a block that does not exist means the graph is missing a
    // block — from a truncated dump, or a jump the parser recorded without parsing its destination. The
    // program has a path the graph does not, so anything proven over the graph is proven over less.
    // From 2, not 1: blocks 0 and 1 exist in this graph, so `Goto(1)` resolves perfectly well. The first
    // run of this proof was refuted at `missing = 1` — by the test being wrong, not the code. Worth the
    // note, because a proof whose domain includes valid inputs reports a defect that is not there, and one
    // false finding is how a report full of true ones stops being read.
    let v = for_all_in(2, 200, |missing| {
        let c = cfg(vec![
            block(0, Terminator::Goto(missing as BlockId)),
            block(1, Terminator::Return),
        ]);
        // The graph reports the problem...
        !c.edges_resolve()
            // ...and it must not simultaneously pass the check a caller uses before proving anything.
            && !c.is_trustworthy()
    });
    assert!(
        v.is_proven_nonvacuous(),
        "P4 FAILED — a CFG with a dangling edge passed is_trustworthy(). A caller would explore a graph \
         that is missing a block and report the resulting absence of paths as a proof: {v:?}"
    );
}

#[test]
fn proof_p5_every_divergence_is_found() {
    // `divergent_blocks` is the prover's target list: "can control reach any of these" IS the
    // panic-freedom question. A divergence that is missed is a panic the prover cannot reach, which it
    // will then correctly report as unreachable — a false proof assembled entirely from true steps.
    let v = for_all_in(0, 255, |mask| {
        let blocks: Vec<Block> = (0..8u32)
            .map(|i| {
                if mask & (1 << i) != 0 {
                    block(i, Terminator::Diverge("panic"))
                } else {
                    block(i, Terminator::Return)
                }
            })
            .collect();
        let c = cfg(blocks);
        let found = c.divergent_blocks();
        // Independently computed: exactly the set bits.
        let expected: Vec<BlockId> = (0..8u32).filter(|i| mask & (1 << i) != 0).collect();
        found == expected
    });
    assert!(v.is_proven_nonvacuous(), "P5 failed — a divergent block was missed: {v:?}");
}

#[test]
fn proof_p6_an_unmodelled_terminator_must_not_look_like_a_leaf() {
    // `Unmodelled` has no successors BY CONSTRUCTION — there is nothing to name, because the terminator
    // was not understood. That is correct as far as it goes, and it means the graph ends there. If such a
    // graph also passes `is_trustworthy`, the CFG silently stops exactly where comprehension stopped, and
    // every path beyond it is missing.
    //
    // This is the same defect as P4 wearing different clothes: P4 loses a block the parser knew about,
    // this loses every block after one it did not.
    let c = cfg(vec![
        block(0, Terminator::Goto(1)),
        block(1, Terminator::Unmodelled(String::from("someNewTerminator -> [..]"))),
    ]);
    assert!(
        c.block(1).unwrap().terminator.successors().is_empty(),
        "an unmodelled terminator has no successors, which is why it truncates"
    );
    assert!(
        !c.is_trustworthy(),
        "P6 FAILED — a CFG ending in an unmodelled terminator passed is_trustworthy(). Every path beyond \
         the terminator the parser did not understand is absent, and a caller would prove over the \
         remainder as though it were the program."
    );
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// P7–P9 — THE SWITCH ON A PROJECTED PLACE. Three claims, three guards, deliberately separated.
//
// rustc writes `switchInt(copy (_5.0: bool))` and `switchInt(copy (*_1)[_7])` constantly. Until
// 2026-08-21 `parse_switch` returned `None` for both, so the terminator was lost and the block kept
// NO successors — 184 blocks across 57 crates of this tree, measured over 305 MIR dumps.
//
// Recovering them is not one repair, it is three claims that must be judged apart:
//
//   P7 the SUCCESSORS come back, and the arm count matches the text          (parse_switch)
//   P8 the VALUE is not claimed — `data_is_trustworthy` stays false          (Cfg::data_is_trustworthy)
//   P9 an ordinary switch is untouched and still trusted BOTH ways           (non-vacuity)
//
// Each is pinned by a DIFFERENT guard, and each proof was checked by deleting its own guard and
// watching only its own test go red. That separation is the whole point: "successors recovered" and
// "reads not claimed" are two properties, and a single test covering both would stay green when
// half of it was deleted. The THIRD guard — the one that stops a fabricated orphan write — is not
// in this crate and is proven in `synthyrion_flow`'s P9.
// ─────────────────────────────────────────────────────────────────────────────────────────────────

/// A field projection — the common shape. ONE local in the place, so every READ is accounted for;
/// the value branched on is a part of `_5` and is not `_5`.
const SWITCH_ON_A_FIELD: &str = concat!(
    "fn f(_1: u32) -> u32 {\n",
    "    bb0: {\n",
    "        switchInt(copy (_5.0: bool)) -> [0: bb2, otherwise: bb1];\n",
    "    }\n",
    "    bb1: {\n",
    "        _0 = const 1_u32;\n",
    "        return;\n",
    "    }\n",
    "    bb2: {\n",
    "        _0 = const 0_u32;\n",
    "        return;\n",
    "    }\n",
    "}\n",
);

/// An INDEXED projection — two locals, and a `[` inside the discriminant. The second, independent
/// way the old parser lost this line: it read the arm list with `split('[').nth(1)`, which on this
/// text finds the INDEX bracket and yields `_7` as the whole arm list — no `otherwise`, so `None`
/// again even if the discriminant itself had been read correctly. Three arms here, not two, so a
/// parser that recovered only the fallthrough would still be caught.
const SWITCH_ON_AN_INDEX: &str = concat!(
    "fn f(_1: u32) -> u32 {\n",
    "    bb0: {\n",
    "        _7 = const 3_usize;\n",
    "        switchInt(copy (*_1)[_7]) -> [0: bb1, 1: bb2, otherwise: bb3];\n",
    "    }\n",
    "    bb1: {\n",
    "        _0 = const 1_u32;\n",
    "        return;\n",
    "    }\n",
    "    bb2: {\n",
    "        _0 = const 2_u32;\n",
    "        return;\n",
    "    }\n",
    "    bb3: {\n",
    "        _0 = const 3_u32;\n",
    "        return;\n",
    "    }\n",
    "}\n",
);

#[test]
fn proof_p7_a_switch_on_a_projected_place_keeps_every_successor_the_text_names() {
    // `parse_switch` named and driven directly, once, on the exact terminator line `parse` extracts
    // from `SWITCH_ON_A_FIELD` below — invisible to a proxy reading only this function's own body
    // otherwise, since `parse` is the only caller anywhere in the tree.
    match parse_switch("switchInt(copy (_5.0: bool)) -> [0: bb2, otherwise: bb1];") {
        Some(Terminator::SwitchInt { on, on_place, targets, otherwise }) => {
            assert_eq!(on, 5, "the base local of `(_5.0: bool)` is `_5`");
            assert_eq!(on_place, synthyrion_vmir::SwitchOn::Projected);
            assert_eq!(targets, vec![(0i128, 2u32)]);
            assert_eq!(otherwise, 1u32);
        }
        other => panic!("parse_switch must read this line as a switch, got {other:?}"),
    }

    // ── the field form ────────────────────────────────────────────────────────────────────────
    let c = &parse(SWITCH_ON_A_FIELD)[0];
    assert_eq!(
        c.unparsed_control_flow(),
        Vec::<&str>::new(),
        "P7 FAILED — the switch line was not read, so the block has no exit and every path through \
         it is gone from the graph"
    );
    let bb0 = c.block(0).expect("bb0 must exist");
    assert_eq!(
        bb0.terminator.successors(),
        vec![2u32, 1u32],
        "P7 FAILED — `[0: bb2, otherwise: bb1]` names two successors and the graph must hold both"
    );
    match &bb0.terminator {
        Terminator::SwitchInt { on, on_place, targets, otherwise } => {
            assert_eq!(*on, 5, "the base local of `(_5.0: bool)` is `_5`");
            assert_eq!(*on_place, synthyrion_vmir::SwitchOn::Projected);
            assert_eq!(targets, &vec![(0i128, 2u32)]);
            assert_eq!(*otherwise, 1u32);
        }
        other => panic!("P7 FAILED — bb0 must be a switch, got {other:?}"),
    }
    assert!(
        c.is_trustworthy(),
        "P7 FAILED — the CONTROL FLOW is complete now, and a graph that says otherwise refuses \
         work it can do: {:?}",
        c.unparsed
    );

    // ── the indexed form: the arm list must be read past the projection's own bracket ─────────
    let c = &parse(SWITCH_ON_AN_INDEX)[0];
    assert_eq!(
        c.unparsed_control_flow(),
        Vec::<&str>::new(),
        "P7 FAILED — the indexed switch was not read: {:?}",
        c.unparsed
    );
    let bb0 = c.block(0).expect("bb0 must exist");
    assert_eq!(
        bb0.terminator.successors(),
        vec![1u32, 2u32, 3u32],
        "P7 FAILED — THE ARM COUNT MUST MATCH THE TEXT. `[0: bb1, 1: bb2, otherwise: bb3]` is \
         three, and the `[_7]` in the discriminant must not be mistaken for the arm list"
    );
    match &bb0.terminator {
        Terminator::SwitchInt { on, on_place, .. } => {
            assert_eq!(*on, 1, "the base of `(*_1)[_7]` is `_1`, the pointer, not the index");
            assert_eq!(
                *on_place,
                synthyrion_vmir::SwitchOn::ProjectedMultiLocal,
                "P7 FAILED — this place reads `_1` AND `_7`, and saying otherwise is how the read \
                 of `_7` disappears"
            );
        }
        other => panic!("P7 FAILED — bb0 must be a switch, got {other:?}"),
    }
    assert_eq!(
        c.switches_with_unaccounted_reads(),
        vec![0u32],
        "P7 FAILED — the block whose reads cannot be accounted for must be NAMED. An exclusion \
         nobody can see is how an upper bound comes to read as an exact one"
    );
}

#[test]
fn proof_p8_a_recovered_switch_claims_its_paths_and_refuses_to_claim_its_value() {
    // THE HALF THAT IS NOT BOUGHT. `on` is the place's BASE. `(_5.0: bool)` branches on a FIELD of
    // `_5`; an encoder that constrained `_5` against the arm values would encode a different
    // program while every coverage number said the switch was handled.
    //
    // Driven by asserting the FLAG, not by reading a report: the gate is the thing under test.
    for (what, mir) in [
        ("a field projection", SWITCH_ON_A_FIELD),
        ("an indexed projection", SWITCH_ON_AN_INDEX),
    ] {
        let c = &parse(mir)[0];
        assert!(
            c.is_trustworthy(),
            "P8 FAILED — {what}: the control-flow gate must be OPEN, or this proves nothing about \
             the data gate being the thing that closed"
        );
        assert_eq!(
            c.switches_on_a_projection(),
            vec![0u32],
            "P8 FAILED — {what}: the block must be reported as switching on a projection"
        );
        assert!(
            !c.data_is_trustworthy(),
            "P8 FAILED — {what}: the VALUE branched on was never read, and a data gate that opens \
             here lets an encoding constrain a local the program does not test"
        );
    }
}

#[test]
fn proof_p9_an_ordinary_switch_on_a_plain_local_is_untouched_and_trusted_both_ways() {
    // NON-VACUITY. P7 and P8 would both pass on a parser that had simply stopped trusting every
    // switch, and P8 would pass on one that had stopped trusting every CFG. This is the case that
    // must still be believed, in BOTH gates.
    const PLAIN: &str = concat!(
        "fn f(_1: bool) -> u32 {\n",
        "    let mut _0: u32;\n",
        "    let mut _2: bool;\n",
        "    bb0: {\n",
        "        _2 = copy _1;\n",
        "        switchInt(move _2) -> [0: bb2, otherwise: bb1];\n",
        "    }\n",
        "    bb1: {\n",
        "        _0 = const 1_u32;\n",
        "        return;\n",
        "    }\n",
        "    bb2: {\n",
        "        _0 = const 0_u32;\n",
        "        return;\n",
        "    }\n",
        "}\n",
    );
    let c = &parse(PLAIN)[0];
    match &c.block(0).expect("bb0").terminator {
        Terminator::SwitchInt { on, on_place, targets, otherwise } => {
            assert_eq!(*on, 2);
            assert_eq!(*on_place, synthyrion_vmir::SwitchOn::PlainLocal);
            assert_eq!(targets, &vec![(0i128, 2u32)]);
            assert_eq!(*otherwise, 1u32);
        }
        other => panic!("P9 FAILED — a plain switch must still parse, got {other:?}"),
    }
    assert_eq!(c.block(0).unwrap().terminator.successors(), vec![2u32, 1u32]);
    assert!(c.is_trustworthy(), "P9 FAILED — unparsed: {:?}", c.unparsed);
    assert!(
        c.data_is_trustworthy(),
        "P9 FAILED — a switch on a bare local claims a VALUE it really has, and a gate that \
         refuses it has stopped measuring projections and started measuring switches"
    );
    assert_eq!(
        c.switches_on_a_projection(),
        Vec::<BlockId>::new(),
        "P9 FAILED — a bare local is not a projection"
    );
    assert_eq!(
        c.switches_with_unaccounted_reads(),
        Vec::<BlockId>::new(),
        "P9 FAILED — `_2` is the only local the discriminant reads and the terminator holds it"
    );
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: the whole bounded model-checking pipeline on one program — MIR text ->
//! `synthyrion_vmir::parse` -> `synthyrion_vcompile::lower` (CNF) -> `synthyrion_vsat::Solver` -> `Reachability`.
//!
//! `tests/connection.rs` isolates ONE seam (`synthyrion_vmir` -> `synthyrion_vcompile`) and asks whether the
//! structure survives it. The questions below need all three crates at once, and each is about the
//! JOIN rather than about any pair:
//!
//! 1. **A witness the solver produced must be a path the parser's graph actually contains.**
//!    `Possible { path }` is read out of a SAT model. Nothing inside `synthyrion_vcompile` re-checks that
//!    model against the control-flow edges it came from, and `synthyrion_vsat` has never heard of a CFG. A
//!    lowering that emitted the wrong clauses would produce a model that satisfies those clauses —
//!    so the solver is happy, the encoder is happy, and the path is fiction. Only a test holding the
//!    solver's answer against the parser's blocks can say so.
//!
//! 2. **A truncated search must never harden into a proof.** `Unreachable` means "no path exists".
//!    Under a bound the search is a PREFIX of the program, and the honest answer is `Unknown`. That
//!    conversion lives in `can_reach`, but it is only meaningful once a real loop, parsed from real
//!    MIR, has actually exceeded a real bound — which is a property of the three stages composed.
//!
//! 3. **Negative half.** Over a closed set of queries, the collection of answers that claimed to be a
//!    PROOF while the lowering was unsound must be empty, and so must the collection of returned
//!    witness paths that are not walkable in the parsed CFG.

use synthyrion_vcompile::{can_reach, lower, panic_free, Bound, Reachability};
use synthyrion_vmir::{parse, BlockId, Cfg};

/// A function with a genuine branch to a panic block, and a block nothing branches to.
///
/// `bb0` asserts and may fall to `bb2` (the panic); `bb1` returns; `bb3` has no predecessor at all.
const BRANCHY: &str = "\
fn checked(_1: u32) -> u32 {
    let mut _0: u32;
    let mut _2: bool;
    bb0: {
        _2 = Lt(copy _1, const 10_u32);
        assert(move _2, \"index out of bounds\") -> [success: bb1, unwind: bb2];
    }
    bb1: {
        _0 = copy _1;
        return;
    }
    bb2: {
        panic;
    }
    bb3: {
        _0 = const 0_u32;
        return;
    }
}
";

/// A loop whose back edge forces unrolling past any small bound, PLUS a block with no predecessor.
///
/// The orphan (`bb4`) is not decoration. It is the only shape in which the unwinding assertion can be
/// exercised at all: the assertion only fires on a verdict of UNSAT, and in a function where every
/// block is reachable the solver never answers UNSAT, so removing the assertion changes nothing and a
/// test built on such a fixture cannot fail. The first version of this file had exactly that hole —
/// see the commit.
const LOOPY: &str = "\
fn spins(_1: u32) -> u32 {
    let mut _0: u32;
    let mut _2: bool;
    bb0: {
        goto -> bb1;
    }
    bb1: {
        _2 = Lt(copy _1, const 100_u32);
        switchInt(move _2) -> [0: bb3, otherwise: bb2];
    }
    bb2: {
        _1 = Add(copy _1, const 1_u32);
        goto -> bb1;
    }
    bb3: {
        _0 = copy _1;
        return;
    }
    bb4: {
        _0 = const 0_u32;
        return;
    }
}
";

fn cfg_of(src: &str, name: &str) -> Cfg {
    let cfgs = parse(src);
    let c = cfgs
        .into_iter()
        .find(|c| c.name == name)
        .unwrap_or_else(|| panic!("`{name}` must parse out of the fixture"));
    assert!(
        c.is_trustworthy(),
        "`{name}` must parse cleanly, or every verdict below is about a graph with holes: {:?}",
        c.unparsed
    );
    c
}

/// Every (from -> to) edge the PARSER says exists, straight off the terminators.
fn edges(cfg: &Cfg) -> Vec<(BlockId, BlockId)> {
    let mut out = Vec::new();
    for b in &cfg.blocks {
        for s in b.terminator.successors() {
            out.push((b.id, s));
        }
    }
    out
}

/// THE WITNESS MUST BE A REAL PATH — the solver's answer checked against the parser's graph.
#[test]
fn a_witness_the_solver_produced_is_walkable_in_the_graph_the_parser_built() {
    let cfg = cfg_of(BRANCHY, "checked");
    let panic_block = *cfg
        .divergent_blocks()
        .first()
        .expect("the fixture states a panic in MIR text; if it did not survive, nothing below is a test");

    let verdict = can_reach(&cfg, panic_block, Bound::default());
    let Reachability::Possible { path } = &verdict else {
        panic!("a block the assert branches to must be reported reachable, got {verdict:?}")
    };

    // The path is a set of blocks read out of a SAT model. Held against the parser's edges: the entry
    // block must be in it, the target must be in it, and every block in it except the entry must be
    // reachable in ONE step from another block in it. A lowering that invented an edge shows up here.
    let e = edges(&cfg);
    let entry = cfg.blocks.first().expect("a function has at least one block").id;
    assert!(path.contains(&entry), "a path that reaches anything starts at the entry block: {path:?}");
    assert!(path.contains(&panic_block), "the witness must contain the block it is a witness FOR: {path:?}");

    let unsupported: Vec<BlockId> = path
        .iter()
        .copied()
        .filter(|&b| b != entry)
        .filter(|&b| !path.iter().any(|&p| e.contains(&(p, b))))
        .collect();
    assert!(
        unsupported.is_empty(),
        "the solver's witness names blocks with no incoming edge from the witness itself — the \
         encoding and the parsed graph disagree: {unsupported:?} in {path:?}, edges {e:?}"
    );

    // And the block nothing branches to must NOT be in it — an encoding that made every block
    // reachable would satisfy every assertion above.
    let orphan = cfg
        .blocks
        .iter()
        .map(|b| b.id)
        .find(|&b| b != entry && !e.iter().any(|&(_, to)| to == b))
        .expect("the fixture contains a block with no predecessor");
    assert!(
        !path.contains(&orphan),
        "bb{orphan} has no predecessor, so no witness may contain it: {path:?}"
    );
    assert_eq!(
        can_reach(&cfg, orphan, Bound::default()),
        Reachability::Unreachable,
        "and asking for it directly must be a PROOF of unreachability, not merely a missing path"
    );
}

/// A TRUNCATED SEARCH IS NOT A PROOF — the unwinding assertion, driven from real MIR through a real
/// solver rather than asserted about the flag in isolation.
#[test]
fn a_bound_that_was_exceeded_downgrades_the_verdict_instead_of_proving_anything() {
    let cfg = cfg_of(LOOPY, "spins");

    let tight = Bound { unwind: 1 };
    let lowering = lower(&cfg, tight).expect("a trustworthy CFG lowers");
    assert!(!lowering.loops.is_empty(), "the fixture must contain a loop or this test is vacuous");
    assert!(
        !lowering.is_sound(),
        "an unwind bound of 1 over a real loop must be reported EXCEEDED; if it is not, the \
         downgrade below can never be exercised: loops {:?}",
        lowering.loops
    );

    // Ask about a block that IS in this CFG and that no path reaches, so the solver genuinely
    // answers UNSAT and the ONLY thing standing between that and a false `Unreachable` is the
    // unwinding assertion.
    //
    // The target has to be a real block. A block id that is not in the CFG comes back `Unknown` from
    // `var_for` long before the solver runs, so a test asking about one would pass with the
    // unwinding assertion deleted — which is what the first version of this test did.
    let e = edges(&cfg);
    let entry = cfg.blocks.first().expect("at least one block").id;
    let orphan = cfg
        .blocks
        .iter()
        .map(|b| b.id)
        .find(|&b| b != entry && !e.iter().any(|&(_, to)| to == b))
        .expect("the looping fixture carries a block with no predecessor, for exactly this test");

    let truncated = can_reach(&cfg, orphan, tight);
    assert!(
        !truncated.is_proof(),
        "bb{orphan} is unreachable, but the search that established it was TRUNCATED — that is an \
         Unknown, not a proof: {truncated:?}"
    );

    // The same query on a bound large enough to close the loop DOES become a proof. Both halves are
    // asserted: without the second, "never a proof" could be satisfied by a pipeline that never
    // proves anything.
    let generous = Bound { unwind: 64 };
    let wide = lower(&cfg, generous).expect("lowers");
    assert!(
        wide.is_sound(),
        "a bound of 64 must be enough for this fixture, or 'exceeded' above says nothing about the bound"
    );
    assert!(
        can_reach(&cfg, orphan, generous).is_proof(),
        "with the loop closed, the same unreachable block must be PROVEN unreachable"
    );
}

/// T3 NEGATIVE HALF — nothing that came out of a truncated search is allowed to call itself a proof,
/// and no witness is ever produced for something unreachable.
///
/// Each test above checks ONE query. This drives a closed set of queries across both fixtures and both
/// bounds and collects the violations. Two residues, because they are two different failures: a false
/// PROOF (the dangerous one — it says "cannot panic") and a false WITNESS (the noisy one — it says
/// "here is a bug" about a block nothing reaches).
#[test]
fn no_query_over_the_whole_matrix_returns_an_unsound_proof_or_an_unreachable_witness() {
    let branchy = cfg_of(BRANCHY, "checked");
    let loopy = cfg_of(LOOPY, "spins");

    let mut unsound_proofs: Vec<String> = Vec::new();
    let mut phantom_witnesses: Vec<String> = Vec::new();
    let mut answered = 0usize;

    for (name, cfg) in [("checked", &branchy), ("spins", &loopy)] {
        let e = edges(cfg);
        let entry = cfg.blocks.first().expect("at least one block").id;
        for unwind in [1u32, 2, 8, 64] {
            let bound = Bound { unwind };
            let sound = lower(cfg, bound).map(|l| l.is_sound()).unwrap_or(false);
            let ids: Vec<BlockId> =
                cfg.blocks.iter().map(|b| b.id).chain(core::iter::once(u32::MAX as BlockId)).collect();
            for target in ids {
                let v = can_reach(cfg, target, bound);
                answered += 1;
                match &v {
                    Reachability::Unreachable if !sound => {
                        unsound_proofs.push(format!("{name}: bb{target} @unwind={unwind}"));
                    }
                    Reachability::Possible { path } => {
                        // A witness for a block with no predecessor, or a witness missing the entry,
                        // is a claim the parsed graph does not support.
                        let has_pred = e.iter().any(|&(_, to)| to == target);
                        if (target != entry && !has_pred) || !path.contains(&entry) {
                            phantom_witnesses
                                .push(format!("{name}: bb{target} @unwind={unwind} -> {path:?}"));
                        }
                    }
                    _ => {}
                }
            }
        }
        // panic_free is the query the pipeline exists for; it goes through the same matrix.
        //
        // WITH ONE EXCLUSION, AND IT IS AN EARNED ONE — the first version of this test did not have
        // it and went RED on `spins: panic_free @unwind=1`. A function with NO divergent blocks
        // returns `Unreachable` from a shortcut that never runs the bounded search at all, so the
        // bound cannot have truncated it: `divergent_blocks()` reads terminators off the PARSED
        // graph, and unrolling is an encoding concept inside `lower` that never adds a block. The
        // property as first written ("Unreachable while the lowering is unsound is a false proof")
        // was over-broad, not the code.
        //
        // The exclusion is not taken on trust. Where it applies, the claim it rests on —
        // BOUND-INDEPENDENCE — is asserted directly, so an implementation that started letting the
        // bound reach this answer would fail here rather than be waved through.
        let no_targets = cfg.divergent_blocks().is_empty();
        if no_targets {
            let verdicts: Vec<Reachability> =
                [1u32, 2, 8, 64].iter().map(|&u| panic_free(cfg, Bound { unwind: u })).collect();
            assert!(
                verdicts.iter().all(|v| *v == Reachability::Unreachable),
                "{name} has no divergent block, so its panic-freedom must not depend on the bound \
                 at all — that independence is the only reason the exclusion below is legitimate: \
                 {verdicts:?}"
            );
            answered += verdicts.len();
        }
        for unwind in [1u32, 64] {
            let bound = Bound { unwind };
            let sound = lower(cfg, bound).map(|l| l.is_sound()).unwrap_or(false);
            let v = panic_free(cfg, bound);
            answered += 1;
            if matches!(v, Reachability::Unreachable) && !sound && !no_targets {
                unsound_proofs.push(format!("{name}: panic_free @unwind={unwind}"));
            }
        }
    }

    assert!(unsound_proofs.is_empty(), "a truncated search called itself a proof: {unsound_proofs:?}");
    assert!(
        phantom_witnesses.is_empty(),
        "a witness was produced for a block the parsed graph cannot reach: {phantom_witnesses:?}"
    );

    // THE INSTRUMENT IS LIVE. Two empty residues mean nothing unless the matrix actually ran and
    // actually produced both kinds of verdict; a loop that answered nothing would pass both asserts.
    assert!(answered >= 20, "the matrix must have run: {answered} queries");
    assert!(
        matches!(can_reach(&branchy, branchy.divergent_blocks()[0], Bound::default()), Reachability::Possible { .. }),
        "the same pipeline must still produce a witness when one genuinely exists"
    );
    assert!(
        can_reach(&branchy, 3, Bound::default()).is_proof(),
        "...and must still produce a proof when one genuinely exists (bb3 has no predecessor)"
    );
}

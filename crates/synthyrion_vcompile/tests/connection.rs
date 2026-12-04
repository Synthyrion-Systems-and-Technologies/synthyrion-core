// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION. **The seam: `synthyrion_vmir` -> `synthyrion_vcompile`.**
//!
//! What crosses it: MIR *text* enters `synthyrion_vmir::parse`, which returns `Vec<Cfg>` — blocks with
//! ids, terminators carrying their successor block ids, and a `divergent_blocks()` view naming the
//! blocks that end in a panic, abort, or `unreachable`. `synthyrion_vcompile::lower` consumes exactly that
//! structure and encodes it as a propositional formula: **one SAT variable per block, one clause per
//! control-flow edge.** Nothing else in the tree produces a `Cfg`, and `synthyrion_vcompile` has no MIR
//! parser of its own.
//!
//! **The round trip.** A control-flow fact stated only in the MIR source text — that a `bb` ending
//! in `assert` can branch to a panic block, or that a block sits with no predecessor — leaves as
//! text and comes back as a `Reachability` verdict carrying the block PATH that reaches it. Neither
//! crate can produce that alone: `synthyrion_vmir` has no solver and no notion of reachability as a
//! *proof*; `synthyrion_vcompile` cannot read a line of MIR.
//!
//! **The property only this seam establishes: THE ENCODING'S DENOMINATOR IS THE PARSER'S OUTPUT.**
//! `synthyrion_vcompile::panic_free` returns `Unreachable` — a genuine proof — when a function has no
//! divergent blocks. That verdict is only as honest as the set of blocks that crossed the seam. If
//! `synthyrion_vmir` silently dropped the panic block, `panic_free` would return `Unreachable` and be
//! **confidently, provably wrong** — the exact "silently narrowed denominator" defect this project
//! has found seven times. `synthyrion_vcompile` cannot detect it: from inside, a function with no divergent
//! blocks and a function whose divergent block was lost look identical. Only a test that states the
//! panic in MIR text and demands it come back can tell them apart. That is
//! `a_panic_written_in_mir_text_must_survive_the_seam_or_the_proof_is_a_lie` below, and it is the
//! assertion that matters most in this file.
//!
//! **Why these tests can fail.** Break the seam and they go red:
//!   * make `synthyrion_vmir` classify an `assert`/panic terminator as ordinary -> `divergent_blocks()`
//!     empties, `panic_free` returns a vacuous `Unreachable`, and the guard test fires.
//!     **This break was RUN; see the reproving log.**
//!   * drop a successor from a terminator's edge list -> the block stops being reachable, and the
//!     positive `Possible { path }` verdict collapses to `Unreachable`;
//!   * mark a block `Unmodelled` -> `is_trustworthy` goes false and the honesty test fires.
//!
//! None is observable inside either crate: `synthyrion_vmir`'s own tests assert on parse structure and
//! never encode anything; `synthyrion_vcompile`'s run against hand-built `Cfg` values that never came from
//! MIR text, so a parser that produced the wrong `Cfg` would satisfy them perfectly.
//!
//! Deliberately toolchain-FREE — every fixture is hand-written in the syntax rustc emits, so this
//! runs on every machine. A tier-2 seam that silently skipped where no rustc is installed would be a
//! test that cannot fail.

use synthyrion_vcompile::{lower, panic_free, Bound, Reachability};

/// A function whose `assert` can fail. `bb0` branches either to the ordinary continuation `bb1` or
/// to `bb2`, which is a panic. The reachability of `bb2` is stated ONLY by that edge.
const CAN_PANIC: &str = "\
fn checked(_1: u32) -> u32 {
    let mut _0: u32;
    let mut _2: bool;
    bb0: {
        _2 = Lt(move _1, const 10_u32);
        switchInt(move _2) -> [0: bb2, otherwise: bb1];
    }
    bb1: {
        _0 = move _1;
        return;
    }
    bb2: {
        assert(const false, \"index out of bounds\") -> [success: bb1];
    }
}
";

/// The same shape with no divergent block at all — every path returns. `panic_free` must call this
/// `Unreachable`, and that verdict must be EARNED rather than inherited from a parser that lost the
/// panic.
const CANNOT_PANIC: &str = "\
fn total(_1: u32) -> u32 {
    let mut _0: u32;
    let mut _2: bool;
    bb0: {
        _2 = Lt(move _1, const 10_u32);
        switchInt(move _2) -> [0: bb2, otherwise: bb1];
    }
    bb1: {
        _0 = move _1;
        return;
    }
    bb2: {
        _0 = const 0_u32;
        return;
    }
}
";

fn cfg(mir: &str, name: &str) -> synthyrion_vmir::Cfg {
    let cfgs = synthyrion_vmir::parse(mir);
    cfgs.into_iter()
        .find(|c| c.name == name)
        .unwrap_or_else(|| panic!("`{name}` must survive the seam as a Cfg"))
}

/// **The round trip, in the positive direction.** A panic reachable by one branch is stated only in
/// the MIR text and comes back as a `Possible` verdict carrying the block path that reaches it.
#[test]
fn a_reachable_panic_comes_back_with_the_block_path_that_reaches_it() {
    let c = cfg(CAN_PANIC, "checked");

    // The far side did its job first, so a failure below is attributable to the SEAM rather than to
    // an encoder staring at a malformed CFG.
    assert!(
        c.is_trustworthy(),
        "every line of the fixture is modelled, so the Cfg must be trustworthy; an Unmodelled \
         terminator here means synthyrion_vmir handed across a graph with holes synthyrion_vcompile cannot see"
    );
    assert!(
        c.edges_resolve(),
        "every successor named by a terminator must be a block that exists, else the encoding \
         references SAT variables for blocks that were never allocated"
    );

    let divergent = c.divergent_blocks();
    assert!(
        !divergent.is_empty(),
        "`bb2` ends in an assert-false, which is a panic; if synthyrion_vmir does not classify it as \
         divergent, everything downstream proves the wrong thing. blocks: {:?}",
        c.blocks.iter().map(|b| b.id).collect::<Vec<_>>()
    );

    // The encoding must actually allocate a variable per block that crossed. A `Lowering` with no
    // variable for the panic block would encode a question about something else.
    let lowering = lower(&c, Bound::default()).expect("a trustworthy Cfg must lower");
    for b in &divergent {
        assert!(
            lowering.var_for(*b).is_some(),
            "block {b:?} crossed the seam as divergent but the encoding allocated no variable for \
             it — the formula cannot ask about a block it did not encode"
        );
    }

    match panic_free(&c, Bound::default()) {
        Reachability::Possible { path } => {
            assert!(
                !path.is_empty(),
                "a `Possible` verdict must carry the path it found; a bare variant name is the \
                 endpoints restated and would survive an encoder with no edges at all"
            );
            assert!(
                divergent.contains(path.last().expect("non-empty above")),
                "the path must END at a block synthyrion_vmir called divergent, not at an arbitrary \
                 block: path {path:?}, divergent {divergent:?}"
            );
        }
        other => panic!(
            "`bb2` is reachable from `bb0` by the switchInt edge written in the MIR text; the seam \
             lost either the edge or the divergence: {other:?}"
        ),
    }
}

/// **THE ASSERTION THAT MATTERS — the vacuous proof.**
///
/// `panic_free` short-circuits to `Unreachable` when a function has no divergent blocks. That is
/// correct AND it is the most dangerous verdict in the crate, because it is indistinguishable from
/// the verdict a lost panic block produces. `synthyrion_vcompile` cannot tell the difference: from inside,
/// "no panic exists" and "the panic never arrived" are the same empty set.
///
/// So this test does what neither crate can do alone: it holds the MIR text — where the panic is
/// written in plain sight — against the verdict, and requires the clean bill to be EARNED.
#[test]
fn a_panic_written_in_mir_text_must_survive_the_seam_or_the_proof_is_a_lie() {
    // The clean function: `Unreachable` is the right answer, and it is earned because the fixture
    // genuinely contains no panic.
    let clean = cfg(CANNOT_PANIC, "total");
    assert!(
        clean.is_trustworthy() && clean.edges_resolve(),
        "the clean fixture must itself parse whole, else its verdict is inherited from a failure"
    );
    assert!(
        clean.divergent_blocks().is_empty(),
        "the clean fixture genuinely has no panic; if synthyrion_vmir invents one, the negative half of \
         this test is measuring a fabricated block: {:?}",
        clean.divergent_blocks()
    );
    assert_eq!(
        panic_free(&clean, Bound::default()),
        Reachability::Unreachable,
        "with no divergent block anywhere, panic-freedom is a real proof"
    );

    // The dirty function: the SAME verdict would be catastrophic. This is the whole test.
    let dirty = cfg(CAN_PANIC, "checked");
    let verdict = panic_free(&dirty, Bound::default());
    assert!(
        !verdict.is_proof(),
        "VACUOUS PROOF: `checked` contains `assert(const false)` in `bb2`, written in the MIR text \
         above where anyone can read it, and the pipeline certified it panic-free. This is the \
         silently-narrowed-denominator defect: the proof is only as wide as the block set that \
         crossed the seam, and a lost block makes a confident answer wrong rather than absent. \
         Got: {verdict:?}"
    );

    // And the two fixtures must be genuinely DIFFERENT to the pipeline. If both returned the same
    // verdict for any reason, one of the two halves above would be passing by accident.
    assert_ne!(
        panic_free(&clean, Bound::default()),
        verdict,
        "the two fixtures differ only in whether bb2 panics; if the pipeline cannot tell them \
         apart, it is not reading the terminator at all"
    );
}

/// **The honesty channel.** A block `synthyrion_vmir` could not model must not be silently encoded as
/// ordinary — that would let the solver prove a property about a program it was never shown.
///
/// `synthyrion_vcompile::lower` refuses an untrustworthy `Cfg` rather than encoding it, and the input to
/// that decision comes entirely from the far side of the seam.
#[test]
fn a_block_the_parser_could_not_model_is_refused_rather_than_encoded_as_ordinary() {
    // `bb1` ends in a terminator no version of this parser models. It must NOT be quietly treated as
    // a fallthrough.
    const UNMODELLED: &str = "\
fn opaque(_1: u32) -> u32 {
    let mut _0: u32;
    bb0: {
        _0 = move _1;
        someInscrutableTerminator -> bb1;
    }
    bb1: {
        return;
    }
}
";
    let c = cfg(UNMODELLED, "opaque");
    assert!(
        !c.is_trustworthy(),
        "an Unmodelled terminator must make the whole Cfg untrustworthy; if it does not, the \
         encoding proceeds over a graph missing exactly the edges nobody understood: {:?}",
        c.blocks.iter().map(|b| (b.id, &b.terminator)).collect::<Vec<_>>()
    );
    assert!(
        lower(&c, Bound::default()).is_err(),
        "lowering an untrustworthy Cfg must REFUSE. Encoding it would produce a formula the solver \
         answers confidently about a program it was never shown — a proof of the wrong theorem, \
         which is worse than no proof"
    );
}

/// The unwinding bound is a knob, and `Unknown` must remain a real possibility.
///
/// A bounded checker whose `Unknown` variant can never be produced is a checker that always claims
/// to have decided. This asserts the bound reaches the encoding across the seam and that neither
/// setting silently upgrades an undecided answer into a proof.
#[test]
fn the_unwinding_bound_crosses_the_seam_and_never_upgrades_unknown_into_a_proof() {
    let c = cfg(CAN_PANIC, "checked");
    for unwind in [1u32, 2, 8, 32] {
        let v = panic_free(&c, Bound { unwind });
        assert!(
            !v.is_proof(),
            "no unwinding bound may certify `checked` panic-free — the panic block is reachable at \
             every depth. unwind={unwind}, got {v:?}"
        );
        if let Reachability::Unknown { reason } = &v {
            assert!(
                !reason.is_empty(),
                "an Unknown must SAY why; an unexplained Unknown is indistinguishable from a bug \
                 (unwind={unwind})"
            );
        }
    }
}

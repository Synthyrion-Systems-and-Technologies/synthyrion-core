// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Proofs for what [`Cfg::is_trustworthy`] counts — the CONTROL-FLOW half of the honesty channel.
//!
//! # The measurement these exist because of
//!
//! Taken 2026-08-21 over this tree's whole MIR corpus, `target/debug/deps/*.mir`: **304 crate
//! dumps, 22,513 CFGs, 253,145 edges. 1,975 CFGs were untrustworthy, and 1,945 of them for
//! `unparsed` alone** — no dangling edge, no missing entry, no empty block list anywhere in the
//! tree. Of the 2,750 unparsed LINES, **2,207 (80.2%) were one shape: `debug NAME => <projection>;`**,
//! the annotation rustc emits for every closure upvar captured by field. **226 of the 304 call
//! graphs were incomplete and 153 of them — 68% — for nothing else.**
//!
//! In a separate file from `tests.rs` for that file's own stated reason (R2-file-size, and a
//! 1,200-line file is one write surface that lanes clobber), and beside `rvalue_tests.rs`,
//! `memory_tests.rs` and `ub_tests.rs`, which split for the same reason.

use super::*;

/// Real `rustc --emit=mir` output, copied verbatim from
/// `target/debug/deps/synthyrion_advise-df2d996cca52b336.mir` line 1385. A closure capturing a `String`
/// by reference: rustc names the upvar with a PROJECTED debug annotation, because `text` aliases
/// `_1.0` and not `_1` — which is precisely why `parse_debug` refuses to name a local from it.
const CLOSURE_UPVAR: &str = concat!(
    "fn models::{closure#5}(_1: {owner@example.org:263:18}) -> Option<(&str, &str)> {\n",
    "    debug text => (*(_1.0: &std::string::String));\n",
    "    let mut _0: std::option::Option<(&str, &str)>;\n",
    "    let _2: &str;\n",
    "    let mut _3: &str;\n",
    "    let mut _4: &std::string::String;\n",
    "\n",
    "    bb0: {\n",
    "        _4 = copy (_1.0: &std::string::String);\n",
    "        _2 = <String as Deref>::deref(copy _4) -> [return: bb1, unwind continue];\n",
    "    }\n",
    "\n",
    "    bb1: {\n",
    "        _3 = const 10_u32;\n",
    "        _0 = split_once(copy _2, move _3) -> [return: bb2, unwind continue];\n",
    "    }\n",
    "\n",
    "    bb2: {\n",
    "        return;\n",
    "    }\n",
    "}\n",
);

/// The SAME function with the one `debug` line removed, and nothing else changed.
const CLOSURE_UPVAR_WITHOUT_THE_DEBUG_LINE: &str = concat!(
    "fn models::{closure#5}(_1: {owner@example.org:263:18}) -> Option<(&str, &str)> {\n",
    "    let mut _0: std::option::Option<(&str, &str)>;\n",
    "    let _2: &str;\n",
    "    let mut _3: &str;\n",
    "    let mut _4: &std::string::String;\n",
    "\n",
    "    bb0: {\n",
    "        _4 = copy (_1.0: &std::string::String);\n",
    "        _2 = <String as Deref>::deref(copy _4) -> [return: bb1, unwind continue];\n",
    "    }\n",
    "\n",
    "    bb1: {\n",
    "        _3 = const 10_u32;\n",
    "        _0 = split_once(copy _2, move _3) -> [return: bb2, unwind continue];\n",
    "    }\n",
    "\n",
    "    bb2: {\n",
    "        return;\n",
    "    }\n",
    "}\n",
);

#[test]
fn a_closure_upvar_debug_line_is_still_recorded_and_no_longer_severs_the_control_flow() {
    let c = &parse(CLOSURE_UPVAR)[0];

    // NON-VACUITY FIRST. If the parser ever learns to name this local the line leaves `unparsed`,
    // and every assertion below would then pass for a reason that has nothing to do with the
    // exemption. Pin the fixture to the case it claims to be.
    assert_eq!(
        c.unparsed.len(),
        1,
        "the line must still be RECORDED — the honesty channel is what lets an incomplete parser \
         be trusted, and an exemption that deleted the record would be the exact silence this \
         crate is built to refuse. unparsed: {:?}",
        c.unparsed
    );
    assert!(c.unparsed[0].contains("debug text =>"), "{:?}", c.unparsed);

    // The exemption itself, as the two sets differing by exactly that line.
    assert_eq!(
        c.unparsed_control_flow(),
        Vec::<&str>::new(),
        "a `debug` annotation carries no terminator and no successor, so it can hide no path"
    );
    assert!(c.is_trustworthy(), "unparsed: {:?}", c.unparsed);

    // AND THE CONTROL FLOW IS PROVED IDENTICAL, not merely asserted trustworthy. This is the claim
    // the exemption rests on — that the line changes nothing about the graph. If it ever did, these
    // two parses would differ and no argument about debuginfo would matter.
    let without = &parse(CLOSURE_UPVAR_WITHOUT_THE_DEBUG_LINE)[0];
    assert_eq!(c.blocks, without.blocks, "the blocks must be identical with and without the line");
    assert_eq!(c.params, without.params);
    assert_eq!(
        c.name, without.name,
        "and it must be the same function, or the comparison above compared nothing"
    );
    assert!(
        without.unparsed.is_empty(),
        "the control must have nothing unparsed, or it is not a control: {:?}",
        without.unparsed
    );
}

#[test]
fn an_unparsed_line_that_is_not_a_debug_annotation_still_severs_trust() {
    // SUPERSEDED IN PLACE, 2026-08-21. The reasoning this test was written with, verbatim:
    //
    // > THE DIRECTION THAT MATTERS, as a planted probe: a `switchInt` on a PROJECTED place, which
    // > `parse_switch` cannot read — it takes the last `_`-prefixed token inside the FIRST paren
    // > group, and `(_5.0: bool)` opens a second paren in the way. That is real, still-unfixed,
    // > genuinely LOST CONTROL FLOW (measured: 150 blocks across 57 crates, 2026-08-21), so a CFG
    // > carrying it must stay untrustworthy. If the debuginfo exemption ever widened into a general
    // > "unparsed lines are fine", this is where it would show and nowhere else.
    //
    // Every word of that was true of the parser it was written against, and the probe is retired
    // for the only good reason a probe is ever retired: **the defect it pinned is fixed.**
    // `parse_switch` now matches the discriminant's paren group and reads the arms after it, so
    // that line parses, keeps its two successors, and no longer severs anything. Its residual
    // honesty now lives on the DATA gate — see `a_projected_switch_keeps_its_successors_*` in
    // `tests.rs` — which is a different question from the one this test asks.
    //
    // Keeping the old fixture here would have been worse than deleting it: a test that goes RED
    // when you fix the bug is a test that pins the defect. So the probe is replaced by a line that
    // is STILL genuinely unparseable — inline asm, which is what the remaining 25 non-switch
    // entries in this tree's whole `unparsed_control_flow` residue actually are — and the question
    // is unchanged: a real unparsed line beside an exempt `debug` line must still poison.
    const UNPARSEABLE_BESIDE_A_DEBUG_LINE: &str = concat!(
        "fn f(_1: u32) -> u32 {\n",
        "    debug x => (*(_1.0: &u32));\n",
        "    bb0: {\n",
        "        mov rax, rbx\n",
        "        return;\n",
        "    }\n",
        "}\n",
    );
    let c = &parse(UNPARSEABLE_BESIDE_A_DEBUG_LINE)[0];
    assert!(
        !c.is_trustworthy(),
        "an unread line is an unread line, and the debug line beside it must not launder it: {:?}",
        c.unparsed
    );
    // The MESSAGE as well as the verdict: the surviving reason must be the asm, not the debug.
    let cf = c.unparsed_control_flow();
    assert!(
        cf.iter().any(|l| l.contains("mov rax")),
        "the unreadable line must be the one still counted: {cf:?}"
    );
    assert!(
        !cf.iter().any(|l| l.contains("debug x")),
        "and the debug line must be the one exempted, or this test proves the wrong thing: {cf:?}"
    );
}

#[test]
fn a_truncated_dump_is_not_laundered_by_the_debuginfo_exemption() {
    // The other way a CFG loses paths: the input simply stops. `unparsed` then carries the parser's
    // OWN synthetic note, which is not a `debug` line and must keep poisoning.
    let c = &parse(concat!(
        "fn f(_1: u32) -> u32 {\n",
        "    debug x => (*(_1.0: &u32));\n",
        "    bb0: {\n",
        "        goto -> bb1;\n",
    ))[0];
    assert!(!c.is_trustworthy(), "unparsed: {:?}", c.unparsed);
    assert!(
        !c.unparsed_control_flow().is_empty(),
        "the truncation note must survive the filter: {:?}",
        c.unparsed
    );
}

#[test]
fn the_exemption_needs_both_halves_of_the_annotation_shape() {
    // The predicate is narrow ON PURPOSE. A line that merely begins with the word is not the
    // annotation form and must not be exempted, or `debug` becomes a magic prefix that launders
    // anything a future rustc puts after it.
    assert!(is_debuginfo_annotation("debug text => (*(_1.0: &String));"));
    assert!(is_debuginfo_annotation("    debug x => const 5;"));
    assert!(!is_debuginfo_annotation("debug_assert_thing(_1);"), "no space, no arrow");
    assert!(!is_debuginfo_annotation("debug something without an arrow;"), "no arrow");
    assert!(!is_debuginfo_annotation("switchInt(copy (_5.0: bool)) -> [0: bb2, otherwise: bb1];"));
}

#[test]
fn const_eval_counter_is_a_no_op_statement_and_not_a_lost_line() {
    // The second-largest shape in the residue: 125 occurrences across the tree, each poisoning its
    // whole CFG. It is rustc's const-eval loop tick — assigns nothing, reads nothing — so it
    // belongs beside `nop`, and this pins BOTH halves of the parser to agreeing about that.
    const CEC: &str = concat!(
        "fn f(_1: u32) -> u32 {\n",
        "    bb0: {\n",
        "        StorageLive(_2);\n",
        "        ConstEvalCounter;\n",
        "        _0 = copy _1;\n",
        "        return;\n",
        "    }\n",
        "}\n",
    );
    let c = &parse(CEC)[0];
    assert_eq!(c.unparsed, Vec::<String>::new(), "it must be MODELLED, not exempted");
    assert!(c.is_trustworthy());

    let sts = &c.block(0).expect("bb0 parsed").statements;
    assert_eq!(sts.len(), 3, "the counter is a statement, not a dropped line: {sts:?}");
    let cec = &sts[1];
    assert_eq!(cec.place, None, "it assigns nothing");
    assert_eq!(cec.place_base, None, "so it writes no local, not even partially");
    assert_eq!(cec.rv, Rvalue::Marker(String::from("ConstEvalCounter")));

    // The DATA gate must agree with the CONTROL gate. A statement one half models and the other
    // calls `Unmodelled` would report a known construct as unknown values.
    assert_eq!(c.rvalue_counts().unmodelled, 0, "{:?}", c.unmodelled_rvalues());
    assert!(c.data_is_trustworthy(), "{:?}", c.unmodelled_rvalues());
}

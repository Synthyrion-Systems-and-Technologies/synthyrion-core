// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root, so it carries its own forbid (same note as its siblings).
#![forbid(unsafe_code)]

//! TIER 4 — the `||` on `derive_scan.rs:585`, the pattern-`let` guard in `scan_let`, and the survivor
//! of VAL11's live `synthyrion_suitectl mutate --only derive_scan.rs:585` run (2026-09-23 ~20:50).
//!
//! That run found TWO survivors on the one line. `>=` -> `>` is the measured EQUIVALENT mutant the
//! owner accepted (VAL9-2 / Q130, `tools/synthyrion_suitectl/mutate_equivalent.tsv`); `mutate` now names it
//! as such. The other, `||` -> `&&` (`disjunction-strengthened`), is NOT equivalent — MEASURED by
//! dumping `scan_source` over nine inputs with the mutant planted and removed:
//!
//! ```text
//!   "let 1 = x;"      ORIGINAL unparsed [2], bindings []      MUTANT unparsed [], bindings ["1"]
//!   "fn f() { let"    ORIGINAL unparsed [1]                   MUTANT PANICS: index out of bounds, :585
//! ```
//!
//! (A first guess — a tuple `let (a, b)` — did NOT distinguish them: a later branch catches `(`. The
//! dump found the real inputs.) Two distinguishing inputs, so it is a coverage gap, killed here on the
//! OUTPUT: a literal pattern is an Undecided site that binds no name, and a truncated `let` is an
//! Undecided site, not a panic.

use synthyrion_reach::derive::scan_source;

#[test]
fn a_literal_pattern_let_is_an_undecided_site_and_binds_nothing() {
    let fns = scan_source("fn f() {\n    let 1 = x;\n}\n");
    let f = fns.iter().find(|f| f.name == "f").expect("the scanner must see fn f");
    assert_eq!(f.unparsed, vec![2], "the literal-pattern `let` on line 2 is an unparsed site");
    assert!(f.bindings.is_empty(), "a literal is not a name: {:?}", f.bindings.iter().map(|b| b.name.clone()).collect::<Vec<_>>());
    // CONTROL: an ordinary `let` still binds.
    let g = scan_source("fn g() {\n    let c = 1;\n}\n");
    assert!(g[0].bindings.iter().any(|b| b.name == "c"));
}

#[test]
fn a_let_cut_off_at_the_end_of_the_source_is_undecided_not_a_panic() {
    let fns = std::panic::catch_unwind(|| scan_source("fn f() { let")).expect("scan_source must not panic on a truncated `let`");
    let f = fns.iter().find(|f| f.name == "f").expect("the scanner must see fn f");
    assert_eq!(f.unparsed, vec![1]);
}

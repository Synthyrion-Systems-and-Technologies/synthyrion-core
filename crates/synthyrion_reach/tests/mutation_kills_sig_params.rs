// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — every operator on `derive_scan.rs:380`, the `mut`-stripping guard in
//! `parse_sig_params`, and the survivor of run `927bbb766246e467` that exposed it.
//!
//! # The survivor, and why it is a COVERAGE GAP rather than an equivalent mutant
//!
//! `synthyrion_suitectl mutate` run `927bbb766246e467` (2026-08-21) reported one SURVIVED:
//!
//! ```text
//! site=crates/synthyrion_reach/src/derive_scan.rs:380  class=boundary-off-by-one  mut=>=->>
//! ```
//!
//! Line 380 is the leading-`mut` stripper inside `parse_sig_params`:
//!
//! ```text
//! if piece.len() >= p + 3 && &piece[p..p + 3] == b"mut" && (p + 3 == piece.len() || !is_ident_char(piece[p + 3])) {
//! //             ^^                  ^^                       ^^                 ^^
//! //             (1)                 (3)                      (5)                (7)
//! ```
//!
//! `>=` and `>` differ on EXACTLY ONE input class: a parameter piece whose remaining text from `p`
//! is the three bytes `mut` and nothing after, so `piece.len() == p + 3`. The third conjunct
//! `p + 3 == piece.len()` was written to ADMIT that case, so `>` makes that disjunct dead.
//!
//! **Measured before this file was written, by planting the mutation by hand:**
//!
//! ```text
//!   ORIGINAL   scan_source("fn f(mut) {}")       -> sig_params []
//!   MUTATED    scan_source("fn f(mut) {}")       -> sig_params ["mut"]
//!   MUTATED    cargo test -p synthyrion_reach          -> 39 passed, 0 failed   <- SURVIVED
//! ```
//!
//! The outputs DIFFER, so the mutation is not equivalent and it is not a redundant disjunct: there
//! is a distinguishing input and no fixture in the 39-test suite contained one. That is the
//! definition of a coverage gap, and it is killed here by asserting the OUTPUT — never by asserting
//! which branch ran, which would pin the mutant instead of testing the behaviour.
//!
//! # The contract being asserted, which exists independently of the mutant
//!
//! **`mut` is a Rust keyword and can never be a parameter NAME.** A scanner that reports one has
//! invented a binding, and `derive`'s free/bound analysis looks parameters up by name. The
//! assertion below is that contract, not a restatement of line 380.
//!
//! `scan_source` has no precondition that its input parses — `FnScan::unparsed` exists precisely
//! because the scanner meets text it cannot read, and it is fed MASKED source, so ill-formed
//! parameter text is inside its domain rather than outside it.
//!
//! # The label named ONE operator; the line carries SEVEN
//!
//! `mutation_kills_sweep56.rs` records the same discovery about `derive.rs:139` and `derive.rs:782`
//! — *"Trusting either label to name the line's only operator would have left six unmeasured."*
//! The same holds here: the label named `>=`, and the line carries SEVEN operators.
//!
//! **This table is MEASURED, not predicted.** Each mutation was planted into
//! `derive_scan.rs:380` one at a time, this file was run, and the file restored and checked
//! byte-identical afterwards. The `how it dies` column is what the run actually printed — three of
//! the seven die by a bounds panic INSIDE `derive_scan.rs` rather than by the behavioural
//! difference predicted for them before the plant, and the predicted column was wrong until the
//! measurement corrected it.
//!
//! | # | operator | mutation | how it dies (measured) |
//! |---|---|---|---|
//! | 1 | `piece.len() >= p + 3` | `>=` → `>` | the flagged survivor. `fn f(mut)` → `left: ["mut"] right: []` |
//! | 2 | first `&&` | `&&` → `\|\|` | the slice loses its length guard — panics at `derive_scan.rs:380:46` on all four fixtures |
//! | 3 | `&piece[p..p+3] == b"mut"` | `==` → `!=` | `fn f(mut x: u8)` → `left: [] right: ["x"]`, and two more |
//! | 4 | second `&&` | `&&` → `\|\|` | `fn f(mutx: u8)` → `left: ["x"] right: ["mutx"]`, plus a panic at `380:110` |
//! | 5 | `p + 3 == piece.len()` | `==` → `!=` | `fn f(mut)` panics at `380:110`; `fn f(mutx: u8)` also differs |
//! | 6 | `\|\|` | `\|\|` → `&&` | `fn f(mut)` panics at `380:110`; `fn f(mut x: u8)` → `left: [] right: ["x"]` |
//! | 7 | `!is_ident_char(...)` | drop the `!` | `fn f(mutx: u8)` → `left: ["x"] right: ["mutx"]`, and one more |
//!
//! Operators 2, 5 and 6 are the reason the fixtures below must be RUN and not merely reasoned
//! about: their distinguishing input reaches an out-of-bounds index that only exists when
//! `p + 3 == piece.len()`, which is the same input class the flagged survivor needs.

use synthyrion_reach::derive::*;

/// The parameter names one source's single `fn` reports, in order.
///
/// Returns the whole `Vec` rather than a membership answer so the assertions below can use
/// `assert_eq!` — `left:`/`right:` prints the parameter list a failure actually produced, where
/// `assert!(!names.contains("mut"))` would print nothing but `false`.
fn params_of(src: &str) -> Vec<String> {
    let fns = scan_source(src);
    assert_eq!(fns.len(), 1, "fixture {src:?} must scan to exactly ONE fn");
    fns[0].sig_params.iter().map(|p| p.name.clone()).collect()
}

/// **OPERATORS 1, 5 and 6 — a parameter piece that is the bare keyword `mut`.**
///
/// The only input class on which `>=` and `>` disagree, and the only one that reaches the
/// `p + 3 == piece.len()` disjunct at all. Under `>` the guard declines to strip, the fallback path
/// reads `mut` as an identifier, and `after >= piece.len()` pushes it as a parameter NAME.
///
/// Under `==` → `!=` and under `||` → `&&` the same input indexes `piece[p + 3]` with
/// `p + 3 == piece.len()` and panics, which a test can only observe by supplying the input.
#[test]
fn bare_mut_is_never_reported_as_a_parameter_name() {
    let empty: Vec<String> = Vec::new();
    assert_eq!(params_of("fn f(mut) {}"), empty, "`mut` is a keyword and cannot be a parameter name");
    assert_eq!(params_of("fn f(&mut) {}"), empty, "…after `&` is stripped, the same piece remains");
    assert_eq!(params_of("fn f<'a>(&'a mut) {}"), empty, "…and after a lifetime is stripped");
    assert_eq!(
        params_of("fn f(a: u8, mut) {}"),
        vec!["a".to_string()],
        "a well-formed parameter beside it must still be read"
    );
}

/// **OPERATORS 2 and 4 — the two conjunctions.**
///
/// `A && B && C` parses as `(A && B) && C`; weakening either `&&` to `||` yields `(A || B) && C` and
/// `(A && B) || C`. A three-byte piece that is NOT `mut` and ends exactly there makes `A` and `C`
/// true and `B` false, so both weakenings take the branch the original declines. `p` then advances
/// to `piece.len()`, the loop comes round once more, and `A` is now FALSE — which is the whole
/// point of `A`: it is the LENGTH GUARD on the slice in `B`.
///
/// **Measured rather than predicted.** The first weakening does not merely mis-record a parameter;
/// with `A` no longer able to stop `B`, `&piece[p..p + 3]` indexes past the end and the run panics
/// at `derive_scan.rs:380:46` on every fixture in this file. That is a stronger kill than the
/// behavioural difference this test was written to assert, and it was not visible until the
/// mutation was actually planted.
#[test]
fn a_three_letter_parameter_that_is_not_mut_is_still_read() {
    assert_eq!(params_of("fn f(abc) {}"), vec!["abc".to_string()]);
    assert_eq!(params_of("fn f(xyz) {}"), vec!["xyz".to_string()]);
}

/// **OPERATOR 3 — the `mut` comparison itself.**
///
/// Inverted, the guard strips three bytes from every piece that is NOT `mut`, and passes `mut x`
/// through unstripped. Both directions are asserted so an inversion cannot satisfy one and fail the
/// other unnoticed.
#[test]
fn leading_mut_is_stripped_and_nothing_else_is() {
    assert_eq!(params_of("fn f(mut x: u8) {}"), vec!["x".to_string()], "`mut` stripped, `x` kept");
    assert_eq!(params_of("fn f(y: u8) {}"), vec!["y".to_string()], "no `mut` to strip, `y` kept whole");
}

/// **OPERATOR 7 — the negation on the identifier-character test.**
///
/// `mutx` begins with the three bytes `mut` and continues into an identifier character, so the
/// guard must NOT strip: the parameter is called `mutx`, not `x`. Dropping the `!` strips it and the
/// reported name silently loses three characters.
#[test]
fn an_identifier_merely_starting_with_mut_is_not_stripped() {
    assert_eq!(params_of("fn f(mutx: u8) {}"), vec!["mutx".to_string()]);
    assert_eq!(params_of("fn f(mutable: u8) {}"), vec!["mutable".to_string()]);
}

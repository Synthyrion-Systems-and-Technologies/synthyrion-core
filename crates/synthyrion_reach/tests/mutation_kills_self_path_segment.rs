// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `src/lib.rs` is an
// INNER attribute and reaches none of it (see mutation_kills_sweep56.rs for the 2026-08-21 sweep).
#![forbid(unsafe_code)]

//! `derive_scan.rs` — the `self.<segment>` reader inside `collect_mentions`, and the surviving
//! `conjunction-weakened` mutant `mutate` reported there (lane VAL9, 2026-09-23).
//!
//! # What the survivor was, measured
//!
//! `synthyrion_suitectl mutate` (last_all_run.txt, 2026-09-23T04:34Z) reported
//! `crates/synthyrion_reach/src/derive_scan.rs:792 [conjunction-weakened]` SURVIVED: the line
//!
//! ```text
//! if s < init.len() && is_ident_start(init[s]) {
//! ```
//!
//! with `&&` turned into `||` passed the whole crate suite. Two behaviours separate the halves and
//! NO fixture held either: an initializer that ENDS in `self.` (the `||` form indexes `init[s]` with
//! `s == init.len()` and panics), and a `self.` followed by a byte that is not an identifier start.
//!
//! # And the line was wrong as well as under-tested
//!
//! A tuple-struct field — `self.0` — starts with a DIGIT, which `is_ident_start` refuses. So
//! `let x = self.0;` recorded NO mention at all and the binding came out `Origin::Fixed`: a read of
//! the struct's state reported as a constant, while the identical read by name (`self.count`) comes
//! out `Derived { from: ["self.count"] }`. Pinning the old answer to kill the mutant would have
//! pinned that defect, so the reader now accepts a digit-led segment (`self.0`, `self.0.1`) and the
//! mutant is killed by the truncated-input case instead — a property the scanner owes anyway, since
//! it reads arbitrary text.

use synthyrion_reach::derive::*;
use synthyrion_reach::Origin;

fn origin_of(src: &str, fn_name: &str, binding: &str) -> Origin {
    let fns = scan_source(src);
    let f = fns
        .iter()
        .find(|f| f.name.ends_with(fn_name))
        .unwrap_or_else(|| panic!("fn {fn_name} not scanned from {src:?}: {:?}", fns.iter().map(|f| &f.name).collect::<Vec<_>>()));
    f.bindings
        .iter()
        .find(|b| b.name == binding)
        .unwrap_or_else(|| panic!("binding {binding} not found in {fn_name}: {:?}", f.bindings))
        .origin
        .clone()
}

fn derived_from(o: &Origin) -> Vec<String> {
    match o {
        Origin::Derived { from, .. } => from.clone(),
        other => panic!("expected Derived, got {other:?}"),
    }
}

/// The CONTROL: a named field read is state, and has always been reported as such.
#[test]
fn a_named_self_field_is_a_state_mention() {
    let src = "impl S { pub fn f(&self) { let x = self.count; } }";
    assert_eq!(derived_from(&origin_of(src, "f", "x")), vec![String::from("self.count")]);
}

/// A tuple-struct field is state exactly as a named one is — never `Fixed`.
#[test]
fn a_tuple_field_read_is_a_state_mention_not_a_constant() {
    let src = "impl S { pub fn f(&self) { let x = self.0; let y = self.0.1; } }";
    assert_eq!(derived_from(&origin_of(src, "f", "x")), vec![String::from("self.0")]);
    assert_eq!(derived_from(&origin_of(src, "f", "y")), vec![String::from("self.0.1")]);
}

/// **The kill.** An initializer that ends in `self.` must scan without panicking and record no
/// state path — there is no segment after the dot. Under `s < init.len() || …` this indexes past
/// the end of the initializer.
#[test]
fn an_initializer_ending_in_self_dot_scans_without_panicking_and_names_no_path() {
    let src = "impl S { pub fn f(&self) { let x = self.; } }";
    assert_eq!(origin_of(src, "f", "x"), Origin::Fixed);
}

/// A `self.` followed by something that is neither an identifier nor a digit names no path either
/// — `self . (…)` is not a field read, and must not become `self.` with an empty segment.
#[test]
fn a_self_dot_before_punctuation_names_no_path() {
    let src = "impl S { pub fn f(&self) { let x = self.(1); } }";
    assert_eq!(origin_of(src, "f", "x"), Origin::Fixed);
}

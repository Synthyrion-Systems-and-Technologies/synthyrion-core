// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests for [`crate::ssa`]: a loop-carried guard and a proven inductive bound are exactly what lets a loop's index checks go through --
//! and each way to make them false (an off-by-one guard, a step that escapes the bound) must stay REPORTED.

use crate::loops::{classify_file, FnResult, McFileReport};

fn case(tag: &str, body: &str) -> McFileReport {
    let dir = std::env::temp_dir().join(format!("synthyrion_ssa_{}_{}", tag, std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join(format!("{tag}.rs"));
    std::fs::write(&f, format!("#![forbid(unsafe_code)]\n#![allow(dead_code)]\n{body}\n")).unwrap();
    let r = classify_file(&f);
    let _ = std::fs::remove_dir_all(&dir);
    r.unwrap_or_else(|e| panic!("{tag}: {e}"))
}

fn proven(r: &McFileReport, name: &str) -> bool {
    assert!(r.functions.iter().any(|(n, _)| n == name), "no function {name}");
    r.functions.iter().any(|(n, v)| n == name && !matches!(v, FnResult::Candidate { .. } | FnResult::Unknown { .. }))
}

/// The guard and the index read the same loop-carried `i`: the bounds check and the increment's overflow check are discharged.
#[test]
fn a_guarded_slice_loop_is_proven_for_every_iteration() {
    let r = case(
        "guard_ok",
        "pub fn sum(d: &[u8]) -> u32 { let mut i = 0usize; let mut t = 0u32; while i < d.len() { t = t.wrapping_add(d[i] as u32); i += 1; } t }",
    );
    assert!(proven(&r, "sum"), "{:?}", r.functions);
    assert!(r.fact_lines.iter().any(|l| l.starts_with("ssa sum:")), "{:?}", r.fact_lines);
}

/// PLANTED: the guard is `<=`, so the last iteration indexes one past the end. Must stay REPORTED.
#[test]
fn an_off_by_one_guard_stays_reported() {
    let r = case(
        "guard_red",
        "pub fn sum(d: &[u8]) -> u32 { let mut i = 0usize; let mut t = 0u32; while i <= d.len() { t = t.wrapping_add(d[i] as u32); i += 1; } t }",
    );
    assert!(!proven(&r, "sum"), "d[len] must be a candidate panic: {:?}", r.functions);
}

/// A carried local that the guard does not bound needs its inductive invariant: `n = (n + 1) % 4` stays below 4 on entry (0) and on every step,
/// so the table read after the loop is in range.
#[test]
fn an_inductive_bound_on_a_carried_local_is_proven_and_counted() {
    let src = "const T: [u8; 4] = [1, 2, 3, 4];\n\
               pub fn at(v: &[u8]) -> u8 { let mut n = 0usize; let mut k = 0usize; while k < v.len() { if v[k] == 0 { n = (n + 1) % 4; } k += 1; } T[n] }";
    let r = case("inv_ok", src);
    assert!(proven(&r, "at"), "{:?}", r.functions);
    assert!(r.fact_lines.iter().any(|l| l.starts_with("loop-invariant at:") && l.contains("<= 3")), "{:?}", r.fact_lines);
}

/// PLANTED: the step does NOT keep the counter in range (`% 5` into a four-entry table): the invariant is `<= 7`, the read is reported.
#[test]
fn a_step_that_escapes_the_bound_stays_reported() {
    let src = "const T: [u8; 4] = [1, 2, 3, 4];\n\
               pub fn at(v: &[u8]) -> u8 { let mut n = 0usize; let mut k = 0usize; while k < v.len() { if v[k] == 0 { n = (n + 1) % 5; } k += 1; } T[n] }";
    let r = case("inv_red", src);
    assert!(!proven(&r, "at"), "an index that can reach 4 into four entries must be reported: {:?}", r.functions);
}

/// PLANTED: the step has no bound at all (a plain increment), so there is no invariant and the read is reported.
#[test]
fn an_unbounded_step_leaves_no_invariant() {
    let src = "const T: [u8; 4] = [1, 2, 3, 4];\n\
               pub fn at(v: &[u8]) -> u8 { let mut n = 0usize; let mut k = 0usize; while k < v.len() { if v[k] == 0 { n = n.wrapping_add(1); } k += 1; } T[n] }";
    let r = case("inv_none", src);
    assert!(!proven(&r, "at"), "{:?}", r.functions);
    assert!(!r.fact_lines.iter().any(|l| l.starts_with("loop-invariant at:")), "{:?}", r.fact_lines);
}

/// Versioning is not only for loops: a local assigned twice on a straight path is two values.
#[test]
fn a_reassigned_local_on_a_straight_path_is_versioned() {
    let ok = case("v_ok", "pub fn f(a: usize, t: &[u8; 4]) -> u8 { let mut i = 0usize; i = a & 3; t[i] }");
    assert!(proven(&ok, "f"), "{:?}", ok.functions);
    let bad = case("v_bad", "pub fn f(a: usize, t: &[u8; 4]) -> u8 { let mut i = 0usize; i = a; t[i] }");
    assert!(!proven(&bad, "f"), "an unmasked index must be reported: {:?}", bad.functions);
}

/// PLANTED: a join that sees two different values for a local must not keep a bound only one of them has.
#[test]
fn a_join_of_a_bounded_and_an_unbounded_definition_is_unbounded() {
    let r = case(
        "join_red",
        "pub fn f(a: usize, c: bool, t: &[u8; 4]) -> u8 { let mut i = 0usize; if c { i = a & 3; } else { i = a; } t[i] }",
    );
    assert!(!proven(&r, "f"), "{:?}", r.functions);
}

/// The exact phi keeps what BOTH incoming definitions share: a join of two masked values is masked.
#[test]
fn a_join_of_two_bounded_definitions_keeps_the_bound() {
    let r = case(
        "join_ok",
        "pub fn f(a: usize, c: bool, t: &[u8; 4]) -> u8 { let mut i = 0usize; if c { i = a & 3; } else { i = a & 1; } t[i] }",
    );
    assert!(proven(&r, "f"), "{:?}", r.functions);
}

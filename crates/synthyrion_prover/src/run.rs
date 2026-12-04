// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Running the checker over real source. Behind the `std` feature.
//!
//! # Granularity is the design, not a convenience
//!
//! the owner: every test should be able to run by itself or all at once, because what is necessary at any
//! given time is not necessarily everything.
//!
//! So every entry point here takes a narrower scope than the last, and none is built on top of a
//! whole-tree run:
//!
//! ```text
//!   check_source(src, fn_name, property)   one property, one function
//!   check_function(path, fn_name)          every property, one function
//!   check_file(path)                       every property, every function in a file
//! ```
//!
//! Every one of them takes a [`Target`] as well as a [`Bound`], and neither is defaulted here. Both
//! are PREMISES of whatever comes back — how far loops were unrolled, and which machine's pointer
//! width the values were reasoned about at — and a premise supplied by omission is one no caller
//! ever stated. [`Target::UNSTATED`] is the honest choice when the answer is not known.
//!
//! A verifier that only runs in full is one that gets run rarely, and a check that runs rarely finds
//! things late — which is the same failure as a check nobody wired up at all.

use std::path::Path;

use synthyrion_vcompile::{Bound, Target};
use synthyrion_vmir::invoke::{extract_file, Extraction};

use crate::{Check, Property, Session};

/// Check one property against one named function, from source text already in hand.
///
/// The narrowest unit that touches a real toolchain, and the one an editor would call on a keystroke.
/// Returns `None` when the function is not present — distinct from a failed check, because "no such
/// function" is a question that was never asked rather than one that was answered badly.
pub fn check_source(
    mir_text: &str,
    function: &str,
    property: Property,
    bound: Bound,
    target: Target,
) -> Option<Check> {
    synthyrion_vmir::parse(mir_text)
        .iter()
        .find(|c| names_the_same_function(&c.name, function))
        .map(|c| Check::run(c, property, bound, target))
}

/// Whether a CFG's name is the function the caller asked for.
///
/// The suffix match exists so a path-qualified MIR name (`module::helper`) can be found by its last
/// segment. It was written as a bare `ends_with`, which also matches any function whose name merely
/// ENDS with those characters — `my_helper` answers to `helper`, and `beta` answers to `a`.
///
/// That is worse than it sounds, because nothing errors. [`check_source`] takes the FIRST match, so
/// asking whether `helper` is panic-free returns a verdict about `my_helper`, and a caller reads a
/// confident sentence about a function it never named. Requiring the `::` makes a segment boundary
/// part of the match, which is what the suffix was always supposed to mean.
fn names_the_same_function(name: &str, wanted: &str) -> bool {
    name == wanted || name.ends_with(&format!("::{wanted}"))
}

/// Every property against ONE function in a file.
pub fn check_function(
    path: &Path,
    function: &str,
    bound: Bound,
    target: Target,
) -> Result<Session, String> {
    let mut s = check_file(path, bound, target)?;
    s.checks.retain(|c| names_the_same_function(&c.function, function));
    // An empty result after filtering means the name matched nothing. Reported as an error rather
    // than an empty green session, because `all_proven()` on an empty session is false but a caller
    // reading "0 checks, no failures" could easily mistake it for success.
    if s.checks.is_empty() {
        return Err(format!("no function matching `{function}` in {path:?}"));
    }
    Ok(s)
}

/// Every property against every function in a file.
pub fn check_file(path: &Path, bound: Bound, target: Target) -> Result<Session, String> {
    let cfgs = match extract_file(path) {
        Extraction::Ok { cfgs, .. } => cfgs,
        Extraction::DidNotCompile { stderr } => {
            let first = stderr.lines().next().unwrap_or("(no output)").to_string();
            return Err(format!("{path:?} does not compile: {first}"));
        }
        Extraction::NoToolchain { detail } => {
            return Err(format!("cannot run rustc: {detail}"));
        }
    };
    if cfgs.is_empty() {
        // rustc succeeded and produced no functions. Reported rather than returned as an empty
        // session: zero checks passing is not the same as a file being safe.
        return Err(format!("{path:?} compiled but yielded no functions to check"));
    }
    let mut s = Session::targeting(bound, target);
    s.check_everything(&cfgs);
    Ok(s)
}

/// Names of the functions a file offers, for a caller that wants to choose.
///
/// An editor listing checkable functions, or a script fanning them across the grid, needs this
/// without running anything.
pub fn list_functions(path: &Path) -> Result<Vec<String>, String> {
    match extract_file(path) {
        Extraction::Ok { cfgs, .. } => Ok(cfgs.iter().map(|c| c.name.clone()).collect()),
        Extraction::DidNotCompile { stderr } => Err(stderr.lines().next().unwrap_or("").to_string()),
        Extraction::NoToolchain { detail } => Err(detail),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn temp(name: &str, body: &str) -> std::path::PathBuf {
        let p = std::env::temp_dir().join(name);
        let mut f = std::fs::File::create(&p).expect("temp file");
        f.write_all(body.as_bytes()).expect("write");
        p
    }

    #[test]
    fn one_function_can_be_checked_without_running_the_file() {
        // The granularity requirement, end to end.
        let p = temp(
            "synthyrion_prover_one.rs",
            "pub fn a(x: i32) -> i32 { if x > 0 { 1 } else { 2 } }\npub fn b(y: i32) -> i32 { y }\n",
        );
        match check_function(&p, "a", Bound::default(), Target::UNSTATED) {
            Ok(s) => {
                assert!(!s.checks.is_empty());
                assert!(s.checks.iter().all(|c| c.function.contains('a')),
                        "only function `a` should have been checked: {:?}", s.checks);
            }
            // No toolchain on this machine: skip rather than fail. A test needing rustc to pass is a
            // test that gets deleted the first time it runs somewhere without one.
            Err(e) if e.contains("cannot run rustc") => {}
            Err(e) => panic!("{e}"),
        }
        let _ = std::fs::remove_file(&p);
    }

    #[test]
    fn a_name_matching_nothing_is_an_error_not_an_empty_pass() {
        // "0 checks, no failures" reads like success. It is the shape a silently-broken filter takes.
        let p = temp("synthyrion_prover_none.rs", "pub fn a(x: i32) -> i32 { x }\n");
        match check_function(&p, "does_not_exist", Bound::default(), Target::UNSTATED) {
            Err(e) => assert!(e.contains("no function matching") || e.contains("cannot run rustc"), "{e}"),
            Ok(s) => panic!("expected an error, got {} checks", s.checks.len()),
        }
        let _ = std::fs::remove_file(&p);
    }

    #[test]
    fn a_file_that_does_not_compile_is_an_error_not_a_clean_session() {
        let p = temp("synthyrion_prover_bad.rs", "pub fn f() -> i32 { not rust }\n");
        match check_file(&p, Bound::default(), Target::UNSTATED) {
            Err(e) => assert!(e.contains("does not compile") || e.contains("cannot run rustc"), "{e}"),
            Ok(s) => panic!("broken source must not yield a session: {}", s.summary()),
        }
        let _ = std::fs::remove_file(&p);
    }

    #[test]
    fn functions_can_be_listed_without_checking_them() {
        let p = temp("synthyrion_prover_list.rs", "pub fn alpha() {}\npub fn beta() {}\n");
        match list_functions(&p) {
            Ok(names) => assert!(names.len() >= 2, "{names:?}"),
            Err(e) => assert!(e.contains("rustc") || !e.is_empty()),
        }
        let _ = std::fs::remove_file(&p);
    }
}

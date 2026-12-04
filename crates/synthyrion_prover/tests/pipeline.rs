// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! The four parts working together, on real source compiled by real rustc.
//!
//! Every crate proves its own behaviour. This proves the PIPELINE — that MIR extraction, CFG
//! construction, clause lowering and solving compose into a verdict, which is a different claim and
//! the only one that matters to a user.
//!
//! Skips rather than fails where no toolchain is present: a test requiring rustc to pass is a test
//! that gets deleted the first time it runs somewhere without one.

//! Gated on `std`: the whole file needs a real toolchain to mean anything, and `run` only exists
//! with that feature. Without the gate a plain `cargo test --workspace` fails to COMPILE, which reads
//! as a broken crate rather than an unavailable capability — caught by the full workspace run after a
//! feature-flagged run had passed.
#![cfg(feature = "std")]

use synthyrion_prover::run::{check_file, check_function};
use synthyrion_prover::Property;
use synthyrion_vcompile::{Bound, Target};
use std::io::Write;

fn temp(name: &str, body: &str) -> std::path::PathBuf {
    let p = std::env::temp_dir().join(name);
    let mut f = std::fs::File::create(&p).expect("temp file");
    f.write_all(body.as_bytes()).expect("write");
    p
}

fn skip(e: &str) -> bool {
    e.contains("cannot run rustc")
}

#[test]
fn proof_a_branchy_function_proves_panic_free_end_to_end() {
    // rustc -> MIR -> CFG -> clauses -> DPLL -> verdict. Every part exercised.
    let p = temp(
        "synthyrion_pipeline_clean.rs",
        "pub fn clamp(x: i32) -> i32 { if x < 0 { 0 } else if x > 100 { 100 } else { x } }",
    );
    match check_file(&p, Bound::default(), Target::UNSTATED) {
        Ok(s) => {
            assert!(!s.checks.is_empty(), "the pipeline produced no checks");
            let pf: Vec<_> = s.checks.iter().filter(|c| c.property == Property::PanicFree).collect();
            assert!(!pf.is_empty(), "panic-freedom was never checked");
            assert!(
                pf.iter().all(|c| c.verdict.is_proof()),
                "clamp has no panic path: {:?}",
                pf.iter().map(|c| &c.verdict).collect::<Vec<_>>()
            );
        }
        Err(e) if skip(&e) => {}
        Err(e) => panic!("{e}"),
    }
    let _ = std::fs::remove_file(&p);
}

#[test]
fn proof_an_indexing_function_is_not_proven_safe() {
    // Slice indexing compiles to a bounds check that panics. The checker must NOT prove this
    // panic-free — if it did, every proof it ever produced would be worthless.
    let p = temp(
        "synthyrion_pipeline_panics.rs",
        "pub fn nth(v: &[i32], i: usize) -> i32 { v[i] }",
    );
    match check_file(&p, Bound::default(), Target::UNSTATED) {
        Ok(s) => {
            let pf: Vec<_> = s.checks.iter().filter(|c| c.property == Property::PanicFree).collect();
            assert!(!pf.is_empty(), "panic-freedom was never checked");
            assert!(
                pf.iter().any(|c| c.verdict.needs_attention()),
                "an unchecked index must not read as proven safe: {:?}",
                pf.iter().map(|c| &c.verdict).collect::<Vec<_>>()
            );
        }
        Err(e) if skip(&e) => {}
        Err(e) => panic!("{e}"),
    }
    let _ = std::fs::remove_file(&p);
}

#[test]
fn proof_one_function_can_be_checked_without_the_others() {
    // the owner: what is necessary at any given time is not necessarily everything.
    let p = temp(
        "synthyrion_pipeline_gran.rs",
        "pub fn safe(x: i32) -> i32 { x }\npub fn risky(v: &[i32]) -> i32 { v[0] }",
    );
    match check_function(&p, "safe", Bound::default(), Target::UNSTATED) {
        Ok(s) => {
            assert!(!s.checks.is_empty());
            assert!(
                s.checks.iter().all(|c| c.function.contains("safe")),
                "the filter leaked another function: {:?}",
                s.checks.iter().map(|c| &c.function).collect::<Vec<_>>()
            );
            // ...and checking one function in isolation must not be affected by the other's verdict.
            assert!(s.all_proven(), "`safe` alone should prove: {}", s.summary());
        }
        Err(e) if skip(&e) => {}
        Err(e) => panic!("{e}"),
    }
    let _ = std::fs::remove_file(&p);
}

#[test]
fn proof_the_whole_file_and_one_function_agree_about_that_function() {
    // Running a subset must not change a verdict. If it did, "run just this one" would be a different
    // question from "run everything", and neither answer could be trusted.
    let src = "pub fn a(x: i32) -> i32 { if x > 0 { 1 } else { 2 } }\npub fn b(y: i32) -> i32 { y + 1 }";
    let p = temp("synthyrion_pipeline_agree.rs", src);
    match (check_file(&p, Bound::default(), Target::UNSTATED), check_function(&p, "a", Bound::default(), Target::UNSTATED)) {
        (Ok(all), Ok(one)) => {
            for c in &one.checks {
                let same = all
                    .checks
                    .iter()
                    .find(|x| x.function == c.function && x.property == c.property)
                    .unwrap_or_else(|| panic!("{} / {:?} missing from the full run", c.function, c.property));
                assert_eq!(
                    c.verdict, same.verdict,
                    "running a subset changed the verdict for {} / {:?}",
                    c.function,
                    c.property.name()
                );
            }
        }
        (Err(e), _) | (_, Err(e)) if skip(&e) => {}
        (a, b) => panic!("{a:?} / {b:?}"),
    }
    let _ = std::fs::remove_file(&p);
}

#[test]
fn proof_a_verdict_is_never_produced_from_a_file_that_did_not_compile() {
    // The whole chain's honesty in one assertion: no compile, no CFG, no verdict.
    let p = temp("synthyrion_pipeline_broken.rs", "pub fn f() -> i32 { let = = ; }");
    match check_file(&p, Bound::default(), Target::UNSTATED) {
        Err(e) => assert!(e.contains("does not compile") || skip(&e), "{e}"),
        Ok(s) => panic!("broken source produced {} checks: {}", s.checks.len(), s.summary()),
    }
    let _ = std::fs::remove_file(&p);
}

#[test]
fn proof_a_file_that_compiles_but_offers_no_functions_is_refused_not_reported_as_proven() {
    // `run::check_file` guards exactly this, and says why in its own comment: "zero checks passing is
    // not the same as a file being safe". That guard is the prover's answer to this project's named
    // defect class — an empty denominator read as a pass — and NO TEST COULD REACH IT.
    //
    // Every other test here compiles a fixture that HAS a function, so `cfgs` was never empty: the one
    // input shape the guard exists to refuse was the one shape no fixture built. Found by neutralising
    // the guard and watching this whole suite stay green (`tools/synthyrion_guardmut`, 2026-08-17).
    let p = temp("synthyrion_pipeline_no_functions.rs", "pub struct Empty;\npub const N: i32 = 7;\n");
    match check_file(&p, Bound::default(), Target::UNSTATED) {
        Err(e) => assert!(
            e.contains("no functions to check") || skip(&e),
            "a function-free file must be refused BY NAME, got: {e}"
        ),
        Ok(s) => panic!(
            "a file with no functions produced a session of {} checks — an empty proof reading as a proof: {}",
            s.checks.len(),
            s.summary()
        ),
    }
    let _ = std::fs::remove_file(&p);
}

#[test]
fn proof_verdicts_are_reproducible() {
    // A verifier whose answer changes between runs cannot gate anything.
    let p = temp("synthyrion_pipeline_repro.rs", "pub fn f(x: i32) -> i32 { if x > 3 { x } else { -x } }");
    match (check_file(&p, Bound::default(), Target::UNSTATED), check_file(&p, Bound::default(), Target::UNSTATED)) {
        (Ok(a), Ok(b)) => {
            assert_eq!(a.checks.len(), b.checks.len());
            for (x, y) in a.checks.iter().zip(b.checks.iter()) {
                assert_eq!(x.verdict, y.verdict, "{} / {:?} was not reproducible", x.function, x.property);
            }
        }
        (Err(e), _) | (_, Err(e)) if skip(&e) => {}
        (a, b) => panic!("{a:?} / {b:?}"),
    }
    let _ = std::fs::remove_file(&p);
}

/// **Stating a pointer width must not manufacture a proof of memory safety.**
///
/// The one regression that would matter most. `v[i]` with `i: usize` compiles to a bounds check
/// that panics; before targets it was refused because `usize` had no width, and it would be very
/// easy for the width to arrive and the check to start looking encodable. It is not: `bv` has no
/// memory model, so the slice LENGTH is still an unmodelled value and nothing constrains `i`
/// against it. If this ever goes red, the data layer has begun proving things about a heap it
/// cannot see — see the C6 gap named in `VALIDATOR_CHARTER.md`.
#[test]
fn proof_a_stated_width_does_not_prove_an_unchecked_index_safe() {
    let p = temp(
        "synthyrion_pipeline_indexed_target.rs",
        "pub fn nth(v: &[i32], i: usize) -> i32 { v[i] }",
    );
    for t in [Target::UNSTATED, Target::host(), Target::pointer_bits(32).expect("32 is a width")] {
        match check_file(&p, Bound::default(), t) {
            Ok(s) => {
                let pf: Vec<_> =
                    s.checks.iter().filter(|c| c.property == Property::PanicFree).collect();
                assert!(!pf.is_empty(), "panic-freedom was never checked under {}", t.premise());
                assert!(
                    pf.iter().any(|c| c.verdict.needs_attention()),
                    "an unchecked index read as PROVEN SAFE under {}: {:?}",
                    t.premise(),
                    pf.iter().map(|c| &c.verdict).collect::<Vec<_>>()
                );
            }
            Err(e) if skip(&e) => {}
            Err(e) => panic!("{e}"),
        }
    }
    let _ = std::fs::remove_file(&p);
}

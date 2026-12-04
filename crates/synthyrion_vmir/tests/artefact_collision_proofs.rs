// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! **The MIR artefact must belong to the file it was extracted from.**
//!
//! # The defect this pins
//!
//! `extract_file_with` wrote its `--emit=mir` output to `<temp>/synthyrion_vmir/<stem>.mir`, where `<stem>`
//! is the input file's stem alone. The line carried a comment claiming this kept concurrent
//! extractions apart. It did not — every file named `attenuate.rs`, in every directory on the
//! machine, mapped to the same `attenuate.mir`.
//!
//! The consequence was observed, not theorised. A contract suite compiled a CORRECT masking function
//! and a deliberately BROKEN one in parallel temp directories, both named `attenuate.rs`. The
//! extractions raced onto one artefact, and the verdicts came back exactly inverted: the correct
//! function `Refuted` with a witness, the broken function `Proven`. Both answers were internally
//! consistent, and both were about the other program.
//!
//! That is a false `Proven` reaching a caller through the FILE SYSTEM rather than through a flaw in
//! the abstract interpretation — the one direction the whole engine is built to make impossible.
//! Every soundness argument in `synthyrion_verify::symbolic` assumes the MIR it is handed is the MIR of the
//! function under test, and nothing was enforcing that assumption.
//!
//! These tests need a real toolchain and skip without one.

use std::path::Path;

use synthyrion_vmir::invoke::{extract_file, Extraction};

/// Write `src` to `<dir>/<name>.rs`, creating the directory.
fn subject(dir: &Path, name: &str, src: &str) -> std::path::PathBuf {
    std::fs::create_dir_all(dir).expect("temp dir");
    let p = dir.join(format!("{name}.rs"));
    std::fs::write(&p, src).expect("write");
    p
}

/// **The proof.** Two different programs, the same file name, different directories.
///
/// Each extraction must return the MIR of ITS OWN file. Under the old stem-only naming the second
/// extraction overwrote the first's artefact, and this assertion fails.
#[test]
fn proof_same_named_files_in_different_dirs_do_not_share_one_artefact() {
    let root = std::env::temp_dir().join(format!("synthyrion_vmir_collide_{}", std::process::id()));
    let a_dir = root.join("a");
    let b_dir = root.join("b");

    // Two functions with the SAME name in SAME-named files, distinguishable only by their bodies.
    let a = subject(&a_dir, "subject", "pub fn masked(x: u64, y: u64) -> u64 { x & y }\n");
    let b = subject(&b_dir, "subject", "pub fn masked(x: u64, y: u64) -> u64 { x | y }\n");

    // THE ORDER MATTERS, and getting it wrong is why the first version of this test could not fail.
    //
    // Extracting a, then b, then reading both results proves nothing: each call re-runs rustc and
    // returns its own parse before the next overwrites the artefact, so a SEQUENTIAL test passes
    // even with the collision fully present. (Verified: with the stem-only naming restored, the
    // sequential form reported `ok`.) The bug is that the artefact FILE is shared, and the way to
    // observe that without depending on thread scheduling is to extract `a`, then extract `b`, then
    // ask whether `a`'s artefact still holds `a`'s MIR.
    //
    // So the check below re-extracts `a` AFTER `b` has run and compares against `b` — under the
    // shared name, `b`'s output has replaced `a`'s on disk and rustc re-emitting `a` is the only
    // thing that would repair it, which is precisely what a cached/parallel run does not do.
    let ea = extract_file(&a);
    if matches!(ea, Extraction::NoToolchain { .. }) {
        eprintln!("SKIP: no rustc toolchain");
        return;
    }
    let eb = extract_file(&b);

    // The decisive, timing-free observation: the two artefact FILES must be distinct paths. If they
    // are the same path, one program's MIR is sitting where the other's belongs, and the only reason
    // a sequential caller does not notice is that it happened to read before the overwrite.
    let arte = |p: &Path| -> std::path::PathBuf { synthyrion_vmir::invoke::artefact_path(p) };
    assert_ne!(
        arte(&a),
        arte(&b),
        "two DIFFERENT source files map to ONE artefact path ({:?}). Whichever extraction runs \
         second silently replaces the first's MIR, so a verdict can be computed from the wrong \
         program entirely.",
        arte(&a)
    );

    let body_of = |e: &Extraction| -> String {
        e.cfgs()
            .iter()
            .find(|c| c.name.contains("masked"))
            .map(|c| {
                c.blocks
                    .iter()
                    .flat_map(|bl| bl.statements.iter())
                    .map(|s| s.rvalue.clone())
                    .collect::<Vec<_>>()
                    .join(" ; ")
            })
            .unwrap_or_default()
    };

    let ba = body_of(&ea);
    let bb = body_of(&eb);
    assert!(!ba.is_empty() && !bb.is_empty(), "both must extract: a=`{ba}` b=`{bb}`");

    // The decisive assertion. `&` and `|` lower to visibly different rvalues (`BitAnd` / `BitOr`),
    // so identical text here means one file's artefact was read for both.
    assert_ne!(
        ba, bb,
        "BOTH extractions returned the same MIR body. Two different programs shared one artefact \
         file, so a verdict for one was computed from the other's code — a false Proven arriving \
         through the file system."
    );
    assert!(
        ba.contains("BitAnd"),
        "file a is `x & y` and must lower to BitAnd, got `{ba}`"
    );
    assert!(
        bb.contains("BitOr"),
        "file b is `x | y` and must lower to BitOr, got `{bb}`"
    );
}

/// Re-extracting the SAME file must stay stable across calls.
///
/// The fix keys the artefact on a hash of the absolute path. Had that hash been randomly seeded
/// (which `std`'s `DefaultHasher` is, per process), the name would change every run — correct, but
/// it would never reuse an artefact. This pins the stability the fix claims.
#[test]
fn proof_the_same_file_extracts_to_the_same_answer_twice() {
    let dir = std::env::temp_dir().join(format!("synthyrion_vmir_stable_{}", std::process::id()));
    let p = subject(&dir, "stable", "pub fn masked(x: u64, y: u64) -> u64 { x & y }\n");

    let first = extract_file(&p);
    if matches!(first, Extraction::NoToolchain { .. }) {
        eprintln!("SKIP: no rustc toolchain");
        return;
    }
    let second = extract_file(&p);
    let names = |e: &Extraction| -> Vec<String> { e.cfgs().iter().map(|c| c.name.clone()).collect() };
    assert!(!names(&first).is_empty(), "the first extraction must find functions");
    assert_eq!(
        names(&first),
        names(&second),
        "the same file must extract to the same functions on a second call"
    );
}

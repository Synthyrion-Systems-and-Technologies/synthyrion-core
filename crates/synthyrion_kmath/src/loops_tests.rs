// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
use super::*;

fn scratch(name: &str, src: &str) -> (PathBuf, PathBuf) {
    let dir = std::env::temp_dir().join(format!("synthyrion_kmath_loops_{}_{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join(format!("{name}.rs"));
    std::fs::write(&f, src).unwrap();
    (dir, f)
}

/// The four loops V-548 refused are proven panic-free by induction, and nothing in the file is a candidate.
#[test]
fn the_kernel_pure_loops_are_proven_by_induction() {
    let r = classify_file(&kernel_pure_file()).expect("pure.rs compiles standalone");
    for (n, v) in &r.functions {
        eprintln!("   {n}: {v:?}");
    }
    let by_induction = r.functions_in(|v| matches!(v, FnResult::ProvenByInduction { .. }));
    assert_eq!(by_induction, ["stride_next", "major_frame", "window_at", "partition_next"]);
    assert_eq!(r.count(|v| matches!(v, FnResult::Candidate { .. } | FnResult::Unknown { .. })), 0, "{r:?}");
}

/// THE INDUCTION CAN FAIL: a loop whose body really can overflow (an unchecked add of a loop-carried total)
/// is a candidate panic on the cut graph, never proven.
#[test]
fn an_overflowing_loop_body_is_a_candidate_not_a_proof() {
    let (dir, f) = scratch(
        "hostile",
        "#![forbid(unsafe_code)]\npub fn total(xs: &[u64]) -> u64 { let mut t: u64 = 0; for x in xs { t = t + *x; } t }\n",
    );
    let r = classify_file(&f);
    let _ = std::fs::remove_dir_all(&dir);
    let r = r.expect("compiles");
    let (_, v) = r.functions.iter().find(|(n, _)| n == "total").expect("total checked");
    assert!(matches!(v, FnResult::Candidate { .. }), "{v:?}");
}

/// The safe twin of the hostile loop IS proven by induction -- the check separates the two on the overflow alone.
#[test]
fn the_saturating_twin_is_proven() {
    let (dir, f) = scratch(
        "twin",
        "#![forbid(unsafe_code)]\npub fn total(xs: &[u64]) -> u64 { let mut t: u64 = 0; for x in xs { t = t.saturating_add(*x); } t }\n",
    );
    let r = classify_file(&f);
    let _ = std::fs::remove_dir_all(&dir);
    let r = r.expect("compiles");
    let (_, v) = r.functions.iter().find(|(n, _)| n == "total").expect("total checked");
    assert!(matches!(v, FnResult::ProvenByInduction { .. }), "{v:?}");
}

/// The enum-validity premise is NOT applied to a file that does not forbid unsafe code.
#[test]
fn the_premise_needs_forbid_unsafe() {
    let (dir, f) = scratch("nopremise", "pub fn total(xs: &[u64]) -> u64 { let mut t: u64 = 0; for x in xs { t = t.saturating_add(*x); } t }\n");
    let r = classify_file(&f);
    let _ = std::fs::remove_dir_all(&dir);
    let r = r.expect("compiles");
    let (_, v) = r.functions.iter().find(|(n, _)| n == "total").expect("total checked");
    assert!(matches!(v, FnResult::Candidate { .. }), "without the premise the discriminant arm stays: {v:?}");
}

/// The cut leaves an acyclic graph and names every back edge it cut.
#[test]
fn the_cut_is_acyclic() {
    let cfgs = match extract_file(&kernel_pure_file()) {
        Extraction::Ok { cfgs, .. } => cfgs,
        _ => panic!("pure.rs"),
    };
    for c in &cfgs {
        let (cut, edges) = cut_back_edges(c).expect("cut");
        assert!(back_edges(&cut).is_empty(), "{}", c.name);
        assert_eq!(edges.is_empty(), back_edges(c).is_empty());
    }
}

/// The proof-core census (reported, not gated here): every function of each dependency-free core file.
#[test]
fn proof_core_census() {
    for f in proof_core_files() {
        let r = classify_file(&f).expect("a proof-core file compiles standalone");
        let proven = r.count(|v| matches!(v, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. }));
        eprintln!("CENSUS {:?}: {proven} of {} proven", f.file_name().unwrap_or_default(), r.functions.len());
        for l in &r.fact_lines {
            eprintln!("   FACT {l}");
        }
        for n in &r.fact_dependent {
            eprintln!("   USES FACTS {n}");
        }
        for (n, sites) in blocking_in_file(&f).expect("extracts") {
            eprintln!("   BLOCKED {n}: {sites:?}");
        }
        for (n, v) in &r.functions {
            if !matches!(v, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. }) {
                eprintln!("   NOT PROVEN {n}: {v:?}");
            } else if matches!(v, FnResult::ProvenByInduction { .. }) {
                eprintln!("   by induction {n}: {v:?}");
            }
        }
    }
}

/// The premise's precondition is read from the files: a module file inherits its crate root's `forbid` only
/// when the root declares it; a doc comment that merely MENTIONS the attribute does not count.
#[test]
fn a_module_file_inherits_forbid_unsafe_only_from_a_root_that_declares_it() {
    let dir = std::env::temp_dir().join(format!("synthyrion_kmath_premise_{}", std::process::id())).join("src");
    std::fs::create_dir_all(&dir).unwrap();
    let m = dir.join("phy.rs");
    let other = dir.join("stray.rs");
    std::fs::write(&m, "pub fn f(x: u8) -> u8 { x }\n").unwrap();
    std::fs::write(&other, "pub fn g(x: u8) -> u8 { x }\n").unwrap();
    std::fs::write(dir.join("lib.rs"), "//! Safe Rust (`#![forbid(unsafe_code)]`).\n#![forbid(unsafe_code)]\npub mod phy;\n").unwrap();
    assert!(forbids_unsafe(&m), "a declared module of a forbidding root is safe-only");
    assert!(!forbids_unsafe(&other), "a file the root does not declare inherits nothing");
    std::fs::write(dir.join("lib.rs"), "//! Safe Rust (`#![forbid(unsafe_code)]`).\npub mod phy;\n").unwrap();
    assert!(!forbids_unsafe(&m), "a doc-comment mention is not the attribute");
    assert!(!says_forbid_unsafe("/// see #![forbid(unsafe_code)]\n"));
    let _ = std::fs::remove_dir_all(dir.parent().unwrap());
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `reach_derive` — run the source-derivation scanner across the whole `crates/` tree.
//!
//! This is the deployment half of `synthyrion_reach::derive`: it walks every crate's `src/`, derives
//! parameter origins from the source itself, and reports
//!
//! 1. the CENSUS, every figure with its denominator (crates, files, fns, sites classified
//!    Free / Derived / Fixed / Opaque / UNDECIDED — where UNDECIDED is a reported outcome and is
//!    never folded into Free);
//! 2. the PRIME CANDIDATES — public fns where a binding DERIVED from caller input is then used as
//!    a MAP KEY in the same body (`.insert(`/`.entry(`/`.get(`/…). That is the literal Defect-4
//!    shape (`synthyrion_userdata::put` pre-fix), and each candidate names `file:line` for triage;
//! 3. per-crate derived-binding counts, so adoption work can be sized.
//!
//! A candidate is a CANDIDATE, not a verdict: whether a property quantifies over the derived pair
//! is a claim only a manifest can make (boundary item 5 in the module docs). This tool exists so
//! the next `synthyrion_tls_session::PolicyMaxAge`-class defect is found by a walk of the tree instead
//! of by luck.
//!
//! Usage: `cargo run -p synthyrion_reach --bin reach_derive [-- <workspace_root>]`
//! (defaults to the workspace this crate sits in).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use synthyrion_reach::derive::{scan_source, Census, FnScan};
use synthyrion_reach::Origin;

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            rs_files(&p, out);
        } else if p.extension().map(|x| x == "rs").unwrap_or(false) {
            out.push(p);
        }
    }
}

struct Candidate {
    file: String,
    line: u32,
    fn_name: String,
    binding: String,
    by: String,
    from: Vec<String>,
}

fn main() {
    let root = std::env::args()
        .nth(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..").join(".."));
    let crates_dir = root.join("crates");
    let mut crate_dirs: Vec<PathBuf> = Vec::new();
    if let Ok(rd) = fs::read_dir(&crates_dir) {
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() && p.join("Cargo.toml").exists() {
                crate_dirs.push(p);
            }
        }
    }
    crate_dirs.sort();

    let mut census = Census::default();
    let mut crates_scanned = 0usize;
    let mut candidates: Vec<Candidate> = Vec::new();
    let mut derived_public_by_call = 0usize; // derived bindings via a NAMED call, in public fns
    let mut per_crate: Vec<(String, usize)> = Vec::new(); // (crate, derived bindings)
    // Files that EXIST and could not be read. Reported beside the census, because a sweep's
    // denominator is only honest if what fell out of it is named.
    let mut unreadable: Vec<String> = Vec::new();

    for cdir in &crate_dirs {
        let crate_name = cdir.file_name().unwrap_or_default().to_string_lossy().into_owned();
        let src = cdir.join("src");
        let mut files: Vec<PathBuf> = Vec::new();
        rs_files(&src, &mut files);
        files.sort();
        if files.is_empty() {
            continue;
        }
        crates_scanned += 1;
        let mut crate_derived = 0usize;
        for f in &files {
            // A FILE THIS SWEEP COULD NOT READ IS COUNTED AND NAMED, never dropped.
            //
            // This was `let Ok(text) = fs::read_to_string(f) else { continue };`, which
            // `synthyrion_suitectl regress` rule R3a reported against this file. `census.files` is only
            // incremented AFTER the read, so an unreadable file left the denominator without
            // touching any counter -- and `census.denominator_holds()` below then held trivially,
            // because a file that never entered the census cannot narrow it. The assertion was
            // guarding a population the skip had already left.
            //
            // It is attacker-controllable in the usual way: `read_to_string` fails on invalid
            // UTF-8, so one `0x80` byte appended to a crate's source removes it from this sweep
            // while the report still prints a full crate count. This is the same remedy
            // `Unreadable::read` provides inside `synthyrion_suitectl`, written by hand because a binary
            // in this crate cannot reach that type.
            let text = match fs::read_to_string(f) {
                Ok(t) => t,
                Err(_) => {
                    unreadable.push(
                        f.strip_prefix(&root).unwrap_or(f).to_string_lossy().replace('\\', "/"),
                    );
                    continue;
                }
            };
            let fns: Vec<FnScan> = scan_source(&text);
            census.files += 1;
            census.add_fns(&fns);
            let rel = f.strip_prefix(&root).unwrap_or(f).to_string_lossy().replace('\\', "/");
            for func in &fns {
                for b in &func.bindings {
                    if let Origin::Derived { from, by } = &b.origin {
                        crate_derived += 1;
                        if func.is_public && by != "<expr>" {
                            derived_public_by_call += 1;
                        }
                        if func.is_public && b.used_as_key {
                            candidates.push(Candidate {
                                file: rel.clone(),
                                line: b.line,
                                fn_name: func.name.clone(),
                                binding: b.name.clone(),
                                by: by.clone(),
                                from: from.clone(),
                            });
                        }
                    }
                }
            }
        }
        if crate_derived > 0 {
            per_crate.push((crate_name, crate_derived));
        }
    }

    println!("REACH SOURCE-DERIVATION SWEEP");
    println!("  crate roots under crates/ (DENOMINATOR): {}", crate_dirs.len());
    println!("  crates with source scanned:              {crates_scanned}");
    // Printed on EVERY run including the clean one: a counter shown only when non-zero is one
    // nobody can tell is live, and this line is the evidence the skip above is observable at all.
    println!("  files present but UNREADABLE (NOT scanned): {}", unreadable.len());
    for u in &unreadable {
        println!("      UNREADABLE {u}");
    }
    print!("{}", census.report());
    assert!(census.denominator_holds(), "CENSUS DENOMINATOR NARROWED — this run is invalid");

    println!();
    println!(
        "PRIME CANDIDATES — public fn stores/looks up under a key DERIVED from caller input: {} (all listed)",
        candidates.len()
    );
    for c in &candidates {
        println!(
            "  {}:{} — {}: `{}` derived via `{}` from {:?}, then used as a map key",
            c.file, c.line, c.fn_name, c.binding, c.by, c.from
        );
    }
    println!();
    println!(
        "derived-via-named-call bindings in PUBLIC fns across the tree: {derived_public_by_call} \
         (candidate pool for manifest adoption, not findings)"
    );
    println!();
    println!("per-crate derived-binding counts ({} crates with >=1, of {} scanned):", per_crate.len(), crates_scanned);
    per_crate.sort_by_key(|x| core::cmp::Reverse(x.1));
    for (name, n) in &per_crate {
        println!("  {n:6}  {name}");
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE KERNEL TRUSTED BASE, AS A DENOMINATOR** (KERNEL-MATH-6, 2026-10-14).
//!
//! The census (`census.rs`) started from the kernel's decision functions and grew by hand. "Kernel math finished" cannot be
//! read off a list that someone chose, so this module derives the list FROM THE BUILD: the TCB is the transitive closure of
//! the path dependencies (`[dependencies]` and `[target.*.dependencies]`, never dev- or build-dependencies) of the code that
//! runs in ring 0 --
//! `microkernel`, the `kernel` crate, the firmware boot kernel (`boot_legacy/kernel_legacy`) and the UEFI boot kernel (`boot_uefi`).
//! Every non-test source file of every crate in that closure is counted, and each is in exactly one of three states:
//!
//! * **CHECKED** -- the file compiles standalone (`rustc --emit=mir` on it alone succeeds), so the first-party model
//!   checker measures every function in it (a row in the census table);
//! * **UNREACHED** -- the file imports its crate or another crate, so the checker cannot reach it; its functions are
//!   counted from the source (the denominator) and carry no panic-freedom claim;
//! * (a crate with no CHECKED file at all is **NOT-AT-ALL** in the census; with some, **PARTIAL**; with every function
//!   checked, **IN-CENSUS**.)
//!
//! The table is stated in `docs/kmath/KERNEL_MATH_CENSUS.md` as `TCB-CRATE:` lines and one `TCB-TOTAL:` line, and the census
//! test fails when the document differs from the measurement -- a crate added to the TCB, a file split, or a function added
//! changes the denominator and the gate says so.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use crate::census::{crates_dir, source_fns, CensusScope, CensusState, Mode};

/// One crate of the closure.
#[derive(Clone, Debug)]
pub struct TcbCrate {
    pub name: String,
    pub dir: PathBuf,
    /// Non-test `.rs` files under `src/`, sorted.
    pub files: Vec<PathBuf>,
}

fn synthyrion_os_dir() -> PathBuf {
    crates_dir().join("..")
}

/// The roots: the code that runs in ring 0.
pub fn tcb_roots() -> Vec<PathBuf> {
    let a = synthyrion_os_dir();
    vec![a.join("crates").join("microkernel"), a.join("crates").join("kernel"), a.join("boot_legacy").join("kernel_legacy"), a.join("boot_uefi")]
}

/// The path dependencies a `Cargo.toml` names in its runtime dependency sections.
pub fn manifest_path_deps(manifest: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut in_deps = false;
    for line in manifest.lines() {
        let t = line.trim();
        if t.starts_with('[') {
            let h = t.trim_matches(|c| c == '[' || c == ']');
            in_deps = (h == "dependencies" || h.ends_with(".dependencies")) && !h.contains("dev-") && !h.contains("build-");
            continue;
        }
        if !in_deps || t.starts_with('#') {
            continue;
        }
        if let Some(i) = t.find("path") {
            let rest = &t[i + 4..];
            if let Some(q1) = rest.find('"') {
                if let Some(q2) = rest[q1 + 1..].find('"') {
                    if rest[..q1].trim().trim_start_matches('=').trim().is_empty() || rest[..q1].contains('=') {
                        out.push(rest[q1 + 1..q1 + 1 + q2].to_string());
                    }
                }
            }
        }
    }
    out
}

fn normalize(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            std::path::Component::ParentDir => {
                out.pop();
            }
            std::path::Component::CurDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            let n = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if n != "tests" && n != "benches" && n != "examples" && n != "bin" {
                rs_files(&p, out);
            }
        } else if p.extension().is_some_and(|x| x == "rs") {
            let n = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if !(n.ends_with("_tests.rs") || n == "tests.rs") {
                out.push(p);
            }
        }
    }
}

/// The closure, in name order.
pub fn tcb_closure() -> Vec<TcbCrate> {
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    let mut stack: Vec<PathBuf> = tcb_roots().into_iter().map(|p| normalize(&p)).collect();
    let mut out = Vec::new();
    while let Some(dir) = stack.pop() {
        if !seen.insert(dir.clone()) {
            continue;
        }
        let Ok(manifest) = std::fs::read_to_string(dir.join("Cargo.toml")) else { continue };
        for d in manifest_path_deps(&manifest) {
            stack.push(normalize(&dir.join(d)));
        }
        let mut files = Vec::new();
        rs_files(&dir.join("src"), &mut files);
        let name = dir.file_name().and_then(|n| n.to_str()).unwrap_or("?").to_string();
        out.push(TcbCrate { name, dir, files });
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    out
}

/// The crate-relative module label of a file: `src/lib.rs` -> `""` (the crate itself), `src/a/b.rs` -> `a::b`.
fn module_label(krate: &TcbCrate, file: &Path) -> String {
    let rel = file.strip_prefix(krate.dir.join("src")).unwrap_or(file);
    let s = rel.with_extension("").to_string_lossy().replace('\\', "/");
    let s = s.trim_end_matches("/mod").to_string();
    if s == "lib" || s == "main" {
        String::new()
    } else {
        s.replace('/', "::")
    }
}

/// A file that COULD compile alone: every `use` names `core` / `alloc` / `std`, no `mod x;`, no `crate::` / `super::` / `self::`
/// path, no `extern crate` other than `alloc`, and no `synthyrion_` / `microkernel` path in code. Cheap; the real test is the compile.
fn standalone_candidate(src: &str) -> bool {
    for l in src.lines() {
        let t = l.trim();
        if t.starts_with("//") {
            continue;
        }
        let code = t.split("//").next().unwrap_or("");
        if let Some(rest) = code.strip_prefix("use ").or_else(|| code.strip_prefix("pub use ")).or_else(|| code.strip_prefix("pub(crate) use ")) {
            let first = rest.trim_start_matches("::").split(|c: char| !(c.is_alphanumeric() || c == '_')).next().unwrap_or("");
            if !matches!(first, "core" | "alloc" | "std") {
                return false;
            }
        }
        if (code.starts_with("mod ") || code.starts_with("pub mod ") || code.starts_with("pub(crate) mod ")) && code.ends_with(';') {
            return false;
        }
        if code.contains("crate::") || code.contains("super::") || code.contains("self::") || code.contains("extern crate") && !code.contains("extern crate alloc") {
            return false;
        }
    }
    true
}

/// Every file of the closure that compiles standalone and yields at least one function -- the files the checker measures.
/// Computed once per process (it runs rustc on each candidate).
pub fn checked_files() -> &'static Vec<(String, PathBuf)> {
    static CELL: OnceLock<Vec<(String, PathBuf)>> = OnceLock::new();
    CELL.get_or_init(|| {
        use synthyrion_vmir::invoke::{extract_file, Extraction};
        let mut out = Vec::new();
        for k in tcb_closure() {
            for f in &k.files {
                let Ok(src) = std::fs::read_to_string(f) else { continue };
                if !standalone_candidate(&src) {
                    continue;
                }
                if let Extraction::Ok { cfgs, .. } = extract_file(f) {
                    if !cfgs.is_empty() {
                        let m = module_label(&k, f);
                        let label = if m.is_empty() { k.name.clone() } else { format!("{}::{m}", k.name) };
                        out.push((label, f.clone()));
                    }
                }
            }
        }
        out
    })
}

/// The census scope entries the discovery adds: files already named by the hand-written scope are skipped.
pub fn auto_scope(existing: &[CensusScope]) -> Vec<CensusScope> {
    let known: BTreeSet<PathBuf> = existing.iter().flat_map(|s| s.files.iter().map(|f| normalize(f))).collect();
    checked_files()
        .iter()
        .filter(|(_, f)| !known.contains(&normalize(f)))
        .map(|(label, f)| CensusScope { krate: label.clone(), files: vec![f.clone()], mode: Mode::Checked })
        .collect()
}

/// One crate's line in the table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TcbRow {
    pub name: String,
    pub files: usize,
    pub checked_files: usize,
    /// Functions in checked files (census rows).
    pub checked_fns: usize,
    pub proven: usize,
    pub induction: usize,
    pub blocked: usize,
    /// Functions in files the checker cannot reach (source scan).
    pub unreached_fns: usize,
}

impl TcbRow {
    pub fn total_fns(&self) -> usize {
        self.checked_fns + self.unreached_fns
    }
    pub fn census_status(&self) -> &'static str {
        if self.checked_fns == 0 {
            "NOT-AT-ALL"
        } else if self.unreached_fns == 0 {
            "IN-CENSUS"
        } else {
            "PARTIAL"
        }
    }
    pub fn line(&self) -> String {
        format!(
            "TCB-CRATE: {} files={} checked-files={} fns={} checked={} proven={} induction={} blocked={} unreached={} status={}",
            self.name,
            self.files,
            self.checked_files,
            self.total_fns(),
            self.checked_fns,
            self.proven,
            self.induction,
            self.blocked,
            self.unreached_fns,
            self.census_status()
        )
    }
}

/// The table: from the closure and the measured census map (`m`, keyed `(label, function)`) and the Listed declarations.
pub fn tcb_table(m: &std::collections::BTreeMap<(String, String), CensusState>) -> Vec<TcbRow> {
    let checked: Vec<(String, PathBuf)> = checked_files().clone();
    let mut rows = Vec::new();
    for k in tcb_closure() {
        let mut row = TcbRow {
            name: k.name.clone(),
            files: k.files.len(),
            checked_files: 0,
            checked_fns: 0,
            proven: 0,
            induction: 0,
            blocked: 0,
            unreached_fns: 0,
        };
        // The census labels this crate's rows use: the crate name, or `name::module`.
        let owns = |label: &str| label == k.name || label.starts_with(&format!("{}::", k.name));
        let hand_scope = crate::census::hand_scope();
        let in_hand_checked = |f: &Path| hand_scope.iter().any(|s| s.mode == Mode::Checked && s.files.iter().any(|x| normalize(x) == normalize(f)));
        // A crate measured as one unit: a file counts as checked when the build actually compiled it (a module file the module tree
        // never reaches, or one `cfg`-ed out of the default build, is UNREACHED and counted from its source).
        let unit_dir = hand_scope.iter().find(|s| s.mode == Mode::Crate && s.krate == k.name).and_then(crate::census::crate_dir_of);
        let unit_names: Vec<String> = unit_dir
            .as_ref()
            .and_then(|d| crate::loops::classify_crate(d).ok())
            .map(|r| r.functions.into_iter().map(|(n, _)| n).collect())
            .unwrap_or_default();
        let compiled_by_unit = |f: &Path| -> bool {
            let Some(d) = &unit_dir else { return false };
            let rel = f.strip_prefix(d.join("src")).map(|p| p.to_string_lossy().replace('\\', "/")).unwrap_or_default();
            if rel == "lib.rs" || rel == "main.rs" {
                return true;
            }
            let stem = rel.trim_end_matches(".rs").trim_end_matches("/mod").replace('/', "::");
            let tail = rel.replace('/', "\\");
            unit_names.iter().any(|n| n.starts_with(&format!("{stem}::")) || n.contains(&tail) || n.contains(&rel))
        };
        for f in &k.files {
            let is_checked = in_hand_checked(f) || compiled_by_unit(f) || checked.iter().any(|(_, c)| normalize(c) == normalize(f));
            if is_checked {
                row.checked_files += 1;
            } else if let Ok(src) = std::fs::read_to_string(f) {
                let n = source_fns(&src).map(|v| v.len()).unwrap_or(0);
                row.unreached_fns += n;
            }
        }
        for ((label, _), st) in m.iter().filter(|((l, _), _)| owns(l)) {
            let _ = label;
            match st {
                CensusState::Proven => {
                    row.checked_fns += 1;
                    row.proven += 1;
                }
                CensusState::ProvenByInduction => {
                    row.checked_fns += 1;
                    row.induction += 1;
                }
                CensusState::Blocked(_) => {
                    row.checked_fns += 1;
                    row.blocked += 1;
                }
                CensusState::Listed => {}
            }
        }
        rows.push(row);
    }
    rows
}

/// The lines the document must state: one per crate and the total.
pub fn tcb_lines(rows: &[TcbRow]) -> Vec<String> {
    let mut v: Vec<String> = rows.iter().map(|r| r.line()).collect();
    let sum = |f: &dyn Fn(&TcbRow) -> usize| rows.iter().map(f).sum::<usize>();
    let count = |s: &str| rows.iter().filter(|r| r.census_status() == s).count();
    v.push(format!(
        "TCB-TOTAL: crates={} files={} checked-files={} fns={} checked={} proven={} induction={} blocked={} unreached={} in-census={} partial={} not-at-all={}",
        rows.len(),
        sum(&|r| r.files),
        sum(&|r| r.checked_files),
        sum(&|r| r.total_fns()),
        sum(&|r| r.checked_fns),
        sum(&|r| r.proven),
        sum(&|r| r.induction),
        sum(&|r| r.blocked),
        sum(&|r| r.unreached_fns),
        count("IN-CENSUS"),
        count("PARTIAL"),
        count("NOT-AT-ALL"),
    ));
    v
}

/// Empty = the document states exactly the measured table.
pub fn tcb_verdict(rows: &[TcbRow], doc_text: &str) -> Vec<String> {
    let want = tcb_lines(rows);
    let have: Vec<String> = doc_text.lines().map(|l| l.trim().to_string()).filter(|l| l.starts_with("TCB-")).collect();
    let mut p = Vec::new();
    for w in want.iter().filter(|w| !have.contains(w)) {
        p.push(format!("tcb table: the document does not state `{w}`"));
    }
    for h in have.iter().filter(|h| !want.contains(h)) {
        p.push(format!("tcb table: the document states `{h}` which is not the measured one"));
    }
    p
}

#[cfg(test)]
#[path = "tcb_tests.rs"]
mod tcb_tests;

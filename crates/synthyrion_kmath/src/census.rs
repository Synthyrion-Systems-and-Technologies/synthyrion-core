// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE KERNEL-MATH CENSUS -- what "kernel math finished" means, as a gate** (KERNEL-MATH-4, 2026-10-10).
//!
//! Owner, 2026-10-09 21:50: *"please have the kernel and the kernel math be finished already."* Finished
//! cannot be a feeling and cannot be a typed number, so it is defined here as a CLASSIFICATION of every
//! function in the kernel's decision code, checked against the code on every run:
//!
//! * **Checked files** -- the kernel files that compile STANDALONE (dependency-free), so the first-party
//!   model checker (`synthyrion_prover` over `synthyrion_vmir` / `synthyrion_vsat` / `synthyrion_vcompile`, with
//!   [`crate::loops`]' induction and the counted safe-Rust premise) reaches them unmodified. Every MIR
//!   body is classified by MEASUREMENT: `PROVEN`, `PROVEN-INDUCTION`, or `BLOCKED` with the construct
//!   that blocks it named by [`crate::loops::blocking_sites`].
//! * **Listed files** -- kernel files that do NOT compile standalone (they import the rest of their
//!   crate or another crate). The checker cannot reach them, so each function is classified by
//!   DECLARATION: `COVERED` (citing the validator rows -- refinement, flow, liveness -- whose checks drive
//!   it; every cited row must exist in the register) or `NOT-DEP-FREE` (with the reason and what does
//!   test it).
//!
//! The table lives in `docs/kmath/KERNEL_MATH_CENSUS.md`. [`verdict`] fails when:
//! a function exists that the table does not classify (a NEW function cannot slip in unclassified);
//! the table classifies a function that no longer exists; a Checked function's stated state differs
//! from the measured one (a `PROVEN` claim the checker does not reproduce is a finding, and so is a
//! `BLOCKED` row for a function that is now proven -- the table must move with the code); a `COVERED`
//! row cites no row or a row that does not exist; or the stated totals differ from the counted ones.
//!
//! # Disclosed limits
//!
//! The Listed scan is textual (`fn NAME` outside `#[cfg(test)] mod` blocks), keyed by crate and name, so
//! it survives a file split; two functions of one name in one crate share one row. `PROVEN` means
//! panic-free under the checker's encoding and premises (see [`crate::loops`] and [`crate::mc`]), not
//! functional correctness -- the functional properties are the other kernel-math rows.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::loops::{blocking_in_file, classify_file, FnResult};

/// How a file is classified.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Compiles standalone: every function MEASURED by the model checker.
    Checked,
    /// Does not: every function DECLARED in the table, against the register.
    Listed,
    /// KERNEL-MATH-6: the whole crate compiled as ONE unit (every `mod x;` and `crate::` path resolved, see
    /// `synthyrion_vmir::invoke::extract_crate`); `files` is every source file of the crate and every function the build contains is MEASURED.
    Crate,
}

/// The crate directory (the one holding `Cargo.toml`) of a [`Mode::Crate`] scope: the parent of the `src` directory its first file is in.
pub fn crate_dir_of(s: &CensusScope) -> Option<PathBuf> {
    let f = s.files.first()?;
    f.ancestors().find(|a| a.file_name().is_some_and(|n| n == "src")).and_then(|a| a.parent()).map(|p| p.to_path_buf())
}

/// [`readable_name`] for a function of a whole-crate unit: the MIR name may carry a module prefix (`bindings::<impl at crates\microkernel\src\bindings.rs:141:1: ..>::f`)
/// and the `impl` span lives in whichever file the function is declared in.
pub fn readable_name_in_crate(mir_name: &str, files: &[(PathBuf, String)]) -> String {
    let Some(at) = mir_name.find("<impl at ") else { return mir_name.to_string() };
    let (prefix, rest) = (&mir_name[..at], &mir_name[at..]);
    let spec = &rest["<impl at ".len()..];
    let Some(end) = spec.find(".rs:") else { return mir_name.to_string() };
    // the compiler prints the path relative to the workspace, with the platform's separators; compare lexically normalised components
    let norm = |p: &str| -> Vec<String> {
        let mut v: Vec<String> = Vec::new();
        for c in p.replace('\\', "/").split('/') {
            match c {
                "" | "." => {}
                ".." => {
                    v.pop();
                }
                c => v.push(c.to_string()),
            }
        }
        v
    };
    let want = norm(&spec[..end + 3]);
    let src = files
        .iter()
        .find(|(p, _)| {
            let have = norm(&p.to_string_lossy());
            have.len() >= want.len() && have[have.len() - want.len()..] == want[..]
        })
        .map(|(_, t)| t.as_str());
    match src {
        Some(src) => format!("{prefix}{}", readable_name(rest, src)),
        None => mir_name.to_string(),
    }
}

/// One crate's files in the census.
#[derive(Clone, Debug)]
pub struct CensusScope {
    pub krate: String,
    pub files: Vec<PathBuf>,
    pub mode: Mode,
}

/// `.../10_core/synthyrion_os/crates`.
pub fn crates_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// The repository root (`crates/synthyrion_kmath` is four levels below it).
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..").join("..").join("..")
}

/// The census table.
pub fn census_doc() -> PathBuf {
    repo_root().join("docs").join("kmath").join("KERNEL_MATH_CENSUS.md")
}

/// The validator register (every `COVERED` citation must name a row in it).
pub fn register() -> PathBuf {
    repo_root().join("90_support").join("status").join("validator_plan.toml")
}

/// **THE SCOPE.** The microkernel and the kernel crates its decisions are made in. Checked: the files that
/// compile alone. Listed: the microkernel's other files (every `.rs` in `src/` but `pure.rs`, so a file
/// split keeps every function in scope), the A/B boot-slot decisions and the on-disk format parser.
pub fn census_scope() -> Vec<CensusScope> {
    let mut out = hand_scope();
    // KERNEL-MATH-6: every other file of the kernel trusted base that compiles standalone (`crate::tcb`).
    let auto = crate::tcb::auto_scope(&out);
    out.extend(auto);
    out
}

/// The hand-written part of the scope (the files the census started from).
pub fn hand_scope() -> Vec<CensusScope> {
    let c = crates_dir();
    let lib = |k: &str| c.join(k).join("src").join("lib.rs");
    let mut out: Vec<CensusScope> = vec![];
    // KERNEL-MATH-6: whole crates measured as ONE unit (every module, every `crate::` path). A crate listed here replaces the single
    // files it used to be measured through.
    for k in CRATE_UNITS {
        out.push(CensusScope { krate: (*k).into(), files: crate::loops::crate_sources(&c.join(k)), mode: Mode::Crate });
    }
    for k in ["synthyrion_caps", "synthyrion_pmm", "synthyrion_vmm", "synthyrion_sched_rt", "synthyrion_apic", "synthyrion_hal_arch"] {
        if CRATE_UNITS.contains(&k) {
            continue;
        }
        out.push(CensusScope { krate: k.into(), files: vec![lib(k)], mode: Mode::Checked });
    }
    // The device-facing decision code the kernel's drivers act on (KERNEL-MATH-4 resume, 2026-10-13): module
    // FILES that compile standalone, labelled crate::module so two modules' same-named helpers stay two rows.
    for (k, m) in [("synthyrion_usb", "ehci"), ("synthyrion_usb", "ohci"), ("synthyrion_usb", "hid_report"), ("drv_rtl8168", "phy")] {
        out.push(CensusScope {
            krate: format!("{k}::{m}"),
            files: vec![c.join(k).join("src").join(format!("{m}.rs"))],
            mode: Mode::Checked,
        });
    }
    out.push(CensusScope {
        krate: "synthyrion_netboot".into(),
        files: vec![c.join("synthyrion_netboot").join("src").join("abslot.rs")],
        mode: Mode::Listed,
    });
    out.push(CensusScope { krate: "synthyrion_fs".into(), files: vec![c.join("synthyrion_fs").join("src").join("format.rs")], mode: Mode::Listed });
    out
}

/// The crates measured as one compilation unit. Add a name here and the census builds that crate with its default features and
/// measures every function the build contains.
pub const CRATE_UNITS: &[&str] = &["microkernel", "iommu", "synthyrion_vmm", "synthyrion_sched_rt", "synthyrion_heap"];

/// A function's measured (Checked) or scanned (Listed) state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CensusState {
    Proven,
    ProvenByInduction,
    /// Not proven; the blocking sites, named.
    Blocked(Vec<String>),
    /// Found by the source scan of a Listed file; its state is declared, not measured.
    Listed,
}

impl CensusState {
    /// The table's spelling of a Checked state.
    pub fn state(&self) -> &'static str {
        match self {
            CensusState::Proven => "PROVEN",
            CensusState::ProvenByInduction => "PROVEN-INDUCTION",
            CensusState::Blocked(_) => "BLOCKED",
            CensusState::Listed => "LISTED",
        }
    }
}

/// A readable name for a MIR body. `<impl at FILE:L:C: L2:C2>::f` becomes `Type::f` (from `impl Type`),
/// `<Type as Trait>::f` (from `impl Trait for Type`), or `<Type as Trait>::f` for a built-in derive (the
/// span is the trait's name inside `#[derive(..)]`; the type is the next item). Line numbers are dropped,
/// so an edit elsewhere in the file does not rename every function.
pub fn readable_name(mir_name: &str, src: &str) -> String {
    let Some(rest) = mir_name.strip_prefix("<impl at ") else { return mir_name.to_string() };
    let Some(close) = rest.find(">::") else { return mir_name.to_string() };
    let (inner, tail) = (&rest[..close], &rest[close + 3..]);
    let span_start = inner.split(": ").next().unwrap_or("");
    let span_end = inner.split(": ").nth(1).unwrap_or("");
    let mut it = span_start.rsplitn(3, ':');
    let (Some(col), Some(line)) = (it.next().and_then(|x| x.parse::<usize>().ok()), it.next().and_then(|x| x.parse::<usize>().ok()))
    else {
        return mir_name.to_string();
    };
    let end_col = span_end.split(':').nth(1).and_then(|x| x.parse::<usize>().ok());
    let lines: Vec<&str> = src.lines().collect();
    let Some(text) = lines.get(line.saturating_sub(1)) else { return mir_name.to_string() };
    let chars: Vec<char> = text.chars().collect();
    let a = col.saturating_sub(1).min(chars.len());
    let b = end_col.map(|e| e.saturating_sub(1)).unwrap_or(chars.len()).clamp(a, chars.len());
    let span: String = chars[a..b].iter().collect();
    let span = span.trim();
    let strip_generics = |s: &str| -> String {
        let mut depth = 0i32;
        s.chars()
            .filter(|ch| {
                match ch {
                    '<' => depth += 1,
                    '>' => depth -= 1,
                    _ => return depth == 0,
                }
                false
            })
            .collect::<String>()
            .trim()
            .to_string()
    };
    let owner = if let Some(h) = span.strip_prefix("impl") {
        // `impl<T: Copy> Tr for W<T>`: the leading parameter list goes with the generics.
        let h = strip_generics(h.trim_start());
        match h.split_once(" for ") {
            Some((tr, ty)) => format!("<{} as {}>", ty.trim(), tr.trim()),
            None => h,
        }
    } else {
        // A built-in derive: the span is the trait; the type is the next struct / enum declared.
        let ty = lines[line..]
            .iter()
            .find_map(|l| {
                let t = l.trim_start().trim_start_matches("pub ").trim_start_matches("pub(crate) ");
                t.strip_prefix("struct ").or_else(|| t.strip_prefix("enum ")).map(|r| {
                    r.chars().take_while(|ch| ch.is_alphanumeric() || *ch == '_').collect::<String>()
                })
            })
            .unwrap_or_else(|| "?".into());
        format!("<{ty} as {span}>")
    };
    format!("{owner}::{tail}")
}

/// Every `fn NAME` declared in `src` outside `#[cfg(test)] mod .. { .. }` blocks and comments, sorted and
/// deduplicated. `Err` when a test module's braces do not balance (never a silently shortened list).
pub fn source_fns(src: &str) -> Result<Vec<String>, String> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = BTreeSet::new();
    let mut i = 0;
    while i < lines.len() {
        let t = lines[i].trim();
        if t.starts_with("#[cfg(test)]") {
            // The next line that is not an attribute or a comment.
            let mut j = i + 1;
            while j < lines.len() && (lines[j].trim().starts_with("#[") || lines[j].trim().starts_with("//") || lines[j].trim().is_empty()) {
                j += 1;
            }
            let head = lines.get(j).map(|l| l.trim()).unwrap_or("");
            if (head.starts_with("mod ") || head.starts_with("pub mod ")) && head.contains('{') {
                let mut depth = 0i64;
                let mut k = j;
                loop {
                    let Some(l) = lines.get(k) else {
                        return Err(format!("test module at line {} never closes", j + 1));
                    };
                    let code = l.split("//").next().unwrap_or("");
                    depth += code.matches('{').count() as i64 - code.matches('}').count() as i64;
                    k += 1;
                    if depth <= 0 {
                        break;
                    }
                }
                i = k;
                continue;
            }
            i += 1;
            continue;
        }
        if !t.starts_with("//") {
            let code = t.split("//").next().unwrap_or("");
            let bytes = code.as_bytes();
            let mut p = 0;
            while let Some(off) = code[p..].find("fn ") {
                let at = p + off;
                let boundary = at == 0 || !(bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_');
                let name: String = code[at + 3..].chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                if boundary && !name.is_empty() {
                    out.insert(name);
                }
                p = at + 3;
            }
        }
        i += 1;
    }
    Ok(out.into_iter().collect())
}

/// **MEASURE.** Every function of the scope as `((crate, function), state)`. A Checked function with
/// several MIR bodies (a `const fn` has two) is `PROVEN` only when every body is.
pub fn measure_census(scope: &[CensusScope]) -> Result<BTreeMap<(String, String), CensusState>, String> {
    let mut out: BTreeMap<(String, String), CensusState> = BTreeMap::new();
    for s in scope.iter().filter(|s| s.mode == Mode::Crate) {
        let dir = crate_dir_of(s).ok_or_else(|| format!("{}: no src directory above {:?}", s.krate, s.files.first()))?;
        let r = crate::loops::classify_crate(&dir)?;
        let sources: Vec<(PathBuf, String)> = s.files.iter().map(|f| (f.clone(), std::fs::read_to_string(f).unwrap_or_default())).collect();
        let blocked: BTreeMap<String, Vec<String>> = r.blocking.iter().cloned().collect();
        for (mir, v) in &r.functions {
            let key = (s.krate.clone(), readable_name_in_crate(mir, &sources));
            let m = match v {
                FnResult::Proven { .. } => CensusState::Proven,
                FnResult::ProvenByInduction { .. } => CensusState::ProvenByInduction,
                FnResult::Candidate { .. } | FnResult::Unknown { .. } => CensusState::Blocked(blocked.get(mir).cloned().unwrap_or_default()),
            };
            let merged = match (out.remove(&key), m) {
                (None, m) => m,
                (Some(b @ CensusState::Blocked(_)), _) | (Some(_), b @ CensusState::Blocked(_)) => b,
                (Some(CensusState::ProvenByInduction), _) | (Some(_), CensusState::ProvenByInduction) => CensusState::ProvenByInduction,
                (Some(a), _) => a,
            };
            out.insert(key, merged);
        }
    }
    for s in scope.iter().filter(|s| s.mode != Mode::Crate) {
        for f in &s.files {
            let src = std::fs::read_to_string(f).map_err(|e| format!("{f:?}: {e}"))?;
            match s.mode {
                Mode::Listed => {
                    for n in source_fns(&src).map_err(|e| format!("{f:?}: {e}"))? {
                        out.insert((s.krate.clone(), n), CensusState::Listed);
                    }
                }
                Mode::Crate => {
                    // handled once per crate below the file loop
                }
                Mode::Checked => {
                    let r = classify_file(f)?;
                    let blocked: BTreeMap<String, Vec<String>> = blocking_in_file(f)?.into_iter().collect();
                    for (mir, v) in &r.functions {
                        let key = (s.krate.clone(), readable_name(mir, &src));
                        let m = match v {
                            FnResult::Proven { .. } => CensusState::Proven,
                            FnResult::ProvenByInduction { .. } => CensusState::ProvenByInduction,
                            FnResult::Candidate { .. } | FnResult::Unknown { .. } => {
                                CensusState::Blocked(blocked.get(mir).cloned().unwrap_or_default())
                            }
                        };
                        let merged = match (out.remove(&key), m) {
                            (None, m) => m,
                            (Some(b @ CensusState::Blocked(_)), _) | (Some(_), b @ CensusState::Blocked(_)) => b,
                            (Some(CensusState::ProvenByInduction), _) | (Some(_), CensusState::ProvenByInduction) => {
                                CensusState::ProvenByInduction
                            }
                            (Some(a), _) => a,
                        };
                        out.insert(key, merged);
                    }
                }
            }
        }
    }
    Ok(out)
}

/// One row of the table: `| crate | function | STATE | detail |`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocRow {
    pub krate: String,
    pub func: String,
    pub state: String,
    pub detail: String,
}

const STATES: [&str; 5] = ["PROVEN", "PROVEN-INDUCTION", "BLOCKED", "COVERED", "NOT-DEP-FREE"];

/// Every table row whose third column is one of the five states. Function names are written in
/// backticks in the table; the backticks are dropped here.
pub fn parse_doc(text: &str) -> Vec<DocRow> {
    text.lines()
        .filter_map(|l| {
            let l = l.trim();
            if !l.starts_with('|') {
                return None;
            }
            let cols: Vec<&str> = l.trim_matches('|').split('|').map(|c| c.trim()).collect();
            if cols.len() < 4 || !STATES.contains(&cols[2]) {
                return None;
            }
            Some(DocRow {
                krate: cols[0].trim_matches('`').to_string(),
                func: cols[1].trim_matches('`').to_string(),
                state: cols[2].to_string(),
                detail: cols[3..].join("|").trim().to_string(),
            })
        })
        .collect()
}

/// The `V-NNN` ids defined in the register.
pub fn register_ids(plan: &str) -> BTreeSet<String> {
    plan.lines()
        .filter_map(|l| {
            let t = l.trim();
            let r = t.strip_prefix("id")?.trim_start().strip_prefix('=')?.trim();
            Some(r.trim_matches('"').to_string()).filter(|x| x.starts_with("V-"))
        })
        .collect()
}

/// The `V-NNN` ids a detail cites.
fn cited(detail: &str) -> Vec<String> {
    let mut out = Vec::new();
    let b = detail.as_bytes();
    let mut i = 0;
    while i + 2 < b.len() {
        if b[i] == b'V' && b[i + 1] == b'-' && (i == 0 || !b[i - 1].is_ascii_alphanumeric()) {
            let digits: String = detail[i + 2..].chars().take_while(|c| c.is_ascii_digit()).collect();
            if !digits.is_empty() {
                out.push(format!("V-{digits}"));
            }
        }
        i += 1;
    }
    out
}

/// The counted totals, in the one line the table must state them in.
pub fn totals_line(m: &BTreeMap<(String, String), CensusState>, doc: &[DocRow]) -> String {
    let n = |st: &str| doc.iter().filter(|r| r.state == st).count();
    let proven = m.values().filter(|v| matches!(v, CensusState::Proven)).count();
    let induction = m.values().filter(|v| matches!(v, CensusState::ProvenByInduction)).count();
    let blocked = m.values().filter(|v| matches!(v, CensusState::Blocked(_))).count();
    format!(
        "TOTALS: functions={} proven={proven} proven-induction={induction} blocked={blocked} covered={} not-dep-free={}",
        m.len(),
        n("COVERED"),
        n("NOT-DEP-FREE")
    )
}

/// **THE VERDICT**, pure over its three inputs. Empty = the table classifies exactly the functions that
/// exist, each Checked state is the measured one, every citation resolves, and the totals line is true.
pub fn verdict(
    m: &BTreeMap<(String, String), CensusState>,
    doc_text: &str,
    ids: &BTreeSet<String>,
) -> Vec<String> {
    let doc = parse_doc(doc_text);
    let mut problems = Vec::new();
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
    for r in &doc {
        let key = (r.krate.clone(), r.func.clone());
        if !seen.insert(key.clone()) {
            problems.push(format!("DUPLICATE row {}::{}", r.krate, r.func));
            continue;
        }
        match m.get(&key) {
            None => problems.push(format!("STALE row {}::{} -- no such function in scope any more", r.krate, r.func)),
            Some(CensusState::Listed) => match r.state.as_str() {
                "COVERED" => {
                    let c = cited(&r.detail);
                    if c.is_empty() {
                        problems.push(format!("{}::{} is COVERED but cites no row", r.krate, r.func));
                    }
                    for id in c.iter().filter(|id| !ids.contains(*id)) {
                        problems.push(format!("{}::{} cites {id}, which is not in the register", r.krate, r.func));
                    }
                }
                "NOT-DEP-FREE" if !r.detail.is_empty() => {}
                st => problems.push(format!(
                    "{}::{} is in a file that does not compile standalone; it can be COVERED or NOT-DEP-FREE (with a reason), not {st}",
                    r.krate, r.func
                )),
            },
            Some(meas) => {
                if r.state != meas.state() {
                    problems.push(format!(
                        "{}::{} is stated {} but MEASURED {}{}",
                        r.krate,
                        r.func,
                        r.state,
                        meas.state(),
                        match meas {
                            CensusState::Blocked(s) => format!(" by {s:?}"),
                            _ => String::new(),
                        }
                    ));
                } else if r.state == "BLOCKED" && r.detail.is_empty() {
                    problems.push(format!("{}::{} is BLOCKED with no construct named", r.krate, r.func));
                }
            }
        }
    }
    for (k, v) in m {
        if !seen.contains(k) {
            problems.push(format!("UNCLASSIFIED {}::{} (measured {})", k.0, k.1, v.state()));
        }
    }
    let want = totals_line(m, &doc);
    if !doc_text.lines().any(|l| l.trim().trim_matches('`') == want) {
        problems.push(format!("the totals line is missing or wrong; the counted one is `{want}`"));
    }
    problems
}

/// A draft table for the current measurement (Listed rows as `NOT-DEP-FREE` with an empty reason, to be
/// written by hand) -- printed by the census test so a new function's row is copied, never retyped.
pub fn draft_table(m: &BTreeMap<(String, String), CensusState>) -> String {
    draft_table_with(m, &BTreeMap::new())
}

// ── THE DROP PREMISES A PROVEN ROW RESTS ON (census-premise lane, 2026-10-25) ─────────────────────────────────────────────────────
//
// A function whose drops are discharged by a premise BEYOND KERNEL-MATH-6 -- P3 (cross-crate field resolution), P1 (`core::cell::Ref`/`RefMut`), P2 (a `Drop` type whose
// `drop` fn is PROVEN) -- says so in its row: `| microkernel | `f` | PROVEN | premise: P1 |`. The note is MEASURED (the verdict below fails when a row's note is missing,
// stale or invented), so which premise flipped a row is a fact the document states and `census_rows` carries into the document when it applies the upgrade.

/// `(crate, function) -> "premise: P1+P2"` for every PROVEN / PROVEN-INDUCTION function whose drops rest on a premise beyond KERNEL-MATH-6.
pub fn measure_premise_notes(scope: &[CensusScope]) -> Result<BTreeMap<(String, String), String>, String> {
    let mut out: BTreeMap<(String, String), String> = BTreeMap::new();
    let note = |ps: &[String]| {
        let mut v: Vec<&str> = ps.iter().map(|x| x.as_str()).collect();
        v.sort_unstable();
        format!("premise: {}", v.join("+"))
    };
    for s in scope.iter().filter(|s| s.mode == Mode::Crate) {
        let dir = crate_dir_of(s).ok_or_else(|| format!("{}: no src directory", s.krate))?;
        let r = crate::loops::classify_crate(&dir)?;
        let sources: Vec<(PathBuf, String)> = s.files.iter().map(|f| (f.clone(), std::fs::read_to_string(f).unwrap_or_default())).collect();
        let proven: BTreeSet<&String> = r.functions.iter().filter(|(_, v)| v.panic_free_proven()).map(|(n, _)| n).collect();
        for (mir, ps) in &r.drop_premises {
            if proven.contains(mir) {
                out.insert((s.krate.clone(), readable_name_in_crate(mir, &sources)), note(ps));
            }
        }
    }
    for s in scope.iter().filter(|s| s.mode == Mode::Checked) {
        for f in &s.files {
            let src = std::fs::read_to_string(f).map_err(|e| format!("{f:?}: {e}"))?;
            let r = classify_file(f)?;
            let proven: BTreeSet<&String> = r.functions.iter().filter(|(_, v)| v.panic_free_proven()).map(|(n, _)| n).collect();
            for (mir, ps) in &r.drop_premises {
                if proven.contains(mir) {
                    out.insert((s.krate.clone(), readable_name(mir, &src)), note(ps));
                }
            }
        }
    }
    Ok(out)
}

/// Empty = every PROVEN row that rests on a premise states exactly it, and no row states one it does not rest on.
pub fn premise_verdict(m: &BTreeMap<(String, String), CensusState>, notes: &BTreeMap<(String, String), String>, doc_text: &str) -> Vec<String> {
    let mut p = Vec::new();
    for r in parse_doc(doc_text).iter().filter(|r| r.state == "PROVEN" || r.state == "PROVEN-INDUCTION") {
        let key = (r.krate.clone(), r.func.clone());
        let stated = r.detail.split(';').map(|x| x.trim()).find(|x| x.starts_with("premise:")).map(|x| x.to_string());
        match (notes.get(&key), stated) {
            (Some(want), Some(have)) if *want == have => {}
            (Some(want), have) => p.push(format!("{}::{} rests on `{want}` but its row states {:?}", r.krate, r.func, have)),
            (None, Some(have)) if m.contains_key(&key) => p.push(format!("{}::{} states `{have}` but no drop of it rests on a premise beyond KERNEL-MATH-6", r.krate, r.func)),
            _ => {}
        }
    }
    p
}

/// [`draft_table`] with the premise notes written into the PROVEN rows' detail.
pub fn draft_table_with(m: &BTreeMap<(String, String), CensusState>, notes: &BTreeMap<(String, String), String>) -> String {
    let mut s = String::new();
    for ((k, f), v) in m {
        let detail = match v {
            CensusState::Blocked(sites) => sites.join("; "),
            CensusState::Proven | CensusState::ProvenByInduction => notes.get(&(k.clone(), f.clone())).cloned().unwrap_or_default(),
            _ => String::new(),
        };
        let st = if matches!(v, CensusState::Listed) { "NOT-DEP-FREE" } else { v.state() };
        s.push_str(&format!("| {k} | `{f}` | {st} | {detail} |\n"));
    }
    s
}

#[cfg(test)]
#[path = "census_tests.rs"]
mod census_tests;

// ── KERNEL-MATH-4: THE CALLEE-PANIC AXIS ─────────────────────────────────────────────────────────────
//
// FINDING (2026-10-13). The model checker treats a call that RETURNS as "not a panic site": callees outside
// the file are havocked, never re-proven. So `PROVEN` has always meant "no panic in THIS function's own
// checks", and a Vec/BTreeMap index (`Index::index` is a CALL, not an `assert`), an `Option::expect` or an
// `unwrap` inside a PROVEN function panics on a bad key or index with the table still saying PROVEN. That is
// a claim wider than the measurement, so it is measured here as its own axis instead of left implicit: every
// call, in a Checked function, to a callee on a CURATED list of std functions that panic on a violated
// contract. The list is a LOWER bound (it names the common ones, not every panicking function in `alloc`).

/// The panicking-callee pattern a call's text matches, or `None`.
pub fn callee_panic_kind(func: &str) -> Option<&'static str> {
    let f = func.trim();
    if f.contains(" as Index<") && f.ends_with("::index") {
        return Some("index (Vec/BTreeMap/slice/str `[]`)");
    }
    if f.contains(" as IndexMut<") && f.ends_with("::index_mut") {
        return Some("index_mut (`[]` write)");
    }
    // The method name: the last path segment, its turbofish dropped (`Vec::<u8>::remove`, `x::pow::<u32>`).
    let bare = if f.ends_with('>') { f.rsplit_once("::<").map_or(f, |(h, _)| h) } else { f };
    let name = bare.rsplit("::").next().unwrap_or(bare);
    // Containers, slices, strings and cells: a method that panics on a violated contract.
    const CONTAINER_OWNERS: [&str; 9] = ["Option::", "Result::", "Vec::", "VecDeque::", "String::", "RefCell::", "<[", "core::slice", "core::str"];
    const CONTAINER_PANICS: [&str; 24] = [
        "expect", "unwrap", "expect_err", "unwrap_err", "remove", "insert", "swap_remove", "split_off", "drain", "splice", "swap",
        "split_at", "split_at_mut", "copy_from_slice", "clone_from_slice", "copy_within", "rotate_left", "rotate_right", "chunks",
        "chunks_exact", "windows", "step_by", "reserve", "borrow_mut",
    ];
    if CONTAINER_OWNERS.iter().any(|o| f.starts_with(o) || f.contains(&format!("<impl {o}"))) && CONTAINER_PANICS.contains(&name) {
        return Some("container/slice/option method that panics on a violated contract");
    }
    if f.starts_with("RefCell::") && name == "borrow" {
        return Some("RefCell::borrow (panics when mutably borrowed)");
    }
    // Integer helpers that overflow-panic in a debug build or panic on a zero / negative argument.
    const NUMERIC_PANICS: [&str; 8] = ["pow", "abs", "div_euclid", "rem_euclid", "ilog", "ilog2", "ilog10", "next_power_of_two"];
    if (f.starts_with("core::num") || f.contains("<impl u") || f.contains("<impl i") || f.contains("<impl usize") || f.contains("<impl isize"))
        && NUMERIC_PANICS.contains(&name)
    {
        return Some("integer method that panics on overflow or a zero argument");
    }
    None
}

/// Every call to a curated panicking callee in `cfg`, as `bbN: <call text> (<kind>)`.
pub fn callee_panic_sites(cfg: &synthyrion_vmir::Cfg) -> Vec<String> {
    cfg.blocks
        .iter()
        .filter_map(|b| match &b.terminator {
            synthyrion_vmir::Terminator::Call { func, target: Some(_), .. } => {
                callee_panic_kind(func).map(|k| format!("bb{}: {func} ({k})", b.id))
            }
            _ => None,
        })
        .collect()
}

/// Per Checked function, its curated callee-panic sites (the longest list over a `const fn`'s two bodies).
/// Functions with none are absent.
pub fn measure_callee_panics(scope: &[CensusScope]) -> Result<BTreeMap<(String, String), Vec<String>>, String> {
    use synthyrion_vmir::invoke::{extract_file, Extraction};
    let mut out: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    for s in scope.iter().filter(|s| s.mode == Mode::Crate) {
        let dir = crate_dir_of(s).ok_or_else(|| format!("{}: no src directory", s.krate))?;
        let sources: Vec<(PathBuf, String)> = s.files.iter().map(|f| (f.clone(), std::fs::read_to_string(f).unwrap_or_default())).collect();
        for c in &crate::loops::crate_cfgs(&dir)? {
            let sites = callee_panic_sites(c);
            if sites.is_empty() {
                continue;
            }
            let e = out.entry((s.krate.clone(), readable_name_in_crate(&c.name, &sources))).or_default();
            if sites.len() > e.len() {
                *e = sites;
            }
        }
    }
    for s in scope.iter().filter(|s| s.mode == Mode::Checked) {
        for f in &s.files {
            let src = std::fs::read_to_string(f).map_err(|e| format!("{f:?}: {e}"))?;
            let Extraction::Ok { cfgs, .. } = extract_file(f) else { return Err(format!("{f:?} no longer extracts")) };
            for c in &cfgs {
                let sites = callee_panic_sites(c);
                if sites.is_empty() {
                    continue;
                }
                let e = out.entry((s.krate.clone(), readable_name(&c.name, &src))).or_default();
                if sites.len() > e.len() {
                    *e = sites;
                }
            }
        }
    }
    Ok(out)
}

/// The doc lines that state the axis: one `CALLEE-PANIC: <crate> <function> <n>` per function and the
/// `CALLEE-PANIC-SITES: functions=F sites=S` total.
pub fn callee_lines(m: &BTreeMap<(String, String), Vec<String>>) -> Vec<String> {
    let mut v: Vec<String> = m.iter().map(|((k, f), s)| format!("CALLEE-PANIC: {k} `{f}` {}", s.len())).collect();
    v.push(format!(
        "CALLEE-PANIC-SITES: functions={} sites={}",
        m.len(),
        m.values().map(|s| s.len()).sum::<usize>()
    ));
    v
}

/// Empty = the document states exactly the measured axis (every line, no more, no fewer).
pub fn callee_verdict(m: &BTreeMap<(String, String), Vec<String>>, doc_text: &str) -> Vec<String> {
    let want = callee_lines(m);
    let have: Vec<String> = doc_text
        .lines()
        .map(|l| l.trim().trim_matches('`').to_string())
        .filter(|l| l.starts_with("CALLEE-PANIC"))
        .collect();
    let mut problems = Vec::new();
    for w in &want {
        if !have.iter().any(|h| h == w) {
            problems.push(format!("callee-panic axis: the document does not state `{w}`"));
        }
    }
    for h in &have {
        if !want.iter().any(|w| w == h) {
            problems.push(format!("callee-panic axis: the document states `{h}` which is not the measured one"));
        }
    }
    problems
}

// ── KERNEL-MATH-4: THE STRUCT-INVARIANT PREMISES ─────────────────────────────────────────────────────
//
// A struct invariant (`synthyrion_kmath::sinv`) lets a proof assume "this private field is at most K". Each one is
// a COUNTED premise: proven inductive by the checker (every constructor establishes it, every write
// preserves it) and stated here, per crate, so the number of premises a PROVEN row may rest on is a fact
// the gate checks, not a claim.

/// `STRUCT-INVARIANT: <crate> <invariant line>` for every Checked file, plus the total.
pub fn measure_invariants(scope: &[CensusScope]) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for s in scope.iter().filter(|s| s.mode == Mode::Crate) {
        let dir = crate_dir_of(s).ok_or_else(|| format!("{}: no src directory", s.krate))?;
        for l in crate::loops::classify_crate(&dir)?.fact_lines.iter().filter(|l| l.starts_with("struct-invariant ") || l.starts_with("loop-invariant ")) {
            out.push(format!("STRUCT-INVARIANT: {} {l}", s.krate));
        }
    }
    for s in scope.iter().filter(|s| s.mode == Mode::Checked) {
        for f in &s.files {
            for l in classify_file(f)?.fact_lines.iter().filter(|l| l.starts_with("struct-invariant ") || l.starts_with("loop-invariant ")) {
                out.push(format!("STRUCT-INVARIANT: {} {l}", s.krate));
            }
        }
    }
    out.sort();
    out.dedup();
    out.push(format!("STRUCT-INVARIANT-PREMISES: {}", out.len()));
    Ok(out)
}

/// Empty = the document states exactly the measured premises.
pub fn invariant_verdict(measured: &[String], doc_text: &str) -> Vec<String> {
    let have: Vec<String> =
        doc_text.lines().map(|l| l.trim().trim_matches('`').to_string()).filter(|l| l.starts_with("STRUCT-INVARIANT")).collect();
    let mut p = Vec::new();
    for w in measured.iter().filter(|w| !have.contains(w)) {
        p.push(format!("struct-invariant premises: the document does not state `{w}`"));
    }
    for h in have.iter().filter(|h| !measured.contains(h)) {
        p.push(format!("struct-invariant premises: the document states `{h}` which is not the measured one"));
    }
    p
}

// ── THE ALLOCATOR PREMISE (P2 ruling 2 + HEAP-POINTER-HALF-1), COMPUTED FROM THE MEASUREMENT ──────────────────────────────────────
//
// `Box` / `Vec` / `BTreeMap` deallocation inside a `Drop` type is accepted only on the premise (owner 2026-10-25, HEAP-POINTER-HALF-1, "for heaps, do your recommendation"):
// "the `synthyrion_heap` decision core PROVEN by the census + the pointer half (`synthyrion_hal` kalloc.rs) argued: minimal, in the unsafe-confinement table, a SAFETY note per
// site, host tests of the offset<->address mapping at both arena ends, and the no-allocation-in-ISR scan". The ruling forbids trusting a constant, so BOTH measured
// halves are checked in this very run:
//   (a) `synthyrion_heap` is a census unit (in `CRATE_UNITS`) and EVERY row of it measures PROVEN / PROVEN-INDUCTION (classified with the premise itself still off, so the proof of the
//       allocator never rests on the allocator);
//   (b) the pointer half's tests are present in the tree: a `#[test]` for the kalloc mapping at both arena ends and one for the no-allocation-in-ISR scan, DETECTED by
//       [`pointer_half_tests`] (names below), not assumed. Remove either and the premise falls and every free is BLOCKED again.
// `SYNTHYRION_CENSUS_PREMISES` can only turn it OFF (see `dropfree::heap_switch_allows`). Rows that rest on it read "P2 (pointer half argued, not proven)", never plain.

/// The allocator crate whose rows must all be PROVEN.
pub const ALLOCATOR_CRATE: &str = "synthyrion_heap";

/// The owner ruling this premise rests on (a reference, not a switch).
pub const POINTER_HALF_RULING: &str = "HEAP-POINTER-HALF-1";

/// What the premise is decided from.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeapFacts {
    /// `synthyrion_heap` is a [`Mode::Crate`] unit of the census scope.
    pub in_scope: bool,
    /// Its rows, and how many of them are PROVEN / PROVEN-INDUCTION.
    pub rows: usize,
    pub rows_proven: usize,
    /// The kalloc offset<->address mapping test at both arena ends is present.
    pub mapping_test: bool,
    /// The no-allocation-in-ISR scan test is present.
    pub isr_scan_test: bool,
}

/// Pure. EVERY condition: in scope, at least one row, all rows proven, both tests present.
pub fn allocator_premise(f: &HeapFacts) -> bool {
    f.in_scope && f.rows > 0 && f.rows_proven == f.rows && f.mapping_test && f.isr_scan_test
}

/// `(mapping test present, ISR scan test present)` in the sources under `hal_dir` (the `synthyrion_hal` crate directory).
///
/// DETECTION, by `#[test] fn NAME` in non-comment code: the mapping test is a test whose name contains `both_ends` or `arena_ends` in a file whose path contains `kalloc`;
/// the ISR scan is a test whose name contains `isr` and `alloc`, in any file of the crate. (The HEAP-1 pointer-half lane names its tests so.)
pub fn pointer_half_tests(hal_dir: &Path) -> (bool, bool) {
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        let Ok(rd) = std::fs::read_dir(d) else { return };
        for e in rd.filter_map(|e| e.ok()) {
            let p = e.path();
            if p.is_dir() {
                if e.file_name() != "target" {
                    walk(&p, out);
                }
            } else if p.extension().is_some_and(|x| x == "rs") {
                out.push(p);
            }
        }
    }
    let mut files = Vec::new();
    walk(&hal_dir.join("src"), &mut files);
    walk(&hal_dir.join("tests"), &mut files);
    let (mut mapping, mut isr) = (false, false);
    for f in files {
        let Ok(text) = std::fs::read_to_string(&f) else { continue };
        let kalloc_file = f.to_string_lossy().to_ascii_lowercase().contains("kalloc");
        let lines: Vec<&str> = text.lines().collect();
        for (i, l) in lines.iter().enumerate() {
            if l.trim() != "#[test]" {
                continue;
            }
            // the next line that is a `fn`
            let Some(name) = lines[i + 1..].iter().map(|x| x.trim()).find(|x| !x.starts_with("#[") && !x.starts_with("//")).and_then(|x| {
                let x = x.strip_prefix("pub ").unwrap_or(x);
                x.strip_prefix("fn ").map(|r| r.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>())
            }) else {
                continue;
            };
            let n = name.to_ascii_lowercase();
            if kalloc_file && (n.contains("both_ends") || n.contains("arena_ends")) {
                mapping = true;
            }
            if n.contains("isr") && n.contains("alloc") {
                isr = true;
            }
        }
    }
    (mapping, isr)
}

/// The facts, measured: classifies `synthyrion_heap` (the premise itself is off while this runs) and looks for the pointer half's tests.
pub fn heap_facts_measured() -> Result<HeapFacts, String> {
    let (mapping_test, isr_scan_test) = pointer_half_tests(&crates_dir().join("synthyrion_hal"));
    let scope = hand_scope();
    let Some(s) = scope.iter().find(|s| s.mode == Mode::Crate && s.krate == ALLOCATOR_CRATE) else {
        return Ok(HeapFacts { in_scope: false, rows: 0, rows_proven: 0, mapping_test, isr_scan_test });
    };
    let dir = crate_dir_of(s).ok_or_else(|| format!("{}: no src directory", s.krate))?;
    let r = crate::loops::classify_crate(&dir)?;
    Ok(HeapFacts {
        in_scope: true,
        rows: r.functions.len(),
        rows_proven: r.functions.iter().filter(|(_, v)| v.panic_free_proven()).count(),
        mapping_test,
        isr_scan_test,
    })
}

/// The allocator premise for THIS run, decided once per process (before any crate is classified, see `dropfree::prepare_allocator_premise`). While it is being decided it
/// answers `false`, so `synthyrion_heap` is itself classified without it. A measurement error is `false`.
pub fn allocator_premise_measured() -> bool {
    use std::sync::OnceLock;
    thread_local! {
        static COMPUTING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    static M: OnceLock<bool> = OnceLock::new();
    if COMPUTING.with(|c| c.get()) {
        return false;
    }
    *M.get_or_init(|| {
        COMPUTING.with(|c| c.set(true));
        let v = heap_facts_measured().map(|f| allocator_premise(&f)).unwrap_or(false);
        COMPUTING.with(|c| c.set(false));
        v
    })
}

// ── DIAGNOSTIC: WHICH DROPS ARE STILL SITES ──────────────────────────────────────────────────────────────────────────────────────
//
// For every function of a crate unit that is not proven: the declared type of every `Drop` terminator the drop-free discharge still refuses, grouped by type. Printed by the
// census test next to the draft (stderr only; it decides nothing), so "what is left, and why" is measured, not guessed.

/// `(type, [functions])` for the drops still refused in non-proven functions, most frequent first.
pub fn undischarged_drop_report(scope: &[CensusScope]) -> Result<Vec<(String, Vec<String>)>, String> {
    let mut by_ty: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for s in scope.iter().filter(|s| s.mode == Mode::Crate) {
        let dir = crate_dir_of(s).ok_or_else(|| format!("{}: no src directory", s.krate))?;
        let r = crate::loops::classify_crate(&dir)?;
        let cfgs = crate::loops::crate_cfgs(&dir)?;
        let sources: Vec<(PathBuf, String)> = s.files.iter().map(|f| (f.clone(), std::fs::read_to_string(f).unwrap_or_default())).collect();
        let unproven: BTreeSet<&String> = r.functions.iter().filter(|(_, v)| !v.panic_free_proven()).map(|(n, _)| n).collect();
        let krate = crate::dropfree::crate_name_of(&dir);
        for c in cfgs.iter().filter(|c| unproven.contains(&c.name)) {
            let mut seen = BTreeSet::new();
            for b in &c.blocks {
                if let synthyrion_vmir::Terminator::Drop { place: Some(l), .. } = &b.terminator {
                    let ty = c.decls.iter().find(|d| d.local == *l).and_then(|d| d.ty.clone()).unwrap_or_else(|| "?".into());
                    if !crate::dropfree::within_crate(&krate, || crate::dropfree::plain_type(&ty)) && seen.insert(ty.clone()) {
                        by_ty.entry(ty).or_default().push(format!("{}::{}", s.krate, readable_name_in_crate(&c.name, &sources)));
                    }
                }
            }
        }
    }
    let mut v: Vec<(String, Vec<String>)> = by_ty.into_iter().collect();
    v.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then(a.0.cmp(&b.0)));
    Ok(v)
}

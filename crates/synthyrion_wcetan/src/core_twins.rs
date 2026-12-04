// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **CORE TWINS INSIDE THE ANALYSER** (CORE-TWINS-RED-1 item 3, 2026-11-21). WCET-CORE-TWINS-1 counts, with this analyser, a TWIN body written from core's source shape for every core row of
//! `docs/kernel/wcet/wcet_callee_costs.tsv` that can have one (crate `tools/synthyrion_wcet_twins`) and convicts a declared row that is BELOW its twin's count. It used to live only in the test
//! `tests/core_twins.rs`, which the landing gate does not run: 9c42d262b changed the MIR extractor and landed with that test RED on main. The same check is now a function of the analyser, called by
//! `synthyrion_wcetan check` and `once` (the commands the gate runs, [`problems`]), so a `WCET PROBLEM:` line names the row. The test calls the same functions (no second implementation).
//!
//! WHAT THIS PROVES, AND WHAT IT DOES NOT: every TWIN row is "verified against an equivalent body (twin), not the core instance". The real core instance (optimised MIR from a -Zbuild-std build) is NOT read
//! and stays OPEN. NOTWIN rows are still typed-in numbers.

use crate::{analyse_crate, consts_of, normalise_callee, parse_consts, Tables};
use synthyrion_vmir::invoke::{extract_crate, Extraction};
use synthyrion_wcet::Bound;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// One declared core row: its text and the cost it declares (MIR statements).
#[derive(Clone, Debug)]
pub struct Row {
    pub text: String,
    pub cost: u64,
}

/// What `twins.tsv` says about a row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Disp {
    Twin(String),
    NoTwin(String),
    Kernel(String),
}

/// Where the twins crate lives under a repository root.
pub fn twins_dir(root: &Path) -> PathBuf {
    root.join("10_core").join("synthyrion_os").join("tools").join("synthyrion_wcet_twins")
}

/// The declared core rows of `callee_costs` (text of wcet_callee_costs.tsv), costs evaluated against `constants` (text of wcet_constants.tsv). A derived cost (`@crate::function`) is evaluated by the
/// analyser binary, is not a typed-in core number and carries cost 0 here; the same text twice keeps the LOWER declared cost, the one that can fail.
pub fn read_rows(constants: &str, callee_costs: &str) -> Result<Vec<Row>, String> {
    let consts = consts_of(&parse_consts(constants)?);
    let mut v: Vec<Row> = Vec::new();
    for l in callee_costs.lines() {
        if l.starts_with('#') || l.trim().is_empty() {
            continue;
        }
        let c: Vec<&str> = l.split('\t').collect();
        if c.len() < 3 {
            return Err(format!("malformed callee row: {l}"));
        }
        let cost = if c[1].contains('@') { 0 } else { crate::expr::eval(c[1], &consts).map_err(|e| format!("row {:?}: {e}", c[0]))? };
        if let Some(r) = v.iter_mut().find(|r| r.text == c[0]) {
            r.cost = r.cost.min(cost);
        } else {
            v.push(Row { text: c[0].to_string(), cost });
        }
    }
    Ok(v)
}

/// The dispositions of `twins.tsv`.
pub fn read_map(twins_tsv: &str) -> Result<Vec<(String, Disp)>, String> {
    let mut v = Vec::new();
    for l in twins_tsv.lines() {
        if l.starts_with('#') || l.trim().is_empty() {
            continue;
        }
        let c: Vec<&str> = l.split('\t').collect();
        if c.len() != 3 {
            return Err(format!("malformed twins.tsv row: {l}"));
        }
        let d = match c[1] {
            "TWIN" => Disp::Twin(c[2].to_string()),
            "NOTWIN" => Disp::NoTwin(c[2].to_string()),
            "KERNEL" => Disp::Kernel(c[2].to_string()),
            other => return Err(format!("twins.tsv: unknown disposition {other:?} for {:?}", c[0])),
        };
        v.push((c[0].to_string(), d));
    }
    Ok(v)
}

/// Twin function name -> Ok(MIR statements) or Err(why unbounded), counted from the MIR of the twins crate at `dir` (its own manifest states the opt-level the extractor reads it at).
pub fn twin_costs(dir: &Path) -> Result<BTreeMap<String, Result<u64, String>>, String> {
    let dir = dir.canonicalize().map_err(|e| format!("the twins crate {dir:?}: {e}"))?;
    let Extraction::Ok { cfgs, .. } = extract_crate(&dir) else { return Err("the twin fixture's MIR could not be extracted: no count can be claimed".to_string()) };
    let sources: Vec<(PathBuf, String)> = synthyrion_kmath::loops::crate_sources(&dir).into_iter().map(|f| { let t = std::fs::read_to_string(&f).unwrap_or_default(); (f, t) }).collect();
    let named: Vec<(String, synthyrion_vmir::Cfg)> = cfgs.into_iter().map(|c| (synthyrion_kmath::census::readable_name_in_crate(&c.name, &sources), c)).collect();
    let a = analyse_crate("synthyrion_wcet_twins", &named, &Tables::default());
    Ok(a.functions
        .iter()
        .map(|(n, f)| (n.clone(), match &f.bound { Bound::Cycles(c) => Ok(*c), Bound::Unbounded(r) => Err(crate::describe(r)) }))
        .collect())
}

/// THE CHECK. `rows` are the declared costs (a plant may have understated one); every problem comes back by row text.
pub fn violations(rows: &[Row], map: &[(String, Disp)], twins: &BTreeMap<String, Result<u64, String>>) -> Vec<String> {
    let mut out = Vec::new();
    for r in rows {
        let Some((_, d)) = map.iter().find(|(k, _)| *k == r.text) else {
            out.push(format!("NO DISPOSITION: row {:?} (cost {}) is in wcet_callee_costs.tsv but not in twins.tsv: say TWIN, NOTWIN or KERNEL", r.text, r.cost));
            continue;
        };
        if let Disp::Twin(f) = d {
            match twins.get(&normalise_callee(f)) {
                None => out.push(format!("MISSING TWIN: row {:?} names twin fn {f:?}, which the fixture does not define", r.text)),
                Some(Err(why)) => out.push(format!("UNBOUNDED TWIN: row {:?} twin {f:?} is not bounded by the analyser: {why}", r.text)),
                Some(Ok(n)) if r.cost < *n => out.push(format!("ROW BELOW TWIN: row {:?} declares {} MIR statements but its twin {f:?} counts {n}", r.text, r.cost)),
                Some(Ok(_)) => {}
            }
        }
    }
    for (k, _) in map {
        if !rows.iter().any(|r| r.text == *k) {
            out.push(format!("STALE MAPPING: twins.tsv names row {k:?}, which is no longer in wcet_callee_costs.tsv"));
        }
    }
    out
}

/// The core-twin problems of the tree at `root` whose WCET tables are in `tables`: what `synthyrion_wcetan check` / `once` add to their problem list. A tree with no twins crate and no declared callee row has
/// nothing to check (a fixture); a tree WITH callee rows and no twins crate is a problem (the rows are then unverifiable, which is how a deleted crate must not pass).
pub fn problems(root: &Path, tables: &Path) -> Vec<String> {
    let read = |p: PathBuf| std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()));
    let rows = match read(tables.join("wcet_constants.tsv")).and_then(|c| read(tables.join("wcet_callee_costs.tsv")).map(|r| (c, r))).and_then(|(c, r)| read_rows(&c, &r)) {
        Ok(r) => r,
        Err(e) => return vec![format!("core twins: {e}")],
    };
    let dir = twins_dir(root);
    if !dir.join("Cargo.toml").exists() {
        return if rows.is_empty() { Vec::new() } else { vec![format!("core twins: {} declared core row(s) and no twins crate at {}: nothing verifies them", rows.len(), dir.display())] };
    }
    let map = match read(dir.join("twins.tsv")).and_then(|t| read_map(&t)) {
        Ok(m) => m,
        Err(e) => return vec![format!("core twins: {e}")],
    };
    let mut out = match twin_costs(&dir) {
        Ok(twins) => violations(&rows, &map, &twins),
        Err(e) => return vec![format!("core twins: {e}")],
    };
    // TWIN-SHAPE-1: the same rows must also hold when the twins are read in the kernel's own configuration (opt-level 0)
    match twin_costs_opt0(&dir) {
        Ok(twins0) => out.extend(violations_opt0(&rows, &map, &twins0)),
        Err(e) => out.push(format!("core twins (opt-level 0): {e}")),
    }
    out
}

/// **THE SECOND CONFIGURATION (TWIN-SHAPE-1, 2026-11-27).** The kernel crates are read at opt-level 0 (`synthyrion_vmir` passes `-C opt-level=0`), the twins crate at the opt-level its OWN manifest states under
/// `[package.metadata.synthyrion_vmir]` (3: core's shipped, optimised shape). Generic core instances are compiled inside the kernel crate, so a declared core row must hold under BOTH readings: this counts the same
/// twins with that key set to 0. The crate is copied to a directory unique to this process and call (its own parent, so the extractor's per-parent target is unique too) and the copy is REMOVED afterwards, on
/// every path, by a drop guard. The real tree is never edited.
pub fn twin_costs_opt0(dir: &Path) -> Result<BTreeMap<String, Result<u64, String>>, String> {
    twin_costs_opt0_in(dir, &std::env::temp_dir())
}

/// Same as [`twin_costs_opt0`] with the directory the scratch copy is made under named by the caller (a test passes its OWN, so it can see only its own copy).
pub fn twin_costs_opt0_in(dir: &Path, scratch_parent: &Path) -> Result<BTreeMap<String, Result<u64, String>>, String> {
    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            // a handle still open on Windows (an indexer, a scanner) can fail one attempt: retry briefly
            #[cfg(not(feature = "plant_core_twins_scratch_kept"))]
            for _ in 0..5 {
                if std::fs::remove_dir_all(&self.0).is_ok() || !self.0.exists() {
                    return;
                }
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
        }
    }
    fn copy_tree(from: &Path, to: &Path) -> std::io::Result<()> {
        std::fs::create_dir_all(to)?;
        for e in std::fs::read_dir(from)? {
            let e = e?;
            let (src, dst) = (e.path(), to.join(e.file_name()));
            if src.is_dir() {
                copy_tree(&src, &dst)?;
            } else {
                std::fs::copy(&src, &dst)?;
            }
        }
        Ok(())
    }
    let dir = dir.canonicalize().map_err(|e| format!("the twins crate {dir:?}: {e}"))?;
    let manifest = std::fs::read_to_string(dir.join("Cargo.toml")).map_err(|e| format!("twins Cargo.toml: {e}"))?;
    let mut in_meta = false;
    let mut replaced = false;
    let rewritten: Vec<String> = manifest
        .lines()
        .map(|l| {
            let t = l.trim();
            if t.starts_with('[') {
                in_meta = t == "[package.metadata.synthyrion_vmir]";
            }
            if in_meta && !replaced && t.starts_with("opt-level") {
                replaced = true;
                "opt-level = 0".to_string()
            } else {
                l.to_string()
            }
        })
        .collect();
    if !replaced {
        return Err("the twins manifest states no [package.metadata.synthyrion_vmir] opt-level: the opt-level 0 configuration cannot be built".to_string());
    }
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let scratch = Scratch(scratch_parent.join(format!("synthyrion_core_twins_opt0_{}_{nonce}", std::process::id())));
    let copy = scratch.0.join("synthyrion_wcet_twins");
    copy_tree(&dir.join("src"), &copy.join("src")).map_err(|e| format!("copying the twins sources: {e}"))?;
    std::fs::write(copy.join("Cargo.toml"), rewritten.join("\n") + "\n").map_err(|e| format!("writing the opt-level 0 manifest: {e}"))?;
    if dir.join("Cargo.lock").exists() {
        let _ = std::fs::copy(dir.join("Cargo.lock"), copy.join("Cargo.lock"));
    }
    twin_costs(&copy)
}

/// THE CHECK in the opt-level 0 configuration: only the findings that can differ from the opt-level 3 reading (a row below the twin's opt-level 0 count, a twin the opt-level 0 MIR cannot bound), named as such.
pub fn violations_opt0(rows: &[Row], map: &[(String, Disp)], twins0: &BTreeMap<String, Result<u64, String>>) -> Vec<String> {
    violations(rows, map, twins0)
        .into_iter()
        .filter(|m| m.starts_with("ROW BELOW TWIN") || m.starts_with("UNBOUNDED TWIN"))
        .map(|m| m.replacen("ROW BELOW TWIN", "ROW BELOW TWIN (opt-level 0)", 1).replacen("UNBOUNDED TWIN", "UNBOUNDED TWIN (opt-level 0)", 1))
        .collect()
}

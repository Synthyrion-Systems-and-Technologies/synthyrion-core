// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_wcetan` -- run the static WCET analyser over the crates the entry registry names.
//!
//! ```text
//! synthyrion_wcetan table  --root <repo> --tables <dir> [--out <file>]   print (or write) the per-entry-point table
//! synthyrion_wcetan check  --root <repo> --tables <dir> --doc <file>     exit 1 on any stale row, wrong BOUNDED/PENDING status, capacity the kernel does not enforce, or stale doc
//! synthyrion_wcetan missing --root <repo> --tables <dir> [--all | --entry NAME] [--cross-check]   what is STILL MISSING: every callee with no cost row and every loop with no bound row, per PENDING entry
//!                                                                    (--all: per function, every crate an entry names; --entry: the detail of one entry). Informational: exit 0.
//!                                                                    It LISTS THE ROWS IT CAN REACH; `check` is authoritative. --cross-check runs the normal analysis too and exits 1 if the
//!                                                                    root cause the table names for any PENDING entry is not among the rows listed (the list under-reports).
//! ```
//! synthyrion_wcetan once   --root <repo> --tables <dir> --out <table.md> --check-out <check.txt> --missing-out <missing.md> [--doc <committed table>] --all --cross-check
//!                                                                    WCETAN-ONCE-1: table + check + `missing --all --cross-check` from ONE analysis (the MIR of each crate is extracted once per process). Writes
//!                                                                    exactly what the three separate runs print/write: `--out` = `table --out`; `--check-out` = the stdout of `check --doc <D>` (D = `--doc` when given, else the table
//!                                                                    just written, so a stale committed table is NOT a problem here: the gate regenerates it); `--missing-out` = the stdout of `missing --all --cross-check`.
//!                                                                    Exit 0 = no problem and no CROSS-CHECK FAIL; 1 = a check problem or a CROSS-CHECK FAIL; 2 = error.
//! Tables in `--tables`: `wcet_constants.tsv`, `wcet_loop_bounds.tsv`, `wcet_callee_costs.tsv`, `wcet_entries.tsv`. A callee cost written `@crate::function` is DERIVED by analysing
//! that function (in `<root>/10_core/synthyrion_os/crates/<crate>`) with the same tables; until it is bounded the callee stays uncosted, so a caller of it is refused.

#![forbid(unsafe_code)]

use synthyrion_vmir::invoke::{extract_crate, Extraction};
use synthyrion_wcet::Bound;
use synthyrion_wcetan::expr::{derived_paths, eval_with};
use synthyrion_wcetan::{analyse_crate, check_consts, consts_of, normalise_callee, parse_callees, parse_collections, stale_callees, stale_collections, parse_consts, parse_entries, parse_loops, render_doc, root_cause, verdict, Analysis, CalleeRow, Tables};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

fn arg(name: &str) -> Option<String> {
    let a: Vec<String> = std::env::args().collect();
    a.iter().position(|x| x == name).and_then(|i| a.get(i + 1).cloned())
}

type Named = std::rc::Rc<Vec<(String, synthyrion_vmir::Cfg)>>;

thread_local! {
    /// WCETAN-ONCE-1: the MIR of a crate is extracted ONCE per process, whatever asks for it (the derived-callee passes call `analyse_one` up to eight times per crate; `once` asks for the
    /// analysis AND the missing report). The extraction is a pure function of the crate directory, so the cache changes no output.
    static EXTRACTED: std::cell::RefCell<BTreeMap<String, Named>> = const { std::cell::RefCell::new(BTreeMap::new()) };
    /// `once` only: the `missing --all --cross-check` document, produced inside `run()` where the tables it needs exist.
    static MISSING_DOC: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

fn named_cfgs(os: &Path, k: &str) -> Result<Named, String> {
    let key = format!("{}|{}", os.display(), k);
    if let Some(n) = EXTRACTED.with(|c| c.borrow().get(&key).cloned()) {
        return Ok(n);
    }
    let dir = os.join("crates").join(k);
    let Extraction::Ok { cfgs, .. } = extract_crate(&dir) else { return Err(format!("crate {k}: MIR could not be extracted -- no bound can be claimed")) };
    let sources: Vec<(PathBuf, String)> = synthyrion_kmath::loops::crate_sources(&dir).into_iter().map(|f| { let t = std::fs::read_to_string(&f).unwrap_or_default(); (f, t) }).collect();
    let named: Named = std::rc::Rc::new(cfgs.into_iter().map(|c| (synthyrion_kmath::census::readable_name_in_crate(&c.name, &sources), c)).collect());
    EXTRACTED.with(|c| c.borrow_mut().insert(key, named.clone()));
    Ok(named)
}

fn analyse_one(os: &Path, k: &str, tables: &Tables) -> Result<Analysis, String> {
    let named = named_cfgs(os, k)?;
    Ok(analyse_crate(k, &named, tables))
}

/// [`analyse_one`] that also analyses apart the bodies named by TYPE-QUALIFIED key in `wanted` (DERIVED-ROW-KEY-1).
fn analyse_one_typed(os: &Path, k: &str, tables: &Tables, wanted: &std::collections::BTreeSet<String>) -> Result<Analysis, String> {
    let named = named_cfgs(os, k)?;
    Ok(synthyrion_wcetan::analyse_crate_typed(k, &named, tables, wanted))
}

fn missing_one(os: &Path, k: &str, tables: &Tables) -> Result<synthyrion_wcetan::Gaps, String> {
    let named = named_cfgs(os, k)?;
    Ok(synthyrion_wcetan::missing_crate(k, &named, tables))
}

/// The `missing` report. Provisional costs (callee 0, loop 1) are used ONLY to see past the first refusal; nothing here is a bound. Reachability is by in-crate call edges; an ambiguous name counts every candidate,
/// so a count is an upper bound on the work, never a lower one.
fn missing_report(os: &Path, crates: &[String], entries: &[synthyrion_wcetan::EntryRow], tables: &Tables) -> Result<String, String> {
    let all = std::env::args().any(|a| a == "--all");
    let only = arg("--entry");
    // `--entry a,b,c`: several entries in one run
    let is_only = |n: &str| only.as_deref().is_some_and(|o| o.split(',').any(|x| x == n));
    let mut gaps: BTreeMap<String, synthyrion_wcetan::Gaps> = BTreeMap::new();
    for k in crates {
        gaps.insert(k.clone(), missing_one(os, k, tables)?);
    }
    let mut out = String::from("# synthyrion_wcetan missing (host level; provisional costs only to see past the first refusal, NO bound is claimed; lists the rows it can reach: `check` is authoritative)

");
    out.push_str("| entry | status | functions reached | callee rows to write (DISTINCT callees) | callee lines listed below (one per callee AND calling function) | loop rows to write |\n|---|---|---:|---:|---:|---:|\n");
    let (mut rows, mut sections) = (String::new(), String::new());
    let (mut tot_c, mut tot_l) = (std::collections::BTreeSet::new(), std::collections::BTreeSet::new());
    let mut pending = 0usize;
    for e in entries {
        let Some(g) = gaps.get(&e.krate) else { continue };
        let fns = g.reachable(&normalise_callee(&e.func));
        let (c, l) = g.missing_in(&fns);
        if !e.bounded && !e.reference {
            pending += 1;
        }
        for x in &c {
            tot_c.insert(format!("{}::{x}", e.krate));
        }
        for (f, h) in &l {
            tot_l.insert(format!("{}::{f}#bb{h}", e.krate));
        }
        if (only.is_none() || is_only(&e.name)) && ((!e.bounded && !e.reference) || only.is_some()) {
            rows.push_str(&format!("| {} | {} | {} | {} | {} | {} |\n", e.name, if e.bounded { "BOUNDED" } else { "PENDING" }, fns.len(), g.summary_callee_rows(&fns), g.callee_pairs_in(&fns), l.len()));
        }
        if is_only(&e.name) {
            sections.push_str(&format!("
## entry {}
", e.name));
            sections.push_str("
### functions reached
");
            for f in &fns {
                sections.push_str(&format!("- `{f}`
"));
            }
            sections.push_str(&format!("\n### callee rows missing ({} distinct callees = the rows to write; {} lines below = one per callee and calling function)\n\n", g.summary_callee_rows(&fns), g.callee_pairs_in(&fns)));
            for f in &fns {
                for x in g.callees.get(f).into_iter().flatten() {
                    sections.push_str(&format!("- `{x}` (in `{f}`)
"));
                }
            }
            sections.push_str("
### loop rows missing

");
            for (f, h) in &l {
                sections.push_str(&format!("- `{f}` header bb{h}
"));
            }
        }
    }
    out = synthyrion_wcetan::assemble_missing(&out, &rows, &sections);
    out.push_str(&format!("
**{pending} PENDING entries; across every entry's reachable code: {} distinct callee rows and {} loop rows missing.**
", tot_c.len(), tot_l.len()));
    if all {
        out.push_str("
## every function with a gap (crates the entries name)

");
        for (k, g) in &gaps {
            let mut fns: std::collections::BTreeSet<&String> = g.callees.keys().collect();
            fns.extend(g.loops.keys());
            for f in fns {
                for x in g.callees.get(f).into_iter().flatten() {
                    out.push_str(&format!("callee `{x}` in `{k}::{f}`
"));
                }
                for h in g.loops.get(f).into_iter().flatten() {
                    out.push_str(&format!("loop `{k}::{f}` header bb{h}
"));
                }
            }
        }
    }
    if std::env::args().any(|a| a == "--ambiguous") {
        // WCET-RESOLVE-AMBIGUOUS-1: every in-crate call name that answers more than one function (each is REFUSED by the analysis; this lists them all)
        out.push_str("
## Ambiguous in-crate call names (refused)

");
        let mut n = 0usize;
        for k in crates {
            let a = analyse_one(os, k, tables)?;
            for x in &a.ambiguous {
                n += 1;
                out.push_str(&format!("- `{k}`: {x}
"));
            }
        }
        out.push_str(&format!("
**AMBIGUOUS: {n} call name(s).**
"));
    }
    if std::env::args().any(|a| a == "--drops") {
        // DIAGNOSTIC: which BOUNDED entries reach a normal-path drop of a type with drop glue (in-crate edges; an ambiguous name counts every candidate, so the list is an upper bound)
        out.push_str("
## BOUNDED entries that reach a normal-path drop (a type with drop glue: heap owner or Drop impl)

");
        let mut hit_entries = 0usize;
        let mut total_bounded = 0usize;
        let mut types_all: BTreeMap<String, usize> = BTreeMap::new();
        for k in crates {
            let dir = os.join("crates").join(k);
            let Extraction::Ok { cfgs, .. } = extract_crate(&dir) else { continue };
            let sources: Vec<(PathBuf, String)> = synthyrion_kmath::loops::crate_sources(&dir).into_iter().map(|f| { let t = std::fs::read_to_string(&f).unwrap_or_default(); (f, t) }).collect();
            let named: Vec<(String, synthyrion_vmir::Cfg)> = cfgs.into_iter().map(|c| (synthyrion_kmath::census::readable_name_in_crate(&c.name, &sources), c)).collect();
            let mut drops: BTreeMap<String, std::collections::BTreeSet<String>> = BTreeMap::new();
            for (n, c) in &named {
                drops.entry(n.clone()).or_default().extend(synthyrion_wcetan::normal_path_drops(c));
            }
            let a = analyse_one(os, k, tables)?;
            for e in entries.iter().filter(|e| e.krate == *k && e.bounded && !e.reference) {
                total_bounded += 1;
                let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
                let mut todo = vec![normalise_callee(&e.func)];
                let mut hits: Vec<(String, String)> = Vec::new();
                while let Some(f) = todo.pop() {
                    if !seen.insert(f.clone()) {
                        continue;
                    }
                    for t in drops.get(&f).into_iter().flatten() {
                        hits.push((f.clone(), t.clone()));
                    }
                    if let Some(r) = a.functions.get(&f) {
                        todo.extend(r.internal_calls.iter().cloned());
                    }
                }
                if !hits.is_empty() {
                    hit_entries += 1;
                    out.push_str(&format!("- `{}` ({} drop site(s)):", e.name, hits.len()));
                    for (f, t) in hits.iter().take(6) {
                        out.push_str(&format!(" `{}` drops `{}`;", f, t));
                    }
                    out.push('\n');
                    for (_, t) in &hits {
                        *types_all.entry(t.clone()).or_default() += 1;
                    }
                }
            }
        }
        out.push_str(&format!("
**DROPS: {hit_entries} of {total_bounded} BOUNDED entries (in-crate reach) reach a normal-path drop.**

Dropped types (site count): "));
        for (t, n) in &types_all {
            out.push_str(&format!("`{t}` x{n}; "));
        }
        out.push('\n');
    }
    if std::env::args().any(|a| a == "--cross-check") {
        let mut bad = 0usize;
        let mut checked = 0usize;
        for k in crates {
            let a = analyse_one(os, k, tables)?;
            let Some(g) = gaps.get(k) else { continue };
            for e in entries.iter().filter(|e| e.krate == *k && !e.bounded && !e.reference) {
                checked += 1;
                if let Some(why) = synthyrion_wcetan::cross_check_entry(&a, g, &e.func) {
                    bad += 1;
                    out.push_str(&format!("CROSS-CHECK FAIL {why}
"));
                }
            }
        }
        out.push_str(&format!("CROSS-CHECK: {checked} PENDING entries checked, {bad} whose table root cause `missing` does not list
"));
    }
    Ok(out)
}

fn md(s: &str) -> String {
    s.replace('|', "/")
}

fn run() -> Result<(Vec<String>, String), String> {
    let root = PathBuf::from(arg("--root").ok_or("--root <repo> required")?);
    let os = root.join("10_core").join("synthyrion_os");
    let tdir = PathBuf::from(arg("--tables").ok_or("--tables <dir> required")?);
    let read = |n: &str| std::fs::read_to_string(tdir.join(n)).map_err(|e| format!("{}: {e}", tdir.join(n).display()));
    let const_rows = parse_consts(&read("wcet_constants.tsv")?)?;
    let consts = consts_of(&const_rows);
    let mut problems = check_consts(&root, &const_rows);
    // ONE ROW PER KEY in every table (F29 2026-11-04): a duplicate is a problem naming both lines.
    for (f, k) in [("wcet_constants.tsv", 1), ("wcet_callee_costs.tsv", 1), ("wcet_loop_bounds.tsv", 3), ("wcet_collections.tsv", 1), ("wcet_entries.tsv", 1), ("wcet_boot_costs.tsv", 1)] {
        problems.extend(synthyrion_wcetan::duplicate_keys(f, &read(f)?, k));
    }
    let loops = parse_loops(&read("wcet_loop_bounds.tsv")?, &consts)?;
    let callee_rows = parse_callees(&read("wcet_callee_costs.tsv")?, &consts)?;
    let entries = parse_entries(&read("wcet_entries.tsv")?)?;
    let collections = parse_collections(&read("wcet_collections.tsv")?, &consts)?;
    // WCET-USERMEM-1: the DECLARED costs of implementors that live in a bare-metal boot root (their MIR is not readable on the host); a dispatch path `@boot_x::<T as Tr>::m` resolves here
    let boot_rows = synthyrion_wcetan::parse_boot_costs(&read("wcet_boot_costs.tsv")?, &consts)?;

    // DERIVED callee costs: a cost that mentions `@crate::function` is evaluated from the bound the analyser derives for that function. Analyse the crates they name until
    // nothing more resolves. An unresolved derived row is simply ABSENT from the tables (uncosted), never cost 0.
    let derived: Vec<usize> = (0..callee_rows.len()).filter(|i| callee_rows[*i].expr.contains('@')).collect();
    let mut paths: Vec<String> = derived.iter().flat_map(|i| derived_paths(&callee_rows[*i].expr)).collect();
    paths.sort();
    paths.dedup();
    let mut derived_crates: Vec<String> = paths.iter().map(|p| p.split("::").next().unwrap_or("").to_string()).collect();
    derived_crates.sort();
    derived_crates.dedup();
    // a boot root is not analysed (no host MIR): its paths resolve from wcet_boot_costs.tsv
    derived_crates.retain(|k| !k.starts_with("boot_"));
    let mut resolved: BTreeMap<usize, u64> = BTreeMap::new();
    let tables_with = |resolved: &BTreeMap<usize, u64>| Tables {
        loops: loops.clone(),
        collections: collections.clone(),
        callees: callee_rows
            .iter()
            .enumerate()
            .filter_map(|(i, r)| if derived.contains(&i) { resolved.get(&i).map(|c| CalleeRow { cost: *c, ..r.clone() }) } else { Some(r.clone()) })
            .collect(),
    };
    let mut derived_key_checked: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut derived_key_problems: Vec<String> = Vec::new();
    for _ in 0..8 {
        let before = resolved.len();
        let t = tables_with(&resolved);
        let mut bounds: BTreeMap<String, u64> = BTreeMap::new();
        for b in &boot_rows {
            bounds.insert(b.path.clone(), b.cost);
        }
        for k in &derived_crates {
            // DERIVED-ROW-KEY-1: a path that names a QUALIFIED `<Type as Trait>::m` binds the ONE body of that type and trait (its own report), never the maximum over every implementor of `m` in the module
            let wanted: std::collections::BTreeSet<String> = paths.iter().filter(|p| p.starts_with(&format!("{k}::")) && p.contains(" as ")).map(|p| synthyrion_wcetan::normalise_typed(&p[k.len() + 2..])).collect();
            let a = analyse_one_typed(&os, k, &t, &wanted)?;
            for p in &a.typed_loop_problems {
                if !derived_key_problems.contains(p) {
                    derived_key_problems.push(p.clone());
                }
            }
            for p in paths.iter().filter(|p| p.starts_with(&format!("{k}::"))) {
                let tail = &p[k.len() + 2..];
                let typed = p.contains(" as ");
                let tk = synthyrion_wcetan::normalise_typed(tail);
                // a function that runs a closure its CALLER passed has a bound WITHOUT that closure: it can never be the source of a derived row (the row stays unresolved, so uncosted)
                if a.caller_closure_takers.contains(&normalise_callee(tail)) {
                    continue;
                }
                let bound = if typed { a.typed.get(&tk).map(|x| &x.bound) } else { a.functions.get(&normalise_callee(tail)).map(|x| &x.bound) };
                if let Some(Bound::Cycles(n)) = bound {
                    bounds.insert(p.clone(), *n);
                }
                if typed && !derived_key_checked.contains(p) {
                    derived_key_checked.insert(p.clone());
                    let rows_naming: Vec<&str> = derived.iter().filter(|i| callee_rows[**i].expr.contains(p.as_str())).map(|i| callee_rows[*i].callee.as_str()).collect();
                    if let Some(msg) = synthyrion_wcetan::derived_key_problem(&a, k, p, &tk, &rows_naming) {
                        derived_key_problems.push(msg);
                    }
                }
            }
        }
        for i in &derived {
            if let Ok(c) = eval_with(&callee_rows[*i].expr, &consts, &|p| bounds.get(p).copied()) {
                resolved.insert(*i, c);
            }
        }
        if resolved.len() == before {
            // `--explain-derived`: a developer aid, nothing is decided by it: which `@path` atoms of the derived rows did not get a bound, and which functions the crate analysis does hold
            if std::env::args().any(|a| a == "--explain-derived") {
                for k in &derived_crates {
                    if let Ok(a) = analyse_one(&os, k, &t) {
                        for p in paths.iter().filter(|p| p.starts_with(&format!("{k}::"))) {
                            let key = normalise_callee(&p[k.len() + 2..]);
                            let st = match a.functions.get(&key).map(|x| &x.bound) {
                                Some(Bound::Cycles(n)) => format!("bound {n}"),
                                Some(other) => format!("NOT BOUNDED: {other:?}"),
                                None => {
                                    let ty = key.trim_start_matches('<').split(" as ").next().unwrap_or("");
                                    let near: Vec<&String> = a.functions.keys().filter(|f| !ty.is_empty() && f.contains(ty)).take(6).collect();
                                    format!("no such function in the crate analysis (key `{key}`); keys naming `{ty}`: {near:?}")
                                }
                            };
                            eprintln!("explain-derived: @{p}: {st}");
                        }
                    }
                }
            }
            break;
        }
    }
    let tables = tables_with(&resolved);
    let mut crates: Vec<String> = entries.iter().map(|e| e.krate.clone()).collect();
    crates.extend(derived_crates.iter().cloned());
    crates.sort();
    crates.dedup();
    if std::env::args().nth(1).as_deref() == Some("missing") {
        return Ok((Vec::new(), missing_report(&os, &crates, &entries, &tables)?));
    }
    if std::env::args().nth(1).as_deref() == Some("once") {
        let m = missing_report(&os, &crates, &entries, &tables)?;
        MISSING_DOC.with(|c| *c.borrow_mut() = Some(m));
    }
    problems.extend(derived_key_problems);
    let mut analyses: Vec<Analysis> = Vec::new();
    for k in &crates {
        let a = analyse_one(&os, k, &tables)?;
        problems.extend(verdict(&a, &tables, &entries));
        analyses.push(a);
    }
    problems.extend(synthyrion_wcetan::reference_problems(&analyses, &entries));
    problems.extend(synthyrion_wcetan::orphan_loop_rows(&crates, &tables.loops));
    // CORE-TWINS-RED-1 (item 3): the core rows are checked against their twins by `check` and `once` (the gate's commands), not only by the test `core_twins`, which the gate does not run
    if matches!(std::env::args().nth(1).as_deref(), Some("check") | Some("once")) {
        problems.extend(synthyrion_wcetan::core_twins::problems(&root, &tdir).into_iter().map(|m| format!("core twins: {m}")));
    }

    let mut extra = String::from("## Capacities (checked against the kernel source)\n\n| name | value | source | evidence |\n|---|---:|---|---|\n");
    for r in &const_rows {
        extra.push_str(&format!("| `{}` | {} | `{}` | {} |\n", r.name, r.value, r.source, md(&r.evidence)));
    }
    problems.extend(stale_callees(&analyses, &callee_rows));
    problems.extend(synthyrion_wcetan::trait_dispatch_problems(&callee_rows, &|k: &str| {
        // "*" is every crate under crates/ AND every boot root boot_*/ (WCET-USERMEM-1: a trait implemented in a crate no dispatch row names, or only in an image root, must still be seen)
        let dirs: Vec<std::path::PathBuf> = if k == "*" {
            synthyrion_wcetan::dispatch_scan_dirs(&os)
        } else {
            vec![os.join("crates").join(k)]
        };
        dirs.iter().flat_map(|d| synthyrion_kmath::loops::crate_sources(d)).map(|f| std::fs::read_to_string(&f).unwrap_or_default()).collect()
    }));
    // ASSUMED rows: the implementors are held to the source (crates/*/src, titan/*/src and the boot roots boot_*/src: `assumed_scan_tree`).
    let tree = synthyrion_wcetan::assumed_scan_tree(&os);
    problems.extend(synthyrion_wcetan::assumed_problems(&callee_rows, &tree));
    // WCET-USERMEM-1: every boot implementor a dispatch row names is costed by a row of wcet_boot_costs.tsv held to its source and its binding test; an uncosted one is a problem
    let dispatch_paths: Vec<String> = callee_rows.iter().filter(|r| r.expr.contains('@')).flat_map(|r| derived_paths(&r.expr)).collect();
    problems.extend(synthyrion_wcetan::boot_cost_problems(&boot_rows, &dispatch_paths, &tree, &|f: &str| std::fs::read_to_string(root.join(f)).ok()));
    // CORE-GENERIC ROWS AGAINST THE REAL INSTANCE (U9): twin-backed core rows are compared with the real core/alloc instance by `check` itself, so the gate enforces it
    let rd = |p: &str| std::fs::read_to_string(os.join("tools").join(p)).map_err(|e| format!("tools/{p}: {e}"));
    let (real_problems, real_stats) = synthyrion_wcetan::real_core_problems(&rd("synt_wcet_twins/twins.tsv")?, &read("wcet_callee_costs.tsv")?, &rd("synt_wcet_real/real_map.tsv")?, &rd("synt_wcet_real/real_core_counts.tsv")?, &rd("synt_wcet_real/real_roots.tsv")?, &rd("synt_wcet_real/toolchain.txt")?);
    problems.extend(real_problems);
    // LOOP-ROW BINDINGS: every loop row is held to a test or explicitly ASSUMED.
    let bindings = synthyrion_wcetan::parse_bindings(&read("wcet_loop_bindings.tsv")?)?;
    // `--binder-report`: why the binder refuses each ASSUMED loop row (a developer aid; nothing is decided by it)
    if std::env::args().any(|a| a == "--binder-report") {
        for b in bindings.iter().filter(|b| b.kind == "ASSUMED") {
            let said = loops.iter().find(|l| l.krate == b.krate && l.func == b.func && l.header == b.header).and_then(|l| analyses.iter().find(|a| a.krate == l.krate).and_then(|a| a.bound.get(&(synthyrion_wcetan::normalise_callee(&l.func), l.header)).cloned()));
            eprintln!("BINDER-REPORT {}::{} block {}: {:?}", b.krate, b.func, b.header, said);
        }
    }
    problems.extend(synthyrion_wcetan::binding_problems(&loops, &bindings, &|rel: &str| std::fs::read_to_string(root.join(rel)).ok(), &|l: &synthyrion_wcetan::LoopRow| {
        analyses.iter().find(|a| a.krate == l.krate).and_then(|a| a.bound.get(&(synthyrion_wcetan::normalise_callee(&l.func), l.header)).cloned())
    }));

    problems.extend(stale_collections(&analyses, &collections));
    extra.push_str("\n## Collections (capacity the kernel enforces; lookups, lengths and iterator steps costed from it)\n\n| fingerprints | capacity | formula | evidence |\n|---|---:|---|---|\n");
    for r in &collections {
        extra.push_str(&format!("| `{}` | {} | `{}` | {} |\n", md(&r.prints.join(" | ")), r.cap, md(&r.expr), md(&r.evidence)));
    }
    {
        let (src_n, beh_n, mir_n, ass_n) = synthyrion_wcetan::binding_counts(&loops, &bindings);
        extra.push_str(&format!("\n**Loop rows: {src_n} source-bound, {beh_n} behavioural, {mir_n} MIR-bound, {ass_n} ASSUMED** (of {} loop rows; a source-bound row is checked against the loop's code by a test, a behavioural row by a test that runs it, a MIR-bound row by the binder reading the loop's MIR (a counter or a range that provably stops at the bound), an ASSUMED row is taken on trust and counted here)\n", loops.len()));
    }
    {
        let (rows_n, impls_n) = synthyrion_wcetan::assumed_counts(&callee_rows);
        extra.push_str(&format!("\n**ASSUMED {rows_n}** (callee rows whose cost was not counted by the analyser; {impls_n} DISTINCT implementor(s) listed across them; each is held to the source by `check`)\n"));
    }
    extra.push_str(&format!("\n**Core-library callee rows: {} twin-backed, {} compared with the REAL core/alloc instance (optimised -Zbuild-std MIR, rustc {}), {} NOREAL (stated reason); {} of {} extraction roots found no instance** (checked by `check`: a row below its real instance, a missing instance or a missing disposition is a problem)\n", real_stats.twin_rows, real_stats.compared, real_stats.toolchain.get(..9).unwrap_or(&real_stats.toolchain), real_stats.norealt, real_stats.roots_without_instance, real_stats.roots));
    extra.push_str("\n## Callee costs (declared, or derived from analysing the callee)\n\n| callee | cost (MIR statements) | how | evidence |\n|---|---:|---|---|\n");
    for (i, r) in callee_rows.iter().enumerate() {
        let scope = r.scope.as_ref().map(|s| format!("[{s}] ")).unwrap_or_default();
        if r.expr.contains('@') {
            match resolved.get(&i) {
                Some(c) => extra.push_str(&format!("| `{scope}{}` | {} | derived `{}` | {} |\n", r.callee, c, md(&r.expr), md(&r.evidence))),
                None => {
                    let why = match eval_with(&r.expr, &consts, &|_| None) {
                        Err(e) if !e.contains("not bounded") => e,
                        _ => derived_paths(&r.expr)
                            .iter()
                            .filter_map(|p| p.split_once("::").and_then(|(k, f)| analyses.iter().find(|a| a.krate == k).map(|a| format!("`{p}`: {}", root_cause(a, f)))))
                            .collect::<Vec<_>>()
                            .join("; "),
                    };
                    extra.push_str(&format!("| `{scope}{}` | UNRESOLVED | derived `{}` | {} |\n", r.callee, md(&r.expr), md(&why)));
                }
            }
        } else {
            extra.push_str(&format!("| `{scope}{}` | {} | declared `{}` | {} |\n", r.callee, r.cost, md(&r.expr), md(&r.evidence)));
        }
    }
    extra.push_str("\n## Loop bounds (declared, with evidence)\n\n| crate::function | header block | max iterations | formula | evidence |\n|---|---:|---:|---|---|\n");
    for r in &loops {
        extra.push_str(&format!("| `{}::{}` | {} | {} | `{}` | {} |\n", r.krate, r.func, r.header, r.max_iters, md(&r.expr), md(&r.evidence)));
    }
    if let Ok(xe) = read("x86_entries.tsv") {
        let xentries = synthyrion_wcetan::x86::parse_xentries(&xe)?;
        let xt = synthyrion_wcetan::x86::XTables {
            ceilings: synthyrion_wcetan::x86::parse_ceilings(&read("x86_cycle_ceilings.tsv")?)?,
            callees: synthyrion_wcetan::x86::parse_xcallees(&read("x86_callee_costs.tsv")?)?,
            loops: synthyrion_wcetan::x86::parse_xloops(&read("x86_loop_bounds.tsv")?)?,
            assume: synthyrion_wcetan::x86::parse_assumptions(&read("x86_assumptions.tsv")?)?,
        };
        let arows = synthyrion_wcetan::x86::parse_assumption_rows(&read("x86_assumptions.tsv")?)?;
        // the object this section describes: one row `label TAB object sha512 TAB slice sha512 TAB build command`
        let obj_text = read("x86_object.tsv")?;
        let obj: Vec<Vec<&str>> = obj_text.lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).map(|l| l.split('\t').collect()).collect();
        if let Some(o) = obj.first().filter(|o| o.len() == 4) {
            let slice_path = tdir.join("x86").join(format!("{}.dis", o[0].trim()));
            let slice = std::fs::read_to_string(&slice_path).map_err(|e| format!("{}: {e}", slice_path.display()))?;
            let have: String = synthyrion_kcrypto::sha512::sha512(slice.as_bytes()).iter().map(|b| format!("{b:02x}")).collect();
            if have != o[2].trim() {
                problems.push(format!("the slice {} has SHA-512 {have} but x86_object.tsv records {}: it was edited, or re-sliced without updating the row", slice_path.display(), o[2].trim()));
            }
            if !slice.contains(&format!("SHA-512 {}", o[1].trim())) {
                problems.push(format!("the slice {} does not name the object digest {} recorded in x86_object.tsv", slice_path.display(), o[1].trim()));
            }
            let (md_x86, px) = synthyrion_wcetan::x86::x86_section(&slice, o[1].trim(), &xentries, &xt, &arows);
            problems.extend(px);
            extra.push_str("\n");
            extra.push_str(&md_x86);
            extra.push_str(&format!("Build recipe (recorded, run by `docs/kernel/wcet/x86/build.sh` on a machine with the x86_64-unknown-none target): `{}`\n", md(o[3].trim())));
        } else if !xentries.is_empty() {
            problems.push("x86_entries.tsv registers entries but x86_object.tsv has no `label TAB object sha512 TAB slice sha512 TAB build command` row".to_string());
        }
    }
    Ok((problems, render_doc(&analyses, &entries, &extra)))
}

/// `synthyrion_wcetan x86-slice --dis FULL.dis --entries x86_entries.tsv --sha OBJECT_SHA512 --out SLICE.dis`: keep only the functions the registered entries reach.
fn x86_slice() -> Result<(), String> {
    let dis = std::fs::read_to_string(arg("--dis").ok_or("--dis required")?).map_err(|e| e.to_string())?;
    let entries = synthyrion_wcetan::x86::parse_xentries(&std::fs::read_to_string(arg("--entries").ok_or("--entries required")?).map_err(|e| e.to_string())?)?;
    let sha = arg("--sha").ok_or("--sha required")?;
    let funcs = synthyrion_wcetan::x86::parse_objdump(&dis);
    let syms: Vec<String> = entries.iter().map(|e| e.symbol.clone()).collect();
    let keep = synthyrion_wcetan::x86::closure(&funcs, &syms);
    if keep.is_empty() {
        return Err("no entry symbol matched exactly one function of the object".to_string());
    }
    let out = arg("--out").ok_or("--out required")?;
    std::fs::write(&out, synthyrion_wcetan::x86::slice_text(&sha, &keep)).map_err(|e| e.to_string())?;
    eprintln!("x86-slice: {} of {} functions kept -> {out}", keep.len(), funcs.len());
    Ok(())
}

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    if mode == "x86-slice" {
        if let Err(e) = x86_slice() {
            eprintln!("synthyrion_wcetan: {e}");
            std::process::exit(2);
        }
        return;
    }
    let (problems, doc) = match run() {
        Ok(x) => x,
        Err(e) => {
            eprintln!("synthyrion_wcetan: {e}");
            std::process::exit(2);
        }
    };
    match mode.as_str() {
        "table" => match arg("--out") {
            Some(f) => std::fs::write(&f, &doc).unwrap_or_else(|e| {
                eprintln!("{f}: {e}");
                std::process::exit(2)
            }),
            None => print!("{doc}"),
        },
        "once" => {
            // WCETAN-ONCE-1: the three outputs of table + check + missing from this ONE run, byte-for-byte what the separate runs give
            let need = |n: &str| arg(n).unwrap_or_else(|| {
                eprintln!("synthyrion_wcetan once: {n} required");
                std::process::exit(2)
            });
            let (out_f, chk_f, mis_f) = (need("--out"), need("--check-out"), need("--missing-out"));
            let write = |f: &str, t: &str| std::fs::write(f, t).unwrap_or_else(|e| {
                eprintln!("{f}: {e}");
                std::process::exit(2)
            });
            write(&out_f, &doc);
            let mut p = problems;
            let committed = arg("--doc").unwrap_or_else(|| out_f.clone());
            match std::fs::read_to_string(&committed) {
                Ok(on_disk) if on_disk.replace("\r\n", "\n") == doc => {}
                _ => p.push(format!("{committed} is stale or missing: regenerate with `synthyrion_wcetan table --out`")),
            }
            let mut chk = String::new();
            for x in &p {
                chk.push_str(&format!("WCET PROBLEM: {x}\n"));
            }
            chk.push_str(&format!("synthyrion_wcetan check: {} problem(s)\n", p.len()));
            write(&chk_f, &chk);
            let missing = MISSING_DOC.with(|c| c.borrow_mut().take()).unwrap_or_default();
            write(&mis_f, &missing);
            print!("{chk}");
            if !p.is_empty() || missing.contains("CROSS-CHECK FAIL") {
                std::process::exit(1);
            }
        }
        "missing" => {
            print!("{doc}");
            if doc.contains("CROSS-CHECK FAIL") {
                std::process::exit(1);
            }
        }
        "check" => {
            let mut p = problems;
            match arg("--doc").map(|f| (f.clone(), std::fs::read_to_string(&f))) {
                Some((_, Ok(on_disk))) if on_disk.replace("\r\n", "\n") == doc => {}
                Some((f, _)) => p.push(format!("{f} is stale or missing: regenerate with `synthyrion_wcetan table --out`")),
                None => p.push("--doc required".to_string()),
            }
            for x in &p {
                println!("WCET PROBLEM: {x}");
            }
            println!("synthyrion_wcetan check: {} problem(s)", p.len());
            std::process::exit(if p.is_empty() { 0 } else { 1 });
        }
        _ => {
            eprintln!("usage: synthyrion_wcetan table|check|missing --root REPO --tables DIR [--out F | --doc F]");
            std::process::exit(2);
        }
    }
}

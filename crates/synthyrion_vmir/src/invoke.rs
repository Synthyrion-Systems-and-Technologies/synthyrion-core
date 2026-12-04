// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Running rustc to produce MIR. Behind the `std` feature.
//!
//! Separated from the parser deliberately: the parser holds all the logic, must be provable, and must
//! be testable on a machine with no toolchain. This half is a subprocess call and nothing more.
//!
//! The invocation pattern is the one already used by `synthyrion_editor`, which shells out to rustc for
//! single-file diagnostics with `--emit metadata`. This is the same call with `--emit mir`.

use std::path::Path;
use std::process::Command;

use crate::{parse, Cfg};

/// What happened when we asked rustc for MIR.
#[derive(Clone, Debug)]
pub enum Extraction {
    /// rustc produced MIR and it parsed.
    Ok { cfgs: Vec<Cfg>, edition: String },
    /// rustc ran and rejected the source. The program does not compile, which is a fact about the
    /// program rather than a failure of this crate.
    DidNotCompile { stderr: String },
    /// rustc could not be run at all. Distinguished from `DidNotCompile` because the actions differ
    /// entirely: install a toolchain, versus fix the code.
    NoToolchain { detail: String },
}

impl Extraction {
    pub fn cfgs(&self) -> &[Cfg] {
        match self {
            Extraction::Ok { cfgs, .. } => cfgs,
            _ => &[],
        }
    }

    /// Whether every CFG may be treated as evidence.
    ///
    /// Requires extraction to have succeeded AND every CFG to be trustworthy. A caller that checked
    /// only the first would prove things over a partially-parsed graph, which has fewer paths and is
    /// therefore easier to refute.
    pub fn is_trustworthy(&self) -> bool {
        matches!(self, Extraction::Ok { .. }) && self.cfgs().iter().all(|c| c.is_trustworthy())
    }
}

/// Default edition, matching the workspace.
pub const DEFAULT_EDITION: &str = "2021";

/// A stable 64-bit key for a path, used to keep two same-named source files' MIR apart.
///
/// FNV-1a, written out rather than taken from a dependency (this tree is first-party only) and
/// deliberately not `DefaultHasher`: `std`'s hasher is randomly seeded per process, so the artefact
/// name would change on every run and the cache would never hit. Absolute-ised first, so `./x.rs`
/// and `x.rs` are the same subject rather than two.
///
/// This is not a security hash and does not need to be — the requirement is only that two DIFFERENT
/// paths do not collide, and the consequence of the collision it replaces was a proof about the
/// wrong program.
fn path_key(path: &Path) -> u64 {
    let abs = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let text = abs.to_string_lossy();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in text.as_bytes() {
        h ^= *b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Where the `--emit=mir` artefact for `path` is written.
///
/// **Public, and deliberately so.** The collision this replaced was invisible precisely because the
/// naming rule lived inline in `extract_file_with` and nothing could ask it a question. Exposing it
/// means the property "two different inputs never share one artefact" is directly assertable — see
/// `tests/artefact_collision_proofs.rs`. A test that can only observe the bug by racing two threads
/// is a test that passes on most runs; a test that compares two paths cannot be fooled by timing.
pub fn artefact_path(path: &Path) -> std::path::PathBuf {
    let out_dir = std::env::temp_dir().join("synthyrion_vmir");
    let stem = path.file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_else(|| "out".into());
    let key = path_key(path);
    out_dir.join(format!("{stem}-{key:016x}.mir"))
}

/// Extract MIR from one source file.
///
/// `--emit=mir` with `--crate-type=lib`, so a file without a `main` is accepted — verification
/// harnesses are libraries, not binaries.
///
/// Note it does NOT pass `-O`. Optimised MIR is smaller and easier to solve, and it is the wrong
/// thing to verify: optimisation removes exactly the redundant checks a prover is meant to reason
/// about, so proving the optimised form proves something the shipped debug build does not do.
pub fn extract_file(path: &Path) -> Extraction {
    extract_file_with(path, DEFAULT_EDITION)
}

/// As [`extract_file`], with an explicit edition.
pub fn extract_file_with(path: &Path, edition: &str) -> Extraction {
    let out_dir = std::env::temp_dir().join("synthyrion_vmir");
    if let Err(e) = std::fs::create_dir_all(&out_dir) {
        return Extraction::NoToolchain { detail: format!("cannot create {out_dir:?}: {e}") };
    }
    // Name the artefact after the input's FULL PATH, not merely its stem.
    //
    // # A verifier that read a different program's MIR
    //
    // This line used to be `out_dir.join(format!("{stem}.mir"))`, with a comment asserting that
    // naming the artefact after the input stopped concurrent extractions overwriting each other. It
    // did not: the stem is `attenuate` for EVERY file called `attenuate.rs`, in every directory, so
    // two extractions of two DIFFERENT programs both wrote — and both then read — one shared
    // `.../synthyrion_vmir/attenuate.mir`.
    //
    // The failure this produced is the worst shape available to a proof engine. A contract test
    // compiled a correct `attenuate` and a deliberately-broken one in parallel; the broken body's
    // extraction won the race, and the CORRECT function came back `Refuted { witness: [0, 1] }`
    // while the BROKEN one came back `Proven`. Both verdicts were internally consistent and both
    // were about the other program. Nothing in the output said so — the pipeline reported a verdict
    // for a function whose MIR it had never read, which is a false `Proven` arriving through the
    // file system rather than through the logic.
    //
    // A hash of the full path is stable (the same file re-extracted reuses its artefact, so nothing
    // accumulates per run) and collision-resistant across directories, which is the property the
    // stem alone never had. The stem is retained in the name purely so the directory stays legible
    // to a human debugging it.
    let named = artefact_path(path);
    // ...and, per EXTRACTION, a private copy of that name (KERNEL-MATH-4, 2026-10-10). The full-path
    // hash separated two DIFFERENT files; it did not separate two concurrent extractions of the SAME
    // file, which shared one artefact while one rustc was still writing it. Measured: `synthyrion_prover`'s
    // `data_reach` runs two sweeps of the same crates on parallel test threads, and one sweep came back
    // with 534 functions while the other read 574 -- a crate silently dropped from one population
    // because its artefact was mid-write. Process id + a per-process counter makes every extraction's
    // artefact its own; it is removed once read, so nothing accumulates.
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let out = named.with_extension(format!("{}-{n}.mir", std::process::id()));

    let result = Command::new("rustc")
        .args([
            "--edition",
            edition,
            "--emit=mir",
            "--crate-type=lib",
            "-o",
        ])
        .arg(&out)
        .arg(path)
        .output();

    let Ok(o) = result else {
        return Extraction::NoToolchain {
            detail: "rustc could not be executed — is a toolchain installed and on PATH?".into(),
        };
    };
    if !o.status.success() {
        return Extraction::DidNotCompile {
            stderr: String::from_utf8_lossy(&o.stderr).to_string(),
        };
    }
    let read = std::fs::read_to_string(&out);
    let _ = std::fs::remove_file(&out);
    match read {
        Ok(text) => Extraction::Ok { cfgs: parse(&text), edition: edition.to_string() },
        // rustc reported success but produced nothing readable. Not treated as an empty result,
        // because an empty CFG set has no paths and no paths refute trivially.
        Err(e) => Extraction::NoToolchain {
            detail: format!("rustc succeeded but {out:?} could not be read: {e}"),
        },
    }
}

/// **THE EXTRACTION OPT-LEVEL A CRATE ASKS FOR** (CORE-TWINS-RED-1). The extractor reads every crate at opt-level 0; the one exception is a manifest that states
/// `opt-level = N` under `[package.metadata.synthyrion_vmir]`. Only a single digit 0-3 is accepted (a bare number: no quotes, no `s`/`z`, no second digit); anything else is an
/// error naming the value, never a silent fall back to 0 (which would hide a mistyped request). No such table or key: 0.
pub fn manifest_extract_opt_level(manifest: &str) -> Result<u8, String> {
    let mut in_table = false;
    let mut found: Option<u8> = None;
    for raw in manifest.lines() {
        let l = raw.split('#').next().unwrap_or("").trim();
        if l.starts_with('[') {
            in_table = l == "[package.metadata.synthyrion_vmir]";
            continue;
        }
        if !in_table {
            continue;
        }
        let Some((k, v)) = l.split_once('=') else { continue };
        if k.trim() != "opt-level" {
            continue;
        }
        let v = v.trim();
        let b = v.as_bytes();
        let digit = match b {
            [d @ b'0'..=b'3'] => *d,
            _ => return Err(format!("[package.metadata.synthyrion_vmir] opt-level = {v}: only a single digit 0-3 is accepted")),
        };
        if found.is_some() {
            return Err("[package.metadata.synthyrion_vmir] opt-level is stated twice".to_string());
        }
        found = Some(digit.saturating_sub(b'0'));
    }
    Ok(found.unwrap_or(0))
}

/// **A WHOLE CRATE AS ONE UNIT** (KERNEL-MATH-6, 2026-10-14). `extract_file` compiles one file as a crate root, so a file that says
/// `use crate::..` or `super::..` cannot be reached and every function in it stays UNREACHED. This compiles the crate the way its
/// build does -- `cargo rustc --lib` on its manifest, every `mod x;` resolved from the file system, every `crate::` path resolved,
/// every path dependency built -- with `--emit=mir` added, and parses the MIR of EVERY function of the crate (module-qualified:
/// `bindings::<impl at crates\microkernel\src\bindings.rs:141:1: 141:12>::attach_volume`).
///
/// Nothing about the checking changes: a callee in ANOTHER crate is still an opaque call (its result unconstrained), a callee in THIS
/// crate is now a function of the same unit, so the cross-call facts and the blocked-callee disclosure see it. The crate is built with
/// its default features, in the dev profile (debug assertions and overflow checks on, as `extract_file`'s plain `rustc` does).
///
/// Dependencies are built into a private target directory under the system temp dir (one per workspace), never the caller's, so a
/// `cargo test` that is itself holding its target directory's lock cannot deadlock against this build.
pub fn extract_crate(manifest_dir: &Path) -> Extraction {
    use std::sync::Mutex;
    static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());
    let _g = ONE_AT_A_TIME.lock();
    let manifest = manifest_dir.join("Cargo.toml");
    let Ok(toml) = std::fs::read_to_string(&manifest) else {
        return Extraction::NoToolchain { detail: format!("cannot read {manifest:?}") };
    };
    let pkg = toml
        .lines()
        .skip_while(|l| l.trim() != "[package]")
        .skip(1)
        .take_while(|l| !l.trim_start().starts_with('['))
        .find_map(|l| {
            let (k, v) = l.split_once('=')?;
            (k.trim() == "name").then(|| v.trim().trim_matches('"').to_string())
        });
    let Some(pkg) = pkg else {
        return Extraction::NoToolchain { detail: format!("{manifest:?} names no package") };
    };
    let stem = pkg.replace('-', "_");
    let opt = match manifest_extract_opt_level(&toml) {
        Ok(o) => o,
        Err(detail) => return Extraction::DidNotCompile { stderr: format!("{manifest:?}: {detail}") },
    };
    let workspace_key = path_key(manifest_dir.parent().unwrap_or(manifest_dir));
    let target = std::env::temp_dir().join("synthyrion_vmir_crates").join(format!("{workspace_key:016x}"));
    if let Err(e) = std::fs::create_dir_all(&target) {
        return Extraction::NoToolchain { detail: format!("cannot create {target:?}: {e}") };
    }
    let deps = target.join("debug").join("deps");
    let before = newest_mir(&deps, &stem);
    // A stale artefact must never be read as this build's: remove the previous one, so what is read below was written by THIS run.
    if let Some((p, _)) = &before {
        let _ = std::fs::remove_file(p);
    }
    // `cargo rustc` reuses a fresh build, and a fresh build writes no new `.mir`; touching the crate root's fingerprint is not an
    // option, so a missing artefact forces the compile by asking for a rebuild of THIS package only.
    let _ = Command::new("cargo")
        .args(["clean", "-q", "-p", &pkg, "--target-dir"])
        .arg(&target)
        .arg("--manifest-path")
        .arg(&manifest)
        .env_remove("CARGO_TARGET_DIR")
        .output();
    let result = Command::new("cargo")
        .args(["rustc", "-q", "--lib", "--manifest-path"])
        .arg(&manifest)
        .arg("--target-dir")
        .arg(&target)
        // TEST-OPT2-1: the MIR the analyses read is the UNOPTIMISED one, whatever opt-level the dev profile gives this crate (an opt-level 2 profile makes rustc emit mir-opt-level 2 MIR: inlined and
        // simplified bodies, and the WCET table lost 59 bounded entries to it); the last `-C opt-level` wins over the profile's.
        // CORE-TWINS-RED-1: the ONE exception is a crate that states `[package.metadata.synthyrion_vmir] opt-level = N` (a single digit 0-3) in its own manifest: the core twins state 3 on purpose, to mirror core's shipped optimised MIR.
        .args(["--", "--emit=mir", "-C", &format!("opt-level={opt}")])
        .env_remove("CARGO_TARGET_DIR")
        .output();
    let Ok(o) = result else {
        return Extraction::NoToolchain { detail: "cargo could not be executed -- is a toolchain installed and on PATH?".into() };
    };
    if !o.status.success() {
        return Extraction::DidNotCompile { stderr: String::from_utf8_lossy(&o.stderr).to_string() };
    }
    let Some((mir, _)) = newest_mir(&deps, &stem) else {
        return Extraction::NoToolchain { detail: format!("cargo succeeded but wrote no {stem}-*.mir under {deps:?}") };
    };
    match std::fs::read_to_string(&mir) {
        Ok(text) => {
            let (text, _) = resolve_named_consts(&text, manifest_dir);
            Extraction::Ok { cfgs: parse(&text), edition: "crate".to_string() }
        }
        Err(e) => Extraction::NoToolchain { detail: format!("rustc succeeded but {mir:?} could not be read: {e}") },
    }
}

/// **NAMED CONSTANTS, RESOLVED FROM THE SOURCE** (KERNEL-MATH-6). MIR prints a constant of another module or crate by its PATH --
/// `const synthyrion_vmm::PAGE_SIZE`, `const vtd::PAGE` -- not by value, so every product or difference with one was an unknown number and
/// the checker could prove nothing about it. This rewrites such an operand to the literal the source gives it, and ONLY when that is
/// certain:
///
///  * the path is `crate_dir::NAME` (a workspace crate's root file), `crate_dir::module::NAME` (that crate's `module.rs`), or
///    `module::NAME` / `crate::module::NAME` (a module of the crate being built) -- a first segment that is neither a workspace crate nor
///    a module file (a type, `core`, `std`) is left alone;
///  * that one file declares `const NAME: <integer type> = <expression>;` EXACTLY ONCE (a second declaration, e.g. behind a `cfg`, makes
///    it ambiguous and it is left alone);
///  * the expression is built only from integer literals, parentheses and `<<`, `*`, `+`, `-`, `|`, `&` (any name, cast or call leaves
///    it alone) and its value fits the declared type.
///
/// Anything else stays an opaque constant, exactly as before. Returns the rewritten text and how many operands were rewritten.
pub fn resolve_named_consts(mir: &str, manifest_dir: &Path) -> (String, usize) {
    use std::collections::HashMap;
    let crates_dir = manifest_dir.parent().unwrap_or(manifest_dir).to_path_buf();
    let mut cache: HashMap<String, Option<String>> = HashMap::new();
    let mut out = String::with_capacity(mir.len());
    let mut n = 0usize;
    let bytes = mir.as_bytes();
    let mut i = 0usize;
    while i < mir.len() {
        // `const ` at an operand boundary
        let at_boundary = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
        if at_boundary && mir[i..].starts_with("const ") {
            let rest = &mir[i + 6..];
            let end = rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == ':')).unwrap_or(rest.len());
            let path = &rest[..end];
            let last = path.rsplit("::").next().unwrap_or("");
            let screaming = !last.is_empty() && last.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_') && last.chars().any(|c| c.is_ascii_uppercase());
            if screaming && path.contains("::") && !rest[end..].starts_with("::") {
                let lit = cache.entry(path.to_string()).or_insert_with(|| const_literal(path, manifest_dir, &crates_dir)).clone();
                if let Some(lit) = lit {
                    out.push_str("const ");
                    out.push_str(&lit);
                    i += 6 + end;
                    n += 1;
                    continue;
                }
            }
        }
        let ch = mir[i..].chars().next().unwrap_or(' ');
        out.push(ch);
        i += ch.len_utf8();
    }
    (out, n)
}

/// `4096_u64` for the path `synthyrion_vmm::PAGE_SIZE`, or `None` when the source does not settle it (see [`resolve_named_consts`]).
fn const_literal(path: &str, manifest_dir: &Path, crates_dir: &Path) -> Option<String> {
    let segs: Vec<&str> = path.split("::").collect();
    let (name, owners) = segs.split_last()?;
    let (src_root, mods): (std::path::PathBuf, &[&str]) = match owners.split_first() {
        None => return None,
        Some((first, rest)) if *first == "crate" => (manifest_dir.join("src"), rest),
        Some((first, rest)) if crates_dir.join(first).join("Cargo.toml").exists() && !first.is_empty() => (crates_dir.join(first).join("src"), rest),
        Some((_, _)) => (manifest_dir.join("src"), owners),
    };
    let file = match mods {
        [] => {
            let lib = src_root.join("lib.rs");
            if lib.exists() {
                lib
            } else {
                src_root.join("main.rs")
            }
        }
        [m] => {
            let a = src_root.join(format!("{m}.rs"));
            if a.exists() {
                a
            } else {
                src_root.join(m).join("mod.rs")
            }
        }
        _ => return None,
    };
    let text = std::fs::read_to_string(&file).ok()?;
    let mut found: Option<String> = None;
    let mut count = 0usize;
    for line in text.lines() {
        let t = line.trim_start();
        let t = t
            .strip_prefix("pub(crate) ")
            .or_else(|| t.strip_prefix("pub(super) "))
            .or_else(|| t.strip_prefix("pub "))
            .unwrap_or(t);
        let Some(rest) = t.strip_prefix("const ") else { continue };
        let Some(rest) = rest.strip_prefix(name) else { continue };
        let Some(rest) = rest.strip_prefix(':') else { continue };
        count += 1;
        let (ty, expr) = rest.split_once('=')?;
        let ty = ty.trim();
        let expr = expr.trim().strip_suffix(';')?.trim();
        found = const_eval(expr).and_then(|v| fits(v, ty).then(|| format!("{v}_{ty}")));
    }
    if count == 1 { found } else { None }
}

fn fits(v: i128, ty: &str) -> bool {
    let bits: u32 = match ty {
        "u8" => 8,
        "u16" => 16,
        "u32" => 32,
        "u64" | "usize" => 64,
        "u128" => return v >= 0,
        _ => return false,
    };
    v >= 0 && v < (1i128 << bits)
}

/// Integer literals, parentheses and `<< * + - | &` with Rust's precedence; anything else is `None`.
fn const_eval(expr: &str) -> Option<i128> {
    let toks = const_tokens(expr)?;
    let mut p = 0usize;
    let v = const_or(&toks, &mut p)?;
    (p == toks.len()).then_some(v)
}

#[derive(Clone, Debug, PartialEq)]
enum Tk {
    Num(i128),
    Op(&'static str),
}

fn const_tokens(e: &str) -> Option<Vec<Tk>> {
    let b: Vec<char> = e.chars().collect();
    let mut i = 0usize;
    let mut out = Vec::new();
    while i < b.len() {
        let c = b[i];
        if c.is_whitespace() {
            i += 1;
        } else if c.is_ascii_digit() {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == '_') {
                i += 1;
            }
            let lit: String = b[start..i].iter().filter(|c| **c != '_').collect();
            let (digits, radix) = if let Some(h) = lit.strip_prefix("0x") {
                (h.to_string(), 16)
            } else if let Some(h) = lit.strip_prefix("0b") {
                (h.to_string(), 2)
            } else if let Some(h) = lit.strip_prefix("0o") {
                (h.to_string(), 8)
            } else {
                (lit.clone(), 10)
            };
            // an optional integer-type suffix (`u64`, `usize`, ..) ends the digits
            let cut = ["usize", "u128", "u64", "u32", "u16", "u8"].iter().find_map(|s| digits.strip_suffix(s).map(|d| d.to_string())).unwrap_or(digits);
            out.push(Tk::Num(i128::from_str_radix(&cut, radix).ok()?));
        } else if c == '<' && b.get(i + 1) == Some(&'<') {
            out.push(Tk::Op("<<"));
            i += 2;
        } else if "*+-|&()".contains(c) {
            out.push(Tk::Op(match c {
                '*' => "*",
                '+' => "+",
                '-' => "-",
                '|' => "|",
                '&' => "&",
                '(' => "(",
                _ => ")",
            }));
            i += 1;
        } else {
            return None;
        }
    }
    Some(out)
}

fn const_or(t: &[Tk], p: &mut usize) -> Option<i128> {
    let mut v = const_and(t, p)?;
    while t.get(*p) == Some(&Tk::Op("|")) {
        *p += 1;
        v |= const_and(t, p)?;
    }
    Some(v)
}
fn const_and(t: &[Tk], p: &mut usize) -> Option<i128> {
    let mut v = const_shift(t, p)?;
    while t.get(*p) == Some(&Tk::Op("&")) {
        *p += 1;
        v &= const_shift(t, p)?;
    }
    Some(v)
}
fn const_shift(t: &[Tk], p: &mut usize) -> Option<i128> {
    let mut v = const_add(t, p)?;
    while t.get(*p) == Some(&Tk::Op("<<")) {
        *p += 1;
        let s = const_add(t, p)?;
        if !(0..100).contains(&s) {
            return None;
        }
        v = v.checked_mul(1i128.checked_shl(s as u32)?)?;
    }
    Some(v)
}
fn const_add(t: &[Tk], p: &mut usize) -> Option<i128> {
    let mut v = const_mul(t, p)?;
    loop {
        match t.get(*p) {
            Some(Tk::Op("+")) => {
                *p += 1;
                v = v.checked_add(const_mul(t, p)?)?;
            }
            Some(Tk::Op("-")) => {
                *p += 1;
                v = v.checked_sub(const_mul(t, p)?)?;
            }
            _ => return Some(v),
        }
    }
}
fn const_mul(t: &[Tk], p: &mut usize) -> Option<i128> {
    let mut v = const_atom(t, p)?;
    while t.get(*p) == Some(&Tk::Op("*")) {
        *p += 1;
        v = v.checked_mul(const_atom(t, p)?)?;
    }
    Some(v)
}
fn const_atom(t: &[Tk], p: &mut usize) -> Option<i128> {
    match t.get(*p)? {
        Tk::Num(n) => {
            *p += 1;
            Some(*n)
        }
        Tk::Op("(") => {
            *p += 1;
            let v = const_or(t, p)?;
            (t.get(*p) == Some(&Tk::Op(")"))).then(|| {
                *p += 1;
                v
            })
        }
        _ => None,
    }
}

/// The most recently written `<stem>-<hash>.mir` in `dir`.
fn newest_mir(dir: &Path, stem: &str) -> Option<(std::path::PathBuf, std::time::SystemTime)> {
    let prefix = format!("{stem}-");
    std::fs::read_dir(dir)
        .ok()?
        .filter_map(|e| e.ok())
        .filter(|e| {
            let n = e.file_name().to_string_lossy().to_string();
            n.starts_with(&prefix) && n.ends_with(".mir") && n[prefix.len()..n.len() - 4].chars().all(|c| c.is_ascii_hexdigit())
        })
        .filter_map(|e| Some((e.path(), e.metadata().ok()?.modified().ok()?)))
        .max_by_key(|(_, t)| *t)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn write_temp(name: &str, body: &str) -> std::path::PathBuf {
        let p = std::env::temp_dir().join(name);
        let mut f = std::fs::File::create(&p).expect("temp file");
        f.write_all(body.as_bytes()).expect("write");
        p
    }

    /// A `NoToolchain` is an honest SKIP only where this test's own `rustc --version` fails too.
    /// Taken on its word, a skip arm cannot tell "rustc never ran" from "rustc ran and agreed": in
    /// synthyrion_flow's real.rs, an extractor spawning a binary that does not exist left every real-rustc test
    /// GREEN (measured 2026-09-13 on a private copy).
    fn assert_no_toolchain_is_honest(detail: &str) {
        let rustc_runs = Command::new("rustc").arg("--version").output().is_ok_and(|o| o.status.success());
        assert!(!rustc_runs, "`rustc --version` runs here, yet extraction reported NoToolchain: {detail}");
    }

    #[test]
    fn a_real_file_round_trips_through_rustc() {
        let p = write_temp(
            "synthyrion_vmir_ok.rs",
            "pub fn clamp(x: i32) -> i32 { if x < 0 { 0 } else if x > 100 { 100 } else { x } }",
        );
        match extract_file(&p) {
            Extraction::Ok { cfgs, .. } => {
                assert!(!cfgs.is_empty(), "rustc emitted MIR but nothing parsed");
                let c = cfgs.iter().find(|c| c.name.contains("clamp")).expect("clamp not found");
                assert!(c.is_trustworthy(), "unparsed: {:?}", c.unparsed);
                assert!(c.blocks.len() >= 4, "a three-way branch should produce several blocks");
                assert!(c.edges_resolve());
            }
            // A machine without rustc must SKIP, not fail. A test that requires a toolchain to pass
            // is a test that gets deleted the first time it runs somewhere without one.
            Extraction::NoToolchain { detail } => assert_no_toolchain_is_honest(&detail),
            Extraction::DidNotCompile { stderr } => panic!("valid source rejected: {stderr}"),
        }
        let _ = std::fs::remove_file(&p);
    }

    #[test]
    fn a_broken_file_reports_a_compile_error_not_an_empty_result() {
        // An empty CFG set has no paths, and no paths refute trivially. If broken source produced
        // "Ok with nothing", the prover would report it as proven.
        let p = write_temp("synthyrion_vmir_bad.rs", "pub fn f() -> i32 { this is not rust }");
        match extract_file(&p) {
            Extraction::DidNotCompile { stderr } => assert!(!stderr.is_empty()),
            Extraction::NoToolchain { detail } => assert_no_toolchain_is_honest(&detail),
            Extraction::Ok { cfgs, .. } => panic!("broken source must not extract, got {cfgs:?}"),
        }
        let _ = std::fs::remove_file(&p);
    }

    #[test]
    fn a_missing_toolchain_is_distinct_from_a_broken_program() {
        // The actions differ entirely: install a compiler, versus fix the code. Collapsing them sends
        // whoever reads the report in the wrong direction.
        let e = Extraction::NoToolchain { detail: "x".into() };
        assert!(!e.is_trustworthy());
        assert!(e.cfgs().is_empty());
        let d = Extraction::DidNotCompile { stderr: "x".into() };
        assert!(!d.is_trustworthy());
    }

    // CORE-TWINS-RED-1: the manifest key the extractor honours.
    #[test]
    fn a_manifest_without_the_key_is_read_at_opt_level_0() {
        assert_eq!(manifest_extract_opt_level("[package]\nname = \"x\"\n\n[profile.dev]\nopt-level = 3\n"), Ok(0), "a profile's opt-level is NOT the request");
        assert_eq!(manifest_extract_opt_level("[package.metadata.other]\nopt-level = 3\n"), Ok(0), "another metadata table is not the request");
    }

    #[test]
    fn a_single_digit_0_to_3_in_the_synthyrion_vmir_table_is_honoured() {
        for d in 0..=3u8 {
            let m = format!("[package]\nname = \"x\"\n\n[package.metadata.synthyrion_vmir]\nopt-level = {d} # why\n\n[profile.dev]\nopt-level = 1\n");
            assert_eq!(manifest_extract_opt_level(&m), Ok(d));
        }
    }

    #[test]
    fn anything_but_a_single_digit_0_to_3_is_refused_not_ignored() {
        for bad in ["4", "9", "10", "03", "-1", "\"3\"", "s", "z", "", "3x"] {
            let m = format!("[package.metadata.synthyrion_vmir]\nopt-level = {bad}\n");
            assert!(manifest_extract_opt_level(&m).is_err(), "opt-level = {bad:?} must be refused");
        }
        let twice = "[package.metadata.synthyrion_vmir]\nopt-level = 3\nopt-level = 2\n";
        assert!(manifest_extract_opt_level(twice).is_err(), "a second statement is refused");
    }
}

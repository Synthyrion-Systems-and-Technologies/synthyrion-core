// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! INTER-PROCEDURAL PANIC PROPAGATION (lane VALIDATOR-PARITY, 2026-10-14; Kani-parity capability 1).
//!
//! **The gap this closes.** `loops::classify_file` reports a function `Proven` when no panic site is reachable in
//! THAT function's own control-flow graph. A call that returns is not a panic site there, so a function whose only
//! panic is inside a callee (`o.unwrap()`, or a helper in the same file that subtracts without a guard) is reported
//! `Proven`. Real Kani, which analyses the whole call graph, says UNSAFE. `90_support/parity/kani_corpus` measured it:
//! two FALSE PROOFS (`unwrap_none_possible`, `struct_invariant_broken`) in 45 fixtures. A false proof is the one
//! unforgivable outcome, so this module exists before any precision work.
//!
//! **What it does.** Starting from the per-function result, it demotes a `Proven` function when a call it makes could
//! panic, to a fixed point over the file's call graph:
//!   * a call to a curated panicking std callee (`census::callee_panic_kind`) -> `Candidate`;
//!   * a call to a function of the same file that is not itself proven -> `Candidate` naming the callee;
//!   * a call to a callee on the curated TOTAL list (`checked_add`, `saturating_*`, `wrapping_*`, `unwrap_or`, ...)
//!     -> no effect;
//!   * any other callee outside the file -> `Unknown` ("no summary"), never `Proven`.
//!
//! It is sound and incomplete by construction: it can turn a correct proof into a false alarm (a callee that panics
//! only on inputs the caller never passes), never the reverse. The false alarms it adds are the work list for the next
//! capabilities (struct invariants across calls, callee summaries with preconditions).
//!
//! LOCATION: this file lives under `tests/common/` and is included by `tests/kani_parity.rs`, because `synthyrion_kmath/src/lib.rs`
//! is claimed by lane kmath6 (forge overlap refusal 2026-10-14). When that lane lands, move it to `src/xproc.rs` (one `pub mod`
//! line); only the two `use synthyrion_kmath::` paths change.
//!
//! It is a NEW entry point: `loops::classify_file` and the kernel census (V-563) are untouched, because the owner
//! ruled (KERNEL-VALIDATE-AT-END-1, 2026-10-14) that the validator does not run over the kernel until it is finished.
use synthyrion_kmath::census::callee_panic_kind;
use synthyrion_kmath::loops::{classify_file, FnResult, McFileReport};
use synthyrion_vmir::invoke::{extract_file, Extraction};
use synthyrion_vmir::{Cfg, Terminator};
use std::collections::BTreeMap;
use std::path::Path;

/// The method name of a callee text or a function name: the last path segment, turbofish and trailing generics dropped.
pub fn short_name(path: &str) -> String {
    let mut s = path.trim();
    // A trailing turbofish names the instantiation, not the method: `helper::<u32>` -> `helper`.
    if s.ends_with('>') {
        if let Some(i) = s.rfind("::<") {
            s = &s[..i];
        }
    }
    // `Option::<u32>::unwrap` -> `unwrap`; `<Inc as Step>::step` -> `step`; `<impl at x.rs:1:1: 1:5>::width` -> `width`.
    if let Some(i) = s.rfind("::") {
        s = &s[i + 2..];
    }
    let s = s.split('<').next().unwrap_or(s);
    s.trim().to_string()
}

/// Callees known not to panic (integer arithmetic that reports instead of panicking, trivial queries). A LOWER
/// bound: a callee missing here makes the caller `Unknown`, which is the safe direction.
pub fn callee_is_total(func: &str) -> bool {
    // The `fmt::Arguments` constructors a `panic!` message uses (`from_str`, `new_const`, ...) only build a value.
    if func.trim().starts_with("Arguments::") {
        return true;
    }
    let n = short_name(func);
    // `new_const` / `new_v1*` build the `fmt::Arguments` a `panic!` message needs; building them cannot panic.
    const EXACT: [&str; 16] = [
        "unwrap_or", "unwrap_or_default", "is_some", "is_none", "is_ok", "is_err", "len", "is_empty", "min", "max", "abs_diff", "count_ones",
        "leading_zeros", "new_const", "new_v1", "new_v1_formatted",
    ];
    const PREFIX: [&str; 4] = ["checked_", "saturating_", "wrapping_", "overflowing_"];
    EXACT.contains(&n.as_str()) || PREFIX.iter().any(|p| n.starts_with(p))
}

// ── GUARDED UNWRAP (VALPARITY-N, 2026-10-18; Kani-parity capability 5, the `unwrap_after_check` fixture) ──────────────────────────────

/// The segment before the last `::` of a callee text: `Option::<u32>` for `Option::<u32>::unwrap`.
fn type_prefix(func: &str) -> &str {
    func.trim().rsplit_once("::").map(|(p, _)| p).unwrap_or("")
}

/// `_N` -> N.
fn local_of(text: &str) -> Option<u32> {
    text.trim().strip_prefix('_')?.parse().ok()
}

/// Whether `rvalue` is a plain copy or move of one local: `copy _2` / `move _2`.
fn plain_read(rvalue: &str) -> Option<u32> {
    let t = rvalue.trim();
    local_of(t.strip_prefix("copy ").or_else(|| t.strip_prefix("move "))?)
}

/// Whether any statement of the CFG takes a MUTABLE borrow of `local` (`&mut _2`, `&raw mut _2`). While one exists, a write through the
/// borrow could change the value without naming `_2`, so no guard on it can be trusted.
fn mutably_borrowed(cfg: &Cfg, local: u32) -> bool {
    let needles = [format!("&mut _{local}"), format!("&raw mut _{local}"), format!("&mut (_{local}")];
    cfg.blocks.iter().flat_map(|b| b.statements.iter()).any(|s| {
        needles.iter().any(|n| {
            let mut from = 0;
            while let Some(i) = s.rvalue[from..].find(n.as_str()) {
                let end = from + i + n.len();
                // `_2` must not be the prefix of `_21`.
                if !s.rvalue[end..].starts_with(|c: char| c.is_ascii_digit()) {
                    return true;
                }
                from = end;
            }
            false
        })
    })
}

/// Number of control edges that enter `bid`, and the block holding the first.
fn entering_edges(cfg: &Cfg, bid: u32) -> (usize, Option<u32>) {
    let mut n = 0;
    let mut first = None;
    for b in &cfg.blocks {
        let k = b.terminator.successors().iter().filter(|s| **s == bid).count();
        if k > 0 && first.is_none() {
            first = Some(b.id);
        }
        n += k;
    }
    (n, first)
}

fn writes_local(b: &synthyrion_vmir::Block, local: u32) -> bool {
    b.statements.iter().any(|s| s.place_base == Some(local))
}

/// **Is the `unwrap`/`expect` that ends block `bid` reached only when its option is `Some` (a result, `Ok`)?**
///
/// Recognises exactly one shape, the one rustc emits for `if o.is_some() { o.unwrap() }`:
///
/// ```text
///   Q:  r = &X;  t = Option::is_some(move r) -> P          (Q is P's only way in)
///   P:  switchInt(move t) -> [0: Z, otherwise: B]           (P is B's only way in)
///   B:  a = copy X;  Option::unwrap(move a)                 (the call this answers for)
/// ```
///
/// and its mirrored forms (`is_none`/`is_err`, where B is the value-0 edge; `is_ok` for `Result`). Sound by construction, each condition
/// guarding one way it could be false: B has exactly one entering edge and so does P (so no path reaches the call without passing the
/// test); the test call and the call guarded share their type prefix (an `Option` test never clears a `Result` unwrap); `X` is not written
/// in Q after the borrow, in P, or in B (so the value tested is the value unwrapped); and `X` is never mutably borrowed anywhere in the
/// function (so no write through an alias can change it unseen). Anything else returns `false`, which leaves the call a panic site: sound
/// and incomplete, exactly like the rest of this module.
pub fn guarded_unwrap(cfg: &Cfg, bid: u32) -> bool {
    let Some(b) = cfg.block(bid) else { return false };
    let Terminator::Call { func, args, .. } = &b.terminator else { return false };
    let name = short_name(func);
    if name != "unwrap" && name != "expect" {
        return false;
    }
    let prefix = type_prefix(func);
    // which test clears this unwrap, and on which switch value the call is reached
    let (test, reached_when_nonzero) = if prefix.starts_with("Option") {
        ("is_some", true)
    } else if prefix.starts_with("Result") {
        ("is_ok", true)
    } else {
        return false;
    };
    let neg_test = if test == "is_some" { "is_none" } else { "is_err" };
    let Some(Some(a)) = args.first().copied() else { return false };
    // B: the unwrapped local is a plain copy of X, and nothing in B writes X
    let Some(last_write) = b.statements.iter().rposition(|s| s.place_base == Some(a)) else { return false };
    let w = &b.statements[last_write];
    if w.place != Some(a) {
        return false;
    }
    let Some(x) = plain_read(&w.rvalue) else { return false };
    if writes_local(b, x) || mutably_borrowed(cfg, x) {
        return false;
    }
    // exactly one way into B, from a switch
    if bid == 0 {
        return false;
    }
    let (n_b, p_id) = entering_edges(cfg, bid);
    let (true, Some(p_id)) = (n_b == 1, p_id) else { return false };
    let p = cfg.block(p_id).expect("a block that was seen exists");
    let Terminator::SwitchInt { on, on_place, targets, otherwise } = &p.terminator else { return false };
    if !on_place.is_the_value() || writes_local(p, x) || writes_local(p, *on) {
        return false;
    }
    // which test the switch must be on, from which side B hangs off it
    let b_on_nonzero_side = match (targets.as_slice(), *otherwise) {
        ([(0, z)], o) if o == bid && *z != bid => true,
        ([(0, z)], o) if *z == bid && o != bid => false,
        _ => return false,
    };
    let want_test = if b_on_nonzero_side == reached_when_nonzero { test } else { neg_test };
    // exactly one way into P, from the test call
    let (n_p, q_id) = entering_edges(cfg, p_id);
    let (true, Some(q_id)) = (n_p == 1, q_id) else { return false };
    let q = cfg.block(q_id).expect("a block that was seen exists");
    let Terminator::Call { func: gf, args: gargs, dest, target } = &q.terminator else { return false };
    if short_name(gf) != want_test || type_prefix(gf) != prefix || *target != Some(p_id) || *dest != Some(*on) {
        return false;
    }
    let Some(Some(r)) = gargs.first().copied() else { return false };
    // Q: r is `&X` (shared), and X is not written after the borrow
    let Some(last_r) = q.statements.iter().rposition(|s| s.place_base == Some(r)) else { return false };
    let rs = &q.statements[last_r];
    if rs.place != Some(r) || rs.rvalue.trim() != format!("&_{x}") {
        return false;
    }
    !q.statements[last_r + 1..].iter().any(|s| s.place_base == Some(x))
}

/// PURE: given per-function results and, per function, the texts of the calls that return, demote to a fixed point.
/// `calls[name]` is the list of callee texts of function `name`.
pub fn propagate(results: &[(String, FnResult)], calls: &BTreeMap<String, Vec<String>>) -> Vec<(String, FnResult)> {
    let mut out: Vec<(String, FnResult)> = results.to_vec();
    loop {
        let mut changed = false;
        for i in 0..out.len() {
            if !out[i].1.panic_free_proven() {
                continue;
            }
            let name = out[i].0.clone();
            let mut verdict: Option<FnResult> = None;
            for callee in calls.get(&name).map(|v| v.as_slice()).unwrap_or(&[]) {
                if let Some(kind) = callee_panic_kind(callee) {
                    verdict = Some(FnResult::Candidate { detail: format!("calls `{callee}`, which can panic ({kind})") });
                    break;
                }
                if callee_is_total(callee) {
                    continue;
                }
                let sn = short_name(callee);
                let locals: Vec<&(String, FnResult)> = out.iter().filter(|(n, _)| short_name(n) == sn).collect();
                if locals.is_empty() {
                    verdict.get_or_insert(FnResult::Unknown { why: format!("calls `{callee}`, outside this file, with no summary") });
                } else if let Some((cn, _)) = locals.iter().find(|(_, r)| !r.panic_free_proven()) {
                    verdict = Some(FnResult::Candidate { detail: format!("calls `{callee}` (`{}` in this file), which may panic", short_name(cn)) });
                    break;
                }
            }
            if let Some(v) = verdict {
                out[i].1 = v;
                changed = true;
            }
        }
        if !changed {
            return out;
        }
    }
}

/// The transitive classification of every function in `path`. As `loops::classify_file`, then [`propagate`].
#[allow(dead_code)] // `kani_parity` classifies through `classify_file_transitive_with`; `witness_parity` includes this file and uses this form
pub fn classify_file_transitive(path: &Path) -> Result<McFileReport, String> {
    classify_file_transitive_with(path, &|_, _| None)
}

/// [`classify_file_transitive`], where `improve(cfg, premise_ok)` may prove a function the per-function checker left open by a stronger
/// method (the loop unroller) and hand back the result with the graph the proof was drawn on. That graph, not the original, supplies the
/// function's call list for [`propagate`]: the machinery the unroller removed (`Range::next`, `into_iter`) is no longer a call.
#[allow(clippy::type_complexity)] // a one-off tuple/closure type; naming it would add an alias used once
pub fn classify_file_transitive_with(path: &Path, improve: &dyn Fn(&Cfg, bool) -> Option<(FnResult, Cfg)>) -> Result<McFileReport, String> {
    let mut base = classify_file(path)?;
    let premise_ok = synthyrion_kmath::loops::forbids_unsafe(path);
    let cfgs = match extract_file(path) {
        Extraction::Ok { cfgs, .. } => cfgs,
        Extraction::DidNotCompile { stderr } => return Err(format!("{path:?} does not compile standalone: {}", stderr.lines().next().unwrap_or(""))),
        Extraction::NoToolchain { detail } => return Err(format!("cannot run rustc: {detail}")),
    };
    // Phase 1 improves what the per-function checker left open; later rounds improve what the call graph then demoted (a function proven on its
    // own whose callee is not: the inlined form of the caller has no call left to be demoted by). Each function is tried once.
    let mut replaced: BTreeMap<String, Cfg> = BTreeMap::new();
    let mut tried: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut current: Vec<(String, FnResult)>;
    loop {
        for (name, res) in base.functions.iter_mut() {
            if res.panic_free_proven() || tried.contains(name) {
                continue;
            }
            // only the per-function verdict is improved here; demotions are handled below
            tried.insert(name.clone());
            if let Some(c) = cfgs.iter().find(|c| &c.name == name) {
                if let Some((better, graph)) = improve(c, premise_ok) {
                    *res = better;
                    replaced.insert(name.clone(), graph);
                }
            }
        }
        let mut calls: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for c in &cfgs {
            let c = replaced.get(&c.name).unwrap_or(c);
            let list = calls.entry(c.name.clone()).or_default();
            for b in &c.blocks {
                if let Terminator::Call { func, target: Some(_), .. } = &b.terminator {
                    // A call that is reached only after its own option/result was tested is not a panic site.
                    if guarded_unwrap(c, b.id) {
                        continue;
                    }
                    list.push(func.clone());
                }
            }
        }
        current = propagate(&base.functions, &calls);
        // a function the call graph demoted, never tried: improve it from its ORIGINAL per-function proof
        let mut progress = false;
        for (name, res) in &current {
            if res.panic_free_proven() || tried.contains(name) {
                continue;
            }
            tried.insert(name.clone());
            if let Some(c) = cfgs.iter().find(|c| &c.name == name) {
                if let Some((better, graph)) = improve(c, premise_ok) {
                    if let Some(slot) = base.functions.iter_mut().find(|(n, _)| n == name) {
                        slot.1 = better;
                    }
                    replaced.insert(name.clone(), graph);
                    progress = true;
                }
            }
        }
        if !progress {
            break;
        }
    }
    Ok(McFileReport { functions: current, ..base })
}

#[cfg(test)]
mod xproc_tests {
    use super::*;

    fn p() -> FnResult {
        FnResult::Proven { premises: 0 }
    }
    fn c() -> FnResult {
        FnResult::Candidate { detail: "x".into() }
    }
    fn calls(v: &[(&str, &[&str])]) -> BTreeMap<String, Vec<String>> {
        v.iter().map(|(k, cs)| (k.to_string(), cs.iter().map(|s| s.to_string()).collect())).collect()
    }

    #[test]
    fn short_names_cover_the_shapes_rustc_prints() {
        assert_eq!(short_name("Option::<u32>::unwrap"), "unwrap");
        assert_eq!(short_name("<Inc as Step>::step"), "step");
        assert_eq!(short_name("<impl at x.rs:3:1: 3:10>::width"), "width");
        assert_eq!(short_name("core::num::<impl u32>::checked_add"), "checked_add");
        assert_eq!(short_name("helper"), "helper");
        assert_eq!(short_name("generic_identity::<u32>"), "generic_identity");
        assert_eq!(short_name("Vec::<u8>::push"), "push");
    }

    /// A proven function that calls a curated panicking std callee is NOT proven (the false proof the corpus found).
    #[test]
    fn a_call_to_unwrap_demotes_a_proven_caller() {
        let r = vec![("f".to_string(), p())];
        let out = propagate(&r, &calls(&[("f", &["Option::<u32>::unwrap"])]));
        assert!(matches!(out[0].1, FnResult::Candidate { .. }), "{:?}", out[0].1);
        // control: the same caller without that call stays proven
        let out = propagate(&r, &calls(&[("f", &[])]));
        assert!(matches!(out[0].1, FnResult::Proven { .. }));
    }

    #[test]
    fn a_proven_caller_of_an_unproven_local_callee_is_demoted_and_names_it() {
        let r = vec![("caller".to_string(), p()), ("<impl at a.rs:1:1: 1:2>::width".to_string(), c())];
        let out = propagate(&r, &calls(&[("caller", &["Span::width"])]));
        match &out[0].1 {
            FnResult::Candidate { detail } => assert!(detail.contains("width"), "{detail}"),
            o => panic!("expected a demotion, got {o:?}"),
        }
    }

    /// Demotion reaches a fixed point: a -> b -> c where only c is a candidate.
    #[test]
    fn demotion_propagates_through_a_chain() {
        let r = vec![("a".to_string(), p()), ("b".to_string(), p()), ("c".to_string(), c())];
        let out = propagate(&r, &calls(&[("a", &["b"]), ("b", &["c"]), ("c", &[])]));
        assert!(matches!(out[0].1, FnResult::Candidate { .. }) && matches!(out[1].1, FnResult::Candidate { .. }));
    }

    #[test]
    fn total_callees_do_not_demote_and_unknown_externals_never_stay_proven() {
        let r = vec![("f".to_string(), p()), ("g".to_string(), p())];
        let out = propagate(
            &r,
            &calls(&[("f", &["core::num::<impl u32>::checked_add", "Option::<u32>::unwrap_or"]), ("g", &["mystery::thing"])]),
        );
        assert!(matches!(out[0].1, FnResult::Proven { .. }), "{:?}", out[0].1);
        assert!(matches!(out[1].1, FnResult::Unknown { .. }), "{:?}", out[1].1);
    }

    // ---- guarded unwrap: positive controls and the hostile fixtures that must NOT be guarded --------------------------------------

    use synthyrion_vmir::invoke::{extract_file, Extraction};

    /// (guarded, total) over the `unwrap`/`expect` calls of function `fname` in `src`, compiled standalone by the real rustc.
    fn unwraps(tag: &str, src: &str, fname: &str) -> (usize, usize) {
        let dir = std::env::temp_dir().join(format!("valparity_n_guard_{}_{}", std::process::id(), tag));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fixture.rs");
        std::fs::write(&path, src).unwrap();
        let cfgs = match extract_file(&path) {
            Extraction::Ok { cfgs, .. } => cfgs,
            Extraction::DidNotCompile { stderr } => panic!("fixture {tag} does not compile: {stderr}"),
            Extraction::NoToolchain { detail } => panic!("no rustc: {detail}"),
        };
        let cfg = cfgs.iter().find(|c| short_name(&c.name) == fname).unwrap_or_else(|| panic!("no function {fname} in {tag}"));
        let (mut g, mut t) = (0, 0);
        for b in &cfg.blocks {
            if let Terminator::Call { func, .. } = &b.terminator {
                let n = short_name(func);
                if n == "unwrap" || n == "expect" {
                    t += 1;
                    g += usize::from(guarded_unwrap(cfg, b.id));
                }
            }
        }
        (g, t)
    }

    const OPT: &str = "pub fn f(x: u32) -> u32 { let o = if x > 10 { Some(x) } else { None };";

    #[test]
    fn the_shape_rustc_emits_for_if_is_some_unwrap_is_guarded() {
        assert_eq!(unwraps("p1", &format!("{OPT} if o.is_some() {{ o.unwrap() }} else {{ 0 }} }}"), "f"), (1, 1));
    }

    #[test]
    fn the_mirrored_is_none_form_is_guarded_on_its_else_side() {
        assert_eq!(unwraps("p2", &format!("{OPT} if o.is_none() {{ 0 }} else {{ o.unwrap() }} }}"), "f"), (1, 1));
    }

    #[test]
    fn a_result_is_guarded_by_is_ok_and_expect_counts_like_unwrap() {
        let src = "pub fn f(x: u32) -> u32 { let r: Result<u32, u32> = if x > 3 { Ok(x) } else { Err(x) }; if r.is_ok() { r.expect(\"ok\") } else { 0 } }";
        assert_eq!(unwraps("p3", src, "f"), (1, 1));
    }

    // The fixtures below are programs that CAN panic. Each one is a way the analysis could be fooled; each must stay a panic site.

    #[test]
    fn an_unguarded_unwrap_is_not_guarded() {
        assert_eq!(unwraps("n0", &format!("{OPT} o.unwrap() }}"), "f"), (0, 1));
    }

    #[test]
    fn the_inverted_test_is_not_a_guard() {
        // unwraps exactly when the option is None
        assert_eq!(unwraps("n1", &format!("{OPT} if o.is_some() {{ 0 }} else {{ o.unwrap() }} }}"), "f"), (0, 1));
    }

    #[test]
    fn a_test_of_a_different_option_is_not_a_guard() {
        let src = "pub fn f(x: u32) -> u32 { let o = if x > 10 { Some(x) } else { None }; let p = Some(x); if p.is_some() { o.unwrap() } else { 0 } }";
        assert_eq!(unwraps("n2", src, "f"), (0, 1));
    }

    #[test]
    fn a_value_reassigned_after_the_test_is_not_guarded() {
        let src = "pub fn f(x: u32) -> u32 { let mut o = if x > 10 { Some(x) } else { None }; if o.is_some() { o = None; o.unwrap() } else { 0 } }";
        assert_eq!(unwraps("n3", src, "f"), (0, 1));
    }

    #[test]
    fn an_option_that_is_ever_mutably_borrowed_is_not_trusted() {
        let src = "pub fn f(x: u32) -> u32 { let mut o = if x > 10 { Some(x) } else { None }; drop(&mut o); if o.is_some() { o.unwrap() } else { 0 } }";
        assert_eq!(unwraps("n4", src, "f"), (0, 1));
    }

    #[test]
    fn a_path_that_bypasses_the_test_is_not_guarded() {
        // when x > 5 the test runs and the function may return; otherwise the unwrap is reached with no test at all
        let src = "pub fn f(x: u32) -> u32 { let o = if x > 10 { Some(x) } else { None }; if x > 5 { if o.is_some() { return 1; } } o.unwrap() }";
        assert_eq!(unwraps("n5", src, "f"), (0, 1));
    }

    #[test]
    fn an_option_test_does_not_clear_a_result_unwrap() {
        let src = "pub fn f(x: u32) -> u32 { let o = Some(x); let r: Result<u32, u32> = if x > 3 { Ok(x) } else { Err(x) }; if o.is_some() { r.unwrap() } else { 0 } }";
        assert_eq!(unwraps("n6", src, "f"), (0, 1));
    }

    #[test]
    fn a_function_that_calls_itself_is_judged_on_its_own_result() {
        let r = vec![("rec".to_string(), p())];
        let out = propagate(&r, &calls(&[("rec", &["rec"])]));
        assert!(matches!(out[0].1, FnResult::Proven { .. }));
    }
}

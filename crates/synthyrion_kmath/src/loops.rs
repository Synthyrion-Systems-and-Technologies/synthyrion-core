// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **C10 / K21 -- THE LOOPS THE MODEL CHECKER REFUSED, PROVEN BY INDUCTION** (KERNEL-MATH-2, 2026-10-09).
//!
//! # The gap this closes
//!
//! Row V-548 runs the first-party model checker (`synthyrion_prover` over `synthyrion_vmir` / `synthyrion_vsat` /
//! `synthyrion_vcompile`) over the kernel's dependency-free decision functions and proved every loop-free one
//! panic-free. Four functions it REFUSED, by name, at its stated limit -- `stride_next`, `major_frame`,
//! `window_at`, `partition_next` -- because each contains a loop, and the data encoding gives every local
//! ONE bitvector, which a loop (a block that runs many times) cannot be described by. `synthyrion_vcompile`'s own
//! comment names the fix it did not build: "Unrolling is the fix and it is not this change."
//!
//! # The method: cut every back edge -- an inductive proof with the invariant `true`
//!
//! [`cut_back_edges`] finds every back edge of the CFG (an edge to a block still on the depth-first stack)
//! and redirects it to one fresh `Return` block, leaving an ACYCLIC graph the checker's data layer accepts.
//! Proving that graph panic-free proves EVERY iteration of the original loop panic-free, for any number of
//! iterations, because the cut graph over-approximates every iteration:
//!
//! * a local assigned more than once (a loop-carried variable: initialised before the loop, updated in it)
//!   is, by the encoding's own rule (`synthyrion_vcompile::path`: "assigned at most once ... else left FREE"),
//!   left UNCONSTRAINED -- it may hold any value, so every value it holds on any iteration is covered.
//!   That is the induction step with the weakest invariant there is;
//! * a local assigned once BEFORE the loop and never in it is loop-invariant, so constraining it to that one
//!   value is exact on every iteration;
//! * a local assigned once INSIDE the body is read, by Rust's definite-initialisation rule, only after that
//!   assignment in the same iteration (a read reachable from the loop head around the assignment would be a
//!   read of an uninitialised local on the first iteration, which does not compile) -- so the per-iteration
//!   value is the one the cut graph constrains it to;
//! * every exit from the loop is still an edge of the cut graph, so the code after the loop is checked too.
//!
//! # The one premise, stated: Rust's enum-validity invariant
//!
//! Measured 2026-10-09: with the loop cut, the ONLY panic block the checker still reached in `major_frame`
//! was `bb4: unreachable` -- the `otherwise` arm rustc emits for `match iter.next()`, on the discriminant of
//! an `Option` returned by a call (a call's result is left free, so the encoding cannot know the
//! discriminant is 0 or 1). rustc emits the MIR `unreachable` terminator only for a match arm its own
//! exhaustiveness check proved impossible; in safe Rust a value of an enum type always holds a declared
//! variant (the validity invariant; breaking it needs `unsafe`). So, ONLY in a file that carries
//! `#![forbid(unsafe_code)]`, [`discharge_impossible_arms`] rewrites a switch on a `discriminant(..)` whose
//! `otherwise` is that `unreachable` block into the same switch with its last named arm as the `otherwise`
//! -- exact under the premise. Every use is COUNTED and reported (`premises`), never silent; a user-written
//! panic (`unreachable!()`, `unwrap`, an overflow check) is a call or an assert, never this terminator, and
//! is untouched.
//!
//! The base case is the entry path itself, which the cut graph contains unchanged. The proof can FAIL: a
//! loop whose safety depends on a value carried between iterations (an invariant stronger than `true`)
//! comes back `Possible`, and that is reported as unproven, never rounded up. The planted fault for the row
//! removes the guard `window_at`'s subtraction depends on and the cut proof turns RED.
//!
//! # Disclosed limits
//!
//! The proof is relative to the checker's encoding (control flow + its partial data layer, the `Target`
//! premise -- this host's pointer width) exactly as V-548's is; callees outside the file (the slice
//! iterator's `next`) are havocked, never re-proven; and it proves panic-freedom, not functional
//! correctness (the functional properties of the same functions are V-545 / V-549's exhaustive sweeps).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use synthyrion_prover::{Check, Property, Verdict};
use synthyrion_vcompile::{Bound, Target};
use synthyrion_vmir::invoke::{extract_file, Extraction};
use synthyrion_vmir::{Block, BlockId, Cfg, Terminator};

/// Every back edge of `cfg`'s depth-first walk from the entry, as `(from, to)`. Iterative, so a large CFG
/// cannot overflow the stack.
pub fn back_edges(cfg: &Cfg) -> Vec<(BlockId, BlockId)> {
    #[derive(Clone, Copy, PartialEq)]
    enum Mark {
        White,
        Grey,
        Black,
    }
    let ids: Vec<BlockId> = cfg.blocks.iter().map(|b| b.id).collect();
    let pos = |id: BlockId| ids.iter().position(|&x| x == id);
    let mut mark = vec![Mark::White; ids.len()];
    let mut out = Vec::new();
    let Some(entry) = pos(0) else { return out };
    // (block index, its successor list, next successor to visit)
    let mut stack: Vec<(usize, Vec<BlockId>, usize)> = vec![(entry, cfg.blocks[entry].terminator.successors(), 0)];
    mark[entry] = Mark::Grey;
    while let Some(top) = stack.last_mut() {
        if top.2 < top.1.len() {
            let succ = top.1[top.2];
            top.2 += 1;
            let from = ids[top.0];
            if let Some(si) = pos(succ) {
                match mark[si] {
                    Mark::Grey => out.push((from, succ)),
                    Mark::White => {
                        mark[si] = Mark::Grey;
                        let next = cfg.blocks[si].terminator.successors();
                        stack.push((si, next, 0));
                    }
                    Mark::Black => {}
                }
            }
        } else {
            mark[top.0] = Mark::Black;
            stack.pop();
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Point every edge `old` of terminator `t` at `new`.
fn retarget(t: &mut Terminator, old: BlockId, new: BlockId) {
    let fix = |b: &mut BlockId| {
        if *b == old {
            *b = new;
        }
    };
    match t {
        Terminator::Goto(b) => fix(b),
        Terminator::SwitchInt { targets, otherwise, .. } => {
            for (_, b) in targets.iter_mut() {
                fix(b);
            }
            fix(otherwise);
        }
        Terminator::Call { target, .. } => {
            if let Some(b) = target {
                fix(b);
            }
        }
        Terminator::Assert { success, unwind, .. } => {
            fix(success);
            if let Some(b) = unwind {
                fix(b);
            }
        }
        Terminator::Drop { target, unwind, .. } => {
            fix(target);
            if let Some(b) = unwind {
                fix(b);
            }
        }
        Terminator::Return | Terminator::Diverge(_) | Terminator::Unmodelled(_) => {}
    }
}

/// **THE CUT.** `cfg` with every back edge redirected to one fresh `Return` block, and the edges cut. The
/// result is acyclic (checked: `Err` if a back edge survives, which would mean the walk was wrong).
pub fn cut_back_edges(cfg: &Cfg) -> Result<(Cfg, Vec<(BlockId, BlockId)>), String> {
    let edges = back_edges(cfg);
    let mut cut = cfg.clone();
    if edges.is_empty() {
        return Ok((cut, edges));
    }
    let fresh = cfg.blocks.iter().map(|b| b.id).max().unwrap_or(0) + 1;
    for &(from, to) in &edges {
        if let Some(b) = cut.blocks.iter_mut().find(|b| b.id == from) {
            retarget(&mut b.terminator, to, fresh);
        }
    }
    cut.blocks.push(Block { id: fresh, statements: Vec::new(), terminator: Terminator::Return });
    let left = back_edges(&cut);
    if !left.is_empty() {
        return Err(format!("{}: {} back edge(s) survived the cut: {left:?}", cfg.name, left.len()));
    }
    Ok((cut, edges))
}

/// **THE ENUM-VALIDITY PREMISE** (module header): a switch on a `discriminant(..)` local whose `otherwise`
/// is MIR's `unreachable` terminator becomes the same switch with its last named arm as `otherwise`. Returns
/// the rewritten CFG and how many switches were rewritten. Call ONLY for a file that forbids unsafe code.
pub fn discharge_impossible_arms(cfg: &Cfg) -> (Cfg, usize) {
    let is_discriminant = |l: synthyrion_vmir::Local| {
        cfg.blocks.iter().flat_map(|b| b.statements.iter()).any(|st| {
            st.place == Some(l) && matches!(st.rv, synthyrion_vmir::Rvalue::Discriminant(_))
        })
    };
    let is_unreachable = |b: BlockId| {
        cfg.block(b).is_some_and(|blk| matches!(blk.terminator, Terminator::Diverge("unreachable")))
    };
    let mut out = cfg.clone();
    let mut n = 0;
    for blk in out.blocks.iter_mut() {
        if let Terminator::SwitchInt { on, on_place: synthyrion_vmir::SwitchOn::PlainLocal, targets, otherwise } = &mut blk.terminator {
            if targets.len() >= 2 && is_unreachable(*otherwise) && is_discriminant(*on) {
                let (_, last) = targets.pop().expect("len >= 2");
                *otherwise = last;
                n += 1;
            }
        }
    }
    (out, n)
}

/// **THE SAME PREMISE, ITS GENERAL FORM** (KERNEL-MATH-4, 2026-10-10): in a file that forbids unsafe code,
/// every remaining MIR `unreachable` terminator is a block rustc ITSELF placed where its own analysis says
/// control cannot go -- a match arm its exhaustiveness check ruled out, or the impossible arm of a
/// built-in `#[derive(PartialEq)]` (which compares the two discriminants first and only then matches
/// on both values; the arms where they differ are emitted as `unreachable`). Reaching one is undefined
/// behaviour, and safe Rust cannot reach undefined behaviour -- that guarantee is the premise, exactly
/// the one [`discharge_impossible_arms`] already rests on. User code cannot write this terminator
/// without `unsafe` (`unreachable!()` is a panic CALL, untouched here), and the file forbids `unsafe`.
/// Each such block becomes a `Return` (no successors, no panic site) and is COUNTED. Measured need:
/// the two derived `PartialEq::eq` impls in `synthyrion_sched_rt`, whose impossible arms depend on
/// "discriminant(self) == discriminant(other)" -- a relation between two memory reads the
/// bit-vector encoding cannot carry.
pub fn discharge_compiler_unreachable(cfg: &Cfg) -> (Cfg, usize) {
    let mut out = cfg.clone();
    let mut n = 0;
    for blk in out.blocks.iter_mut() {
        if matches!(blk.terminator, Terminator::Diverge("unreachable")) {
            blk.terminator = Terminator::Return;
            n += 1;
        }
    }
    (out, n)
}

/// Both premise rewrites, in order (the precise enum-validity one first, so a discriminant switch keeps
/// its constraint), with their combined count.
fn apply_premises(cfg: &Cfg) -> (Cfg, usize) {
    let (a, n1) = discharge_impossible_arms(cfg);
    let (b, n2) = discharge_compiler_unreachable(&a);
    // KERNEL-MATH-6: a drop of plain data (buffer frees only) cannot unwind -- see `crate::dropfree`.
    let (c, n3) = crate::dropfree::discharge_total_drops(&b);
    (c, n1 + n2 + n3)
}

/// One function's panic-freedom result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FnResult {
    /// Proven; `premises` = rewrites under the safe-Rust premise -- enum-validity switches plus
    /// compiler-placed `unreachable` blocks (0 = proven as written).
    Proven { premises: usize },
    /// The checker refused the loop; proven on the cut graph (every iteration). `back_edges` were cut;
    /// `premises` as above.
    ProvenByInduction { back_edges: usize, premises: usize },
    /// A reachable panic block the checker could not rule out (on the original or the cut graph).
    Candidate { detail: String },
    /// Nothing established (an untrusted CFG, a refusal other than a loop).
    Unknown { why: String },
}

impl FnResult {
    /// Proven as written or by induction: the one predicate every consumer of a result asks (VALPARITY-15:
    /// one definition instead of a private copy per test module, which dupegate convicted).
    pub fn panic_free_proven(&self) -> bool {
        matches!(self, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. })
    }
}

/// The per-function classification of one file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct McFileReport {
    pub file: PathBuf,
    pub functions: Vec<(String, FnResult)>,
    /// Every cross-call fact derived for the file (`summary ..` / `precondition ..`), each proven.
    pub fact_lines: Vec<String>,
    /// Functions whose proof USES a derived fact (proven with it, not without it).
    pub fact_dependent: Vec<String>,
    /// For every function that is NOT proven: the panic sites the checker could not rule out, named (see [`blocking_sites_with`]).
    pub blocking: Vec<(String, Vec<String>)>,
    /// KERNEL-MATH-6, crate mode: `(caller, callee)` for every call from a function of the unit to ANOTHER function of the same unit that
    /// is not proven. A caller's own PROVEN means "no panic in its own checks"; this is the disclosure that one of the functions it calls
    /// can panic. Only a callee the call path names unambiguously is resolved (the last path segment is unique in the unit).
    pub blocked_callees: Vec<(String, String)>,
    /// Census-premise lane: for every function whose drops rest on a premise BEYOND KERNEL-MATH-6 (`P3`, `P1`, `P2`), the premises, by MIR name.
    pub drop_premises: Vec<(String, Vec<String>)>,
}

impl McFileReport {
    pub fn count(&self, pred: fn(&FnResult) -> bool) -> usize {
        self.functions.iter().filter(|(_, r)| pred(r)).count()
    }
    /// Names of functions in the given class.
    pub fn functions_in(&self, pred: fn(&FnResult) -> bool) -> Vec<String> {
        self.functions.iter().filter(|(_, r)| pred(r)).map(|(n, _)| n.clone()).collect()
    }
}

fn is_loop_refusal(refusal: &Option<String>) -> bool {
    refusal.as_deref().is_some_and(|r| r.contains("loop"))
}

/// Classify one CFG: the checker on the function as written; then, if it refused a loop, on the cut graph;
/// and in either case, only when `premise_ok` (the file forbids unsafe code), under the enum-validity
/// premise. A function proven as written never touches the premise.
pub fn classify(cfg: &Cfg, bound: Bound, target: Target, premise_ok: bool) -> FnResult {
    classify_with(cfg, bound, target, premise_ok, &synthyrion_vcompile::path::CallFacts::default())
}

/// [`classify`] under the facts [`crate::xcall`] derived for this function (callee summaries and private
/// parameter preconditions, each proven by the checker).
pub fn classify_with(
    cfg: &Cfg,
    bound: Bound,
    target: Target,
    premise_ok: bool,
    facts: &synthyrion_vcompile::path::CallFacts,
) -> FnResult {
    classify_full(cfg, bound, target, premise_ok, facts).0
}

/// A readable function name for a premise line: `<impl at ...>::descend` -> `descend`.
fn short_name(name: &str) -> String {
    match name.strip_prefix("<impl at ").and_then(|r| r.split_once(">::")) {
        Some((_, m)) => m.to_string(),
        None => name.to_string(),
    }
}

/// **THE VERSIONED ATTEMPT** (KERNEL-MATH-6, [`crate::ssa`]): the cut (and premise-rewritten) graph with every multi-assigned scalar local split
/// into versions -- exact phi at joins, havoc at loop heads -- checked FIRST with nothing assumed; only if that leaves a panic site and the loop
/// has carried locals is the (expensive) inductive-invariant search run, and the graph re-checked under the proven bounds. `None` when nothing
/// needed versioning. Returns the graph and facts the verdict was drawn on, the premise lines, and the verdict.
pub(crate) struct VersionedAttempt {
    pub graph: Cfg,
    pub facts: synthyrion_vcompile::path::CallFacts,
    pub lines: Vec<String>,
    pub verdict: Verdict,
    pub regime: String,
}

pub(crate) fn versioned_attempt(
    cfg: &Cfg,
    premise_ok: bool,
    bound: Bound,
    target: Target,
    facts: &synthyrion_vcompile::path::CallFacts,
) -> Option<VersionedAttempt> {
    let edges = back_edges(cfg);
    let cut = if edges.is_empty() { cfg.clone() } else { cut_back_edges(cfg).ok()?.0 };
    let g = if premise_ok { apply_premises(&cut).0 } else { cut };
    let v = crate::ssa::versioned(cfg, &g, &edges)?;
    let name = short_name(&cfg.name);
    let mut lines = vec![format!(
        "ssa {name}: {} local(s) versioned, {} loop-head havoc(s), {} exact phi(s)",
        v.split, v.havocs, v.phis
    )];
    let first = Check::run_with_facts(&v.cfg, Property::PanicFree, bound, target, facts);
    if matches!(first.verdict, Verdict::Proven) || v.carried.is_empty() {
        return Some(VersionedAttempt { graph: v.cfg, facts: facts.clone(), lines, verdict: first.verdict, regime: first.regime.describe() });
    }
    let inv = crate::ssa::invariants(&v, &name, bound, target, facts);
    if inv.bounds.is_empty() {
        return Some(VersionedAttempt { graph: v.cfg, facts: facts.clone(), lines, verdict: first.verdict, regime: first.regime.describe() });
    }
    let mut f2 = facts.clone();
    f2.param_max.extend(inv.bounds.iter().copied());
    let second = Check::run_with_facts(&v.cfg, Property::PanicFree, bound, target, &f2);
    lines.extend(inv.lines);
    Some(VersionedAttempt { graph: v.cfg, facts: f2, lines, verdict: second.verdict, regime: second.regime.describe() })
}

/// [`classify_with`] plus the premise lines the proof used (versioning and loop invariants).
pub fn classify_full(
    cfg: &Cfg,
    bound: Bound,
    target: Target,
    premise_ok: bool,
    facts: &synthyrion_vcompile::path::CallFacts,
) -> (FnResult, Vec<String>) {
    let mut slot = None;
    classify_with_attempt(cfg, bound, target, premise_ok, facts, &mut slot)
}

/// [`classify_full`], keeping the versioned attempt (graph, facts, lines) it computed so the blocking-site report can reuse it instead of
/// paying for the invariant search twice.
pub(crate) fn classify_with_attempt(
    cfg: &Cfg,
    bound: Bound,
    target: Target,
    premise_ok: bool,
    facts: &synthyrion_vcompile::path::CallFacts,
    slot: &mut Option<VersionedAttempt>,
) -> (FnResult, Vec<String>) {
    let first = Check::run_with_facts(cfg, Property::PanicFree, bound, target, facts);
    let mut candidate_detail: Option<String> = None;
    let looped = match &first.verdict {
        Verdict::Proven => return (FnResult::Proven { premises: 0 }, Vec::new()),
        Verdict::Unknown { reason } => return (FnResult::Unknown { why: reason.clone() }, Vec::new()),
        Verdict::Possible { detail } => {
            let looped = is_loop_refusal(&first.regime.refusal);
            if !looped && !premise_ok {
                candidate_detail = Some(detail.clone());
            }
            looped
        }
    };
    let mut premises = 0usize;
    let mut edges_n = 0usize;
    if candidate_detail.is_none() {
        let (cut, edges) = if looped {
            match cut_back_edges(cfg) {
                Ok(x) => x,
                Err(why) => return (FnResult::Unknown { why }, Vec::new()),
            }
        } else {
            (cfg.clone(), Vec::new())
        };
        edges_n = edges.len();
        let (graph, p) = if premise_ok { apply_premises(&cut) } else { (cut, 0) };
        premises = p;
        let second = Check::run_with_facts(&graph, Property::PanicFree, bound, target, facts);
        match second.verdict {
            Verdict::Proven if looped => return (FnResult::ProvenByInduction { back_edges: edges_n, premises }, Vec::new()),
            Verdict::Proven => return (FnResult::Proven { premises }, Vec::new()),
            Verdict::Unknown { reason } => return (FnResult::Unknown { why: reason }, Vec::new()),
            Verdict::Possible { detail } => {
                candidate_detail = Some(format!(
                    "{} ({} rewrite(s) under the safe-Rust premise; data: {}): {detail}",
                    if looped { format!("on the cut graph, {} back edge(s) cut", edges_n) } else { "as written".to_string() },
                    premises,
                    second.regime.describe()
                ));
            }
        }
    }
    // Third attempt: the versioned graph.
    if let Some(a) = versioned_attempt(cfg, premise_ok, bound, target, facts) {
        let out = match &a.verdict {
            Verdict::Proven if looped => (FnResult::ProvenByInduction { back_edges: edges_n.max(back_edges(cfg).len()), premises }, a.lines.clone()),
            Verdict::Proven => (FnResult::Proven { premises }, a.lines.clone()),
            Verdict::Possible { detail } => {
                (FnResult::Candidate { detail: format!("on the versioned graph ({}): {detail}", a.regime) }, Vec::new())
            }
            Verdict::Unknown { reason } => (FnResult::Unknown { why: reason.clone() }, Vec::new()),
        };
        *slot = Some(a);
        return out;
    }
    (FnResult::Candidate { detail: candidate_detail.unwrap_or_default() }, Vec::new())
}

/// Whether `src` carries `#![forbid(unsafe_code)]` as an attribute LINE -- not in a doc comment that merely
/// mentions it (`drv_rtl8168`'s crate doc does exactly that, in backticks, beside the real attribute).
pub fn says_forbid_unsafe(src: &str) -> bool {
    src.lines().any(|l| l.trim_start().starts_with("#![forbid(unsafe_code)]"))
}

/// **THE PREMISE'S PRECONDITION, READ FROM THE FILES.** `path` is safe-only code when the file itself forbids
/// `unsafe`, or when it is a module file of a crate whose root (`lib.rs` in the same `src/` directory) forbids it
/// AND declares that module: `forbid` cannot be lifted by an inner `allow`, so the crate's real build rejects any
/// `unsafe` in the file. A file in `src/` that the root does not declare as a module gets nothing from the root.
/// (KERNEL-MATH-4, 2026-10-13: `synthyrion_usb::{ehci, ohci, hid_report}` and `drv_rtl8168::phy` are module files.)
pub fn forbids_unsafe(path: &Path) -> bool {
    let read = |p: &Path| std::fs::read_to_string(p).unwrap_or_default();
    if says_forbid_unsafe(&read(path)) {
        return true;
    }
    let (Some(dir), Some(stem)) = (path.parent(), path.file_stem().and_then(|s| s.to_str())) else { return false };
    if dir.file_name().is_none_or(|n| n != "src") || stem == "lib" {
        return false;
    }
    let root = read(&dir.join("lib.rs"));
    says_forbid_unsafe(&root)
        && root.lines().any(|l| {
            let t = l.trim_start();
            let t = t.strip_prefix("pub ").unwrap_or(t);
            t.strip_prefix("mod ").is_some_and(|r| r.trim_end() == format!("{stem};"))
        })
}

/// **THE HARNESS.** Classify every function of `path`. `Err` when the file does not compile standalone,
/// there is no toolchain, or it yields no function -- never an empty green report.
pub fn classify_file(path: &Path) -> Result<McFileReport, String> {
    // KERNEL-MATH-6: one measurement per (file, contents) per process. The census, the callee-panic axis, the struct-invariant premises and
    // the TCB table all ask about the same files; each used to pay for the whole run.
    use std::collections::HashMap;
    use std::sync::{Mutex, OnceLock};
    #[allow(clippy::type_complexity)] // a one-off tuple/closure type; naming it would add an alias used once
    static CACHE: OnceLock<Mutex<HashMap<(PathBuf, u64), Result<McFileReport, String>>>> = OnceLock::new();
    let text = std::fs::read(path).unwrap_or_default();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in &text {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    let key = (path.to_path_buf(), h);
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(hit) = cache.lock().ok().and_then(|g| g.get(&key).cloned()) {
        return hit;
    }
    let r = classify_file_uncached(path);
    if let Ok(mut g) = cache.lock() {
        g.insert(key, r.clone());
    }
    r
}

fn classify_file_uncached(path: &Path) -> Result<McFileReport, String> {
    let cfgs = match extract_file(path) {
        Extraction::Ok { cfgs, .. } => cfgs,
        Extraction::DidNotCompile { stderr } => {
            return Err(format!("{path:?} does not compile standalone: {}", stderr.lines().next().unwrap_or("")))
        }
        Extraction::NoToolchain { detail } => return Err(format!("cannot run rustc: {detail}")),
    };
    if cfgs.is_empty() {
        return Err(format!("{path:?} yielded no function to check"));
    }
    // The premise is applied only to a file that forbids unsafe code (read from the file, not assumed).
    let premise_ok = forbids_unsafe(path);
    let src = std::fs::read_to_string(path).unwrap_or_default();
    classify_unit(path, cfgs, premise_ok, &src)
}

/// Classify every function of one compilation unit -- a file compiled as a crate root, or (crate mode) a whole crate.
pub(crate) fn classify_unit(path: &Path, cfgs: Vec<Cfg>, premise_ok: bool, src: &str) -> Result<McFileReport, String> {
    let krate = crate::dropfree::crate_name_of(path);
    crate::dropfree::within_crate(&krate, || classify_unit_in(path, cfgs, premise_ok, src))
}

fn classify_unit_in(path: &Path, cfgs: Vec<Cfg>, premise_ok: bool, src: &str) -> Result<McFileReport, String> {
    let (bound, target) = (Bound::default(), Target::host());
    let src = src.to_string();
    let graphs: crate::xcall::Judged = cfgs.iter().map(|c| judged_graph(c, premise_ok).ok()).collect();
    let facts = crate::sinv::derive_file_facts(&src, &cfgs, &graphs, premise_ok, bound, target);
    let mut functions = Vec::new();
    let mut fact_dependent = Vec::new();
    let mut used_lines: Vec<String> = Vec::new();
    let mut attempts: Vec<Option<VersionedAttempt>> = Vec::new();
    for (c, f) in cfgs.iter().zip(facts.per_cfg.iter()) {
        let mut slot = None;
        let (r, premise_lines) = classify_with_attempt(c, bound, target, premise_ok, f, &mut slot);
        attempts.push(slot);
        used_lines.extend(premise_lines);
        let proven = matches!(r, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. });
        if proven && *f != synthyrion_vcompile::path::CallFacts::default() {
            let plain = classify(c, bound, target, premise_ok);
            if !matches!(plain, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. }) {
                fact_dependent.push(c.name.clone());
            }
        }
        functions.push((c.name.clone(), r));
    }
    let mut blocking = Vec::new();
    for (((name, r), (c, f)), a) in functions.iter().zip(cfgs.iter().zip(facts.per_cfg.iter())).zip(attempts) {
        if !matches!(r, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. }) {
            blocking.push((name.clone(), blocking_sites_from(c, premise_ok, f, a)));
        }
    }
    let mut fact_lines = facts.lines;
    used_lines.sort();
    used_lines.dedup();
    fact_lines.extend(used_lines);
    let blocked_callees = blocked_callees_of(&cfgs, &functions);
    // WHICH premise a PROVEN function actually rests on: the smallest cumulative level (KERNEL-MATH-6, +P3, +P1, +P2) at which it is still proven; the note
    // lists the premises of its drops up to that level. A function proven at KERNEL-MATH-6 has none, however many of its (cleanup-path) drops would use one.
    let drop_premises: Vec<(String, Vec<String>)> = if premise_ok {
        let cur = crate::dropfree::current_premises();
        let heap_on = crate::dropfree::allocator_dealloc_proven();
        let p4_on = crate::dropfree::p4_active();
        // cumulative levels, each with its rank: KERNEL-MATH-6 (0), +P3 (1), +P1 (2), +P2 without the heap clause (3), +the heap clause (4, only when the allocator
        // premise holds), +P4 (5, only when P4 is on), +P5 (6, only when P5 is on). (premises, heap-clause override, P4 override, P5 override, rank)
        type Level = (crate::dropfree::Premises, Option<bool>, Option<bool>, Option<bool>, u8);
        let mut levels: Vec<Level> = vec![
            (crate::dropfree::Premises::LEGACY, Some(false), Some(false), Some(false), 0),
            (crate::dropfree::Premises { scoped: cur.scoped, cell_ref: false, impl_drop: false }, Some(false), Some(false), Some(false), 1),
            (crate::dropfree::Premises { scoped: cur.scoped, cell_ref: cur.cell_ref, impl_drop: false }, Some(false), Some(false), Some(false), 2),
            (cur, Some(false), Some(false), Some(false), 3),
        ];
        if heap_on {
            levels.push((cur, None, Some(false), Some(false), 4));
        }
        if p4_on {
            levels.push((cur, None, None, Some(false), 5));
        }
        if crate::dropfree::p5_active() {
            levels.push((cur, None, None, None, 6));
        }
        let mut out = Vec::new();
        for (idx, c) in cfgs.iter().enumerate() {
            let used = crate::dropfree::drop_premises_used(c);
            if used.is_empty() || !functions[idx].1.panic_free_proven() {
                continue;
            }
            let f = &facts.per_cfg[idx];
            let mut need: Option<u8> = None;
            for (k, (p, h, p4o, p5o, rank)) in levels.iter().enumerate() {
                if k > 0 && (levels[k - 1].0, levels[k - 1].1, levels[k - 1].2, levels[k - 1].3) == (*p, *h, *p4o, *p5o) {
                    continue;
                }
                let run = || classify_with(c, bound, target, premise_ok, f).panic_free_proven();
                let run3 = || match p5o {
                    Some(v) => crate::dropfree::with_p5(*v, run),
                    None => run(),
                };
                let run2 = || match p4o {
                    Some(v) => crate::dropfree::with_p4(*v, run3),
                    None => run3(),
                };
                let proven = crate::dropfree::with_premises(*p, || match h {
                    Some(v) => crate::dropfree::with_heap_premise(*v, run2),
                    None => run2(),
                });
                if proven {
                    need = Some(*rank);
                    break;
                }
            }
            // a function proven at KERNEL-MATH-6 (rank 0) has no note; otherwise the premises its drops use, up to the rank it needed. Rank 4 = it needed the allocator
            // premise: its P2 reads "P2 (pointer half argued, not proven)" (HEAP-POINTER-HALF-1), never plain.
            let Some(k) = need.filter(|k| *k > 0) else { continue };
            let notes: Vec<String> = used
                .iter()
                .filter_map(|u| {
                    let pos = match *u {
                        "P3" => 1,
                        "P1" => 2,
                        "P2" => 3,
                        "P4" => 5,
                        _ => 6,
                    };
                    (pos <= if k >= 5 { k } else { k.min(3) }).then(|| if *u == "P2" && k == 4 { "P2 (pointer half argued, not proven)".to_string() } else { u.to_string() })
                })
                .collect();
            if !notes.is_empty() {
                out.push((c.name.clone(), notes));
            }
        }
        out
    } else {
        Vec::new()
    };
    Ok(McFileReport { file: path.to_path_buf(), functions, fact_lines, fact_dependent, blocking, blocked_callees, drop_premises })
}

/// The last `::` segment of a function path, generics and a trailing closure marker dropped.
fn leaf(path: &str) -> &str {
    let p = path.split('<').next().unwrap_or(path);
    p.rsplit("::").next().unwrap_or(p).trim()
}

/// `(caller, callee)` for a call to a function of the same unit that is not proven (see [`McFileReport::blocked_callees`]).
fn blocked_callees_of(cfgs: &[Cfg], functions: &[(String, FnResult)]) -> Vec<(String, String)> {
    use std::collections::BTreeMap;
    let proven = |r: &FnResult| matches!(r, FnResult::Proven { .. } | FnResult::ProvenByInduction { .. });
    // leaf name -> the unit's functions of that name (a closure or a compiler-derived impl is never a call target by name).
    let mut by_leaf: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, (n, _)) in functions.iter().enumerate() {
        if n.contains("{closure") {
            continue;
        }
        by_leaf.entry(leaf(n)).or_default().push(i);
    }
    let mut out = Vec::new();
    for (ci, c) in cfgs.iter().enumerate() {
        for b in &c.blocks {
            if let synthyrion_vmir::Terminator::Call { func, .. } = &b.terminator {
                let Some(ids) = by_leaf.get(leaf(func)) else { continue };
                if ids.len() != 1 || ids[0] == ci {
                    continue;
                }
                let (callee, r) = &functions[ids[0]];
                if !proven(r) {
                    let pair = (functions[ci].0.clone(), callee.clone());
                    if !out.contains(&pair) {
                        out.push(pair);
                    }
                }
            }
        }
    }
    out
}

/// **A WHOLE CRATE AS ONE UNIT** (KERNEL-MATH-6): classify every function of the crate in `dir` (its `Cargo.toml` directory), with every
/// `mod x;` and `crate::` path resolved. See [`synthyrion_vmir::invoke::extract_crate`]. The premise (enum validity of a safe-Rust crate) is
/// applied only when the crate root says `#![forbid(unsafe_code)]`, which no inner `allow` can lift.
pub fn classify_crate(dir: &Path) -> Result<McFileReport, String> {
    crate::dropfree::prepare_allocator_premise();
    use std::collections::HashMap;
    use std::sync::{Mutex, OnceLock};
    #[allow(clippy::type_complexity)] // a one-off tuple/closure type; naming it would add an alias used once
    static CACHE: OnceLock<Mutex<HashMap<(PathBuf, u64), Result<McFileReport, String>>>> = OnceLock::new();
    let mut files = crate_sources(dir);
    files.sort();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for f in files.iter().chain(std::iter::once(&dir.join("Cargo.toml"))) {
        for b in std::fs::read(f).unwrap_or_default() {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    let key = (dir.to_path_buf(), h);
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(hit) = cache.lock().ok().and_then(|g| g.get(&key).cloned()) {
        return hit;
    }
    let r = classify_crate_uncached(dir, &files).and_then(|r0| p2_fixpoint(dir, &files, r0));
    if let Ok(mut g) = cache.lock() {
        g.insert(key, r.clone());
    }
    r
}

/// Every `.rs` file under the crate's `src/` (tests and benches excluded: they are not part of the library build).
pub fn crate_sources(dir: &Path) -> Vec<PathBuf> {
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        let Ok(rd) = std::fs::read_dir(d) else { return };
        for e in rd.filter_map(|e| e.ok()) {
            let p = e.path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|x| x == "rs") {
                out.push(p);
            }
        }
    }
    let mut out = Vec::new();
    walk(&dir.join("src"), &mut out);
    out
}

/// The CFGs of every function of the crate in `dir`, built once per process per (directory, sources) -- the census, the callee-panic axis
/// and the struct-invariant premises all ask about the same crates.
pub fn crate_cfgs(dir: &Path) -> Result<Vec<Cfg>, String> {
    use std::collections::HashMap;
    use std::sync::{Mutex, OnceLock};
    #[allow(clippy::type_complexity)] // a one-off tuple/closure type; naming it would add an alias used once
    static CACHE: OnceLock<Mutex<HashMap<(PathBuf, u64), Result<Vec<Cfg>, String>>>> = OnceLock::new();
    let mut files = crate_sources(dir);
    files.sort();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for f in files.iter().chain(std::iter::once(&dir.join("Cargo.toml"))) {
        for b in std::fs::read(f).unwrap_or_default() {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    let key = (dir.to_path_buf(), h);
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(hit) = cache.lock().ok().and_then(|g| g.get(&key).cloned()) {
        return hit;
    }
    let r = match synthyrion_vmir::invoke::extract_crate(dir) {
        Extraction::Ok { cfgs, .. } if cfgs.is_empty() => Err(format!("{dir:?} yielded no function to check")),
        Extraction::Ok { cfgs, .. } => Ok(cfgs),
        Extraction::DidNotCompile { stderr } => Err(format!("{dir:?} does not build: {}", stderr.lines().next().unwrap_or(""))),
        Extraction::NoToolchain { detail } => Err(format!("cannot build {dir:?}: {detail}")),
    };
    if let Ok(mut g) = cache.lock() {
        g.insert(key, r.clone());
    }
    r
}

/// **P2: THE LEAST FIXPOINT OF "THIS TYPE'S `drop` IS PROVEN".** Start with no type accepted. A type with an `impl Drop` in this crate enters the set when its `drop` fn is
/// measured PROVEN under the current set AND under the strict rules (heap-owning drops refused, `dropfree::with_alloc_forbidden`; no curated panicking callee). The unit
/// is re-classified with the grown set until it stops growing. The set only grows, so the result is the least fixpoint: a type whose drop needs itself (a cycle) never
/// enters, and a `drop` fn that is BLOCKED keeps every dependant BLOCKED. Recomputed from nothing on every run, so a regression re-blocks every dependant.
fn p2_fixpoint(dir: &Path, files: &[PathBuf], first: McFileReport) -> Result<McFileReport, String> {
    if !crate::dropfree::p2_enabled() {
        return Ok(first);
    }
    let cfgs = crate_cfgs(dir)?;
    let root = ["lib.rs", "main.rs"].iter().map(|n| dir.join("src").join(n)).find(|p| p.exists());
    let premise_ok = root.is_some_and(|r| says_forbid_unsafe(&std::fs::read_to_string(r).unwrap_or_default()));
    if !premise_ok {
        return Ok(first);
    }
    let sources: Vec<(PathBuf, String)> = files.iter().map(|f| (f.clone(), std::fs::read_to_string(f).unwrap_or_default())).collect();
    let krate = crate::dropfree::crate_name_of(dir);
    let mut proven: BTreeSet<String> = BTreeSet::new();
    let mut r = first;
    for _round in 0..16 {
        let mut grown = proven.clone();
        for (mir, _) in r.functions.iter().filter(|(_, res)| res.panic_free_proven()) {
            let Some(ty) = drop_impl_type(&crate::census::readable_name_in_crate(mir, &sources)) else { continue };
            let key = format!("{krate}::{ty}");
            if grown.contains(&key) {
                continue;
            }
            // a `drop` fn that calls a function of the same unit that is not proven is not accepted either (its PROVEN would not cover the callee)
            if r.blocked_callees.iter().any(|(caller, _)| caller == mir) {
                continue;
            }
            let bodies: Vec<&Cfg> = cfgs.iter().filter(|c| &c.name == mir).collect();
            let strict = !bodies.is_empty()
                && bodies.iter().all(|c| {
                    crate::dropfree::within_crate(&krate, || {
                        crate::dropfree::with_proven_drops(&proven, || {
                            crate::dropfree::with_strict_alloc(|| {
                                classify(c, Bound::default(), Target::host(), premise_ok).panic_free_proven()
                            })
                        })
                    }) && crate::census::callee_panic_sites(c).is_empty()
                });
            if strict {
                grown.insert(key);
            }
        }
        if grown == proven {
            return Ok(r);
        }
        proven = grown;
        r = crate::dropfree::with_proven_drops(&proven, || classify_crate_uncached(dir, files))?;
    }
    Err(format!("{dir:?}: the P2 fixpoint did not settle in 16 rounds"))
}

/// `Type` of a readable drop-impl name (`guardmap::<GMut as Drop>::drop`, `<Vault as core::ops::drop::Drop>::drop`); `None` for anything else or a generic type.
fn drop_impl_type(readable: &str) -> Option<String> {
    let tail = readable.rsplit_once("::drop")?;
    if !tail.1.is_empty() {
        return None;
    }
    let head = tail.0;
    let inner = head.rsplit_once('<')?.1;
    let (ty, tr) = inner.split_once(" as ")?;
    let tr = tr.trim_end_matches('>');
    if !matches!(tr, "Drop" | "core::ops::Drop" | "core::ops::drop::Drop" | "std::ops::Drop") || ty.contains('<') {
        return None;
    }
    Some(ty.trim().to_string())
}

fn classify_crate_uncached(dir: &Path, files: &[PathBuf]) -> Result<McFileReport, String> {
    let cfgs = crate_cfgs(dir)?;
    let root = ["lib.rs", "main.rs"].iter().map(|n| dir.join("src").join(n)).find(|p| p.exists());
    let premise_ok = root.is_some_and(|r| says_forbid_unsafe(&std::fs::read_to_string(r).unwrap_or_default()));
    let mut src = String::new();
    for f in files {
        src.push_str(&std::fs::read_to_string(f).unwrap_or_default());
        src.push('\n');
    }
    classify_unit(dir, cfgs, premise_ok, &src)
}

/// The graph [`classify`] judges on its SECOND pass: cut (if the function loops) and, when `premise_ok`,
/// under the enum-validity premise. `Err` only when the cut fails.
pub(crate) fn judged_graph(cfg: &Cfg, premise_ok: bool) -> Result<Cfg, String> {
    let cut = if back_edges(cfg).is_empty() { cfg.clone() } else { cut_back_edges(cfg)?.0 };
    Ok(if premise_ok { apply_premises(&cut).0 } else { cut })
}

/// The rvalue text that defines local `l` (its single whole-local assignment), if there is one.
fn defining_rvalue(cfg: &Cfg, l: synthyrion_vmir::Local) -> Option<String> {
    cfg.blocks.iter().flat_map(|b| b.statements.iter()).find(|st| st.place == Some(l)).map(|st| st.rvalue.clone())
}

/// **WHAT BLOCKS A PROOF, NAMED** (KERNEL-MATH-4, census). For a function that is not proven, every panic
/// site the checker could not rule out on the graph it judged, each described by the construct that
/// produces it: an `assert` with the operation it checks (`Lt(..)` = a bounds check, `AddWithOverflow(..)`
/// = an overflow check, `Eq(.., const 0)` = a divide-by-zero check) and whether its condition was inside
/// the encoder's fragment at all; a diverging call by callee; a `Drop`; an `unreachable`. Empty for a
/// proven function. A site whose question the solver could not answer is named as such.
pub fn blocking_sites(cfg: &Cfg, premise_ok: bool) -> Vec<String> {
    blocking_sites_with(cfg, premise_ok, &synthyrion_vcompile::path::CallFacts::default())
}

/// [`blocking_sites`] under derived facts.
pub fn blocking_sites_with(cfg: &Cfg, premise_ok: bool, facts: &synthyrion_vcompile::path::CallFacts) -> Vec<String> {
    let attempt = versioned_attempt(cfg, premise_ok, Bound::default(), Target::host(), facts);
    blocking_sites_from(cfg, premise_ok, facts, attempt)
}

/// [`blocking_sites_with`] from an attempt already computed.
pub(crate) fn blocking_sites_from(
    cfg: &Cfg,
    premise_ok: bool,
    facts: &synthyrion_vcompile::path::CallFacts,
    attempt: Option<VersionedAttempt>,
) -> Vec<String> {
    let (g, facts_owned) = match attempt {
        Some(a) => (a.graph, a.facts),
        None => match judged_graph(cfg, premise_ok) {
            Ok(g) => (g, facts.clone()),
            Err(e) => return vec![format!("cut failed: {e}")],
        },
    };
    let facts = &facts_owned;
    let mut out = Vec::new();
    for b in g.divergent_blocks() {
        let r = synthyrion_vcompile::path::can_panic_at_with_facts(&g, b, Bound::default(), Target::host(), facts);
        let unsure = match &r {
            synthyrion_vcompile::Reachability::Unreachable => continue,
            synthyrion_vcompile::Reachability::Possible { .. } => "",
            synthyrion_vcompile::Reachability::Unknown { .. } => " [solver gave no answer]",
        };
        let Some(blk) = g.block(b) else { continue };
        let what = match &blk.terminator {
            Terminator::Assert { check: Some((op, expected)), .. } => {
                let (base, field) = match op {
                    synthyrion_vmir::Operand::Copy(l) | synthyrion_vmir::Operand::Move(l) => (Some(*l), None),
                    synthyrion_vmir::Operand::Projection { place, .. } => (place.base, place.field),
                    _ => (None, None),
                };
                let def = base.and_then(|l| defining_rvalue(&g, l)).unwrap_or_else(|| "?".into());
                let shown = match field {
                    Some(f) => format!("(_{}.{f})", base.unwrap_or(0)),
                    None => format!("_{}", base.unwrap_or(0)),
                };
                format!("assert {}{shown} where it = {def}", if *expected { "" } else { "!" })
            }
            Terminator::Assert { check: None, .. } => "assert with an unreadable condition".to_string(),
            Terminator::Call { func, target: None, .. } => format!("diverging call {func}"),
            Terminator::Drop { .. } => "drop (a destructor may panic)".to_string(),
            Terminator::Diverge(k) => format!("diverge {k}"),
            other => format!("{other:?}"),
        };
        out.push(format!("bb{b}: {what}{unsure}"));
    }
    out
}

/// [`blocking_sites`] for every unproven function of `path` -- the census's "blocked by" column.
pub fn blocking_in_file(path: &Path) -> Result<Vec<(String, Vec<String>)>, String> {
    Ok(classify_file(path)?.blocking)
}

/// [`blocking_in_file`] for a whole crate.
pub fn blocking_in_crate(dir: &Path) -> Result<Vec<(String, Vec<String>)>, String> {
    Ok(classify_crate(dir)?.blocking)
}

/// The kernel file V-548 checks.
pub fn kernel_pure_file() -> PathBuf {
    crate::mc::kernel_pure_file()
}

/// The frozen proof core's OTHER dependency-free files (PROOFCORE-1: microkernel + synthyrion_pmm + synthyrion_vmm +
/// synthyrion_caps), plus the real-time scheduler the kernel inherits its EDF decision from. Each compiles
/// standalone, so the checker reaches it unmodified.
pub fn proof_core_files() -> Vec<PathBuf> {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    // `synthyrion_vmm` left this list on 2026-10-23: its `lib.rs` imports `synthyrion_kheal` (the self-heal landing), so it no longer compiles as ONE standalone file. It is not dropped from the
    // census: `census::CRATE_UNITS` measures it as a whole crate (every module and dependency resolved), which is strictly wider than this single-file report.
    ["synthyrion_caps", "synthyrion_pmm", "synthyrion_sched_rt"]
        .iter()
        .map(|c| crates.join(c).join("src").join("lib.rs"))
        .collect()
}

#[cfg(test)]
#[path = "loops_tests.rs"]
mod loops_tests;

#[cfg(test)]
#[path = "crate_tests.rs"]
mod crate_tests;

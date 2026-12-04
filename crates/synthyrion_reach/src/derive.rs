// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! # `derive` — ROUTE DECLARATIONS DERIVED FROM SOURCE, so a manifest cannot lie about origins
//!
//! ## The hole this closes (§9 item 2 of `SYNTHYRION_MUTATION_GATE.md`)
//!
//! The reachability pre-check reads a hand-written [`Manifest`]. A manifest that declares `name`
//! as [`Origin::Free`] when the body actually computes `let name = blob_name(content);` **passes
//! silently** — the gate trusts the declaration. A gate whose input can be mis-stated without
//! detection is a measurement that cannot fail, which is this project's recurring defect class.
//!
//! This module reads the SOURCE and classifies each caller-visible value itself:
//!
//! | classification | meaning |
//! |---|---|
//! | `Free` | a signature parameter the caller supplies |
//! | `Derived { from, by }` | a body binding computed from parameters / state — the Defect-4 shape |
//! | `Fixed` | a body binding that mentions no caller input (in a fully-parsed fn) |
//! | `Opaque` / unparsed site | **could not be analysed — REPORTED, never bucketed as Free** |
//!
//! [`cross_check`] then compares a hand-written manifest against the scan: a parameter declared
//! `Free` that the source derives is a **mismatch, named by `file:line`**.
//!
//! ## WHAT THIS IS AND IS NOT — the boundary, stated up front
//!
//! Deciding reachability in general is **undecidable**, and parsing Rust in general requires a
//! real compiler front-end (`syn` is refused by `synthyrion_buildgate`; a first-party general parser
//! would be a project of its own and a fresh source of confident-and-wrong results). What is built
//! here is a **targeted signature-and-binding scanner** for one recognisable shape:
//!
//! > a `let` binding (or field assignment) in a function body whose initializer mentions a
//! > signature parameter — directly, or transitively through other tracked bindings.
//!
//! ### What it can see
//!
//! * `pub fn put(&mut self, content: &[u8])` + `let name = blob_name(content);`
//!   → `name` is `Derived { from: [content], by: "blob_name" }` — **the literal Defect-4 signal**.
//! * shadowing: `let lifetime = core::cmp::min(lifetime, self.policy.max_lifetime);`
//!   → the value the fn goes on to use is `Derived` from the caller's `lifetime` AND the state
//!   path `self.policy.max_lifetime` — the `synthyrion_tls_session::PolicyMaxAge` dead-code shape.
//! * field assignment: `e.mac = self.mac_of(&peer, &e);`
//!   → `e.mac` is `Derived` (transitively) from every parameter that flowed into `e` — the
//!   `synthyrion_tls_session::Tampered` unreachability shape.
//! * transitive flow through simple `let` chains and struct literals (textual mention analysis).
//! * `self.a.b` state paths as named `Fixed` entities, so a property may quantify over them.
//!
//! ### What it CANNOT see — each of these lands in an UNDECIDED bucket or is out of scope
//!
//! 1. **Pattern bindings**: `let (a, b) = f(x);`, `let Some(v) = …`, `if let` / `while let` /
//!    `let-else`, `match`-arm and closure and `for`-loop bindings. Recorded as **unparsed sites**;
//!    a fn containing any is counted `fns_undecided`, and its `Fixed` verdicts are downgraded to
//!    `Opaque` (a fn we could not fully read cannot support a "no caller influence" claim).
//! 2. **Interprocedural derivation**: `put` passing a derived `name` into `put_under` is seen in
//!    `put` (where the `let` is), not in `put_under`. Helpers that derive internally are separate
//!    fns with their own scan.
//! 3. **Macro-generated code, nested `fn` items, trait-provided methods, compound-assignment
//!    mutation** (`x ^= 1`), **indexing writes** (`a[i] = v`), and **conditional derivation**
//!    (a binding derived on one branch only is treated as derived unconditionally — the sound
//!    direction: over-reporting derivation, never under-reporting).
//! 4. **Semantics of the deriving function.** `Derived` means "cannot be varied independently of
//!    its sources through this route" — the analysis does not know that `min` clamps downward or
//!    that `blob_name` is collision-resistant. Direction and strength stay with the human.
//! 5. **Properties.** A property is a claim, not a syntactic fact; properties remain declared.
//!    This module closes the mis-declared-ORIGIN hole, not the undeclared-property hole (§9 item
//!    1 of the gate doc, which remains the biggest hole).
//!
//! The mention analysis is deliberately biased: a binding whose initializer mentions a parameter
//! in ANY form is `Derived` even when the shape is not a recognisable call (`by = "<expr>"`).
//! False `Derived` is the safe direction — it can only make the gate ask for a route that turns
//! out to be easy to provide; false `Free` is the defect this module exists to eliminate.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::{Origin, Param, Route};

// The lexer and the scanner live in their own files so this one stays under `regress` rule
// R2-file-size (ceiling 1,200). Declared HERE rather than in `lib.rs`, and re-exported, for two
// reasons: `synthyrion_reach::derive::*` is the published path that `reach.rs`, `reach_derive.rs` and
// three proof files import, and it must not move; and a CHILD module can reach this module's
// private items, which a sibling of `derive` could not.
//
// The seam is the drvdiff one — the rules apart from what they read. `mask` answers "what bytes
// are code", `scan` answers "what does the code say", and the verdicts below answer "is that
// acceptable". Three questions, three write-locks.
#[path = "derive_mask.rs"]
mod mask;
#[path = "derive_scan.rs"]
mod scan;

pub use mask::mask_source;
pub use scan::{scan_source, Binding, FnScan, SigParam};

// ---------------------------------------------------------------------------------------------
// DERIVED ROUTES — a Manifest route built from the scan, not from anyone's claim
// ---------------------------------------------------------------------------------------------

/// Build a [`Route`] from a scan.
///
/// * every simple signature parameter → [`Origin::Free`] (the caller supplies it);
/// * every `Derived`/`Opaque` binding → an additional route parameter. A binding SHADOWING a
///   signature parameter keeps the caller's `Free` param and adds `name'` for the value the fn
///   actually uses (`lifetime` vs `lifetime'` after the clamp);
/// * every `self.…` state path mentioned by a derivation → a [`Origin::Fixed`] parameter, so a
///   property may quantify over it;
/// * every unparsed site → an `Origin::Opaque` parameter named `<unparsed@LINE>`, so a property
///   quantifying over anything in an unreadable fn lands in `Undecided`, never in a pass.
///
/// `test_only` is NOT derivable from source and is left `false`; callers mark their declared test
/// routes with [`Route::test_route`] semantics themselves.
pub fn route_from_scan(f: &FnScan) -> Route {
    let mut params: Vec<Param> = Vec::new();
    for sp in &f.sig_params {
        params.push(Param::free(&sp.name));
    }
    // last-wins per name: the route parameter reflects the FINAL value the fn uses
    let mut finals: BTreeMap<String, Origin> = BTreeMap::new();
    for b in &f.bindings {
        finals.insert(b.name.clone(), b.origin.clone());
    }
    let mut state_paths: BTreeSet<String> = BTreeSet::new();
    for (name, origin) in &finals {
        if let Origin::Derived { from, .. } = origin {
            for s in from {
                if s.starts_with("self.") {
                    state_paths.insert(s.clone());
                }
            }
        }
        let is_shadow = f.sig_param(name).is_some();
        let pname = if is_shadow { format!("{name}'") } else { name.clone() };
        match origin {
            Origin::Free => {}
            o => params.push(Param { name: pname, origin: o.clone() }),
        }
    }
    for s in state_paths {
        if !params.iter().any(|p| p.name == s) {
            params.push(Param::fixed(&s));
        }
    }
    for u in &f.unparsed {
        params.push(Param::opaque(&format!("<unparsed@{u}>")));
    }
    Route { name: f.name.clone(), params, test_only: false }
}

// ---------------------------------------------------------------------------------------------
// THE CENSUS — every figure with its denominator
// ---------------------------------------------------------------------------------------------

/// Classification totals over a set of scans. The identity
/// `params_free + params_derived + params_fixed + params_opaque + sites_undecided ==
/// sites_total` is asserted by [`Census::denominator_holds`], as is
/// `fns_fully_parsed + fns_undecided == fns`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Census {
    pub files: usize,
    /// **DENOMINATOR** for fns.
    pub fns: usize,
    pub public_fns: usize,
    pub fns_fully_parsed: usize,
    /// fns containing at least one site the scanner could not read.
    pub fns_undecided: usize,
    /// **DENOMINATOR** for classification sites: signature params + bindings + unparsed sites.
    pub sites_total: usize,
    pub params_free: usize,
    pub params_derived: usize,
    pub params_fixed: usize,
    pub params_opaque: usize,
    /// Unparsed sites — **UNDECIDED, reported, never folded into Free.**
    pub sites_undecided: usize,
}

impl Census {
    pub fn add_fns(&mut self, fns: &[FnScan]) {
        for f in fns {
            self.fns += 1;
            if f.is_public {
                self.public_fns += 1;
            }
            if f.fully_parsed() {
                self.fns_fully_parsed += 1;
            } else {
                self.fns_undecided += 1;
            }
            for _ in &f.sig_params {
                self.sites_total += 1;
                self.params_free += 1;
            }
            for b in &f.bindings {
                self.sites_total += 1;
                match &b.origin {
                    Origin::Free => self.params_free += 1, // unreachable by construction
                    Origin::Derived { .. } => self.params_derived += 1,
                    Origin::Fixed => self.params_fixed += 1,
                    Origin::Opaque => self.params_opaque += 1,
                }
            }
            for _ in &f.unparsed {
                self.sites_total += 1;
                self.sites_undecided += 1;
            }
        }
    }

    pub fn denominator_holds(&self) -> bool {
        self.params_free + self.params_derived + self.params_fixed + self.params_opaque + self.sites_undecided
            == self.sites_total
            && self.fns_fully_parsed + self.fns_undecided == self.fns
    }

    pub fn report(&self) -> String {
        use core::fmt::Write as _;
        let mut s = String::new();
        let _ = writeln!(s, "SOURCE-DERIVATION CENSUS");
        let _ = writeln!(s, "  files scanned:                        {}", self.files);
        let _ = writeln!(s, "  fns examined (DENOMINATOR):           {}", self.fns);
        let _ = writeln!(s, "    public:                             {}", self.public_fns);
        let _ = writeln!(s, "    fully parsed:                       {}", self.fns_fully_parsed);
        let _ = writeln!(s, "    UNDECIDED (unparsed sites inside):  {}", self.fns_undecided);
        let _ = writeln!(s, "  classification sites (DENOMINATOR):   {}", self.sites_total);
        let _ = writeln!(s, "    Free (caller-supplied):             {}", self.params_free);
        let _ = writeln!(s, "    Derived (the Defect-4 shape):       {}", self.params_derived);
        let _ = writeln!(s, "    Fixed (no caller influence seen):   {}", self.params_fixed);
        let _ = writeln!(s, "    Opaque (unclassifiable binding):    {}", self.params_opaque);
        let _ = writeln!(s, "    UNDECIDED sites (unparsed):         {}", self.sites_undecided);
        let _ = writeln!(
            s,
            "  denominator identity holds:           {}",
            if self.denominator_holds() { "YES" } else { "NO — NARROWED" }
        );
        s
    }
}

// ---------------------------------------------------------------------------------------------
// CROSS-CHECK — the derived truth against the hand-written claim
// ---------------------------------------------------------------------------------------------

/// One declared parameter's fate under the cross-check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParamFinding {
    /// The declaration matches the source.
    Confirmed,
    /// **THE MIS-DECLARATION HOLE, CAUGHT.** Declared `Free`, but the source derives it.
    MismatchFreeButDerived { line: u32, by: String, from: Vec<String> },
    /// Declared `Derived`, but the source shows an ordinary un-shadowed caller parameter.
    /// Over-claiming is also a lie — it manufactures obstructions that do not exist.
    MismatchDerivedButFree,
    /// The scan could not confirm or refute (name not found in source, conceptually renamed
    /// param, unmatched route, Opaque declaration). **Reported with a reason — never a pass and
    /// never a silent skip.**
    Unverified { why: String },
}

/// The cross-check result. `declared_params` is the DENOMINATOR;
/// `confirmed + mismatched + unverified == declared_params` is asserted by
/// [`CrossCheck::denominator_holds`].
#[derive(Clone, Debug)]
pub struct CrossCheck {
    pub crate_name: String,
    pub file: String,
    /// **DENOMINATOR.**
    pub declared_params: usize,
    pub findings: Vec<(String, String, ParamFinding)>, // (route, param, finding)
}

impl CrossCheck {
    pub fn confirmed(&self) -> usize {
        self.findings.iter().filter(|(_, _, f)| matches!(f, ParamFinding::Confirmed)).count()
    }
    pub fn mismatched(&self) -> usize {
        self.findings
            .iter()
            .filter(|(_, _, f)| {
                matches!(f, ParamFinding::MismatchFreeButDerived { .. } | ParamFinding::MismatchDerivedButFree)
            })
            .count()
    }
    pub fn unverified(&self) -> usize {
        self.findings.iter().filter(|(_, _, f)| matches!(f, ParamFinding::Unverified { .. })).count()
    }
    pub fn denominator_holds(&self) -> bool {
        self.findings.len() == self.declared_params
            && self.confirmed() + self.mismatched() + self.unverified() == self.declared_params
    }
    /// Mismatches fail; `Unverified` is reported, not gating (the same trade as `Undecided` in
    /// the pre-check, for the same reason: gating on it would push declarers to rename until the
    /// checker goes quiet, converting a visible unknown into an invisible false pass).
    pub fn passed(&self) -> bool {
        self.mismatched() == 0
    }
    /// Failure lines carry `file:line`.
    pub fn failures(&self) -> Vec<String> {
        let mut v = Vec::new();
        for (route, param, f) in &self.findings {
            match f {
                ParamFinding::MismatchFreeButDerived { line, by, from } => v.push(format!(
                    "{}:{} — `{route}` declares `{param}` as Free but the source DERIVES it via `{by}` from {from:?}",
                    self.file, line
                )),
                ParamFinding::MismatchDerivedButFree => v.push(format!(
                    "{} — `{route}` declares `{param}` as Derived but the source shows a plain caller parameter",
                    self.file
                )),
                _ => {}
            }
        }
        v
    }
    pub fn report(&self) -> String {
        use core::fmt::Write as _;
        let mut s = String::new();
        let _ = writeln!(s, "MANIFEST CROSS-CHECK — {} against {}", self.crate_name, self.file);
        let _ = writeln!(s, "  declared params (DENOMINATOR): {}", self.declared_params);
        let _ = writeln!(s, "  confirmed against source:      {}", self.confirmed());
        let _ = writeln!(s, "  MISMATCHED (FAILURE):          {}", self.mismatched());
        let _ = writeln!(s, "  unverified (reported):         {}", self.unverified());
        let _ = writeln!(
            s,
            "  denominator identity holds:    {}",
            if self.denominator_holds() { "YES" } else { "NO — NARROWED" }
        );
        for line in self.failures() {
            let _ = writeln!(s, "  [FAIL] {line}");
        }
        for (route, param, f) in &self.findings {
            if let ParamFinding::Unverified { why } = f {
                let _ = writeln!(s, "  [unverified] {route}.{param}: {why}");
            }
        }
        s
    }
}

/// Compare a hand-written manifest against source scans. Route matching is by exact name
/// (`BlobStore::put`) with a fallback on the bare fn name when unambiguous; composite routes
/// (`"remember+decide"`) cannot be matched and land in `Unverified` — visibly.
pub fn cross_check(manifest: &crate::Manifest, fns: &[FnScan], file: &str) -> CrossCheck {
    let mut findings: Vec<(String, String, ParamFinding)> = Vec::new();
    let mut declared = 0usize;
    for route in &manifest.routes {
        let scan = fns.iter().find(|f| f.name == route.name).or_else(|| {
            let bare: Vec<&FnScan> = fns
                .iter()
                .filter(|f| f.name.rsplit("::").next() == route.name.rsplit("::").next())
                .collect();
            if bare.len() == 1 { Some(bare[0]) } else { None }
        });
        for p in &route.params {
            declared += 1;
            let finding = match scan {
                None => ParamFinding::Unverified {
                    why: String::from("route not matched to any scanned fn (composite or renamed)"),
                },
                Some(f) => check_param(f, p),
            };
            findings.push((route.name.clone(), p.name.clone(), finding));
        }
    }
    CrossCheck {
        crate_name: manifest.crate_name.clone(),
        file: String::from(file),
        declared_params: declared,
        findings,
    }
}

/// `pub` (not `pub(crate)`) so `tests/derive_proofs.rs` — a separate compilation unit that sees only
/// this crate's public API — can drive it directly rather than only through [`cross_check`].
pub fn check_param(f: &FnScan, p: &Param) -> ParamFinding {
    match &p.origin {
        Origin::Free => {
            if let Some(sp) = f.sig_param(&p.name) {
                match sp.shadowed_at {
                    None => ParamFinding::Confirmed,
                    Some(line) => {
                        // the caller's value is accepted but REPLACED before use
                        let (by, from) = f
                            .last_binding(&p.name)
                            .and_then(|b| match &b.origin {
                                Origin::Derived { from, by } => Some((by.clone(), from.clone())),
                                _ => None,
                            })
                            .unwrap_or((String::from("<unknown>"), Vec::new()));
                        ParamFinding::MismatchFreeButDerived { line, by, from }
                    }
                }
            } else if let Some(b) = f.last_binding(&p.name) {
                match &b.origin {
                    Origin::Derived { from, by } => ParamFinding::MismatchFreeButDerived {
                        line: b.line,
                        by: by.clone(),
                        from: from.clone(),
                    },
                    _ => ParamFinding::Unverified {
                        why: format!("declared Free; source shows a non-derived binding at line {}", b.line),
                    },
                }
            } else {
                ParamFinding::Unverified { why: String::from("name not found in the scanned fn") }
            }
        }
        Origin::Derived { .. } => {
            if let Some(b) = f.last_binding(&p.name) {
                match &b.origin {
                    Origin::Derived { .. } => ParamFinding::Confirmed,
                    _ => ParamFinding::Unverified {
                        why: format!("declared Derived; binding at line {} is not derived", b.line),
                    },
                }
            } else if let Some(sp) = f.sig_param(&p.name) {
                match sp.shadowed_at {
                    Some(_) => ParamFinding::Confirmed,
                    None => ParamFinding::MismatchDerivedButFree,
                }
            } else {
                ParamFinding::Unverified {
                    why: String::from("declared Derived under a conceptual name the source does not use"),
                }
            }
        }
        Origin::Fixed => ParamFinding::Unverified { why: String::from("Fixed declarations are not source-checked") },
        Origin::Opaque => ParamFinding::Unverified { why: String::from("declared Opaque — nothing to confirm") },
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The SCANNER — masked source in, [`FnScan`] out. The parser, apart from what reads its output.
//!
//! Split out of `derive.rs` on 2026-08-15 for the reason `regress` rule R2-file-size gates on: the
//! module was 1,369 lines, over the 1,200 ceiling.
//!
//! # The seam
//!
//! This is the same seam `drvdiff.rs` was split on — **the evaluator apart from what is evaluated**.
//! Everything here answers ONE question: *what does this source text say?* Nothing here has an
//! opinion about whether the answer is acceptable. The verdicts — [`super::route_from_scan`],
//! [`super::Census`], [`super::cross_check`] — stay in `derive.rs` and read this file's output.
//!
//! They change for different reasons. This file changes when Rust SYNTAX the scanner must survive
//! changes, or when a shape moves out of the unparsed bucket. `derive.rs` changes when the RULE
//! changes — what counts as a mismatch, what a census must add up to. A reader chasing "why did it
//! not see this binding" comes here; a reader chasing "why is this a finding" stays there.
//!
//! Everything here reads MASKED text (see `derive_mask.rs`), so no comment or string literal can
//! be mistaken for code. Offsets are valid in the original because masking preserves length.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::mask::{is_ident_char, is_ident_start, line_of, line_starts, mask_source};
use crate::Origin;

// ---------------------------------------------------------------------------------------------
// SCAN RESULT TYPES
// ---------------------------------------------------------------------------------------------

/// One signature parameter, as read from the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SigParam {
    pub name: String,
    /// Line of a later derivation that SHADOWS this parameter (`let lifetime = min(lifetime, …)`)
    /// — the caller still supplies the original freely, but the value the fn uses is derived.
    pub shadowed_at: Option<u32>,
}

/// One classified body binding: a `let ident = …;` or an `x.field = …;` assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    /// `name`, or a field path like `e.mac` / `self.count`.
    pub name: String,
    pub line: u32,
    /// Never `Free` — a body binding is by definition not caller-supplied.
    pub origin: Origin,
    /// The binding re-binds a signature parameter's name.
    pub shadows_param: bool,
    /// The bound name later appears as the KEY of a map operation
    /// (`.insert(`/`.entry(`/`.get(`/`.remove(`/`.contains_key(`) in the same body — the
    /// store-under-a-derived-key shape, the strongest Defect-4 candidate signal.
    pub used_as_key: bool,
}

/// Everything the scanner learned about one `fn` item.
#[derive(Clone, Debug)]
pub struct FnScan {
    /// `BlobStore::put` when inside `impl BlobStore`, else the bare name.
    pub name: String,
    pub line: u32,
    /// Bare `pub` — `pub(crate)`/private fns are scanned too but flagged.
    pub is_public: bool,
    pub sig_params: Vec<SigParam>,
    pub bindings: Vec<Binding>,
    /// Lines of binding sites the scanner COULD NOT parse (pattern lets, `if let`, destructuring
    /// params). **Each is an Undecided site — counted, reported, never folded into Free.**
    pub unparsed: Vec<u32>,
}

impl FnScan {
    /// A fn with no unparsed sites was fully read; anything else is UNDECIDED at fn level.
    pub fn fully_parsed(&self) -> bool {
        self.unparsed.is_empty()
    }

    pub(super) fn sig_param(&self, name: &str) -> Option<&SigParam> {
        self.sig_params.iter().find(|p| p.name == name)
    }
    /// The LAST binding of a name — the value the fn goes on to use.
    pub(super) fn last_binding(&self, name: &str) -> Option<&Binding> {
        self.bindings.iter().rev().find(|b| b.name == name)
    }
}

// ---------------------------------------------------------------------------------------------
// THE SCANNER
// ---------------------------------------------------------------------------------------------

/// Scan one source file. Returns every top-level and impl-level `fn` item found.
///
/// This consumes each fn body whole, so `fn` items NESTED inside bodies are not scanned
/// separately (boundary item 3 in the module docs).
pub fn scan_source(src: &str) -> Vec<FnScan> {
    let masked = mask_source(src);
    let m = masked.as_bytes();
    let starts = line_starts(src);
    let mut fns: Vec<FnScan> = Vec::new();
    // (type name, brace depth INSIDE the impl block)
    let mut impls: Vec<(String, i32)> = Vec::new();
    let mut depth: i32 = 0;
    let mut i = 0usize;
    while i < m.len() {
        let c = m[i];
        if c == b'{' {
            depth += 1;
            i += 1;
            continue;
        }
        if c == b'}' {
            depth -= 1;
            impls.retain(|&(_, d)| d <= depth);
            i += 1;
            continue;
        }
        if is_ident_start(c) && (i == 0 || !is_ident_char(m[i - 1])) {
            let w = read_word(m, i);
            if w == "impl" {
                if let Some((ty, brace)) = parse_impl_header(m, i + 4) {
                    impls.push((ty, depth + 1));
                    depth += 1;
                    i = brace + 1;
                    continue;
                }
            } else if w == "fn" {
                let ctx = impls.last().map(|(t, _)| t.as_str());
                if let Some((scan, end)) = parse_fn(m, i, &starts, ctx) {
                    fns.push(scan);
                    i = end;
                    continue;
                }
            }
            i += w.len();
            continue;
        }
        i += 1;
    }
    fns
}

fn read_word(m: &[u8], i: usize) -> String {
    let mut j = i;
    while j < m.len() && is_ident_char(m[j]) {
        j += 1;
    }
    String::from_utf8_lossy(&m[i..j]).into_owned()
}
fn skip_ws(m: &[u8], mut i: usize) -> usize {
    while i < m.len() && (m[i] as char).is_whitespace() {
        i += 1;
    }
    i
}
fn prev_word(m: &[u8], i: usize) -> Option<(String, usize)> {
    let mut j = i;
    while j > 0 && (m[j - 1] as char).is_whitespace() {
        j -= 1;
    }
    let end = j;
    while j > 0 && is_ident_char(m[j - 1]) {
        j -= 1;
    }
    if j == end {
        None
    } else {
        Some((String::from_utf8_lossy(&m[j..end]).into_owned(), j))
    }
}

/// Balanced skip from an opening delimiter at `i`; returns index just past the close.
fn skip_balanced(m: &[u8], i: usize, open: u8, close: u8) -> usize {
    let mut d = 0i32;
    let mut j = i;
    while j < m.len() {
        if m[j] == open {
            d += 1;
        } else if m[j] == close {
            d -= 1;
            if d == 0 {
                return j + 1;
            }
        }
        j += 1;
    }
    m.len()
}

/// Skip a generics block starting at `<`. `>` preceded by `-` (the `->` in `Fn(A) -> B`) does not
/// close a level.
fn skip_generics(m: &[u8], i: usize) -> usize {
    let mut d = 0i32;
    let mut j = i;
    while j < m.len() {
        match m[j] {
            b'<' => d += 1,
            b'>' if j > 0 && m[j - 1] != b'-' => {
                d -= 1;
                if d == 0 {
                    return j + 1;
                }
            }
            _ => {}
        }
        j += 1;
    }
    m.len()
}

/// `impl [<…>] [Trait for] Type [where …] {` — returns (type name, index of `{`).
fn parse_impl_header(m: &[u8], mut i: usize) -> Option<(String, usize)> {
    i = skip_ws(m, i);
    if i < m.len() && m[i] == b'<' {
        i = skip_generics(m, i);
    }
    // Read tokens until `{` or `;`. The implementing type's name is the LAST path segment seen
    // before `{` (or before `where`) — and `for` resets it, so `impl Trait for Type` yields
    // `Type`, not `Trait`.
    let mut last_ident = String::new();
    let mut frozen: Option<String> = None; // set at `where`: nothing after it is the type
    while i < m.len() {
        let c = m[i];
        if c == b'{' {
            let n = frozen.unwrap_or(last_ident);
            return if n.is_empty() { None } else { Some((n, i)) };
        }
        if c == b';' {
            return None;
        }
        if c == b'<' {
            i = skip_generics(m, i);
            continue;
        }
        if is_ident_start(c) && (i == 0 || !is_ident_char(m[i - 1])) {
            let w = read_word(m, i);
            let l = w.len();
            if w == "for" {
                last_ident.clear();
            } else if w == "where" {
                if frozen.is_none() {
                    frozen = Some(last_ident.clone());
                }
            } else if frozen.is_none() {
                last_ident = w;
            }
            i += l;
            continue;
        }
        i += 1;
    }
    None
}

/// Parse one `fn` item starting at the `fn` keyword. Returns the scan and the index just past the
/// body (or past the `;` for a bodiless trait signature).
fn parse_fn(m: &[u8], fn_kw: usize, starts: &[usize], impl_ctx: Option<&str>) -> Option<(FnScan, usize)> {
    // Visibility: walk back over `const`/`unsafe`/`async`/`extern`, then look for a bare `pub`.
    // `pub(crate)`/`pub(super)` leave a `)` directly before the qualifiers — scanned, not public.
    let mut is_public = false;
    {
        let mut back = fn_kw;
        while let Some((w, at)) = prev_word(m, back) {
            if w == "const" || w == "unsafe" || w == "async" || w == "extern" {
                back = at;
                continue;
            }
            is_public = w == "pub";
            break;
        }
    }

    let mut i = skip_ws(m, fn_kw + 2);
    if i >= m.len() || !is_ident_start(m[i]) {
        return None;
    }
    let bare = read_word(m, i);
    let line = line_of(starts, i);
    i += bare.len();
    i = skip_ws(m, i);
    if i < m.len() && m[i] == b'<' {
        i = skip_generics(m, i);
        i = skip_ws(m, i);
    }
    if i >= m.len() || m[i] != b'(' {
        return None;
    }
    let params_end = skip_balanced(m, i, b'(', b')');
    let params_src = &m[i + 1..params_end.saturating_sub(1)];
    let params_off = i + 1;
    i = params_end;

    // find body `{` or trait-decl `;`
    let mut body_open = None;
    let mut j = i;
    while j < m.len() {
        match m[j] {
            b'{' => {
                body_open = Some(j);
                break;
            }
            b';' => break,
            b'<' => {
                j = skip_generics(m, j);
                continue;
            }
            _ => j += 1,
        }
    }

    let name = match impl_ctx {
        Some(t) => format!("{t}::{bare}"),
        None => bare.clone(),
    };
    let mut scan = FnScan {
        name,
        line,
        is_public,
        sig_params: Vec::new(),
        bindings: Vec::new(),
        unparsed: Vec::new(),
    };

    parse_sig_params(params_src, params_off, starts, &mut scan);

    let end = match body_open {
        None => j.saturating_add(1), // bodiless: consume the `;`
        Some(open) => {
            let close = skip_balanced(m, open, b'{', b'}');
            scan_body(m, open + 1, close.saturating_sub(1), starts, &mut scan);
            close
        }
    };
    Some((scan, end))
}

/// Split the parameter list at top-level commas and read `ident: Type` items. `self` receivers are
/// skipped; a pattern parameter (`(a, b): (u8, u8)`) is an UNPARSED site.
fn parse_sig_params(params: &[u8], off: usize, starts: &[usize], scan: &mut FnScan) {
    let mut d = 0i32;
    let mut start = 0usize;
    let mut pieces: Vec<(usize, usize)> = Vec::new();
    let mut k = 0usize;
    while k < params.len() {
        match params[k] {
            b'(' | b'[' | b'{' => d += 1,
            b')' | b']' | b'}' => d -= 1,
            b'<' => {
                let rel = skip_generics(params, k);
                k = rel;
                continue;
            }
            b',' if d == 0 => {
                pieces.push((start, k));
                start = k + 1;
            }
            _ => {}
        }
        k += 1;
    }
    pieces.push((start, params.len()));
    for (a, bnd) in pieces {
        let piece = &params[a..bnd];
        let mut p = skip_ws(piece, 0);
        if p >= piece.len() {
            continue;
        }
        // strip leading `&`, lifetimes, `mut`
        loop {
            if p < piece.len() && (piece[p] == b'&' || piece[p] == b'\'') {
                p += 1;
                if piece[p.saturating_sub(1)] == b'\'' {
                    while p < piece.len() && is_ident_char(piece[p]) {
                        p += 1;
                    }
                }
                p = skip_ws(piece, p);
                continue;
            }
            if piece.len() >= p + 3 && &piece[p..p + 3] == b"mut" && (p + 3 == piece.len() || !is_ident_char(piece[p + 3])) {
                p = skip_ws(piece, p + 3);
                continue;
            }
            break;
        }
        if p >= piece.len() {
            continue;
        }
        if is_ident_start(piece[p]) {
            let w = read_word(piece, p);
            let after = skip_ws(piece, p + w.len());
            if w == "self" {
                continue; // receiver
            }
            if after >= piece.len() || piece[after] == b':' {
                scan.sig_params.push(SigParam { name: w, shadowed_at: None });
                continue;
            }
        }
        // pattern parameter — an Undecided site, never Free
        scan.unparsed.push(line_of(starts, off + a));
    }
}

/// The body pass: classify `let` bindings and field assignments, tracking transitive mentions.
fn scan_body(m: &[u8], body_start: usize, body_end: usize, starts: &[usize], scan: &mut FnScan) {
    let params: BTreeSet<String> = scan.sig_params.iter().map(|p| p.name.clone()).collect();
    // local name -> the set of params/state-paths its value textually depends on
    let mut locals: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut i = body_start;
    while i < body_end {
        let c = m[i];
        // THE BOUNDARY GUARD, and the EQUIVALENT MUTANT that lives on it.
        //
        // `synthyrion_suitectl mutate` reported this line as its ONLY survivor on 2026-08-18
        // (`equality-inverted`, 1 of 8 verdicts). It is NOT a test gap. It is a mutation that
        // cannot change observable behaviour, and the work to establish that is written here so
        // nobody repeats it:
        //
        //  1. INSTRUMENTED the clause to panic whenever it was the DECIDING factor -- that is,
        //     whenever `is_ident_start(c)` held and the boundary half was what refused. IT FIRED.
        //     So the guard is genuinely reached and is not dead code, which was the first and
        //     wrong hypothesis.
        //  2. The deciding context, printed verbatim from a real run:
        //         i=22075  ctx="ew(), head: [0u8; NAME_LEN] "  word="u8"
        //     It decides on NUMERIC TYPE SUFFIXES. At the `u` of `0u8` the previous byte is `0`,
        //     which IS an ident char, so the guard correctly refuses to read `u8` as a word start.
        //  3. Built a fixture from exactly that construct -- `[0u8; 4]` and `1usize` -- and ran it
        //     with the mutation planted and with it removed. IDENTICAL output both ways:
        //     bindings ["head", "n", "z"], unparsed [].
        //
        // WHY IT CANNOT MATTER: at a suffix the mutant reads the word `u8` and advances by its
        // length; the original fails the guard and advances by one. Both walk past the suffix
        // emitting nothing, because a suffix is never a keyword. No token is skipped, no binding
        // moves. The difference is a stride, not a decision.
        //
        // THE GUARD STAYS. It becomes load-bearing the moment this loop's advance discipline
        // changes -- every other path here advances by a WHOLE WORD, and that is what makes the
        // mutation harmless today rather than something guaranteed tomorrow.
        //
        // The general point, recorded for the owner: `mutate` has no way to express an equivalent
        // mutant. Its own page says "There is no baseline to accept them into: the only way to
        // clear one is a test that catches it" -- and for this class no such test exists. A
        // survivor that cannot be cleared sits in the list forever and teaches readers to skip it,
        // which is this project's own "a gate red on day one is switched off by day ten".
        if is_ident_start(c) && (i == 0 || !is_ident_char(m[i - 1])) {
            let w = read_word(m, i);
            if w == "let" {
                // `if let` / `while let` bind pattern names scoped to their own block; record the
                // site as unparsed (we cannot track those names) and keep scanning INSIDE.
                if let Some((pw, _)) = prev_word(m, i) {
                    if pw == "if" || pw == "while" {
                        scan.unparsed.push(line_of(starts, i));
                        i += 3;
                        continue;
                    }
                }
                i = parse_let(m, i + 3, body_end, starts, &params, &mut locals, scan);
                continue;
            }
            // assignment? `ident(.field)* = …;` with a plain `=`
            if params.contains(&w) || locals.contains_key(&w) || w == "self" {
                if let Some(next) = parse_assignment(m, i, &w, body_end, starts, &params, &mut locals, scan) {
                    i = next;
                    continue;
                }
            }
            i += w.len();
            continue;
        }
        i += 1;
    }
    // downgrade: in a fn we could NOT fully read, "mentions nothing" is not evidence of "caller
    // cannot influence" — Fixed claims require a fully-parsed body.
    if !scan.unparsed.is_empty() {
        for b in &mut scan.bindings {
            if b.origin == Origin::Fixed {
                b.origin = Origin::Opaque;
            }
        }
    }
    // used-as-key pass
    let body = &m[body_start..body_end];
    let mut keyed: BTreeSet<String> = BTreeSet::new();
    for pat in [".insert(", ".entry(", ".get(", ".get_mut(", ".remove(", ".contains_key("] {
        let pb = pat.as_bytes();
        let mut k = 0usize;
        while k + pb.len() <= body.len() {
            if &body[k..k + pb.len()] == pb {
                let mut a = skip_ws(body, k + pb.len());
                while a < body.len() && (body[a] == b'&' || body[a] == b'*') {
                    a = skip_ws(body, a + 1);
                }
                if a < body.len() && is_ident_start(body[a]) {
                    let arg = read_word(body, a);
                    let after = skip_ws(body, a + arg.len());
                    if after < body.len() && (body[after] == b',' || body[after] == b')') {
                        keyed.insert(arg);
                    }
                }
            }
            k += 1;
        }
    }
    for b in &mut scan.bindings {
        if keyed.contains(&b.name) {
            b.used_as_key = true;
        }
    }
    // mark shadowed sig params
    for sp in &mut scan.sig_params {
        if let Some(b) = scan.bindings.iter().find(|b| b.shadows_param && b.name == sp.name) {
            sp.shadowed_at = Some(b.line);
        }
    }
}

/// Skip forward to just past the `;` that terminates a statement, balancing every bracket kind —
/// so `let x = match y { … };` and let-else blocks are consumed whole.
fn skip_to_semicolon(m: &[u8], mut i: usize, end: usize) -> usize {
    let mut d = 0i32;
    while i < end {
        match m[i] {
            b'(' | b'[' | b'{' => d += 1,
            b')' | b']' | b'}' => d -= 1,
            b';' if d <= 0 => return i + 1,
            _ => {}
        }
        i += 1;
    }
    end
}

#[allow(clippy::too_many_arguments)]
fn parse_let(
    m: &[u8],
    after_let: usize,
    body_end: usize,
    starts: &[usize],
    params: &BTreeSet<String>,
    locals: &mut BTreeMap<String, BTreeSet<String>>,
    scan: &mut FnScan,
) -> usize {
    let mut i = skip_ws(m, after_let);
    // optional `mut`
    if m.len() >= i + 3 && &m[i..i + 3] == b"mut" && (i + 3 >= m.len() || !is_ident_char(m[i + 3])) {
        i = skip_ws(m, i + 3);
    }
    // ── A SECOND EQUIVALENT MUTANT, AND IT IS THE OTHER DIAGNOSIS FROM `:380` — 2026-08-21 ───────
    //
    // `synthyrion_suitectl mutate` reported this line as its only survivor (`boundary-off-by-one`,
    // `>=` -> `>`, 1 of 7 verdicts). The same run's predecessor flagged `parse_sig_params` at
    // `:380`, and that one WAS a coverage gap — `tests/mutation_kills_sig_params.rs` kills it and
    // all six of its co-located operators. **This one is not, and the difference is the whole
    // point: a surviving mutant is EITHER a coverage gap OR a redundant disjunct, the two need
    // opposite repairs, and this file now carries one of each within 170 lines.**
    //
    // `>=` and `>` disagree on EXACTLY ONE input: `i == body_end`. There, the mutant goes on to
    // evaluate `!is_ident_start(m[i])` — and `m[body_end]` is the body's closing brace, which is
    // never an identifier start, so the fallback returns the same answer the boundary half would
    // have. **The branch is equivalent to its own fallback**, the shape recorded ~15 lines below
    // for the `(`/`{` disjunction.
    //
    // MEASURED, not argued. With `>` planted, `scan_source` was run over the whole first-party
    // corpus and fingerprinted:
    //
    //     1,787 files · 23,402 fns · 4,757 unparsed sites · 14,790 sig params · 53,096 bindings
    //     FNV-1a over every unparsed LINE and every param NAME: 2f97e0c5706b376b
    //
    // Byte-identical with the mutation planted and with it removed — every count and the hash.
    // Five truncated sources (`"fn f() { let "`, `"fn f() { let"`, `"fn f() {let "`,
    // `"fn f() { let mut "`, `"fn f() { let x"`) were also run under `catch_unwind` to look for the
    // one way the two could differ observably — an out-of-bounds `m[i]` when `body_end == m.len()`
    // — and NEITHER version panicked, because `scan_body` is only entered for a body whose closing
    // brace was found.
    //
    // So no test can kill this without asserting WHICH BRANCH RAN, and that is pinning the mutant
    // rather than testing the behaviour. `mutate_verdict.rs` states the standing position: the
    // equivalent-mutant question is Q130, OPEN, and its two options — accept survivors, or edit
    // correct code to satisfy a tool — are the owner's to take and not a lane's.
    //
    // THE DISJUNCT STAYS. It is the BOUNDS GUARD on `m[i]`, and it is harmless-today rather than
    // guaranteed-tomorrow: it becomes load-bearing the moment a caller can pass `body_end` equal
    // to `m.len()`, which is exactly one edit away and which the measurement above cannot foresee.
    if i >= body_end || !is_ident_start(m[i]) {
        // pattern binding — Undecided site
        scan.unparsed.push(line_of(starts, i.min(m.len().saturating_sub(1))));
        return skip_to_semicolon(m, i, body_end);
    }
    let name = read_word(m, i);
    let name_at = i;
    i = skip_ws(m, i + name.len());
    // `let Some(x)` / `let Point { .. }` — enum/struct pattern: Undecided site.
    //
    // ── A SURVIVING MUTANT THAT WAS NOT A COVERAGE GAP, 2026-08-21 ──────────────────────────────
    //
    // This case USED TO BE its own branch here:
    //
    //     if i < body_end && (m[i] == b'(' || m[i] == b'{') {
    //         scan.unparsed.push(line_of(starts, name_at));
    //         return skip_to_semicolon(m, i, body_end);
    //     }
    //
    // `mutate` strengthened that `||` to `&&` and the crate suite stayed green. The obvious reading
    // is the one the comment ~200 lines below records for the OTHER surviving disjunction in this
    // file — *"a COVERAGE gap, not a redundant disjunct"* — and here it was the other diagnosis.
    //
    // The branch was EQUIVALENT TO ITS OWN FALLBACK for every input that could reach it. `(` and
    // `{` both fall past the `: Type` skip below (which runs only on `:`) and past the `let x;`
    // arm (which runs only on `;` or end-of-body), and land on `if m[i] != b'='`, which pushes
    // `line_of(starts, name_at)` and returns `skip_to_semicolon(m, i, body_end)` — the same line
    // number, from the same `i`, to the same caller. `derive.rs` turns every unparsed site into
    // `Param::opaque("<unparsed@LINE>")`, so the line is the whole of what either branch produced.
    //
    // So no test could have killed that mutant WITHOUT asserting which branch ran, and a test that
    // asserts which branch ran is a test that pins the mutant instead of the property. The branch
    // is folded into the fallback; `r11_a_destructuring_let_is_undecided_and_never_a_binding_named
    // _after_its_pattern` in `tests/derive_proofs.rs` was written first, passes identically before
    // and after, and is what makes that safe — it pins the OBSERVABLE contract this comment
    // describes, which nothing had tested at all.
    //
    // optional `: Type` up to a top-level `=` or `;`
    if i < body_end && m[i] == b':' && !(i + 1 < body_end && m[i + 1] == b':') {
        let mut d = 0i32;
        let mut j = i + 1;
        while j < body_end {
            match m[j] {
                b'(' | b'[' | b'{' => d += 1,
                b')' | b']' | b'}' => d -= 1,
                b'<' => {
                    j = skip_generics(m, j);
                    continue;
                }
                b'=' | b';' if d == 0 => break,
                _ => {}
            }
            j += 1;
        }
        i = j;
    }
    if i >= body_end || m[i] == b';' {
        // `let x;` — value comes from a later assignment or a branch we cannot see: Opaque
        scan.bindings.push(Binding {
            name: name.clone(),
            line: line_of(starts, name_at),
            origin: Origin::Opaque,
            shadows_param: params.contains(&name),
            used_as_key: false,
        });
        locals.insert(name, BTreeSet::new());
        return if i < body_end { i + 1 } else { body_end };
    }
    if m[i] != b'=' {
        scan.unparsed.push(line_of(starts, name_at));
        return skip_to_semicolon(m, i, body_end);
    }
    let init_start = i + 1;
    let stmt_end = skip_to_semicolon(m, init_start, body_end);
    let init = &m[init_start..stmt_end.saturating_sub(1).max(init_start)];

    let mentions = collect_mentions(init, params, locals);
    let origin = if mentions.is_empty() {
        Origin::Fixed
    } else {
        Origin::Derived {
            from: mentions.iter().cloned().collect(),
            by: callee_of(init).unwrap_or_else(|| String::from("<expr>")),
        }
    };
    scan.bindings.push(Binding {
        name: name.clone(),
        line: line_of(starts, name_at),
        origin,
        shadows_param: params.contains(&name),
        used_as_key: false,
    });
    locals.insert(name, mentions);
    stmt_end
}

/// `base(.field)+ = INIT;` or `base = INIT;` (base already known). Returns None if this is not a
/// plain assignment (compound ops, `==`, `=>`, indexing writes are skipped).
#[allow(clippy::too_many_arguments)]
fn parse_assignment(
    m: &[u8],
    at: usize,
    base: &str,
    body_end: usize,
    starts: &[usize],
    params: &BTreeSet<String>,
    locals: &mut BTreeMap<String, BTreeSet<String>>,
    scan: &mut FnScan,
) -> Option<usize> {
    let mut i = at + base.len();
    let mut path = String::from(base);
    loop {
        let j = skip_ws(m, i);
        if j < body_end && m[j] == b'.' {
            let k = skip_ws(m, j + 1);
            if k < body_end && is_ident_start(m[k]) {
                let f = read_word(m, k);
                let after = k + f.len();
                // a method call is not a field path
                if skip_ws(m, after) < body_end && m[skip_ws(m, after)] == b'(' {
                    return None;
                }
                path.push('.');
                path.push_str(&f);
                i = after;
                continue;
            }
            return None;
        }
        i = j;
        break;
    }
    if i >= body_end || m[i] != b'=' {
        return None;
    }
    // reject `==`, `=>` and compound assignment (`+=` has `+` before the `=`)
    if i + 1 < body_end && (m[i + 1] == b'=' || m[i + 1] == b'>') {
        return None;
    }
    if i > 0 && matches!(m[i - 1], b'+' | b'-' | b'*' | b'/' | b'%' | b'^' | b'&' | b'|' | b'<' | b'>' | b'!') {
        return None;
    }
    let init_start = i + 1;
    let stmt_end = skip_to_semicolon(m, init_start, body_end);
    let init = &m[init_start..stmt_end.saturating_sub(1).max(init_start)];
    let mentions = collect_mentions(init, params, locals);
    let is_field = path.contains('.');
    let origin = if mentions.is_empty() {
        Origin::Fixed
    } else {
        Origin::Derived {
            from: mentions.iter().cloned().collect(),
            by: callee_of(init).unwrap_or_else(|| String::from("<expr>")),
        }
    };
    scan.bindings.push(Binding {
        name: path.clone(),
        line: line_of(starts, at),
        origin,
        shadows_param: !is_field && params.contains(base),
        used_as_key: false,
    });
    if is_field {
        // the container now carries the assigned value's influence
        if let Some(ms) = locals.get_mut(base) {
            ms.extend(mentions);
        }
    } else {
        locals.insert(path, mentions);
    }
    Some(stmt_end)
}

/// Textual mention analysis over an initializer: which parameters (and `self.…` state paths) does
/// this expression depend on, directly or through tracked locals?
///
/// Exclusions: words preceded by `.` or `:` (field names, path segments), words followed by `:`
/// (struct-literal field labels). `self.a.b` is read as one state-path entity; a `self.method(…)`
/// receiver contributes nothing (the method's effect is interprocedural — boundary item 2).
fn collect_mentions(
    init: &[u8],
    params: &BTreeSet<String>,
    locals: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut i = 0usize;
    while i < init.len() {
        if is_ident_start(init[i]) && (i == 0 || !is_ident_char(init[i - 1])) {
            let w = read_word(init, i);
            let end = i + w.len();
            // Exclusion by the IMMEDIATE previous byte, not the previous non-whitespace one:
            // in `ticket: ticket.to_vec()` the VALUE `ticket` sits after `: ` — its immediate
            // prev is a space, so it counts; the label's own colon must not swallow it. (Caught
            // by R5: the mac's sources were missing `ticket` under a prev-non-ws rule.)
            let prev = if i == 0 { None } else { Some(init[i - 1]) };
            if prev == Some(b'.') || prev == Some(b':') {
                i = end;
                continue;
            }
            if w == "self" {
                // read `self(.ident)+`, dropping a trailing method-call segment. A segment may
                // also start with a DIGIT — a tuple-struct field, `self.0` — which is state exactly
                // as `self.count` is; refusing it made `let x = self.0;` read as `Fixed` (VAL9,
                // 2026-09-23, tests/mutation_kills_self_path_segment.rs).
                let mut segs: Vec<String> = Vec::new();
                let mut j = end;
                loop {
                    let k = skip_ws(init, j);
                    if k < init.len() && init[k] == b'.' {
                        let s = skip_ws(init, k + 1);
                        if s < init.len() && (is_ident_start(init[s]) || init[s].is_ascii_digit()) {
                            let f = read_word(init, s);
                            let fe = s + f.len();
                            segs.push(f);
                            j = fe;
                            continue;
                        }
                    }
                    break;
                }
                // if the char after the path is `(` the LAST segment is a method name — drop it
                let after = skip_ws(init, j);
                if after < init.len() && init[after] == b'(' && !segs.is_empty() {
                    segs.pop();
                }
                if !segs.is_empty() {
                    let mut p = String::from("self");
                    for s in &segs {
                        p.push('.');
                        p.push_str(s);
                    }
                    out.insert(p);
                }
                i = j;
                continue;
            }
            // struct-literal field label `name: …` — skip (the VALUE side is scanned on its own)
            let mut nx = end;
            while nx < init.len() && (init[nx] as char).is_whitespace() {
                nx += 1;
            }
            if nx < init.len() && init[nx] == b':' && !(nx + 1 < init.len() && init[nx + 1] == b':') {
                i = end;
                continue;
            }
            if params.contains(&w) {
                out.insert(w);
            } else if let Some(ms) = locals.get(&w) {
                out.extend(ms.iter().cloned());
            }
            i = end;
            continue;
        }
        i += 1;
    }
    out
}

/// If the initializer is a single call `path::to::f(…)` / `recv.method(…)` (with an optional
/// trailing `?`), name it. Otherwise `None` and the binding reports `by = "<expr>"`.
///
/// # The sigil strip is LOAD-BEARING — measured, not assumed
///
/// The ` || ` below survived a `disjunction-strengthened` mutation on 2026-08-17: `mutate` rewrote it
/// to ` && `, no byte can be both `&` and `*`, the strip went dead for every input, and the whole
/// crate suite stayed GREEN. That was a COVERAGE gap, not a redundant disjunct. `let x = *path(…)?;`
/// — an initialiser that is one sigil-prefixed call and nothing else, exactly what reaches this line
/// — occurs **29 times under `crates/**/src/` and 32 times under `crates/**/tests/`, across 34
/// crates**; `let x = &path(…);` twice more. `synthyrion_apic/src/lib.rs:160` is one:
/// `let raw = *self.entries.get(gsi)?;`, which the mutant downgrades from
/// `by = "self.entries.get"` to `by = "<expr>"`. `Origin::Derived` still fires and `from` is
/// unchanged, so no census and no existing assertion moves — only the field a reader uses to find
/// the deriving function silently goes opaque on 61 real in-tree sites.
///
/// Both arms are now pinned SEPARATELY by `tests/lexer_proofs.rs::l6_…`, each shown red against its
/// own planted probe, because ` || `->` && ` kills both at once and a single assertion would leave one
/// disjunct unmeasured. Re-measured by hand with `cargo clean -p synthyrion_reach` around the plant: the
/// mutant exits 101 with **exactly one** test red, `l6_…`. See that test's header for the full
/// accounting of all four `derive_scan.rs` sites the b3 sweep selects.
fn callee_of(init: &[u8]) -> Option<String> {
    let mut i = skip_ws(init, 0);
    // strip leading `&`/`*`/`mut` — see the header: each of these two disjuncts is separately pinned
    loop {
        if i < init.len() && (init[i] == b'&' || init[i] == b'*') {
            i = skip_ws(init, i + 1);
            continue;
        }
        if init.len() >= i + 3 && &init[i..i + 3] == b"mut" && (i + 3 >= init.len() || !is_ident_char(init[i + 3])) {
            i = skip_ws(init, i + 3);
            continue;
        }
        break;
    }
    let mut head = String::new();
    let start = i;
    while i < init.len() {
        let c = init[i];
        if is_ident_char(c) {
            head.push(c as char);
            i += 1;
            continue;
        }
        if c == b':' && i + 1 < init.len() && init[i + 1] == b':' {
            if i + 2 < init.len() && init[i + 2] == b'<' {
                i = skip_generics(init, i + 2);
                continue;
            }
            head.push_str("::");
            i += 2;
            continue;
        }
        if c == b'.' {
            head.push('.');
            i += 1;
            continue;
        }
        break;
    }
    if head.is_empty() || i == start || i >= init.len() || init[i] != b'(' {
        return None;
    }
    let close = skip_balanced(init, i, b'(', b')');
    let mut rest = skip_ws(init, close);
    if rest < init.len() && init[rest] == b'?' {
        rest = skip_ws(init, rest + 1);
    }
    // trailing whitespace only?
    if init[rest..].iter().all(|b| (*b as char).is_whitespace()) {
        Some(head)
    } else {
        None
    }
}


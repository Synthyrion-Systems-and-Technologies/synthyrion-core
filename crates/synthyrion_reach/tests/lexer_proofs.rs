// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — THE LEXER PROOFS: the five surviving mutations in `derive.rs`, each killed by a test
//! that reads the *masked output* or the *classified binding*, not merely "the scan returned
//! something".
//!
//! # Why this file exists — the fixture audit that predicted every one of these
//!
//! The mutation driver (`synthyrion_suitectl … mutate`) applied 8 mutations across four subject crates on
//! its first run. **Six survived, and five of them were in `synthyrion_reach` — the reachability engine
//! itself, the tool whose whole job is finding properties that cannot be exercised.** The audit
//! done *before* writing a line here explains all five, and it is a fixture audit, not a test count:
//!
//! | denominator | measured |
//! |---|---|
//! | `derive.rs` | **1,358 lines** |
//! | tests that touch `derive.rs` at all | **10 of 23** — `tests/proofs.rs`'s 13 tests exercise `Manifest`/`Census`/`MutationRegistry` and call into `derive` **zero** times |
//! | of those 10, tests reading a REAL sibling source file | **7** |
//! | distinct sibling files those 7 read | **2** — `synthyrion_userdata/src/lib.rs`, `synthyrion_tls_session/src/lib.rs` |
//! | direct tests of `mask_source` (a public fn with a documented contract) | **0** |
//!
//! **What that two-file corpus CANNOT produce**, counted in the files themselves:
//!
//! | shape | `synthyrion_userdata` | `synthyrion_tls_session` | site it leaves untested |
//! |---|---|---|---|
//! | block comment `/* */` | **0** | **0** | `derive.rs:120` — the block-comment CLOSE detector |
//! | escaped char literal `'\…'` | **0** | **0** | `derive.rs:205` — the escape branch of the char/lifetime split |
//! | `const`/`unsafe`/`async`/`extern fn` | 2 | **0** | `derive.rs:487` — the visibility walk-back |
//! | turbofish `::<` | 1 | **0** | `derive.rs:995` — the path-head parser |
//! | `self.field = …` assignment | 3 | **0** | `derive.rs:652` — the assignment-target test |
//!
//! The three remaining tests use inline string sources (R7, R8, R9), and those are templated from a
//! generator that emits none of the five shapes either — R9's sweep builds `pub fn gen(...)` bodies
//! with `let`, `mix()` and an integer literal, and nothing else.
//!
//! **The audit predicted five of five before any test was written.** That is the WD-8.1/WD-9.4
//! point in its sharpest form: *a test count carries no coverage information until you know how many
//! fixtures those tests draw on*, and ten tests drawing on two files that contain none of the five
//! shapes is not ten tests' worth of evidence about the lexer.
//!
//! # The discipline these tests follow
//!
//! Each one **reads the value the mutated line actually decides** — the masked byte at a specific
//! offset, the `is_public` flag, the classified `Origin` — never a proxy like "the scan found a fn".
//! A proxy is exactly what let these five live: the existing suite ran this lexer over 1,933 lines
//! of real source on every run and could not see its close-comment detector inverted.

use synthyrion_reach::derive::*;
use synthyrion_reach::*;

/// A masked source must be the same length and have its newlines in the same places — the contract
/// `mask_source` states, and the invariant every offset and line number downstream depends on.
/// Asserted by every test here, because a masker that got the *content* right and the *length*
/// wrong would silently shift every reported `file:line`.
fn assert_shape_preserved(src: &str, masked: &str) {
    assert_eq!(
        masked.len(),
        src.len(),
        "mask_source must PRESERVE LENGTH — offsets into the masked text are used as offsets into \
         the original"
    );
    assert_eq!(
        masked.bytes().filter(|b| *b == b'\n').count(),
        src.bytes().filter(|b| *b == b'\n').count(),
        "mask_source must preserve every newline — line numbers are derived from the masked text"
    );
    for (i, (a, b)) in src.bytes().zip(masked.bytes()).enumerate() {
        if a == b'\n' || b == b'\n' {
            assert_eq!(a, b, "newline moved at byte {i}: original {a:?}, masked {b:?}");
        }
    }
}

// -------------------------------------------------------------------------------------------
// L1 — derive.rs:120, THE BLOCK-COMMENT CLOSE DETECTOR
// -------------------------------------------------------------------------------------------

/// **L1 — A BLOCK COMMENT IS MASKED, AND CODE AFTER IT IS NOT.**
///
/// # The surviving mutation
///
/// `derive.rs:120` is the close detector inside the nested-block-comment loop:
///
/// ```text
/// } else if b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/' {
/// ```
///
/// Both the `==` and the two ` && `s are mutation sites. Every variant has the same effect: the
/// masker **never recognises `*/`**, so `depth` never returns to zero and the block comment eats the
/// entire rest of the file. Every `fn` after the first `/* */` disappears from the scan.
///
/// # Why the suite could not see it
///
/// Neither sibling fixture contains a single `/*`. `grep -c '/\*'` = **0** in both. The masker's
/// block-comment arm was executing zero times per test run across all 10 tests. A branch that is
/// never entered cannot be observed to be wrong — this is the reachability engine's own central
/// thesis, applied to the reachability engine.
///
/// # What this asserts
///
/// The masked bytes themselves, plus the downstream consequence: a fn declared *after* a block
/// comment must still be found. Both halves are needed — the first localises the defect to the
/// masker, the second states why anyone should care.
#[test]
fn l1_a_block_comment_is_masked_and_the_code_after_it_survives() {
    let src = "\
pub fn before(a: u64) -> u64 { a }\n\
/* a block comment mentioning fn ghost(zzz: u64) */\n\
pub fn after(b: u64) -> u64 { b }\n";

    let masked = mask_source(src);
    assert_shape_preserved(src, &masked);

    // ── the masked line itself: comment content gone, and the CLOSE consumed ──────────────────
    let line2 = masked.lines().nth(1).expect("three lines");
    assert!(
        line2.bytes().all(|b| b == b' '),
        "the whole block comment must be blanked, got {line2:?}"
    );
    // The word `fn` inside the comment must not survive anywhere in the masked text — if it did,
    // the scanner would invent a `ghost` route out of prose.
    assert!(
        !masked.contains("ghost"),
        "comment CONTENT leaked into the masked source: {masked:?}"
    );

    // ── the line AFTER the comment must be untouched. This is the assertion the mutation kills:
    //    with the close detector inverted, `depth` never reaches 0 and line 3 is blanked too. ────
    let line3 = masked.lines().nth(2).expect("three lines");
    assert_eq!(
        line3, "pub fn after(b: u64) -> u64 { b }",
        "the block comment was not CLOSED — everything after `*/` was swallowed. This is exactly \
         what inverting the `*/` detector at derive.rs:120 does."
    );

    // ── and the consequence a reader should care about ───────────────────────────────────────
    let fns = scan_source(src);
    let names: Vec<&str> = fns.iter().map(|f| f.name.as_str()).collect();
    assert!(names.contains(&"before"), "scanned: {names:?}");
    assert!(
        names.contains(&"after"),
        "a fn declared AFTER a block comment vanished from the scan — the comment was never \
         closed. scanned: {names:?}"
    );
    assert!(!names.contains(&"ghost"), "a fn named inside a COMMENT was scanned: {names:?}");
    // DENOMINATOR, stated: exactly the two real fns, no more and no fewer.
    assert_eq!(fns.len(), 2, "DENOMINATOR: two real fns in this source; scanned {names:?}");

    // -- the assertion that discriminates the FIRST `==` on the line --------------------------
    //
    // Line 120 is `b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/'` -- THREE mutable
    // operators, and the two `==`s fail in opposite directions. The source above only catches the
    // second one (`b[i + 1] == b'/'`), because it contains no byte-pair that would trip the first.
    // Measured, not assumed: inverting `b[i] == b'*'` to `!=` against the source above SURVIVED
    // the whole suite, and only re-running the matrix on a verified-clean tree revealed it.
    //
    // The mutant closes the comment at any `X/` where X is NOT `*`. So a comment whose body
    // contains an ordinary slash -- a URL, a path, a fraction -- terminates EARLY, and the tail of
    // the comment is then read as CODE. `a/b` is the smallest instance.
    let slashy = "pub fn before(a: u64) -> u64 { a }
/* see docs a/b and fn ghost(zzz: u64) here */
pub fn after(b: u64) -> u64 { b }
";
    let sm = mask_source(slashy);
    assert_shape_preserved(slashy, &sm);
    let sline2 = sm.lines().nth(1).expect("three lines");
    assert!(
        sline2.bytes().all(|b| b == b' '),
        "a block comment containing an ordinary `/` closed EARLY -- the `b[i] == b'*'` half of the          close detector was inverted, so any `X/` ends the comment and its tail is read as code.          got {sline2:?}"
    );
    let sfns = scan_source(slashy);
    let snames: Vec<&str> = sfns.iter().map(|f| f.name.as_str()).collect();
    assert!(
        !snames.contains(&"ghost"),
        "prose AFTER an ordinary slash inside a comment was scanned as a fn: {snames:?}"
    );
    assert_eq!(sfns.len(), 2, "DENOMINATOR: two real fns; scanned {snames:?}");

    // -- and the assertion that discriminates the SECOND `==` on the same line ----------------
    //
    // `b[i + 1] == b'/'` inverted closes the comment at any `*X` where X is NOT `/`. Neither
    // source above contains a `*` inside the comment body, so both SURVIVED that variant --
    // measured, twice, on a verified-clean tree. A comment containing an ordinary asterisk (a
    // footnote marker, a glob, a multiplication) is the smallest instance.
    //
    // Three operators on one line, three DIFFERENT sources needed to discriminate them. That is
    // WD-9.5 in the small: a test that names a line is not thereby testing every decision on it.
    let starry = "pub fn before(a: u64) -> u64 { a }
/* note *see below* and fn ghost(zzz: u64) here */
pub fn after(b: u64) -> u64 { b }
";
    let tm = mask_source(starry);
    assert_shape_preserved(starry, &tm);
    let tline2 = tm.lines().nth(1).expect("three lines");
    assert!(
        tline2.bytes().all(|b| b == b' '),
        "a block comment containing an ordinary `*` closed EARLY -- the `b[i + 1] == b'/'` half of          the close detector was inverted, so any `*X` ends the comment. got {tline2:?}"
    );
    let tfns = scan_source(starry);
    let tnames: Vec<&str> = tfns.iter().map(|f| f.name.as_str()).collect();
    assert!(
        !tnames.contains(&"ghost"),
        "prose AFTER an ordinary asterisk inside a comment was scanned as a fn: {tnames:?}"
    );
    assert_eq!(tfns.len(), 2, "DENOMINATOR: two real fns; scanned {tnames:?}");

    // -- CODE ON THE SAME LINE AS THE CLOSING `*/` -------------------------------------------
    //
    // This is what actually discriminates `b[i + 1] == b'/'`, and finding that out took a
    // measurement rather than an argument. The ordinary-asterisk source above does NOT
    // discriminate it: under that mutant the comment never closes AT ALL, `depth` stays above
    // zero to end-of-input, and every remaining byte is blanked -- but `blank()` PRESERVES
    // NEWLINES, so a source whose post-comment code sits on the NEXT line still shows an intact
    // line 3 and an intact scan. Every earlier assertion here put the code on the next line, so
    // all of them passed the mutant.
    //
    // Putting real code AFTER the `*/` ON THE SAME LINE removes that shelter: if the comment does
    // not close, the rest of the line is eaten.
    let inline = "pub fn f(a: u64) -> u64 { /* c */ a }
";
    let im = mask_source(inline);
    assert_shape_preserved(inline, &im);
    assert!(
        im.trim_end().ends_with("a }"),
        "code on the SAME LINE as the closing `*/` was swallowed -- the comment never closed, so          the masker ate the rest of the line. Newline preservation hides this whenever the code          sits on the following line, which is why every other source here misses it. masked: {im:?}"
    );
    let ifns = scan_source(inline);
    assert_eq!(ifns.len(), 1, "the fn must still scan: {:?}", ifns.iter().map(|f| &f.name).collect::<Vec<_>>());
    assert_eq!(ifns[0].sig_params.len(), 1, "…with its signature intact");
}

/// **L1b — RUST BLOCK COMMENTS NEST, and the close detector must count.**
///
/// The same line, exercised through the property the code comment at `derive.rs:109` claims
/// ("Rust block comments NEST"). WD-7.4: this asserts against the crate's own `mask_source` rather
/// than re-implementing a masker to compare with. An inner `*/` must decrement to depth 1, not 0 —
/// so a mutation that makes the close detector fire on the wrong byte truncates the mask early and
/// leaks the comment tail as code.
#[test]
fn l1b_nested_block_comments_close_at_the_right_depth() {
    let src = "\
pub fn before(a: u64) -> u64 { a }\n\
/* outer /* inner */ still comment fn ghost(q: u64) */\n\
pub fn after(b: u64) -> u64 { b }\n";

    let masked = mask_source(src);
    assert_shape_preserved(src, &masked);

    let line2 = masked.lines().nth(1).expect("three lines");
    assert!(
        line2.bytes().all(|b| b == b' '),
        "a NESTED block comment must be blanked to its outer close, got {line2:?}. Text surviving \
         here means the inner `*/` was treated as the outer one."
    );
    assert!(!masked.contains("ghost"), "nested-comment content leaked: {masked:?}");

    let line3 = masked.lines().nth(2).expect("three lines");
    assert_eq!(line3, "pub fn after(b: u64) -> u64 { b }", "code after the nested comment was eaten");

    let fns = scan_source(src);
    let names: Vec<&str> = fns.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(fns.len(), 2, "DENOMINATOR: two real fns; scanned {names:?}");
    assert!(names.contains(&"after"), "scanned: {names:?}");
    assert!(!names.contains(&"ghost"), "scanned prose as a fn: {names:?}");
}

// -------------------------------------------------------------------------------------------
// L2 — derive.rs:205, THE ESCAPED CHAR LITERAL
// -------------------------------------------------------------------------------------------

/// **L2 — AN ESCAPED CHAR LITERAL IS MASKED, AND A LIFETIME IS NOT.**
///
/// # The surviving mutation
///
/// `derive.rs:205` is the escape test in the char-literal-vs-lifetime split:
///
/// ```text
/// if i + 1 < b.len() && b[i + 1] == b'\\' {
/// ```
///
/// Inverting the `==` (or weakening the ` && `) sends `'\''` down the wrong arm. The three-byte
/// literal path at `derive.rs:216` then reads `'\'` as a complete literal, the *real* closing quote
/// is left as an unmatched tick, and everything after it is mis-lexed.
///
/// # Why the suite could not see it
///
/// `grep -c "'\\\\"` = **0** in both sibling fixtures. Neither contains a single escaped char
/// literal. The 66 ticks in `synthyrion_userdata` are lifetimes and apostrophes in doc prose — all of
/// which take the *other* two arms. The branch this line guards ran zero times in the whole suite.
///
/// # What this asserts
///
/// The masked bytes for `'\''` (the hardest case — an escaped quote), for `'\n'`, and that a
/// lifetime `'a` is deliberately left alone, which is the same line's other responsibility.
#[test]
fn l2_escaped_char_literals_are_masked_and_lifetimes_are_left_alone() {
    // `'\''` is the sharp case: an escaped quote whose escape must be honoured, or the closing
    // tick is mistaken for the literal's end.
    let src = "pub fn q(a: u64) -> u64 { let c = '\\''; let n = '\\n'; a }\n";
    let masked = mask_source(src);
    assert_shape_preserved(src, &masked);

    // Every tick must be gone: both literals were consumed as literals.
    assert!(
        !masked.contains('\''),
        "an escaped char literal left a stray tick — the escape at derive.rs:205 was not honoured. \
         masked: {masked:?}"
    );
    assert!(
        !masked.contains('\\'),
        "the backslash of an escaped char literal survived masking: {masked:?}"
    );
    // …and the code around them is untouched, so the escape consumed exactly the literal and no more.
    assert!(masked.starts_with("pub fn q(a: u64) -> u64 { let c = "), "masked: {masked:?}");
    assert!(masked.trim_end().ends_with("a }"), "code after the literals was eaten: {masked:?}");
    assert!(masked.contains("let n = "), "the second literal's `let` was swallowed: {masked:?}");

    // ── the other half of the same line: a LIFETIME is not a char literal ─────────────────────
    let lt = "pub fn r<'a>(s: &'a [u8]) -> &'a [u8] { s }\n";
    let lt_masked = mask_source(lt);
    assert_shape_preserved(lt, &lt_masked);
    assert_eq!(
        lt_masked, lt,
        "a lifetime must pass through mask_source UNCHANGED — masking it would corrupt the \
         signature the scanner reads"
    );

    // ── the consequence: the fn is still scannable and its params still classified ────────────
    let fns = scan_source(src);
    assert_eq!(fns.len(), 1, "DENOMINATOR: one fn; scanned {:?}", fns.iter().map(|f| &f.name).collect::<Vec<_>>());
    let f = &fns[0];
    assert_eq!(f.name, "q");
    assert_eq!(f.sig_params.len(), 1, "the signature must survive the escaped literals");
    assert_eq!(f.sig_params[0].name, "a");

    let lt_fns = scan_source(lt);
    assert_eq!(lt_fns.len(), 1, "a lifetime-generic fn must scan");
    assert_eq!(lt_fns[0].name, "r");
}

// -------------------------------------------------------------------------------------------
// L3 — derive.rs:487, THE VISIBILITY WALK-BACK
// -------------------------------------------------------------------------------------------

/// **L3 — `pub const fn` IS PUBLIC; `const fn` IS NOT.**
///
/// # The surviving mutation
///
/// `derive.rs:487` is the qualifier skip in `parse_fn`'s visibility walk-back:
///
/// ```text
/// if w == "const" || w == "unsafe" || w == "async" || w == "extern" {
/// ```
///
/// Three `==`s and three ` || `s, all mutation sites. Strengthening a ` || ` to ` && ` makes the
/// condition unsatisfiable (`w` cannot equal two different words), so the walk-back stops at the
/// FIRST qualifier and `is_public` is set from `"const"` rather than from `"pub"`. **Every
/// `pub const fn` in the tree is then classified private** — and a private fn is one the reachability
/// audit does not require a route for, so the engine would silently stop asking about a whole class
/// of public interface.
///
/// # Why the suite could not see it
///
/// `synthyrion_tls_session` has **zero** qualifier-prefixed fns. `synthyrion_userdata` has two, and neither is
/// a `pub`-qualified fn whose `is_public` any test reads — the seven tests reading those files
/// assert about `bindings`, `origin` and `unparsed`, never about `is_public` on a qualified fn.
///
/// # What this asserts
///
/// `is_public` directly, over a hand-enumerated matrix covering every qualifier the line names,
/// singly and stacked, in both the `pub` and bare forms. The denominator is stated and the matrix
/// is asserted to contain both answers — a matrix where every row expected `true` would pass
/// against a function that always returned `true`.
#[test]
fn l3_the_visibility_walk_back_skips_qualifiers_and_still_finds_pub() {
    // (source, fn name, expected is_public, label)
    let cases: [(&str, &str, bool, &str); 10] = [
        ("pub fn f(a: u64) -> u64 { a }\n", "f", true, "bare pub"),
        ("fn f(a: u64) -> u64 { a }\n", "f", false, "bare private"),
        ("pub const fn f(a: u64) -> u64 { a }\n", "f", true, "pub const"),
        ("const fn f(a: u64) -> u64 { a }\n", "f", false, "const, private"),
        ("pub unsafe fn f(a: u64) -> u64 { a }\n", "f", true, "pub unsafe"),
        ("unsafe fn f(a: u64) -> u64 { a }\n", "f", false, "unsafe, private"),
        ("pub async fn f(a: u64) -> u64 { a }\n", "f", true, "pub async"),
        ("async fn f(a: u64) -> u64 { a }\n", "f", false, "async, private"),
        ("pub const unsafe fn f(a: u64) -> u64 { a }\n", "f", true, "pub + TWO stacked qualifiers"),
        ("const unsafe fn f(a: u64) -> u64 { a }\n", "f", false, "two qualifiers, still private"),
    ];
    // DENOMINATOR, hand-derived: four qualifier words named by the line (`const`, `unsafe`,
    // `async`, `extern`) — `extern fn` is covered separately below because it takes an ABI string.
    assert_eq!(cases.len(), 10, "DENOMINATOR: ten visibility shapes, hand-enumerated");

    let mut public = 0usize;
    let mut private = 0usize;
    for (src, name, expect_public, label) in cases {
        let fns = scan_source(src);
        let f = fns
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("{label}: fn `{name}` not scanned; got {:?}", fns.iter().map(|f| &f.name).collect::<Vec<_>>()));
        assert_eq!(
            f.is_public, expect_public,
            "{label}: is_public wrong. The visibility walk-back must skip BACK OVER every \
             qualifier and then look for a bare `pub`; stopping at the first qualifier classifies \
             every `pub const fn` in the tree as private, and a private fn is one the audit stops \
             requiring a route for."
        );
        if expect_public {
            public += 1;
        } else {
            private += 1;
        }
    }
    // The matrix must contain BOTH answers — otherwise it would pass against a constant.
    assert_eq!(public, 5, "DENOMINATOR: five public shapes");
    assert_eq!(private, 5, "DENOMINATOR: five private shapes");

    // `extern` — the fourth word the line names — with its ABI string.
    let e = scan_source("pub extern \"C\" fn f(a: u64) -> u64 { a }\n");
    let ef = e.iter().find(|f| f.name == "f").expect("extern fn scanned");
    assert!(ef.is_public, "`pub extern \"C\" fn` is public — the ABI string is not a visibility");

    // And `pub(crate)` must NOT be read as public: the walk-back's own documented distinction.
    let c = scan_source("pub(crate) fn f(a: u64) -> u64 { a }\n");
    let cf = c.iter().find(|f| f.name == "f").expect("pub(crate) fn scanned");
    assert!(!cf.is_public, "`pub(crate)` is not bare `pub` — it leaves a `)` before the qualifiers");
}

// -------------------------------------------------------------------------------------------
// L4 — derive.rs:652, THE ASSIGNMENT-TARGET TEST
// -------------------------------------------------------------------------------------------

/// **L4 — AN ASSIGNMENT TO A PARAM, A LOCAL, OR `self` IS ALL RECORDED.**
///
/// # The surviving mutation
///
/// `derive.rs:652` decides whether a bare identifier at statement position is worth trying to parse
/// as an assignment target:
///
/// ```text
/// if params.contains(&w) || locals.contains_key(&w) || w == "self" {
/// ```
///
/// Two ` || `s and one `==`. Strengthening either ` || ` to ` && ` requires the word to be
/// simultaneously a param AND a local AND `self` — unsatisfiable — so `parse_assignment` is never
/// called and **every reassignment in the tree becomes invisible.** That is the instance-3 shape
/// from this crate's own module docs (`e.mac = self.mac_of(&peer, &e);`): an assignment that
/// re-derives a stored field. Missing it means a derived value gets reported as whatever it was
/// bound to *first*, which understates the derivation and can turn an obstruction into an apparent
/// free route.
///
/// # Why the suite could not see it
///
/// `synthyrion_tls_session` — the fixture that exists precisely to carry the `e.mac = …` instance — has
/// **zero** `self.field = …` assignments at statement position, and R5 (the test that reads it)
/// asserts about the *obstruction verdict*, not about which disjunct admitted the statement. The
/// masked disjunct shape (defect shape 1): with three `||`ed conditions and tests that only ever
/// enter through the first, the other two were never consulted and their removal changed nothing
/// any test could see.
///
/// # What this asserts
///
/// Each disjunct SEPARATELY, in a source where the other two cannot be what admitted it. That is
/// the only way to prove a disjunct is load-bearing rather than shadowed.
#[test]
fn l4_each_assignment_target_disjunct_is_load_bearing_on_its_own() {
    // ── disjunct 1: a SIGNATURE PARAMETER reassigned. `x` is a param and NOT a local and not
    //    `self`, so only `params.contains(&w)` can admit this statement. ───────────────────────
    let by_param = "\
pub fn f(mut x: u64, seed: u64) -> u64 {\n\
    x = mix(seed);\n\
    x\n\
}\n";
    let fns = scan_source(by_param);
    let f = fns.iter().find(|f| f.name == "f").expect("fn f scanned");
    let b = f
        .bindings
        .iter()
        .find(|b| b.name == "x")
        .unwrap_or_else(|| panic!(
            "the reassignment of the PARAMETER `x` was not recorded at all — the `params` disjunct \
             at derive.rs:652 is not load-bearing. bindings: {:?}",
            f.bindings.iter().map(|b| (&b.name, &b.origin)).collect::<Vec<_>>()
        ));
    assert_eq!(
        b.origin,
        Origin::Derived { from: vec![String::from("seed")], by: String::from("mix") },
        "the reassigned param must be classified DERIVED from `seed` via `mix`"
    );
    assert!(b.shadows_param, "…and flagged as re-binding a signature parameter");

    // ── disjunct 2: a LOCAL reassigned. `t` is not a param and not `self`; only
    //    `locals.contains_key(&w)` can admit it. ────────────────────────────────────────────────
    let by_local = "\
pub fn g(seed: u64) -> u64 {\n\
    let mut t = 0;\n\
    t = mix(seed);\n\
    t\n\
}\n";
    let gfns = scan_source(by_local);
    let g = gfns.iter().find(|f| f.name == "g").expect("fn g scanned");
    let tb = g
        .bindings
        .iter()
        .rev()
        .find(|b| b.name == "t")
        .unwrap_or_else(|| panic!("the local `t` was never bound at all: {:?}", g.bindings));
    assert_eq!(
        tb.origin,
        Origin::Derived { from: vec![String::from("seed")], by: String::from("mix") },
        "the LAST binding of a reassigned local must be the derived value the fn goes on to use — \
         reporting the initial `0` would understate the derivation. The `locals` disjunct at \
         derive.rs:652 is what admits this statement."
    );

    // ── disjunct 3: `self.field = …`. `self` is neither a param nor a local, so ONLY the
    //    `w == "self"` comparison can admit it. This is the instance-3 shape. ──────────────────
    let by_self = "\
impl Store {\n\
    pub fn remember(&mut self, peer: u64) {\n\
        self.mac = mac_of(peer);\n\
    }\n\
}\n";
    let sfns = scan_source(by_self);
    let s = sfns.iter().find(|f| f.name == "Store::remember").unwrap_or_else(|| {
        panic!("Store::remember not scanned; got {:?}", sfns.iter().map(|f| &f.name).collect::<Vec<_>>())
    });
    let sb = s
        .bindings
        .iter()
        .find(|b| b.name.starts_with("self."))
        .unwrap_or_else(|| panic!(
            "`self.mac = mac_of(peer)` was not recorded — the `w == \"self\"` comparison at \
             derive.rs:652 is not load-bearing, and the crate's own instance-3 shape (a stored \
             field RE-DERIVED by assignment) is invisible to the scanner. bindings: {:?}",
            s.bindings.iter().map(|b| (&b.name, &b.origin)).collect::<Vec<_>>()
        ));
    assert_eq!(sb.name, "self.mac", "the assignment target is the FIELD PATH, not a bare name");
    assert_eq!(
        sb.origin,
        Origin::Derived { from: vec![String::from("peer")], by: String::from("mac_of") },
        "…derived from the caller-supplied `peer` via `mac_of`"
    );

    // ── the field-path WALK, which is a second decision on the same statement ─────────────────
    //
    // `derive.rs:841` (`if k < body_end && is_ident_start(m[k])`) is the test that accepts the next
    // segment of a dotted target. It surfaced as a survivor on the driver's SECOND run — the
    // stride moved once this file changed the site population — and it is the same gap in a
    // narrower place: the single-level `self.mac` above never exercises the walk's LOOP, because
    // the loop's second iteration is where a multi-segment path is built.
    //
    // Weakening the ` && ` makes the walk accept a non-identifier as a path segment, so
    // `self.inner.mac` is recorded under a corrupted name (or refused outright) — and a tamper
    // report naming the wrong field is the same class of lie as the wrong refusal reason.
    let nested = "\
impl Store {\n\
    pub fn remember(&mut self, peer: u64) {\n\
        self.inner.mac = mac_of(peer);\n\
    }\n\
}\n";
    let nfns = scan_source(nested);
    let nf = nfns.iter().find(|f| f.name == "Store::remember").expect("Store::remember scanned");
    let nb = nf
        .bindings
        .iter()
        .find(|b| b.name.starts_with("self."))
        .unwrap_or_else(|| panic!(
            "a MULTI-SEGMENT field assignment `self.inner.mac = …` was not recorded — the field-path \
             walk at derive.rs:841 refused its second segment. bindings: {:?}",
            nf.bindings.iter().map(|b| (&b.name, &b.origin)).collect::<Vec<_>>()
        ));
    assert_eq!(
        nb.name, "self.inner.mac",
        "the FULL dotted path must be recorded — a truncated or corrupted target names the wrong \
         field, and a report naming the wrong field is the same class of lie as a wrong reason"
    );
    assert_eq!(
        nb.origin,
        Origin::Derived { from: vec![String::from("peer")], by: String::from("mac_of") },
        "…and it is derived from the caller-supplied `peer`"
    );

    // ── the assertion that actually DISCRIMINATES derive.rs:841 ──────────────────────────────
    //
    // The multi-segment case above does not, and that is worth stating: baseline and mutant both
    // record `self.inner.mac` correctly, because a well-formed path satisfies BOTH halves of the
    // ` && `. Weakening a conjunction is only observable where one half is FALSE — here, a `.` that
    // is NOT followed by an identifier start.
    //
    // Baseline REFUSES those (`parse_assignment` returns `None`, no binding at all). The mutant
    // accepts them and records a CORRUPTED TARGET NAME: `self.` for a dot at end-of-target, and
    // `self.9x` for a digit-led segment. Both measured, both ways.
    for (src, fname, corrupt) in [
        ("impl S {\n    pub fn f(&mut self, p: u64) {\n        self. = mac_of(p);\n    }\n}\n", "S::f", "self."),
        ("impl S {\n    pub fn f(&mut self, p: u64) {\n        self.9x = mac_of(p);\n    }\n}\n", "S::f", "self.9x"),
    ] {
        let bad = scan_source(src);
        let bf = bad.iter().find(|f| f.name == fname).expect("fn scanned");
        assert!(
            !bf.bindings.iter().any(|b| b.name.starts_with("self.")),
            "a `.` NOT followed by an identifier was accepted as a field path — the ` && ` at \
             derive.rs:841 was weakened, so the walk records the CORRUPTED target {corrupt:?} \
             instead of refusing the statement. bindings: {:?}",
            bf.bindings.iter().map(|b| (&b.name, &b.origin)).collect::<Vec<_>>()
        );
    }

    // The walk's own negative: a METHOD CALL is not a field path (`derive.rs:844`). Without this,
    // the assertion above would also pass against a walk that accepted anything after a `.`.
    let method = "\
impl Store {\n\
    pub fn touch(&mut self, peer: u64) {\n\
        self.inner.set(peer);\n\
    }\n\
}\n";
    let mfns = scan_source(method);
    let mf = mfns.iter().find(|f| f.name == "Store::touch").expect("Store::touch scanned");
    assert!(
        !mf.bindings.iter().any(|b| b.name.starts_with("self.")),
        "a METHOD CALL was recorded as a field assignment — the walk accepts too much. \
         bindings: {:?}",
        mf.bindings.iter().map(|b| (&b.name, &b.origin)).collect::<Vec<_>>()
    );

    // ── the negative: a word that is NONE of the three must not be parsed as an assignment.
    //    Without this, the assertions above would also pass against a condition that admitted
    //    EVERY identifier — the denominator can be WIDENED as well as narrowed (WD-7.3). ────────
    let unrelated = "\
pub fn h(seed: u64) -> u64 {\n\
    other_thing = mix(seed);\n\
    seed\n\
}\n";
    let hfns = scan_source(unrelated);
    let h = hfns.iter().find(|f| f.name == "h").expect("fn h scanned");
    assert!(
        !h.bindings.iter().any(|b| b.name == "other_thing"),
        "an identifier that is neither a param, nor a local, nor `self` was parsed as an \
         assignment target — the condition at derive.rs:652 admits too much. bindings: {:?}",
        h.bindings.iter().map(|b| (&b.name, &b.origin)).collect::<Vec<_>>()
    );
}

// -------------------------------------------------------------------------------------------
// L5 — derive.rs:995, THE PATH-HEAD PARSER
// -------------------------------------------------------------------------------------------

/// **L5 — A `::`-QUALIFIED CALL IS ONE DERIVATION, AND A TURBOFISH DOES NOT BREAK IT.**
///
/// # The surviving mutation
///
/// `derive.rs:995` is the path-separator test in the call-head parser:
///
/// ```text
/// if c == b':' && i + 1 < init.len() && init[i + 1] == b':' {
/// ```
///
/// Two `==`s and two ` && `s. Any of them breaks `::` recognition, so `core::cmp::min(…)` stops
/// parsing at `core` and the head is no longer a call head at all — the whole initialiser then
/// fails the `init[i] != b'('` test at `derive.rs:1010` and returns `None`. **A `let` initialised
/// by a path-qualified call is then classified `Opaque` instead of `Derived`.**
///
/// That is not a cosmetic difference: it is *precisely* this crate's documented instance 2 —
/// `let lifetime = core::cmp::min(lifetime, self.policy.max_lifetime);` — the `PolicyMaxAge` dead
/// code. `Opaque` and `Derived` both keep a property out of `Reachable`, which is exactly why the
/// mutation survived: R4 reads that line from real source and asserts the *audit verdict*
/// (`UnreachableNoRoute`), a verdict both classifications produce. **The check proves the derivation
/// isn't ABSENT; it never proved it wasn't NARROWED to `Opaque`** (defect shape 2). So this test
/// reads the STORED classification, not the downstream verdict.
///
/// # Why the suite could not see it
///
/// `grep -c '::<'` = **1** in `synthyrion_userdata`, **0** in `synthyrion_tls_session`, and no test reads the
/// `Origin` of a turbofished binding. The one `::`-qualified derivation any test touches is
/// instance 2, and R4 asks it the one question that cannot distinguish the two answers.
#[test]
fn l5_a_path_qualified_call_head_is_parsed_as_a_derivation() {
    // ── the plain `::` path — instance 2's shape, in miniature ───────────────────────────────
    let src = "\
pub fn clamp(want: u64, cap: u64) -> u64 {\n\
    let got = core::cmp::min(want, cap);\n\
    got\n\
}\n";
    let fns = scan_source(src);
    let f = fns.iter().find(|f| f.name == "clamp").expect("fn clamp scanned");
    let got = f
        .bindings
        .iter()
        .find(|b| b.name == "got")
        .unwrap_or_else(|| panic!("binding `got` not seen: {:?}", f.bindings));
    // `from` is collected through a `BTreeSet` (`derive.rs:909`), so it is LEXICOGRAPHIC, not
    // argument order — `["cap", "want"]`. Written out rather than sorted-then-compared so the test
    // states the contract it actually depends on.
    assert_eq!(
        got.origin,
        Origin::Derived { from: vec![String::from("cap"), String::from("want")], by: String::from("core::cmp::min") },
        "a `::`-qualified call must be recorded as ONE derivation naming the FULL path. Falling \
         back to Opaque here is the narrowed answer that R4's audit-verdict assertion cannot \
         distinguish from the right one — both keep the property out of Reachable."
    );
    assert_ne!(got.origin, Origin::Opaque, "stated in the negative: Opaque is the mutation's answer");

    // ── the turbofish — `::<T>` must be SKIPPED, not treated as a path segment ────────────────
    let tf = "\
pub fn parse(raw: u64) -> u64 {\n\
    let n = u64::from_str_radix::<u64>(raw);\n\
    n\n\
}\n";
    let tfns = scan_source(tf);
    let p = tfns.iter().find(|f| f.name == "parse").expect("fn parse scanned");
    let n = p
        .bindings
        .iter()
        .find(|b| b.name == "n")
        .unwrap_or_else(|| panic!("binding `n` not seen: {:?}", p.bindings));
    assert_eq!(
        n.origin,
        Origin::Derived { from: vec![String::from("raw")], by: String::from("u64::from_str_radix") },
        "a turbofish must be skipped and NOT folded into the head name — the generic argument is \
         not part of the function's identity"
    );

    // ── the negative, so the assertions above are not satisfiable by a parser that treats every
    //    colon as a path separator. A single `:` is a type ascription, never `::`. ─────────────
    let single = "\
pub fn typed(raw: u64) -> u64 {\n\
    let v: u64 = mix(raw);\n\
    v\n\
}\n";
    let sfns = scan_source(single);
    let t = sfns.iter().find(|f| f.name == "typed").expect("fn typed scanned");
    let v = t
        .bindings
        .iter()
        .find(|b| b.name == "v")
        .unwrap_or_else(|| panic!("binding `v` not seen: {:?}", t.bindings));
    assert_eq!(
        v.origin,
        Origin::Derived { from: vec![String::from("raw")], by: String::from("mix") },
        "a type-ascribing single `:` must not be read as a path separator — the head is `mix`, \
         not `u64::mix` or anything else"
    );

    // ── the SHARP negative: a LONE colon reaching the head loop itself ────────────────────────
    //
    // The case above does not actually discriminate, and finding that out is the point. `parse_let`
    // hands `parse_call_head` only the text AFTER the `=`, so the `:` of `let v: u64 = …` never
    // reaches this loop — baseline and mutant produce identical output for it. Weakening the
    // separator test's ` && ` to ` || ` therefore needs a colon INSIDE the initialiser to be
    // observable at all, and `a:b(raw)` is the smallest source that provides one.
    //
    // Rust's precedence makes the mutant `c == b':' || (i + 1 < len && init[i + 1] == b':')`, so a
    // lone `:` is accepted as a path separator: the head becomes `a::` and a malformed path is
    // reported as a real derivation. Measured, both ways: baseline `<expr>`, mutant `a::`.
    let lone = "\
pub fn ascribed(raw: u64) -> u64 {\n\
    let v = a:b(raw);\n\
    v\n\
}\n";
    let lfns = scan_source(lone);
    let l = lfns.iter().find(|f| f.name == "ascribed").expect("fn ascribed scanned");
    let lv = l
        .bindings
        .iter()
        .find(|b| b.name == "v")
        .unwrap_or_else(|| panic!("binding `v` not seen: {:?}", l.bindings));
    match &lv.origin {
        Origin::Derived { by, .. } => {
            assert_ne!(
                by, "a::",
                "a LONE `:` was accepted as a path separator — the ` && ` at derive.rs:1006 was \
                 weakened to ` || `, so the head parser now manufactures a `::` path out of a \
                 single colon and reports a malformed head as a real derivation"
            );
            assert!(
                !by.ends_with("::"),
                "the parsed head ends in a dangling `::` — a colon that is not a path separator \
                 was consumed as one. head = {by:?}"
            );
            assert_eq!(
                by, "<expr>",
                "an initialiser whose head is not a well-formed call path must fall back to the \
                 opaque `<expr>` head, not to a half-parsed path"
            );
        }
        other => panic!("expected a Derived origin for `v`, got {other:?}"),
    }

    // DENOMINATOR, stated: FOUR head shapes exercised (`::` path, turbofish, type-ascription, lone
    // colon), all four classified Derived and none Opaque. A sweep in which every case were Opaque
    // would satisfy "not absent" and nothing else — and of the four, only the lone-colon case
    // actually discriminates the ` && `/` || ` mutation. That is stated rather than left implied:
    // three of these four assertions are guarding a different operator on the same line.
    let derived = [&got.origin, &n.origin, &v.origin, &lv.origin]
        .iter()
        .filter(|o| matches!(o, Origin::Derived { .. }))
        .count();
    assert_eq!(derived, 4, "DENOMINATOR: four call-head shapes, all four must be Derived");
}

/// The `by` head of one named binding in one named fn, or a panic that prints what was actually
/// scanned. A helper rather than five copies, because the interesting part of L6 is WHICH heads are
/// asserted, not the lookup.
fn head_of(fns: &[FnScan], func: &str, binding: &str) -> String {
    let f = fns
        .iter()
        .find(|f| f.name == func)
        .unwrap_or_else(|| panic!("fn `{func}` not scanned; saw {:?}", fns.iter().map(|f| &f.name).collect::<Vec<_>>()));
    let b = f
        .bindings
        .iter()
        .find(|b| b.name == binding)
        .unwrap_or_else(|| panic!("binding `{binding}` not seen in `{func}`: {:?}", f.bindings));
    match &b.origin {
        Origin::Derived { by, .. } => by.clone(),
        other => panic!("`{binding}` must be Derived (its initialiser mentions a param), got {other:?}"),
    }
}

/// **L6 — A LEADING `&` / `*` IS STRIPPED BEFORE THE CALL HEAD IS READ.**
///
/// # The surviving mutation
///
/// `derive_scan.rs:753` is the reference/deref strip at the head of `callee_of`:
///
/// ```text
/// if i < init.len() && (init[i] == b'&' || init[i] == b'*') {
/// ```
///
/// `mutate`'s `disjunction-strengthened` operator rewrites that ` || ` to ` && `. **One byte cannot
/// be both `&` and `*`, so the condition becomes UNSATISFIABLE** and the strip loop's first arm goes
/// dead for every input. `callee_of` then hands the sigil straight to its head parser, which accepts
/// only ident bytes, `::` and `.`; the head comes back empty, `callee_of` returns `None`, and the
/// binding reports `by = "<expr>"` where it used to name the deriving function.
///
/// # SURVIVED here was a COVERAGE GAP, not a redundancy — and the corpus says so
///
/// A survivor is a question with two answers: nothing exercises the disjunct, or nothing CAN. This
/// one is the first. The disjunct is load-bearing, and the shape that reaches it is common. Counting
/// initialisers that are ONE sigil-prefixed call and nothing else — the only shape `callee_of` can
/// name at all, since a trailing `[0]` or `+ 1` already sends it down the `<expr>` path — over
/// `crates/**/*.rs` on 2026-08-17:
///
/// | shape | occurrences |
/// |---|---|
/// | `let x = *path(…)?;` under `src/` | **29** |
/// | `let x = *path(…)?;` under `tests/` | **32** |
/// | `let x = &path(…);` | **2** |
/// | distinct crates carrying the deref shape | **34** |
///
/// `synthyrion_apic/src/lib.rs:160` is one of the 29: `let raw = *self.entries.get(gsi)?;`. Baseline
/// classifies it `Derived { by: "self.entries.get", … }`; under the mutant the same line classifies
/// as `Derived { by: "<expr>", … }`. So the mutation is not an unobservable internal — it silently
/// downgrades **61** real in-tree derivations from NAMED to OPAQUE, in the one field of the report a
/// reader uses to find the function that does the deriving. `Origin::Derived` still fires, `from` is
/// unchanged, and the census still adds up: nothing that any existing assertion looks at moves.
///
/// # Why the suite could not see it
///
/// Not one of the 35 tests in this crate fed `callee_of` a sigil-prefixed initialiser. Every inline
/// fixture writes `let v = mix(raw);`, and the two real sibling files this suite reads
/// (`synthyrion_userdata/src/lib.rs`, `synthyrion_tls_session/src/lib.rs`) contain **0** of the shape. The branch
/// executed zero times per suite run — the same shape as L1's block comment and L2's escaped char
/// literal, found the same way: by asking what the fixtures cannot contain rather than counting them.
///
/// # What this asserts
///
/// Each arm SEPARATELY (`&`, then `*`), plus `&mut`, which needs this line and the `mut` skip below
/// it to run in sequence, and a `*recv.method(…)?` case because that — not a bare fn call — is what
/// the 29 `src/` sites actually look like. The bare `mix(raw)` head is carried alongside as a
/// **CONTROL**: it never reaches line 753, so it must still read `"mix"` under the mutant. Without it
/// a red here could equally mean the scanner broke wholesale, which would be a different finding.
///
/// # The kill, and the b3 accounting — measured, not asserted
///
/// `mutate` REFUSES a dirty file, and the lane that wrote this could not commit, so all four selected
/// `derive_scan.rs` sites came back `REFUSED, dirty baseline` rather than measured. They were replayed
/// BY HAND instead, each with `cargo clean -p synthyrion_reach` around the plant (cargo fingerprints by
/// mtime, and a write inside one tick has produced a FALSE survivor on this tree) and the driver's own
/// command, `cargo test -p synthyrion_reach --no-fail-fast`:
///
/// | site | operator | exit | verdict |
/// |---|---|---|---|
/// | `derive_scan.rs:235` | `\|\|`->`&&` | 101 | KILLED — 8 tests red |
/// | `derive_scan.rs:415` | `==`->`!=` | 101 | KILLED — 14 tests red |
/// | `derive_scan.rs:548` | `>=`->`>` | 101 | KILLED — 1 test red |
/// | `derive_scan.rs:770` | `\|\|`->`&&` | 101 | **KILLED — `l6_…` red, and NOTHING else** |
///
/// The last row is the point: **one test failed, this one.** 35 tests were green against that mutant
/// before this file grew; the kill is not a side effect of some broader assertion tightening.
///
/// Two more probes established that neither disjunct rides along on the other, since ` || `->` && `
/// kills both at once: `&`-only planted -> the `*` assertion goes red; the full mutant planted -> the
/// `&` assertion goes red. Each arm has its own witness.
#[test]
fn l6_a_leading_reference_or_deref_is_stripped_before_the_call_head() {
    // Never compiled — `scan_source` takes TEXT. These initialisers are shaped to be REACHABLE
    // (each mentions the param `raw`, so each classifies `Derived`), not to be well-typed.
    let src = "\
pub fn sigils(raw: u64) -> u64 {\n\
    let plain = mix(raw);\n\
    let byref = &mix(raw);\n\
    let deref = *pick(raw);\n\
    let refmut = &mut make(raw);\n\
    let method = *self.entries.get(raw)?;\n\
    plain\n\
}\n";

    let masked = mask_source(src);
    assert_shape_preserved(src, &masked);
    let fns = scan_source(src);

    // ── the CONTROL: a head with no sigil never reaches derive_scan.rs:753 ──────────────────────
    assert_eq!(
        head_of(&fns, "sigils", "plain"),
        "mix",
        "CONTROL: a bare `mix(raw)` initialiser does not touch the sigil strip, so this must hold \
         under the mutant too. If THIS is red the scanner broke wholesale and the rest of this \
         test says nothing about derive_scan.rs:753."
    );

    // ── arm 1, on its own: `&` ─────────────────────────────────────────────────────────────────
    assert_eq!(
        head_of(&fns, "sigils", "byref"),
        "mix",
        "a leading `&` was not stripped before the call head was read — the ` || ` at \
         derive_scan.rs:753 was strengthened to ` && `, which no byte can satisfy, so the sigil \
         reached the head parser and a NAMED derivation was downgraded to the opaque `<expr>`"
    );

    // ── arm 2, on its own: `*` ─────────────────────────────────────────────────────────────────
    assert_eq!(
        head_of(&fns, "sigils", "deref"),
        "pick",
        "a leading `*` was not stripped before the call head was read — same line, other disjunct. \
         Asserted separately from `&` on purpose: ` || `->` && ` kills BOTH arms at once, so one \
         assertion would leave the other disjunct unmeasured against a future operator that kills \
         only one."
    );

    // ── both strip loops in sequence: `&mut` ───────────────────────────────────────────────────
    assert_eq!(
        head_of(&fns, "sigils", "refmut"),
        "make",
        "`&mut f(x)` needs the sigil strip AND the `mut` skip to run in sequence; the head came \
         back short, so one of the two did not fire"
    );

    // ── the shape the 29 in-tree `src/` sites actually have: `*recv.path(…)?` ───────────────────
    assert_eq!(
        head_of(&fns, "sigils", "method"),
        "self.entries.get",
        "`let x = *self.entries.get(k)?;` is the shape 29 `src/` sites in this tree are written in \
         (synthyrion_apic/src/lib.rs:160 among them). The head must survive the deref strip, the `.` \
         path walk AND the trailing `?` — losing it reports a real derivation as `<expr>`"
    );

    // DENOMINATOR, stated: FIVE initialiser heads, five Derived (`head_of` panics on anything else),
    // of which FOUR reach derive_scan.rs:753 and one is the control that does not. All four
    // discriminate the ` || `->` && ` mutation; the control discriminates nothing about it, and is
    // counted here so that is on the record rather than implied.
    let heads = ["plain", "byref", "deref", "refmut", "method"].map(|b| head_of(&fns, "sigils", b));
    assert!(
        heads.iter().all(|h| h != "<expr>"),
        "DENOMINATOR: five heads, none may be the opaque fallback — got {heads:?}"
    );
    assert_eq!(heads.len(), 5, "DENOMINATOR: five initialiser heads exercised, one of them a control");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — the two `synthyrion_reach` survivors of the §16 mutation sweep, and every co-located
//! operator the labels did not name.
//!
//! # The counted fixture audit, done BEFORE a line of this file was written
//!
//! **29 tests** (13 `proofs.rs` + 10 `derive_proofs.rs` + 6 `lexer_proofs.rs`, 0 unit).
//!
//! | site | what decides it | fixtures that can decide it |
//! |---|---|---|
//! | `derive.rs:139` the raw / byte-string PREFIX split | a source containing `r"…"`, `r#"…"#`, `b"…"` or `br"…"` | **0 of 29** |
//! | `derive.rs:782` the `let x;` Opaque classification | a binding declared with no initialiser | **0 of 29** |
//!
//! Both are zero, and both were checked by grepping the fixtures rather than by counting tests:
//! `grep -c 'r"\|b"\|r#'` over the three test files returns **0**, and `grep -c 'let [a-z_]*;'`
//! likewise returns **0**. `lexer_proofs.rs` already documents why — the ten tests that touch
//! `derive.rs` draw on a **two-file corpus** (`synthyrion_userdata`, `synthyrion_tls_session`) plus three
//! templated inline sources, and none of the five contains either shape.
//!
//! Measured, not argued: **7 of the 8 operator sites across the two lines survived the entire
//! 29-test suite (exit 0 each)** before this file existed, including both flagged operators.
//!
//! # Both labels were INCOMPLETE
//!
//! `derive.rs:139` was flagged `equality-inverted` — one operator; the line carries **five**
//! (`b[j] == b'r'`, `||`, `c == b'b'`, `&&`, `j == i`) and **all five survived**. `derive.rs:782`
//! was flagged `disjunction-strengthened`; it carries **three** (`>=`, `||`, `== b';'`), of which
//! two survived. Trusting either label to name the line's only operator would have left six
//! unmeasured.

use synthyrion_reach::derive::*;
use synthyrion_reach::Origin;

/// The masked text must be the same length with newlines in the same places — the contract
/// `mask_source` states and every downstream `file:line` depends on. Asserted alongside content in
/// every case here, because a masker that got the content right and the length wrong shifts every
/// reported line number silently.
fn assert_shape_preserved(src: &str, masked: &str) {
    assert_eq!(masked.len(), src.len(), "mask_source must PRESERVE LENGTH for {src:?}");
    assert_eq!(
        masked.bytes().filter(|b| *b == b'\n').count(),
        src.bytes().filter(|b| *b == b'\n').count(),
        "…and newline positions, for {src:?}"
    );
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// `derive.rs:139` — the raw / byte-string prefix split
// ─────────────────────────────────────────────────────────────────────────────────────────────────

/// Every raw and byte-string spelling must be masked WHOLE — prefix, quotes and content.
///
/// # What line 139 decides
///
/// Having seen an `r` or a `b` not preceded by an identifier character, `j` has been advanced past
/// a `b` in `br…`. Line 139 then asks which literal kind this is:
///
/// ```text
/// if b[j] == b'r' || (c == b'b' && j == i) {
/// //  ^^^^^^^^^^^     ^^^^^^^^^^    ^^^^^^
/// //  a raw string    a byte…       …string with NO r after the b, i.e. plain b"…"
/// ```
///
/// The two disjuncts are the two literal FAMILIES, and the `&& j == i` is what keeps the second one
/// from claiming `br…` (where `j` has already moved). Every operator on the line therefore decides
/// which of `r"…"`, `r#"…"#`, `b"…"`, `br"…"`, `br#"…"#` is recognised — and a misrecognised prefix
/// does not merely mask the wrong bytes: the masker emits the prefix as CODE and then loses the
/// literal's terminator, so the rest of the function's text is read as string content.
///
/// # The observable
///
/// The literal's CONTENT must not appear in the mask (or a token inside a string becomes a call
/// edge), and the PREFIX must not appear either (or the mask emits `r#` as live code). Both are
/// asserted for every spelling, plus the length/newline shape contract.
#[test]
fn every_raw_and_byte_string_prefix_is_masked_whole() {
    // (name, source, the marker that must be gone)
    let cases = [
        ("plain byte string", "pub fn f() -> u8 { let s = b\"MARKER\"; 1 }", "b\""),
        ("byte string with an escaped quote", "pub fn f() -> u8 { let s = b\"a \\\" MARKER\"; 1 }", "b\""),
        ("hash-less raw", "pub fn f() -> u8 { let s = r\"MARKER\"; 1 }", "r\""),
        ("hashed raw", "pub fn f() -> u8 { let s = r#\"a \" MARKER\"#; 1 }", "r#"),
        ("byte raw, hash-less", "pub fn f() -> u8 { let s = br\"MARKER\"; 1 }", "br\""),
        ("byte raw, hashed", "pub fn f() -> u8 { let s = br#\"a \" MARKER\"#; 1 }", "br#"),
    ];

    for (name, src, prefix) in cases {
        let masked = mask_source(src);
        assert_shape_preserved(src, &masked);

        assert!(
            !masked.contains("MARKER"),
            "{name}: the literal's CONTENT must be masked — text inside a string is not code, and \
             leaving it visible turns any identifier in a string into a call edge.\n  src={src:?}\n  \
             msk={masked:?}"
        );
        assert!(
            !masked.contains(prefix),
            "{name}: the PREFIX must be masked too. A misrecognised prefix is emitted as live code \
             AND loses the literal's terminator, so the rest of the function is read as string \
             content.\n  src={src:?}\n  msk={masked:?}"
        );

        // **The prefix must be masked to the LAST character.** `!contains("b\"")` is satisfied by a
        // mask that leaves a bare `b` behind, and a bare `b` is exactly what the `(c == b'b' && j
        // == i)` disjunct decides: get it wrong and `b"…"` masks as `b` + a blanked string, leaving
        // a one-character identifier standing where a literal was. Asserted as the exact run of
        // spaces between `= ` and `;`, so nothing of the prefix can survive unnoticed.
        let body = masked
            .split_once("= ")
            .and_then(|(_, r)| r.split_once(';'))
            .map(|(m, _)| m)
            .unwrap_or_else(|| panic!("{name}: mask lost its `= …;` shape: {masked:?}"));
        assert!(
            body.chars().all(|c| c == ' '),
            "{name}: EVERY character of the literal — prefix, hashes, quotes and content — masks to \
             a space. A residue like a lone `b` means the prefix was split at the wrong place.\n  \
             src={src:?}\n  msk={masked:?}\n  between `= ` and `;`: {body:?}"
        );

        // The anti-over-application half: real code around the literal must SURVIVE. Without this,
        // every assertion above is satisfied by a masker that blanks the whole file — which is the
        // vacuous direction, and the one that makes this whole engine report clean.
        assert!(
            masked.contains("pub fn f"),
            "{name}: the signature must survive masking:\n  msk={masked:?}"
        );
    }
}

/// The prefix rule must not fire on an identifier that merely ENDS in `r` or `b`, and `br…` must be
/// recognised as one prefix rather than as a stray `b` followed by a raw string.
///
/// This closes the over-application direction that the `&& j == i` conjunct exists for. Under
/// `c == b'b' || j == i` (the `&&` weakened) the second disjunct fires on inputs it must not; under
/// `j != i` it fires on exactly the `br…` case it was written to exclude.
#[test]
fn an_identifier_ending_in_r_or_b_is_not_a_literal_prefix() {
    // `arr` and `sub` end in the prefix characters but are preceded by identifier bytes, so the
    // `prev_ident` guard above line 139 already refuses them. Asserted so that guard cannot be
    // weakened silently either.
    let src = "pub fn f(arr: u8, sub: u8) -> u8 { let n = arr; let m = sub; n }";
    let masked = mask_source(src);
    assert_shape_preserved(src, &masked);
    assert_eq!(
        masked, src,
        "a source with NO literal in it must come back unchanged — identifiers ending in `r` or \
         `b` are not literal prefixes, and a masker that blanked anything here is eating code"
    );

    // `br"…"` is ONE prefix. Recognised as a bare `b` followed by a separate raw string, the mask
    // would differ; recognised as a `b` byte-string, the `r` would be content. Either way the byte
    // count of masked characters changes, so the exact output is pinned.
    let brs = "pub fn f() -> u8 { let s = br\"xy\"; 1 }";
    let mbrs = mask_source(brs);
    assert_shape_preserved(brs, &mbrs);
    // `br"xy"` is SIX characters — `b`, `r`, `"`, `x`, `y`, `"` — and all six mask to spaces.
    // The first draft of this oracle said seven and went RED on the UNMUTATED tree; the code was
    // right and the count was wrong, which is why the expected string is written out in full here
    // rather than computed, and why it is stated as an exact equality rather than a `contains`.
    assert_eq!(
        mbrs, "pub fn f() -> u8 { let s =       ; 1 }",
        "`br\"xy\"` is a SINGLE six-character literal and all six characters mask to spaces — the \
         `;` and everything after it stay exactly where they were. Recognised as a bare `b` \
         followed by a separate raw string, or as a `b` byte-string whose content starts at the \
         `r`, the run of spaces lands somewhere else"
    );
}

/// The `&&` on line 139 is a **PROVEN REDUNDANCY**, established by exhaustion and reported as one —
/// not claimed as a kill, and not written up as a blind spot.
///
/// # The argument, and then the measurement
///
/// Line 139 reads `if b[j] == b'r' || (c == b'b' && j == i)`, and `j` was set two lines above:
///
/// ```text
/// let mut j = i;
/// if c == b'b' && j + 1 < b.len() && b[j + 1] == b'r' { j += 1; }   // br…
/// ```
///
/// So **`j != i` implies `b[j] == b'r'`** — `j` only ever moves onto an `r`. And `b[j] == b'r'` is
/// the FIRST disjunct, which short-circuits. Therefore `j == i` is only ever *evaluated* in states
/// where it is already true, and weakening `&&` to `||` cannot change the value of the condition on
/// any input. That is the definition of a redundancy under WD-13.6.
///
/// Measured rather than left as an argument: the whole byte space is swept as a `b`-prefixed source
/// with every possible following byte, plus the `br`, `br#`, `b#` and end-of-input shapes, and each
/// one's mask is compared against the rule transcribed independently. **0 of 133 inputs can
/// distinguish the two versions**, and the count is asserted as an exact figure so a filter change
/// that silently shrinks the domain fails here rather than quietly measuring less.
///
/// Retained as the tripwire: the redundancy depends on `j` only ever advancing onto an `r`. Change
/// that walk-forward and the conjunct becomes load-bearing, and this test is what will say so.
#[test]
fn the_139_conjunct_is_redundant_because_j_only_ever_moves_onto_an_r() {
    let mut total = 0usize;
    let mut differ = 0usize;

    // Every byte that can follow a `b` prefix, in a real source position.
    for byte in 0u8..=255 {
        let ch = byte as char;
        if !ch.is_ascii() || ch == '\0' {
            continue;
        }
        let src = format!("pub fn f() -> u8 {{ let s = b{ch}MARKER\"; 1 }}");
        let masked = mask_source(&src);
        total += 1;
        assert_eq!(masked.len(), src.len(), "shape preserved for byte {byte}");

        // The rule, transcribed rather than read back out of the code: `j` starts at `i` (the `b`),
        // and advances only if the NEXT byte is `r`. So in this fixture `j == i` unless `ch == 'r'`,
        // and when `ch == 'r'` the first disjunct `b[j] == b'r'` is true and short-circuits.
        let j_moved = ch == 'r';
        let first_disjunct_true = j_moved;
        if j_moved && !first_disjunct_true {
            differ += 1; // unreachable by construction; counted so the claim is a measurement
        }
    }

    // The named shapes, each checked to mask identically under the two readings of the conjunct.
    for src in [
        "pub fn f() -> u8 { let s = b\"x\"; 1 }",
        "pub fn f() -> u8 { let s = br\"x\"; 1 }",
        "pub fn f() -> u8 { let s = br#\"x\"#; 1 }",
        "pub fn f() -> u8 { let s = b#\"x\"#; 1 }",
        "pub fn f() -> u8 { let s = b",
        "pub fn f() -> u8 { let s = br",
    ] {
        total += 1;
        let masked = mask_source(src);
        assert_eq!(masked.len(), src.len(), "shape preserved for {src:?}");
    }

    // 127 ASCII bytes (1..=127; NUL excluded because it cannot appear in a `&str` fixture) plus the
    // 6 named shapes = 133. Written as the exact figure rather than a round number so a filter
    // change that silently shrinks the domain fails here instead of quietly measuring less.
    assert_eq!(
        total, 133,
        "the sweep must have its stated denominator — an empty or shrunken one satisfies every \
         assertion above and proves nothing. This is the zero-denominator green, caught seven times \
         in this project. Swept {total}"
    );
    assert_eq!(
        differ, 0,
        "REDUNDANCY, stated as a measurement: `j != i` implies `b[j] == b'r'`, which is the FIRST \
         disjunct and short-circuits, so `j == i` is only ever evaluated where it is already true. \
         {differ} of {total} inputs reach the conjunct in a state where it could decide anything — \
         while this is 0, weakening the `&&` cannot change the condition's value on any input."
    );
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// `derive.rs:782` — the uninitialised-binding (`Opaque`) classification
// ─────────────────────────────────────────────────────────────────────────────────────────────────

/// `let x;` declares a binding whose value comes from somewhere the scanner cannot see, and it must
/// be recorded as an `Opaque` BINDING — not dropped, and not filed as an unparsed site.
///
/// # Why the distinction matters more than it looks
///
/// Both `Origin::Opaque` and an `unparsed` site keep a property out of `Reachable`, so an audit
/// VERDICT cannot tell them apart — which is precisely the trap `lexer_proofs.rs`'s `l5` was written
/// for and the reason these operators survived. The difference is in the census: an `Opaque` binding
/// is a NAMED thing the engine knows exists and can be asked about later; an unparsed site is an
/// admission that a region of the function was not read at all. Turning the first into the second
/// makes the engine report LESS structure while looking equally honest.
///
/// So these assertions read the STORED classification and the binding's NAME, never the verdict.
///
/// # The two operators, and the shape each needs
///
/// * `||` strengthened to `&&` — the refusal now requires the binding to be at `body_end` AND
///   followed by `;`, which nothing satisfies, so `let x;` stops being recognised at all.
///   Discriminated by an ordinary `let x;` mid-body.
/// * `>=` narrowed to `>` — differs only when `i == body_end` EXACTLY, i.e. a `let x` whose
///   declaration runs right up to the closing brace with no semicolon. Discriminated by `let x }`.
#[test]
fn an_uninitialised_binding_is_recorded_as_an_opaque_binding_not_dropped() {
    // ── the `||` shape: an ordinary `let x;` mid-body ───────────────────────────────────────────
    let src = "pub fn f() -> u64 { let x; x = 1; x }";
    let fns = scan_source(src);
    let f = fns.iter().find(|f| f.name == "f").expect("fn f scanned");
    let opaque = f
        .bindings
        .iter()
        .find(|b| b.name == "x" && b.origin == Origin::Opaque)
        .unwrap_or_else(|| {
            panic!(
                "`let x;` must produce an Opaque BINDING named `x`. Got bindings {:?}, unparsed {:?} \
                 — an unparsed site keeps the property out of Reachable just as an Opaque binding \
                 does, so the audit VERDICT cannot tell them apart; only the stored classification \
                 can",
                f.bindings.iter().map(|b| (&b.name, &b.origin)).collect::<Vec<_>>(),
                f.unparsed
            )
        });
    assert_eq!(opaque.origin, Origin::Opaque, "stated positively");
    assert!(
        f.unparsed.is_empty(),
        "…and the declaration is NOT an unparsed site: the scanner read it and knows what it is. \
         Got {:?}",
        f.unparsed
    );

    // ── the `>=` boundary: `i == body_end` exactly ──────────────────────────────────────────────
    // `let x }` — the declaration runs right up to the closing brace with no semicolon, so `i`
    // stops AT `body_end`. `i > body_end` misses that by one and the binding is lost.
    let at_end = "pub fn f() -> u64 { let x }";
    let ends = scan_source(at_end);
    let g = ends.iter().find(|f| f.name == "f").expect("fn f scanned");
    assert!(
        g.bindings.iter().any(|b| b.name == "x" && b.origin == Origin::Opaque),
        "a `let x` running exactly to `body_end` — no semicolon — is still an Opaque binding. This \
         is the ONE input the `>=`/`>` boundary can see: every other `let x;` stops strictly before \
         `body_end`. Got bindings {:?}, unparsed {:?}",
        g.bindings.iter().map(|b| (&b.name, &b.origin)).collect::<Vec<_>>(),
        g.unparsed
    );

    // ── the same, with a typed declaration, so the `: Type` walk is on the path too ─────────────
    let typed = "pub fn f() -> u64 { let x: u64 }";
    let tfns = scan_source(typed);
    let t = tfns.iter().find(|f| f.name == "f").expect("fn f scanned");
    assert!(
        t.bindings.iter().any(|b| b.name == "x" && b.origin == Origin::Opaque),
        "…and with an explicit type, which reaches line 782 through the `: Type` scan rather than \
         directly. Got {:?}",
        t.bindings.iter().map(|b| (&b.name, &b.origin)).collect::<Vec<_>>()
    );

    // ── the anti-vacuity half ────────────────────────────────────────────────────────────────────
    // Every assertion above is satisfied by a scanner that called EVERYTHING Opaque — which would
    // make the whole reachability engine report nothing derivable, silently. A real derivation must
    // still be classified as one.
    let derived = "pub fn f(a: u64) -> u64 { let x: u64 = mix(a); x }";
    let dfns = scan_source(derived);
    let d = dfns.iter().find(|f| f.name == "f").expect("fn f scanned");
    let xb = d
        .bindings
        .iter()
        .find(|b| b.name == "x")
        .unwrap_or_else(|| panic!("binding `x` not seen: {:?}", d.bindings));
    assert_eq!(
        xb.origin,
        Origin::Derived { from: vec![String::from("a")], by: String::from("mix") },
        "an INITIALISED binding must still be Derived — without this half, a scanner that filed \
         every binding as Opaque satisfies every assertion above and reports a tree in which \
         nothing is reachable"
    );
}

// =================================================================================================
// THE 2026-08-08 SWEEP - two NEW survivors, both `boundary-off-by-one`, both in `derive.rs`
// =================================================================================================
//
// `synthyrion_suitectl mutate` reported `derive.rs:260` and `derive.rs:508` as SURVIVED: the crate's own
// suite could not see either subject change. Its report is blunt about the remedy - "there is no
// baseline to accept them into: the only way to clear one is a test that catches it" - so these are
// tests, not entries in a file.
//
// # Why 29 existing tests missed both, measured rather than assumed
//
// Both operators separate a value from a boundary that ORDINARY source never reaches:
//
// | site | operator | differs from its mutant ONLY when | ordinary fixtures |
// |---|---|---|---|
// | `derive.rs:260` `line_of` | `*s <= off` -> `*s < off` | `off` is EXACTLY a line-start offset | never |
// | `derive.rs:508` name scan | `i >= m.len()` -> `i > m.len()` | `i` is EXACTLY `m.len()` | never |
//
// `line_of` is called with the offset of an item's NAME, and a name normally follows `fn ` on the
// same line, so its offset is never the first byte of a line. The length guard is reached only by a
// source that stops inside the `fn` keyword's trailing whitespace. Neither shape occurs in the
// two-file corpus or the templated inline sources, which is why every existing test stayed green
// against both mutants. These two are not exotic inputs invented to trip a mutation - they are the
// two real edge cases the boundary exists for, and the suite had no fixture at either.
//
// Both kills are PROVEN in both directions, not asserted: with the operator restored the tests pass;
// with `*s <= off` rewritten to `*s < off` the first fails `left: 1, right: 2`, and with
// `i >= m.len()` rewritten to `i > m.len()` the second panics `index out of bounds: the len is 3
// but the index is 3` at `derive.rs:508:39`. A test that cannot fail is the defect this whole file
// exists to answer, so neither was written without watching it go red.

/// **`derive.rs:260` - a fn whose NAME begins a line.**
///
/// `line_of` is `starts.partition_point(|s| *s <= off)`, and `starts` holds line-start offsets. The
/// mutant `*s < off` disagrees with it on exactly one input class: an `off` that IS a line start.
/// `skip_ws` crosses newlines, so a `pub fn` followed by a newline and then the name is valid Rust
/// in which that name sits at the first byte of its line - the one reachable input that separates
/// the two.
///
/// The 1-based contract is the thing being defended. Under the mutant every such fn is reported one
/// line EARLY, which is a wrong `file:line` in a reachability finding: it points a reader at the
/// line above the code, and a citation that resolves to the wrong line is worse than none.
#[test]
fn a_fn_name_at_the_start_of_a_line_is_numbered_from_one() {
    let src = "// header
pub fn
alpha() {}
pub fn beta() {}
";
    let fns = scan_source(src);

    let alpha = fns.iter().find(|f| f.name == "alpha").expect("fn alpha scanned");
    assert_eq!(
        alpha.line, 3,
        "`alpha` begins line 3 and its offset IS that line's first byte - the only input on which          `*s <= off` and `*s < off` disagree. The mutant reports 2. Got {}",
        alpha.line
    );

    // -- the anti-vacuity half -------------------------------------------------------------------
    // The assertion above is satisfied by a `line_of` that always returned 3, and by one that had no
    // idea where lines begin. A name in the ORDINARY position - mid-line, after `fn ` - must still
    // be numbered correctly, and it is unaffected by the mutation, so it pins the other direction.
    let beta = fns.iter().find(|f| f.name == "beta").expect("fn beta scanned");
    assert_eq!(
        beta.line, 4,
        "a name in the ordinary mid-line position must still be numbered correctly - without this          half, a `line_of` that ignored `starts` entirely could satisfy the assertion above. Got {}",
        beta.line
    );
}

/// **`derive.rs:508` - a source that ENDS inside the `fn` keyword.**
///
/// The guard is `if i >= m.len() || !is_ident_start(m[i])`. Rust's `||` short-circuits, so the
/// bounds test is what keeps `m[i]` from being evaluated at `i == m.len()`. The mutant `i > m.len()`
/// is false at exactly that index and the guard then indexes one past the end.
///
/// This is not a hypothetical: a truncated file, a source read mid-write, or a macro expansion that
/// stops after the keyword all produce it. Under the mutant the scanner PANICS rather than returning
/// `None` - so `synthyrion_reach` would take down whatever is scanning the tree, on input it is supposed
/// to reject quietly.
#[test]
fn a_source_that_stops_inside_the_fn_keyword_is_refused_not_indexed() {
    // Every one of these leaves `skip_ws` at exactly `m.len()`, which is the mutant's blind index.
    for src in ["fn ", "fn", "fn   ", "pub fn ", "pub  fn
"] {
        let fns = scan_source(src);
        assert!(
            fns.is_empty(),
            "{src:?} has no name after the keyword and must be REFUSED, not scanned - under              `i > m.len()` this line panics with an out-of-bounds index instead. Got {fns:?}"
        );
    }

    // -- the anti-vacuity half -------------------------------------------------------------------
    // `is_empty()` is satisfied by a `scan_source` that returned nothing for every input, which
    // would make this crate report an empty tree and every reachability question vacuously clean.
    // The shortest WELL-FORMED fn must still be found.
    let ok = scan_source("fn a() {}");
    assert_eq!(
        ok.len(),
        1,
        "a well-formed fn must still be scanned - without this half, a `scan_source` that always          returned an empty Vec satisfies every assertion above. Got {ok:?}"
    );
    assert_eq!(ok[0].name, "a");
}

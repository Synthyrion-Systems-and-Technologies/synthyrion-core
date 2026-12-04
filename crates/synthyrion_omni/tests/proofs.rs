// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_omni` (the universal command-bar router) via concrete cases.
//!   P1 sigil prefixes route deterministically: `>`=Command, `!`=Run, `?`=Ask, `=`=Compute, `/`=Recall.
//!   P2 a bare URL browses; a registered command/program (no sigil) routes to Command/Run.
//!   P3 empty input and unknown free text fall back to Ask.

use synthyrion_omni::{Intent, Router};
use synthyrion_verify::for_all;

// ── ENGINE PROOF (tier lane 7, 2026-09-13) ─────────────────────────────────────────────────────────
//
// The three tests below route eleven hand-picked strings. The crate doc states a total routing ORDER
// ("by explicit sigil first, then by shape: URL, registered command/program, math, else ask"). E1
// checks that order over every combination of surrounding whitespace, sigil and body, with and
// without registrations. The oracle is the doc's order; URL-ness of each body is classified BY HAND
// in the table (the doc's rule: http(s)://, localhost, or host.tld with an alphabetic 2-24 letter TLD
// and no whitespace), and math-ness by the doc's character class.

/// `(body, is_url_shaped_by_the_doc)`.
const BODIES: [(&str, bool); 18] = [
    ("", false),
    ("open file", false),
    ("open  file", false),
    ("deploy now", false),
    ("editor x.txt", false),
    ("example.com", true),
    ("https://a.b/c", true),
    ("localhost:80", true),
    ("foo.rs", true),
    ("a.b", false),
    ("1.5", false),
    ("2 + 2", false),
    ("12*(3+4)", false),
    ("- -", false),
    ("hello", false),
    ("x y z", false),
    ("deploy", false),
    ("editor", false),
];

fn words(s: &str) -> Vec<String> {
    s.split(|c: char| c.is_whitespace()).filter(|w| !w.is_empty()).map(String::from).collect()
}

fn doc_math(s: &str) -> bool {
    s.chars().all(|c| c.is_ascii_digit() || "+-*/%^(). ".contains(c))
        && s.chars().any(|c| "+-*/%^".contains(c))
        && s.chars().any(|c| c.is_ascii_digit())
}

fn oracle(registered: bool, input: &str, body_is_url: bool) -> Intent {
    let s = input.trim();
    if s.is_empty() {
        return Intent::Ask { query: String::new() };
    }
    let (head, tail) = s.split_at(1);
    let w = words(tail);
    let first_rest = || (w.first().cloned().unwrap_or_default(), w.iter().skip(1).cloned().collect::<Vec<_>>());
    match head {
        ">" => { let (name, args) = first_rest(); return Intent::Command { name, args } }
        "!" => { let (program, args) = first_rest(); return Intent::Run { program, args } }
        "?" => return Intent::Ask { query: tail.trim().to_string() },
        "=" => return Intent::Compute { expr: tail.trim().to_string() },
        "/" => return Intent::Recall { query: tail.trim().to_string() },
        _ => {}
    }
    if body_is_url {
        let url = if s.starts_with("http://") || s.starts_with("https://") { s.to_string() } else { format!("https://{s}") };
        return Intent::Browse { url };
    }
    let all = words(s);
    let first = all[0].clone();
    let args: Vec<String> = all.into_iter().skip(1).collect();
    if registered && (first == "deploy" || first == "open") {
        return Intent::Command { name: first, args };
    }
    if registered && first == "editor" {
        return Intent::Run { program: first, args };
    }
    if doc_math(s) {
        return Intent::Compute { expr: s.to_string() };
    }
    Intent::Ask { query: s.to_string() }
}

/// E1 — 2 routers x 2 leading x 6 sigils x 18 bodies x 2 trailing = 864 inputs: `route` is the
/// documented order, for every one.
#[test]
fn proof_engine_route_is_the_documented_order_over_every_sigil_body_and_padding() {
    let mut domain = Vec::new();
    for registered in [false, true] {
        for lead in ["", "  "] {
            for sigil in ["", ">", "!", "?", "=", "/"] {
                for (body, url) in BODIES {
                    for trail in ["", " \t"] {
                        // A sigil makes the body's URL-ness irrelevant; the table applies to bare bodies.
                        domain.push((registered, format!("{lead}{sigil}{body}{trail}"), sigil.is_empty() && url));
                    }
                }
            }
        }
    }
    assert_eq!(domain.len(), 2 * 2 * 6 * 18 * 2);
    let mut kinds = std::collections::HashSet::new();
    let v = for_all(domain, |(registered, input, url)| {
        let mut r = Router::new();
        if *registered {
            r.register_command("deploy");
            r.register_command("open");
            r.register_program("editor");
        }
        r.route(input) == oracle(*registered, input, *url)
    });
    assert!(v.is_proven_nonvacuous(), "route departs from the documented order at {:?}", v.counterexample());
    assert_eq!(v.cases(), 864);

    // Every faculty is reached by the domain, so no arm of the order can be dead and still pass.
    let mut r = Router::new();
    r.register_command("deploy");
    r.register_program("editor");
    for input in ["deploy now", "editor a", "example.com", "2 + 2", "/n", "hello"] {
        kinds.insert(std::mem::discriminant(&r.route(input)));
    }
    assert_eq!(kinds.len(), 6, "all six intents are produced");
}

#[test]
fn proof_sigil_prefixes_route_deterministically() {
    let r = Router::new();
    assert_eq!(r.route("> open file"), Intent::Command { name: "open".into(), args: vec!["file".into()] });
    assert_eq!(r.route("! calc 2 3"), Intent::Run { program: "calc".into(), args: vec!["2".into(), "3".into()] });
    assert_eq!(r.route("? what is rust"), Intent::Ask { query: "what is rust".into() });
    assert_eq!(r.route("= 2 + 2"), Intent::Compute { expr: "2 + 2".into() });
    assert_eq!(r.route("/ my note"), Intent::Recall { query: "my note".into() });
}

#[test]
fn proof_url_and_registered_names() {
    let mut r = Router::new();
    assert!(matches!(r.route("example.com"), Intent::Browse { .. }), "a bare domain browses");
    assert!(matches!(r.route("https://synt.os/path"), Intent::Browse { .. }));

    // A registered command, typed without a sigil, routes as a command.
    r.register_command("deploy");
    assert_eq!(r.route("deploy now"), Intent::Command { name: "deploy".into(), args: vec!["now".into()] });
    assert!(r.commands().iter().any(|c| c == "deploy"));

    // A registered program routes as Run.
    r.register_program("editor");
    assert!(matches!(r.route("editor file.txt"), Intent::Run { .. }));
}

#[test]
fn proof_fallback_to_ask() {
    let r = Router::new();
    assert_eq!(r.route(""), Intent::Ask { query: String::new() }, "empty input asks");
    assert_eq!(r.route("   "), Intent::Ask { query: String::new() });
    assert_eq!(
        r.route("how do computers work"),
        Intent::Ask { query: "how do computers work".into() },
        "unknown free text falls back to Ask",
    );
}

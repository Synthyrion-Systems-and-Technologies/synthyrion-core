// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in this crate's `src/lib.rs`
// is an INNER attribute and reaches none of it. `forbid` — unlike `deny` — cannot be lifted by an
// inner `#[allow(unsafe_code)]`.
#![forbid(unsafe_code)]

//! **The constraint that blocks the highest-value migration in the tree, turned from a convention
//! into a check.** Added 2026-08-22, lane FB.
//!
//! # The silence this closes
//!
//! `SHA3_MIGRATION_CHANGE_LIST.md` §3a refuses to consolidate `synthyrion_verify::ledger`'s SHA-512 on the
//! ground of *"same property, same reason"* as `synthyrion_vcrypto`. §13b caught that: the property was not
//! the same, because `synthyrion_vcrypto` HAS a test —
//! `crates/synthyrion_vcrypto/tests/parity.rs::the_published_closure_stays_empty` — and `synthyrion_verify` had
//! **nothing**. Its empty `[dependencies]` block was a thing people remembered.
//!
//! the owner's standing directive is verbatim: *"every time I hear 'no rule…' what I am really hearing is,
//! 'we need a new rule.'"* This is that rule.
//!
//! # ⚠ THIS IS NOT A COPY OF `synthyrion_vcrypto`'s TEST, AND IT COULD NOT HAVE BEEN
//!
//! Two reasons, both measured rather than argued.
//!
//! **1. The copy does not run here.** `synthyrion_vcrypto`'s version reads its manifest by
//! `split("[dependencies]").nth(1)`, then `split("[dev-dependencies]").next()`, then treats every
//! surviving non-`[`-prefixed line as a dependency. `synthyrion_vcrypto`'s manifest has nothing between
//! those two headers. **`synthyrion_verify`'s has two `[[test]]` tables**, declaring
//! `required-features = ["std"]` for `safety_proofs` and `harvest_proofs` — so the copied parser
//! reports FOUR dependencies (`name = "safety_proofs"`, `required-features = ["std"]`, and the same
//! pair again) on a crate whose `[dependencies]` block is empty. A copy would have failed on day one,
//! and the only cheap way to make it pass would have been to delete the `[[test]]` declarations —
//! which are themselves load-bearing, because a `#![cfg(...)]`-wrapped test file compiles to ZERO
//! tests and reports `ok`.
//!
//! **2. `[dependencies]` being empty is not the property that keeps this crate shippable.** Cargo
//! strips a dev-dependency from the published manifest **only if it has no `version` key**. Add
//! `version = "0.0.1"` next to `synthyrion_provision`'s `path`, and cargo publishes the dev-dependency —
//! the closure stops being empty while `[dependencies]` is still, truthfully, empty.
//! `synthyrion_vcrypto`'s test could not see that. [`the_dev_dependencies_stay_strippable`] is the half that
//! can, and it is the half that matters here: `synthyrion_verify` is the crate carrying `repository`,
//! `keywords` and `categories` — it is the one actually aimed at a registry.
//!
//! ⚠ **UPDATED 2026-08-24, lane HD (work-queue D6).** `synthyrion_vcrypto` now has both halves too —
//! `tests/parity.rs` carries a `the_dev_dependencies_stay_strippable` of its own and its
//! `the_published_closure_stays_empty` reads through a section-aware scanner instead of the
//! `split("[dependencies]")` parser described below. So the sentence *"`synthyrion_vcrypto` has the same
//! exposure and still has no equivalent check"* (§15c of the change list) is DISCHARGED, and the two
//! scanners are held to the same written specification by `the_scanner_sees_the_shapes_a_line_filter_misses`
//! existing in both files with the same cases. What is described below stays as the record of why a
//! verbatim copy was refused; it is history now, not the current state of the other crate.
//!
//! # What is asserted, and what is not
//!
//! ASSERTED: nothing this package would publish carries a dependency —
//!   * no entry in `[dependencies]` or `[build-dependencies]`, in either table or sub-table form,
//!     including `[target.'cfg(…)'.dependencies]`;
//!   * every `[dev-dependencies]` entry is path-only, with no `version` key, so cargo strips it.
//!
//! NOT ASSERTED, stated rather than discovered later: this reads the MANIFEST TEXT, not cargo's
//! resolved graph. It cannot see a dependency injected by `[patch]`, by a workspace-inherited
//! `dependencies` table (this package inherits only `version`/`edition`/`license`), or by a
//! `build.rs` (this package has none). The nearest checkable proxy for those is `cargo tree -p
//! synthyrion_verify --edges no-dev`, which is not run here because a test that shells out to cargo inside
//! a cargo build deadlocks on the target lock. A manifest check catches the way this property has
//! actually been at risk — somebody adding a line — and says so rather than implying more.

/// One dependency entry found in the manifest: the table it was declared in, and its name.
#[derive(Debug, PartialEq, Eq)]
struct Entry {
    table: String,
    name: String,
    /// The text to the right of `=` for inline-table form, or the accumulated sub-table body.
    value: String,
}

/// A deliberately small, section-aware TOML scanner.
///
/// Written by hand because the workspace takes no third-party crates, and because the failure this
/// guards against is a HUMAN ADDING A LINE — which a line scanner sees perfectly well. It classifies
/// each `[header]` and attributes the key lines beneath it.
fn scan(manifest: &str) -> Vec<Entry> {
    /// Which dependency table, if any, a `[header]` denotes — and, for sub-table form, the single
    /// dependency it names. `Some(("dependencies", None))` is `[dependencies]` or
    /// `[target.'cfg(unix)'.dependencies]`; `Some(("dependencies", Some("serde")))` is
    /// `[dependencies.serde]`.
    fn classify(header: &str) -> Option<(&'static str, Option<String>)> {
        // Longest first: `dev-dependencies` and `build-dependencies` both END in `dependencies`, so
        // testing `dependencies` first would misclassify them.
        for kind in ["dev-dependencies", "build-dependencies", "dependencies"] {
            if header == kind || header.ends_with(&format!(".{kind}")) {
                return Some((kind, None));
            }
            let dotted = format!("{kind}.");
            if let Some(name) = header.strip_prefix(&dotted) {
                return Some((kind, Some(name.to_string())));
            }
            if let Some(name) = header.split(&format!(".{dotted}")).nth(1) {
                return Some((kind, Some(name.to_string())));
            }
        }
        None
    }

    let mut out: Vec<Entry> = Vec::new();
    // The current table header. `[[test]]` and friends are array-of-tables and never dependency
    // tables, so they are recorded in a form `classify` cannot match.
    let mut header = String::new();
    for raw in manifest.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line.starts_with("[[") {
            header = format!("<array-of-tables {}>", line.trim_matches(['[', ']']));
            continue;
        }
        if line.starts_with('[') {
            header = line.trim_matches(['[', ']']).to_string();
            if let Some((kind, Some(name))) = classify(&header) {
                out.push(Entry { table: kind.to_string(), name, value: String::new() });
            }
            continue;
        }
        // A key line. Which table is it in?
        let Some((kind, sub)) = classify(&header) else { continue };
        let Some((name, value)) = line.split_once('=') else { continue };
        match sub {
            // Inside `[dependencies.serde]`, key lines describe THAT dependency.
            Some(_) => {
                if let Some(e) = out.last_mut() {
                    e.value.push_str(name.trim());
                    e.value.push('=');
                    e.value.push_str(value.trim());
                    e.value.push('\n');
                }
            }
            // Inside `[dependencies]`, each key line IS a dependency.
            None => out.push(Entry {
                table: kind.to_string(),
                name: name.trim().to_string(),
                value: value.trim().to_string(),
            }),
        }
    }
    out
}

const MANIFEST: &str = include_str!("../Cargo.toml");

/// The half `synthyrion_vcrypto` also has: a real dependency would be published verbatim.
///
/// This is the one that blocks the obvious route to a Keccak in this crate — `synthyrion_verify` taking
/// `synthyrion_crypto`. Note that route does NOT fail to compile: `synthyrion_crypto` names `synthyrion_verify` only as
/// a *dev*-dependency and cargo permits dev-dependency cycles. Before this test, that edit went
/// green, and the architectural decision refusing it lived only in prose.
#[test]
fn no_dependency_is_published_with_this_crate() {
    let entries = scan(MANIFEST);
    let real: Vec<&Entry> = entries
        .iter()
        .filter(|e| e.table == "dependencies" || e.table == "build-dependencies")
        .collect();
    assert!(
        real.is_empty(),
        "synthyrion_verify publishes standalone: its `[dependencies]` and `[build-dependencies]` must be \
         EMPTY, so an adopter of the proof engine imports nothing of SYNTHYRION OS. Found: {:?}. \
         If a Keccak, a hash or anything else is needed here, it goes IN this crate — that is why \
         `src/sha3.rs` exists rather than a dependency on `synthyrion_crypto`.",
        real.iter().map(|e| &e.name).collect::<Vec<_>>()
    );
}

/// The half `synthyrion_vcrypto`'s test does not have, and the reason this file is not a copy.
///
/// Cargo strips a dev-dependency from the published manifest **only when it has no `version` key**.
/// The two dev-deps here are path-only and therefore invisible to a registry — that is the mechanism
/// the crate's own docs claim ("the same mechanism letting `synthyrion_verify` ship clean while naming
/// `synthyrion_provision` and `synthyrion_caps`"), and until now nothing checked the claim.
///
/// A `version` added beside a `path` is the realistic way this breaks: it is what somebody does when
/// preparing to publish, it looks like progress, and `[dependencies]` stays truthfully empty while
/// the published closure quietly gains an entry.
#[test]
fn the_dev_dependencies_stay_strippable() {
    let entries = scan(MANIFEST);
    let devs: Vec<&Entry> = entries.iter().filter(|e| e.table == "dev-dependencies").collect();

    // Vacuity guard. If a refactor renamed the table or broke the scanner, the filter above would
    // return nothing and this test would pass over an empty domain — the defect class this crate
    // exists to catch, appearing inside the test written to catch it.
    assert!(
        !devs.is_empty(),
        "no `[dev-dependencies]` entries were parsed at all. Either the manifest changed shape or \
         `scan` is broken; either way this test just proved nothing. Expected at least \
         `synthyrion_provision` and `synthyrion_caps`."
    );

    for d in &devs {
        assert!(
            d.value.contains("path"),
            "dev-dependency `{}` is not a path dependency: {}. Cargo publishes a dev-dependency that \
             names a registry, so this one would appear in synthyrion_verify's published manifest.",
            d.name,
            d.value
        );
        assert!(
            !d.value.contains("version"),
            "dev-dependency `{}` carries a `version` key: {}. Cargo strips a path dev-dependency ONLY \
             when it has no version — with one, this dependency is PUBLISHED, and `[dependencies]` \
             being empty no longer means the closure is. Drop the version, or accept that synthyrion_verify \
             stops shipping standalone and say so where the decision is recorded.",
            d.name,
            d.value
        );
    }
}

/// The scanner is the whole test, so the scanner is what has to be shown to work.
///
/// Every case below is a manifest shape that WOULD hide a dependency from a naive line filter. This
/// is not decoration: `synthyrion_vcrypto`'s parser passes on its own manifest because that manifest has
/// nothing between `[dependencies]` and `[dev-dependencies]` — the check and the input happened to
/// suit each other. Feeding this one inputs it does not see every day is how that stops being luck.
#[test]
fn the_scanner_sees_the_shapes_a_line_filter_misses() {
    // Sub-table form.
    let m = "[package]\nname = \"x\"\n[dependencies.serde]\nversion = \"1\"\n";
    assert_eq!(scan(m).iter().filter(|e| e.table == "dependencies").count(), 1, "sub-table form");

    // Target-conditional form.
    let m = "[target.'cfg(unix)'.dependencies]\nlibc = \"0.2\"\n";
    assert_eq!(scan(m).iter().filter(|e| e.table == "dependencies").count(), 1, "target-conditional");

    // `[[test]]` keys must NOT be counted — the exact reason a copy of synthyrion_vcrypto's test fails here.
    let m = "[dependencies]\n[[test]]\nname = \"t\"\nrequired-features = [\"std\"]\n\
             [dev-dependencies]\na = { path = \"../a\" }\n";
    let e = scan(m);
    assert_eq!(e.iter().filter(|x| x.table == "dependencies").count(), 0, "[[test]] is not a dep table");
    assert_eq!(e.iter().filter(|x| x.table == "dev-dependencies").count(), 1);

    // Comments and blank lines are not dependencies.
    let m = "[dependencies]\n# synthyrion_crypto = { path = \"../synthyrion_crypto\" }\n\n";
    assert_eq!(scan(m).iter().filter(|e| e.table == "dependencies").count(), 0, "commented-out dep");

    // And the case the whole file is about: a version beside a path in dev-deps is VISIBLE.
    let m = "[dev-dependencies]\nsynthyrion_provision = { path = \"../synthyrion_provision\", version = \"0.0.1\" }\n";
    let e = scan(m);
    assert!(e[0].value.contains("version"), "a version key must be visible to the strippability check");
}

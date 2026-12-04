// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// SPDX-License-Identifier: MIT OR Apache-2.0
// A `tests/` target is its own crate root: the workspace-level guard reaches none of it. `forbid`
// — unlike `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Added by the RED-TESTS
// lane, 2026-09-05, closing rootguard::the_real_tree_is_guarded_end_to_end.
#![forbid(unsafe_code)]
//! Conformance: drive the Unicode `NormalizationTest.txt` file and check the canonical
//! (NFC / NFD) identities of every data row. This is the oracle — correctness is
//! MEASURED here, not asserted in the library.
//!
//! Corpus location: `$SYNTHYRION_UCD_DIR/NormalizationTest.txt` (and `UnicodeData.txt`). There is NO
//! default (2026-09-13): unset prints `SKIPPED — corpus path not configured` and returns. The
//! estate configures it in ONE place, `90_support/status/external_prerequisites.toml`
//! (`[[corpus]] unicode-ucd-17.0.0` -> `90_support/corpora/ucd/17.0.0`, SHA-512 manifested,
//! fetched from https://www.unicode.org/Public/17.0.0/ucd/), and `synthyrion_suitectl plan --record`
//! verifies that manifest, sets the variable, and REFUSES any run that prints a skip — so a
//! skip can never become this crate's validator evidence. Set but unreadable still FAILS LOUDLY.
//!
//! Discipline mirrored from `ucdtorture.rs`:
//!   * `@PartN` section headers outside the known set (`@Part0`..`@Part5`) FAIL — a future
//!     Unicode version that grew a seventh category, or the wrong file, is never a silent
//!     skip.
//!   * A data row that does not split into five columns of space-delimited hex code points
//!     FAILS by line number — never quietly dropped from the denominator.
//!
//! The identities checked (from the file's own header), all four normalization forms:
//!   NFC:  c2 == toNFC(c1) == toNFC(c2) == toNFC(c3);   c4 == toNFC(c4) == toNFC(c5)
//!   NFD:  c3 == toNFD(c1) == toNFD(c2) == toNFD(c3);   c5 == toNFD(c4) == toNFD(c5)
//!   NFKC: c4 == toNFKC(c1) == toNFKC(c2) == toNFKC(c3) == toNFKC(c4) == toNFKC(c5)
//!   NFKD: c5 == toNFKD(c1) == toNFKD(c2) == toNFKD(c3) == toNFKD(c4) == toNFKD(c5)

use std::path::PathBuf;

// WHERE THE CORPUS HAS LIVED -- DOCUMENTATION, NOT A DEFAULT. Until 2026-09-13 an unset SYNTHYRION_UCD_DIR fell
// back to <local>\_corpora\ucd, so a plain `cargo test` read D: -- which was down for repair. Point SYNTHYRION_UCD_DIR
// at that directory (or any copy of it) to run these tests.

/// `SYNTHYRION_UCD_DIR`, if set, names the corpus directory. Unset means NOT CONFIGURED: no directory, nothing probed.
fn dir_from(var: Option<&std::ffi::OsStr>) -> Option<PathBuf> {
    var.map(PathBuf::from)
}

fn ucd_dir() -> Option<PathBuf> {
    dir_from(std::env::var_os("SYNTHYRION_UCD_DIR").as_deref())
}

/// Parse one column: space-delimited hex code points -> String. `None` if malformed.
fn parse_col(col: &str) -> Option<String> {
    let col = col.trim();
    if col.is_empty() {
        return None;
    }
    let mut s = String::new();
    for tok in col.split_whitespace() {
        let cp = u32::from_str_radix(tok, 16).ok()?;
        s.push(char::from_u32(cp)?);
    }
    if s.is_empty() {
        None
    } else {
        Some(s)
    }
}

struct Rows {
    /// (line_no, c1, c2, c3, c4, c5)
    rows: Vec<(usize, String, String, String, String, String)>,
    /// **THE DENOMINATOR, BROKEN OUT BY SECTION.** Data rows counted per `@PartN`, in the
    /// order [`PART_FLOORS`] declares them. Carried on the struct rather than computed and
    /// discarded inside [`load_corpus`] so the census is printable beside the verdict — a
    /// denominator is a DISCLOSURE, and a reader who cannot see it cannot notice it moved.
    per_part: [usize; PART_FLOORS.len()],
}

/// **EVERY `@PartN` THIS FILE MUST CARRY, AND THE FLOOR EACH MUST CLEAR.**
///
/// # The measurement that could not fail, measured 2026-09-10
///
/// Until this table existed the only size guard in [`load_corpus`] was `seen_part` — a BOOL set by
/// the FIRST `@Part` header — plus `assert!(total > 0)` in the test below. Both are satisfied by one
/// section and one row. Driven against a corpus truncated to its first 60 lines
/// (`SYNTHYRION_UCD_DIR` pointed at a `head -60` copy), `normalization_conformance` printed
/// *"canonical (NFC/NFD): 17 of 17 rows / compatibility (NFKC/NFKD): 17 of 17 rows"* and passed
/// GREEN — **17 of the real 20,034, or 0.08% of the corpus, reported as full conformance.** Every
/// row of `@Part1` (the character-by-character test, 17,086 rows and the bulk of the oracle),
/// `@Part2` (canonical ordering, 1,936), `@Part3` (PRI #29, 194), `@Part4` (canonical closures,
/// 735) and `@Part5` (chained primary composites, 38) was absent, and nothing said so. The crate
/// doc, this file's own header and the workspace manifest all state "20,034 data rows across
/// @Part0..@Part5" — prose, in three places, that no run checked.
///
/// # Why FLOORS and not the exact counts
///
/// The exact census at Unicode 17.0.0 is `[45, 17086, 1936, 194, 735, 38]`. Pinning those would
/// make a Unicode version bump a test failure, which is a maintenance burden that gets a guard
/// disabled rather than a defect that gets fixed. A floor well beneath each real count survives the
/// bump and still refuses a truncation, a filtered copy, or the wrong file — the three ways this
/// corpus actually goes wrong. `@Part1`'s floor is the same 10,000 that `part1_global_closure`
/// already applies to the SAME section read a second way, so the two tests cannot disagree about
/// whether Part1 arrived.
const PART_FLOORS: [(&str, usize); 6] = [
    ("@Part0", 20),      // specific cases — 45 at Unicode 17.0.0
    ("@Part1", 10_000),  // character by character — 17,086
    ("@Part2", 500),     // canonical order test — 1,936
    ("@Part3", 50),      // PRI #29 test — 194
    ("@Part4", 200),     // canonical closures (excluding Hangul) — 735
    ("@Part5", 10),      // chained primary composites — 38
];

fn load_corpus() -> Option<Rows> {
    let Some(dir) = ucd_dir() else {
        println!(
            "SKIPPED — corpus path not configured: SYNTHYRION_UCD_DIR is unset, so no directory was probed and no \
             drive was touched. Set it to the directory holding NormalizationTest.txt to run this conformance test."
        );
        return None;
    };
    let path = dir.join("NormalizationTest.txt");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| {
        panic!(
            "NormalizationTest.txt not readable at {} ({e}). Set SYNTHYRION_UCD_DIR to the UCD \
             directory. This conformance test refuses to pass without its corpus.",
            path.display()
        )
    });

    let mut rows = Vec::new();
    let mut per_part = [0usize; PART_FLOORS.len()];
    // Which section the reader is inside. `None` until the first `@PartN`, and a data row seen
    // while it is `None` is a HARD FAIL rather than a row counted into no section: a row nobody
    // can attribute is the same narrowed denominator arriving from the other direction.
    let mut current: Option<usize> = None;
    for (i, raw) in text.lines().enumerate() {
        let line_no = i + 1;
        let line = raw.trim_start();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('@') {
            // Section header. Only @PartN adjudicated; anything else is a hard fail.
            let tag = line.split_whitespace().next().unwrap_or("");
            let idx = PART_FLOORS.iter().position(|(name, _)| *name == tag);
            assert!(
                idx.is_some(),
                "line {line_no}: unknown section header {tag:?} — a Unicode version grew a \
                 category nobody adjudicated, or this is not NormalizationTest.txt"
            );
            current = idx;
            continue;
        }
        if line.starts_with('#') {
            continue;
        }
        // Data rows begin with a hex digit.
        let first = line.chars().next().unwrap();
        if !first.is_ascii_hexdigit() {
            continue;
        }
        // Strip trailing comment, split into columns.
        let payload = line.split('#').next().unwrap_or("");
        let cols: Vec<&str> = payload.split(';').collect();
        // Expect at least 5 real columns (a trailing empty after the last ';' is normal).
        let mut parsed = Vec::with_capacity(5);
        for c in cols.iter().take(5) {
            match parse_col(c) {
                Some(s) => parsed.push(s),
                None => panic!(
                    "line {line_no}: malformed data row — column {:?} is not space-delimited \
                     hex: {raw:?}",
                    parsed.len() + 1
                ),
            }
        }
        assert!(
            parsed.len() == 5,
            "line {line_no}: data row has {} columns, expected 5: {raw:?}",
            parsed.len()
        );
        let part = current.unwrap_or_else(|| {
            panic!(
                "line {line_no}: a data row before any @PartN header — it belongs to no section \
                 and would be counted into no census: {raw:?}"
            )
        });
        per_part[part] += 1;
        rows.push((
            line_no,
            parsed[0].clone(),
            parsed[1].clone(),
            parsed[2].clone(),
            parsed[3].clone(),
            parsed[4].clone(),
        ));
    }

    // ── THE SIZE GATE. Every section, by name, against its own floor, and the FIRST shortfall
    // names both numbers. A missing section reads as 0 here and is convicted by the same line as a
    // present-but-truncated one, so "the file stopped early" and "the file was filtered" are not
    // two different failures to write two different guards for.
    let short: Vec<String> = PART_FLOORS
        .iter()
        .zip(per_part.iter())
        .filter(|((_, floor), got)| **got < *floor)
        .map(|((name, floor), got)| format!("{name}: {got} data row(s), floor {floor}"))
        .collect();
    assert!(
        short.is_empty(),
        "NormalizationTest.txt at {} is NOT the full corpus — {} of the {} sections are under \
         their floor: {}. A conformance run over a fraction of the oracle reports the same \
         all-green as a run over all of it; that is the measurement that cannot fail this floor \
         exists to refuse. Census this run: {:?}",
        path.display(),
        short.len(),
        PART_FLOORS.len(),
        short.join("; "),
        PART_FLOORS.iter().map(|(n, _)| *n).zip(per_part.iter().copied()).collect::<Vec<_>>()
    );
    Some(Rows { rows, per_part })
}

#[test]
fn normalization_conformance() {
    use synthyrion_unicode::{nfc, nfd, nfkc, nfkd};

    let Some(corpus) = load_corpus() else { return };
    let total = corpus.rows.len();
    assert!(total > 0, "corpus produced zero data rows");

    // Two honest denominators: a row "passes canonical" iff all its NFC/NFD identities
    // hold, and "passes compatibility" iff all its NFKC/NFKD identities hold. Both are
    // reported separately so neither can silently prop up the other.
    let mut passed_canon = 0usize;
    let mut passed_compat = 0usize;
    let mut failures: Vec<String> = Vec::new();

    for (line_no, c1, c2, c3, c4, c5) in &corpus.rows {
        let mut ok_canon = true;
        let mut ok_compat = true;
        let mut record = |cond: bool, canon: bool, what: &str| {
            if !cond && failures.len() < 40 {
                failures.push(format!("line {line_no}: {what}"));
            }
            if canon {
                ok_canon &= cond;
            } else {
                ok_compat &= cond;
            }
        };

        // NFD identities: c3 == toNFD(c1|c2|c3); c5 == toNFD(c4|c5)
        record(nfd(c1) == *c3, true, "toNFD(c1) != c3");
        record(nfd(c2) == *c3, true, "toNFD(c2) != c3");
        record(nfd(c3) == *c3, true, "toNFD(c3) != c3");
        record(nfd(c4) == *c5, true, "toNFD(c4) != c5");
        record(nfd(c5) == *c5, true, "toNFD(c5) != c5");

        // NFC identities: c2 == toNFC(c1|c2|c3); c4 == toNFC(c4|c5)
        record(nfc(c1) == *c2, true, "toNFC(c1) != c2");
        record(nfc(c2) == *c2, true, "toNFC(c2) != c2");
        record(nfc(c3) == *c2, true, "toNFC(c3) != c2");
        record(nfc(c4) == *c4, true, "toNFC(c4) != c4");
        record(nfc(c5) == *c4, true, "toNFC(c5) != c4");

        // NFKD identities: c5 == toNFKD(c1|c2|c3|c4|c5)
        record(nfkd(c1) == *c5, false, "toNFKD(c1) != c5");
        record(nfkd(c2) == *c5, false, "toNFKD(c2) != c5");
        record(nfkd(c3) == *c5, false, "toNFKD(c3) != c5");
        record(nfkd(c4) == *c5, false, "toNFKD(c4) != c5");
        record(nfkd(c5) == *c5, false, "toNFKD(c5) != c5");

        // NFKC identities: c4 == toNFKC(c1|c2|c3|c4|c5)
        record(nfkc(c1) == *c4, false, "toNFKC(c1) != c4");
        record(nfkc(c2) == *c4, false, "toNFKC(c2) != c4");
        record(nfkc(c3) == *c4, false, "toNFKC(c3) != c4");
        record(nfkc(c4) == *c4, false, "toNFKC(c4) != c4");
        record(nfkc(c5) == *c4, false, "toNFKC(c5) != c4");

        if ok_canon {
            passed_canon += 1;
        }
        if ok_compat {
            passed_compat += 1;
        }
    }

    // Always emit the honest N-of-M for each family (visible under `--nocapture`), AND the
    // per-section census the total is the sum of — so a reader can see WHICH part of the oracle
    // produced the number rather than only how big it was.
    eprintln!(
        "NormalizationTest.txt conformance @ Unicode {}:\n  canonical  (NFC/NFD):   {passed_canon} of {total} rows\n  compatibility (NFKC/NFKD): {passed_compat} of {total} rows\n  census by section: {}",
        synthyrion_unicode::UNICODE_VERSION,
        PART_FLOORS
            .iter()
            .zip(corpus.per_part.iter())
            .map(|((name, floor), got)| format!("{name}={got} (floor {floor})"))
            .collect::<Vec<_>>()
            .join(", ")
    );

    if passed_canon != total || passed_compat != total {
        eprintln!("first {} failures:", failures.len());
        for f in &failures {
            eprintln!("  {f}");
        }
        panic!(
            "conformance: canonical {passed_canon}/{total}, compatibility {passed_compat}/{total} \
             (expected all {total} in both)"
        );
    }
}

/// **THE POSITIVE CONTROL THAT RUNS ON EVERY `cargo test -p synthyrion_unicode`, WITH NO FEATURE FLAG.**
///
/// # Why the sabotage-gated control below was not enough
///
/// `positive_control_corpus_convicts_a_broken_impl` is the stronger control — it drives the
/// library's own deliberately-broken steps — but it is `#[cfg(feature = "sabotage")]`, and
/// `sabotage` is not a default feature. Measured 2026-09-10: plain `cargo test -p synthyrion_unicode`
/// runs **2** tests in this target, `--features sabotage` runs **3**. Nothing in the estate's gate
/// vectors passes that flag; `HANDOFF.md` documents it as a command a human types. So on every run
/// that actually happens, the all-green conformance verdict stood as a negative control with no
/// positive control beside it — the exact pairing this tree requires, absent precisely where it is
/// automated.
///
/// The gate must NOT be lifted: `sabotage` exposes broken normalizers and is documented as
/// never-ship. So this control is built from the PUBLIC API only — the four real, correct
/// normalizers, each applied where a DIFFERENT one is expected. Every arm must be convicted by the
/// corpus, which proves four separate things the row counts alone do not:
///
///   * the corpus contains rows that are not already normalized (identity is wrong somewhere);
///   * it separates NFC from NFD (composition is load-bearing);
///   * it separates the canonical forms from the compatibility forms (the NFK* tables are
///     load-bearing);
///   * it separates NFKC from NFKD.
///
/// A corpus degenerate enough to satisfy the [`PART_FLOORS`] census by shape while carrying no
/// discriminating content — all-ASCII rows, say, where all four forms agree — passes the floors and
/// FAILS here. The two guards refuse different frauds and neither subsumes the other.
#[test]
fn positive_control_the_corpus_separates_all_four_forms() {
    use synthyrion_unicode::{nfc, nfd, nfkc, nfkd};

    let Some(corpus) = load_corpus() else { return };

    // Each arm: (what is being proven, how many rows convict the wrong answer).
    // Counted first, asserted once, so the failure message states every arm rather than stopping
    // at the first — the `assert!` short-circuit lesson this register records in its own header.
    let identity_vs_nfd =
        corpus.rows.iter().filter(|(_, c1, _, c3, ..)| c1 != c3).count();
    let nfc_where_nfd = corpus.rows.iter().filter(|(_, c1, _, c3, ..)| nfc(c1) != **c3).count();
    let nfd_where_nfc = corpus.rows.iter().filter(|(_, c1, c2, ..)| nfd(c1) != **c2).count();
    let nfd_where_nfkd =
        corpus.rows.iter().filter(|(_, c1, _, _, _, c5)| nfd(c1) != **c5).count();
    let nfkd_where_nfkc =
        corpus.rows.iter().filter(|(_, c1, _, _, c4, _)| nfkd(c1) != **c4).count();
    let nfkc_where_nfkd =
        corpus.rows.iter().filter(|(_, c1, _, _, _, c5)| nfkc(c1) != **c5).count();

    let arms = [
        ("c1 is not already NFD (the corpus is not a list of fixed points)", identity_vs_nfd),
        ("NFC answering where NFD is expected is convicted", nfc_where_nfd),
        ("NFD answering where NFC is expected is convicted", nfd_where_nfc),
        ("NFD answering where NFKD is expected is convicted", nfd_where_nfkd),
        ("NFKD answering where NFKC is expected is convicted", nfkd_where_nfkc),
        ("NFKC answering where NFKD is expected is convicted", nfkc_where_nfkd),
    ];
    let dead: Vec<&str> = arms.iter().filter(|(_, n)| *n == 0).map(|(w, _)| *w).collect();
    assert!(
        dead.is_empty(),
        "positive control FAILED — {} of {} arms found ZERO convicting rows, so this corpus \
         cannot tell those forms apart and the all-green verdict beside it means nothing: {:?}. \
         Full arm census: {:?}",
        dead.len(),
        arms.len(),
        dead,
        arms
    );

    eprintln!("positive control (no feature flag) — rows convicting each wrong answer: {arms:?}");
}

/// Positive control: a deliberately-broken normalizer MUST be convicted by the corpus.
/// A negative control (the corpus passing our real implementation) is only meaningful if
/// the corpus can actually fail something — so we prove it does. Requires `--features
/// sabotage` to reach the broken variants.
#[cfg(feature = "sabotage")]
#[test]
fn positive_control_corpus_convicts_a_broken_impl() {
    use synthyrion_unicode::sabotage::{nfc_no_compose, nfd_no_reorder, nfkd_canonical_only};

    let Some(corpus) = load_corpus() else { return };

    // Broken NFC (composition disabled) must disagree with column c2 on some row.
    let compose_mismatches = corpus
        .rows
        .iter()
        .filter(|(_, c1, c2, ..)| nfc_no_compose(c1) != **c2)
        .count();
    assert!(
        compose_mismatches > 0,
        "positive control FAILED: a no-compose NFC agreed with every c2 — the corpus has no \
         teeth for the composition step"
    );

    // Broken NFD (reordering disabled) must disagree with column c3 on some row.
    let reorder_mismatches = corpus
        .rows
        .iter()
        .filter(|(_, c1, _, c3, ..)| nfd_no_reorder(c1) != **c3)
        .count();
    assert!(
        reorder_mismatches > 0,
        "positive control FAILED: a no-reorder NFD agreed with every c3 — the corpus has no \
         teeth for the canonical ordering step"
    );

    // Broken NFKD (compatibility mappings ignored, only canonical applied) must disagree
    // with column c5 on some row — proving the compatibility table is load-bearing.
    let compat_mismatches = corpus
        .rows
        .iter()
        .filter(|(_, c1, _, _, _, c5)| nfkd_canonical_only(c1) != **c5)
        .count();
    assert!(
        compat_mismatches > 0,
        "positive control FAILED: a canonical-only NFKD agreed with every c5 — the corpus has \
         no teeth for the compatibility decomposition step"
    );

    eprintln!(
        "positive control: corpus convicts broken impls (no-compose mismatches={compose_mismatches}, \
         no-reorder mismatches={reorder_mismatches}, canonical-only-NFKD mismatches={compat_mismatches})"
    );
}

/// Part-1 global-closure conformance (NormalizationTest.txt header, clause 2): every code
/// point assigned in this Unicode version that is NOT specifically listed in `@Part1` must
/// satisfy `X == toNFC(X) == toNFD(X) == toNFKC(X) == toNFKD(X)`. The per-row test proves
/// the listed characters; this proves the ENORMOUS complement (every other assigned scalar
/// maps to itself under all four forms), which the rows alone cannot. Reads the assigned
/// set from `UnicodeData.txt` in the same corpus directory.
#[test]
fn part1_global_closure() {
    use synthyrion_unicode::{nfc, nfd, nfkc, nfkd};

    // Collect the set of code points explicitly listed in @Part1 (column c1, which for
    // Part1 is always a single code point per the file's construction).
    let Some(dir) = ucd_dir() else {
        println!(
            "SKIPPED — corpus path not configured: SYNTHYRION_UCD_DIR is unset, so no directory was probed and no \
             drive was touched. Set it to the directory holding NormalizationTest.txt and UnicodeData.txt to run this conformance test."
        );
        return;
    };
    let path = dir.join("NormalizationTest.txt");
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("NormalizationTest.txt not readable at {} ({e})", path.display()));
    let mut listed: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let mut in_part1 = false;
    for raw in text.lines() {
        let line = raw.trim_start();
        if line.starts_with("@Part") {
            in_part1 = line.starts_with("@Part1");
            continue;
        }
        if !in_part1 || line.is_empty() || line.starts_with('#') {
            continue;
        }
        let payload = line.split('#').next().unwrap_or("");
        let c1 = payload.split(';').next().unwrap_or("").trim();
        // Part1 c1 is a single code point.
        if let Ok(cp) = u32::from_str_radix(c1, 16) {
            listed.insert(cp);
        }
    }
    assert!(
        listed.len() > 10_000,
        "Part1 listed only {} code points — parse looks wrong",
        listed.len()
    );

    // Assigned code points from UnicodeData.txt, honoring the `, First>`/`, Last>` ranges.
    let udata = dir.join("UnicodeData.txt");
    let utext = std::fs::read_to_string(&udata)
        .unwrap_or_else(|e| panic!("UnicodeData.txt not readable at {} ({e})", udata.display()));
    let mut assigned: Vec<u32> = Vec::new();
    let mut range_first: Option<u32> = None;
    for line in utext.lines() {
        if line.is_empty() {
            continue;
        }
        let f: Vec<&str> = line.split(';').collect();
        if f.len() < 2 {
            continue;
        }
        let cp = u32::from_str_radix(f[0].trim(), 16).expect("bad cp in UnicodeData.txt");
        let name = f[1].trim();
        if let Some(first) = range_first.take() {
            for c in first..=cp {
                assigned.push(c);
            }
        } else if name.ends_with(", First>") {
            range_first = Some(cp);
        } else {
            assigned.push(cp);
        }
    }
    assert!(range_first.is_none(), "unterminated First/Last range");
    assert!(
        assigned.len() > 100_000,
        "only {} assigned code points parsed — parse looks wrong",
        assigned.len()
    );

    // Every assigned code point NOT listed in Part1 must be invariant under all four forms.
    let mut checked = 0usize;
    let mut violations: Vec<String> = Vec::new();
    for cp in assigned {
        if listed.contains(&cp) {
            continue;
        }
        // Surrogates are not scalar values; UnicodeData.txt does not list them, but guard.
        let Some(ch) = char::from_u32(cp) else { continue };
        let s: String = core::iter::once(ch).collect();
        checked += 1;
        let inv = nfc(&s) == s && nfd(&s) == s && nfkc(&s) == s && nfkd(&s) == s;
        if !inv && violations.len() < 20 {
            violations.push(format!("U+{cp:04X} is not invariant but is not listed in Part1"));
        }
        assert!(
            inv || violations.len() < 20,
            "too many closure violations; first: {:?}",
            violations
        );
    }

    if !violations.is_empty() {
        for v in &violations {
            eprintln!("  {v}");
        }
        panic!("Part1 global closure FAILED: {} violations", violations.len());
    }
    eprintln!(
        "Part1 global closure: {checked} unlisted assigned code points all invariant under NFC/NFD/NFKC/NFKD"
    );
}

/// **A CORPUS DIRECTORY IS CONFIGURED OR ABSENT -- NEVER DEFAULTED, NEVER PROBED** (2026-09-13).
///
/// Until that day an unset `SYNTHYRION_UCD_DIR` pointed this file at a built-in `<drive>:\` directory, so every plain
/// `cargo test` of this crate read a drive that was down for repair. Held here without touching any drive: the
/// unset variable resolves to NO directory; a set one resolves to exactly itself, unprobed; and this file's own
/// source names no drive letter in code and gives `dir_from` no filesystem call to make.
#[test]
fn the_corpus_dir_is_configured_or_absent_and_is_never_defaulted_or_probed() {
    assert_eq!(dir_from(None), None, "an unset SYNTHYRION_UCD_DIR must resolve to no directory at all");
    assert_eq!(
        dir_from(Some(std::ffi::OsStr::new("corpus_a"))),
        Some(PathBuf::from("corpus_a")),
        "a set variable resolves to exactly itself"
    );

    let src = include_str!("conformance.rs");
    let mut drive_literals = Vec::new();
    for (n, line) in src.lines().enumerate() {
        if line.trim_start().starts_with("//") {
            continue;
        }
        for d in 'A'..='Z' {
            if line.contains(&format!("\"{d}:")) {
                drive_literals.push(n + 1);
            }
        }
    }
    assert!(drive_literals.is_empty(), "a drive-letter path literal in code at line(s) {drive_literals:?}");
    let body = src
        .split("fn dir_from(")
        .nth(1)
        .and_then(|rest| rest.split("\n}\n").next())
        .expect("dir_from is defined in this file");
    for probe in ["is_dir", "exists", "read_dir", "metadata", "canonicalize"] {
        assert!(!body.contains(probe), "dir_from must not touch the filesystem; it calls `{probe}`");
    }
}

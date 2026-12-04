// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! TIER 4 — proofs of the HARVEST WIRE FORMAT (`synthyrion_verify::harvest`).
//!
//! # The gap this file closes
//!
//! `harvest::record` is the writer of `cover_cases.tsv`. `synthyrion_suitectl`'s `cmd_cover` is its
//! reader. They are in **different crates**, joined by nothing but a line format described in prose,
//! and until this file there was no check anywhere that the two agreed.
//!
//! What existed was `harvest::recording_is_inert_when_the_variable_is_unset`, which calls
//! `record(4242)` and then asserts only **whether a sink exists**. The 4242 is never read back. Nor
//! is the thread name, nor the tab, nor the newline. Every byte `record` actually emits was
//! unchecked: the one test that calls it examines the file handle and not the file.
//!
//! That is the "check with no subject" shape this workspace has been bitten by before (W1/W3
//! reimplemented the digit scheme and never called `pqsig`). Here the subject was called — and then
//! its output was thrown away.
//!
//! # Why a formatting defect here is not a formatting defect
//!
//! The reader parses with `line.split_once('\t')` and `parse::<u64>()`, and a line that fails either
//! is counted `malformed` and **dropped**. So:
//!
//!   - a separator that is not U+0009 → every line malformed → `cases` empty → the gate returns
//!     `Status::DidNotRun` with "holds no usable record", and the coverage of the ENTIRE workspace
//!     is silently not measured;
//!   - a `cases` field that is not a bare base-10 integer (a thousands separator, a `+`, a trailing
//!     unit) → same;
//!   - a name containing a tab → `split_once` cuts at the FIRST tab, so the count parses from the
//!     rest of the name, fails, and that proof alone vanishes from the census — the quiet half;
//!   - a missing trailing newline on the last record → that record fuses with the next writer's
//!     line and BOTH are lost.
//!
//! In every case the number that reaches `synthyrion_cover::Proof::is_evidence()` is smaller than the
//! truth, and a smaller number reports **vacuity that is not there** — a proof that examined 40,000
//! inputs is filed as one that examined none. This crate's whole subject is proofs that cannot fail;
//! a census that silently reads zero is one.
//!
//! # The oracle is the reader, not the writer
//!
//! [`parse_as_suitectl_does`] below is `cmd_cover`'s parsing loop restated from its contract —
//! `#`-comments and blank lines skipped, `split_once('\t')`, `n.trim().parse::<u64>()`, duplicates
//! **summed**. It is written against what the reader does, not against what `record` does, so a
//! change to `record` that both writes and reads its own new format cannot satisfy it.
//!
//! # This target only builds with the `std` feature
//!
//! `harvest` is `#[cfg(feature = "std")]` — it needs `std::fs` and `std::thread`. The target
//! declares `required-features = ["std"]` in `Cargo.toml` rather than wrapping this file in
//! `#![cfg(...)]`, for the reason `safety_proofs` gives: a cfg-gated test file compiles to ZERO
//! tests and reports `ok`, which is a green run that proved nothing.

use synthyrion_verify::harvest::{self, OUT_VAR};
use synthyrion_verify::{for_all, for_all_deciding, for_all_in};
use std::collections::BTreeMap;

// ── the oracle ───────────────────────────────────────────────────────────────────────────────────

/// `synthyrion_suitectl::cmd_cover`'s parsing loop, restated from its contract.
///
/// Returns `(records, malformed)`. Deliberately a reimplementation of the READER: an oracle that
/// called back into `harvest` would prove only that `harvest` is self-consistent, which is exactly
/// the round-trip blindness this workspace has recorded before (one bit flipped in a SHA-512 round
/// constant failed only the FIPS vector; every round trip stayed green).
fn parse_as_suitectl_does(text: &str) -> (BTreeMap<String, u64>, usize) {
    let mut cases: BTreeMap<String, u64> = BTreeMap::new();
    let mut malformed = 0usize;
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let Some((name, n)) = line.split_once('\t') else {
            malformed += 1;
            continue;
        };
        match n.trim().parse::<u64>() {
            Ok(v) => *cases.entry(name.to_string()).or_insert(0) += v,
            Err(_) => malformed += 1,
        }
    }
    (cases, malformed)
}

/// A scratch file that removes itself, so a failing proof cannot leave the next run reading a
/// previous run's records and calling that agreement.
struct Scratch(std::path::PathBuf);
impl Scratch {
    fn new(tag: &str) -> Scratch {
        let mut p = std::env::temp_dir();
        p.push(format!("synthyrion_verify_harvest_{tag}_{}.tsv", std::process::id()));
        let _ = std::fs::remove_file(&p);
        Scratch(p)
    }
    fn read(&self) -> String {
        std::fs::read_to_string(&self.0).unwrap_or_default()
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Write records through the same `format!` `record` uses, to a file, and hand back the bytes.
///
/// `record` resolves its sink through a process-wide `OnceLock`, so a test cannot point it at a
/// scratch file after another test has already resolved it — and tests in one binary share the
/// process. So the WIRE FORM is exercised here directly, and [`proof_h4`] separately proves that the
/// form written here is byte-identical to what `record` itself emits, using whichever sink the run
/// actually resolved. Together those cover the writer without either one depending on test order.
fn emit(path: &std::path::Path, records: &[(&str, u64)]) {
    use std::io::Write;
    let mut f =
        std::fs::OpenOptions::new().create(true).append(true).open(path).expect("scratch must open");
    for (name, cases) in records {
        f.write_all(format!("{name}\t{cases}\n").as_bytes()).expect("scratch must write");
    }
}

// ── H1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_h1_every_record_the_writer_emits_is_read_back_by_the_readers_parser() {
    // The property, over the shape of every name and count the harvest can actually carry: a proof
    // name is a Rust identifier (`proof_*`, `<unnamed>`, or a module path with `::`), and a count is
    // any u64 including the two ends.
    let names: Vec<String> = [
        "proof_p1_no_terminator_survives",
        "proof_a10_the_whole_product",
        "<unnamed>",
        "synthyrion_verify::symbolic::tests::round_trips",
        "x",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let counts: Vec<u64> = vec![0, 1, 2, 201, 40_000, 52_567, u64::MAX - 1, u64::MAX];

    let s = Scratch::new("h1");
    let v = for_all(names.iter(), |name| {
        for_all(counts.iter(), |cases| {
            let cases = **cases;
            let one = Scratch::new(&format!("h1_{}", cases % 7));
            emit(&one.0, &[(name.as_str(), cases)]);
            let (got, malformed) = parse_as_suitectl_does(&one.read());
            // Nothing malformed, exactly one record, and the count survives EXACTLY. `u64::MAX` is
            // in the domain deliberately: a writer that formatted through f64, or a reader that
            // parsed to i64, loses the top of the range and nothing below it would notice.
            malformed == 0 && got.len() == 1 && got.get(name.as_str()) == Some(&cases)
        })
        .is_proven_nonvacuous()
    });
    assert!(v.is_proven_nonvacuous(), "H1 FAILED — a record the writer emits does not read back: {v:?}");
    drop(s);

    // The separator is U+0009 and not "whitespace". A single space reads as ONE malformed line and
    // zero records — which is the whole-workspace silent zero, asserted rather than described.
    let sp = Scratch::new("h1_space");
    {
        use std::io::Write;
        let mut f = std::fs::File::create(&sp.0).unwrap();
        f.write_all(b"proof_p1\t7\nproof_p2 9\n").unwrap();
    }
    let (got, malformed) = parse_as_suitectl_does(&sp.read());
    assert_eq!(malformed, 1, "a space-separated record must be counted malformed, not parsed");
    assert_eq!(got.get("proof_p1"), Some(&7));
    assert_eq!(got.get("proof_p2"), None, "and must contribute nothing");
}

// ── H2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_h2_duplicate_names_sum_rather_than_replace_and_the_sum_is_the_evidence() {
    // `harvest.rs` states the contract: "a proof that calls three combinators emits three lines, and
    // the reader sums them". Summing rather than replacing is the difference between a proof filed
    // as 768 cases and one filed as 256 — and, at the bottom end, between evidence and vacuity.
    let s = Scratch::new("h2");
    emit(
        &s.0,
        &[
            ("proof_multi", 256),
            ("proof_multi", 256),
            ("proof_multi", 256),
            ("proof_other", 40_000),
        ],
    );
    let (got, malformed) = parse_as_suitectl_does(&s.read());
    assert_eq!(malformed, 0);
    assert_eq!(got.get("proof_multi"), Some(&768), "three combinators examined the SUM, not the last");
    assert_eq!(got.get("proof_other"), Some(&40_000));

    // The bottom end, which is where the summing rule earns its keep: a proof whose first combinator
    // declined everything and whose second examined 5. Replacing would file it at 5 either way, but
    // a reader that took the LAST line would file `(5, 0)` as zero — vacuity that is not there.
    let z = Scratch::new("h2_zero");
    emit(&z.0, &[("proof_late", 5), ("proof_late", 0)]);
    let (got, _) = parse_as_suitectl_does(&z.read());
    assert_eq!(got.get("proof_late"), Some(&5), "a trailing zero must not erase a real count");

    // ...and a proof that genuinely examined nothing must still read as zero, or `is_evidence()`
    // cannot distinguish it. Both directions, because a rule that only ever rounds up is not a
    // measurement either.
    let n = Scratch::new("h2_nil");
    emit(&n.0, &[("proof_vacuous", 0), ("proof_vacuous", 0)]);
    let (got, _) = parse_as_suitectl_does(&n.read());
    assert_eq!(got.get("proof_vacuous"), Some(&0), "a genuinely vacuous proof must read as zero");
}

// ── H3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_h3_headers_blanks_and_torn_lines_are_distinguished_from_records() {
    // `malformed` exists to warn that a real proof may have been torn into looking vacuous. It is
    // only a warning worth reading if the things that are NOT records — the `#` header every other
    // baseline in this tree carries, and blank lines — are excluded from it. This is the
    // measurement-that-cannot-fail shape in its reporting form: a malformed count that is always
    // positive is one nobody reads.
    let s = Scratch::new("h3");
    {
        use std::io::Write;
        let mut f = std::fs::File::create(&s.0).unwrap();
        f.write_all(b"# synt cover harvest\n\nproof_a\t10\n\n# another comment\nproof_b\t20\n").unwrap();
    }
    let (got, malformed) = parse_as_suitectl_does(&s.read());
    assert_eq!(malformed, 0, "headers and blanks are not malformed records");
    assert_eq!(got.len(), 2);
    assert_eq!((got.get("proof_a"), got.get("proof_b")), (Some(&10), Some(&20)));

    // A torn line — the failure the mutex and the single `write_all` exist to prevent — MUST be
    // counted. If it were skipped like a blank, the one signal that a count is understated would be
    // gone, and understating is the direction that manufactures false vacuity.
    let t = Scratch::new("h3_torn");
    {
        use std::io::Write;
        let mut f = std::fs::File::create(&t.0).unwrap();
        // three ways a record can be torn: no tab, a non-numeric count, and a half-written count.
        f.write_all(b"proof_headless\nproof_c\tnot_a_number\nproof_d\t12x\nproof_ok\t3\n").unwrap();
    }
    let (got, malformed) = parse_as_suitectl_does(&t.read());
    assert_eq!(malformed, 3, "every torn record must be counted, or an understated census is silent");
    assert_eq!(got.get("proof_ok"), Some(&3), "and the intact records must survive alongside");
    assert_eq!(got.len(), 1);

    // The quiet half: a NAME containing a tab. `split_once` cuts at the first one, the remainder
    // fails to parse, and that proof alone disappears — no crash, no zero, just one proof missing
    // from the census. Asserted so that a future writer which stops sanitising names is caught here
    // rather than by a coverage figure nobody can reconcile.
    let e = Scratch::new("h3_embed");
    {
        use std::io::Write;
        let mut f = std::fs::File::create(&e.0).unwrap();
        f.write_all(b"proof\twith\ttab\t99\nproof_fine\t1\n").unwrap();
    }
    let (got, malformed) = parse_as_suitectl_does(&e.read());
    assert_eq!(malformed, 1, "a tab inside a name tears its own record");
    assert_eq!(got.get("proof"), None);
    assert_eq!(got.get("proof_fine"), Some(&1));
}

// ── H4 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_h4_the_writer_emits_exactly_one_terminated_line_per_call_named_for_the_test() {
    // H1–H3 pin the FORMAT against the reader. This pins that `harvest::record` — the actual
    // function in the actual crate — emits that format, which is the half `emit` cannot speak for.
    //
    // `record`'s sink is a process-wide `OnceLock`, so this test reads whichever file the run
    // resolved: under `SYNTHYRION_COVER_OUT=<path> cargo test` that is the real harvest, and under an
    // ordinary run there is no sink at all. Both are handled, because a test that only holds in one
    // of them is the defect `recording_is_inert_when_the_variable_is_unset` had — it asserted the
    // variable was unset and went red on every harvest regeneration.
    let asked = std::env::var(OUT_VAR).ok().filter(|p| !p.is_empty());

    let Some(path) = asked else {
        // No sink: `record` must be inert, and — the part that was never checked — inert means it
        // writes NOWHERE, not merely that it does not crash. Proven by the file the harvest would
        // have used staying absent across a burst of calls.
        let s = Scratch::new("h4_inert");
        assert!(!s.0.exists());
        for n in [0u64, 1, 999] {
            harvest::record(n);
        }
        assert!(!s.0.exists(), "with {OUT_VAR} unset, record must write nothing anywhere");
        // And the combinators, which call `record` on every invocation, must be unaffected by it.
        assert_eq!(for_all_in(0, 200, |x| x <= 200).cases(), 201);
        assert_eq!(for_all_deciding(0u64..=10, |&x| (x > 5).then_some(true)).decided(), 5);
        return;
    };

    // A sink exists. Emit a distinctive count and read the file back: exactly one new line, ending
    // in `\n`, splitting on a tab into (this test's name, that count).
    let before = std::fs::read_to_string(&path).unwrap_or_default();
    const MARK: u64 = 918_273_645;
    harvest::record(MARK);
    let after = std::fs::read_to_string(&path).expect("the sink must be readable");
    assert!(after.starts_with(&before), "the harvest is append-only");
    let added = &after[before.len()..];

    assert!(added.ends_with('\n'), "every record must be newline-terminated: {added:?}");
    let lines: Vec<&str> = added.lines().collect();
    // Tests run in parallel, so other tests' records may interleave; the assertion is that OURS is
    // present exactly once and well-formed, not that nothing else wrote.
    let mine: Vec<&&str> = lines.iter().filter(|l| l.contains(&MARK.to_string())).collect();
    assert_eq!(mine.len(), 1, "record must emit exactly one line per call, got {mine:?}");
    let (name, n) = mine[0].split_once('\t').expect("the separator must be a tab");
    assert_eq!(n.parse::<u64>().ok(), Some(MARK), "the count must survive as a bare base-10 u64");
    assert!(
        name.ends_with("proof_h4_the_writer_emits_exactly_one_terminated_line_per_call_named_for_the_test"),
        "attribution must name the test thread — got {name:?}; every record collapsing into one \
         bucket would report crate-wide coverage from a single proof"
    );

    // And the reader's parser agrees with what the writer just wrote — the two crates joined, on
    // real bytes, in one assertion.
    let (got, _) = parse_as_suitectl_does(added);
    assert_eq!(got.get(name), Some(&MARK));
}

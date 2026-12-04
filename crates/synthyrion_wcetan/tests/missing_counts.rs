// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_wcetan missing`: the summary says what it counts and agrees with its own listing (found 2026-11-21: the table said 190 callee rows, the listing printed 314 lines).
//! The summary counts DISTINCT callees (the rows to write); the listing has one line per (callee, calling function) pair; both numbers are shown and named.
//! PLANTS: `plant_wcet_missing_summary_counts_pairs` (the summary counts pairs) and `plant_wcet_missing_interleaves` (a table row lands after the sections): each turns one test RED.

use synthyrion_wcetan::{assemble_missing, Gaps};
use std::collections::{BTreeMap, BTreeSet};

fn gaps() -> Gaps {
    // f1 calls f2 (in-crate); X is missing in BOTH f1 and f2, Y only in f1, Z only in f2: 3 distinct callees, 4 (callee, caller) pairs.
    let mut g = Gaps::default();
    g.edges.insert("f1".into(), BTreeSet::from(["f2".to_string()]));
    g.callees.insert("f1".into(), BTreeSet::from(["X".to_string(), "Y".to_string()]));
    g.callees.insert("f2".into(), BTreeSet::from(["X".to_string(), "Z".to_string()]));
    g.loops = BTreeMap::new();
    g
}

#[test]
fn the_summary_counts_distinct_callees_and_the_listing_counts_pairs() {
    let g = gaps();
    let fns = g.reachable("f1");
    assert_eq!(g.summary_callee_rows(&fns), 3, "the summary is the number of rows to write: X, Y, Z");
    assert_eq!(g.callee_pairs_in(&fns), 4, "the listing has one line per callee and calling function");
}

#[test]
fn the_summary_equals_the_distinct_callees_of_the_listing() {
    let g = gaps();
    let fns = g.reachable("f1");
    let mut listed: BTreeSet<String> = BTreeSet::new();
    for f in &fns {
        for x in g.callees.get(f).into_iter().flatten() {
            listed.insert(x.clone());
        }
    }
    assert_eq!(g.summary_callee_rows(&fns), listed.len(), "a summary that disagrees with its own listing is a measurement that cannot fail");
}

#[test]
fn every_table_row_precedes_the_first_entry_section() {
    let head = "# head\n\n| entry |\n|---|\n";
    let rows = "| e1 |\n| e2 |\n| e3 |\n";
    let sections = "\n## entry e1\n- a\n\n## entry e2\n- b\n\n## entry e3\n- c\n";
    let doc = assemble_missing(head, rows, sections);
    let first_section = doc.find("## entry").expect("a section");
    for r in ["| e1 |", "| e2 |", "| e3 |"] {
        assert!(doc.find(r).expect("a row") < first_section, "the row {r} must come before the first section");
    }
    for r in ["| e1 |", "| e2 |", "| e3 |"] {
        assert_eq!(doc.matches(r).count(), 1, "the row {r} is neither lost nor doubled");
    }
}

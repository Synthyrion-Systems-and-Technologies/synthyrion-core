// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! `synthyrion_font::wrap::plan`: the long NETWORK line wraps instead of being clipped, and a cut is visible.
use synthyrion_font::wrap::{plan, ELLIPSIS, MAX_ROWS};

#[test]
fn short_text_is_one_row_and_empty_text_is_none() {
    let p = plan(10, 60, 3);
    assert_eq!((p.n, p.cut, p.rows[0]), (1, false, (0, 10)));
    assert_eq!(plan(0, 60, 3).n, 0);
}

#[test]
fn text_wraps_into_full_rows_and_a_remainder() {
    let p = plan(130, 60, 3);
    assert_eq!((p.n, p.cut), (3, false));
    assert_eq!(&p.rows[..3], &[(0, 60), (60, 120), (120, 130)]);
}

#[test]
fn exactly_full_rows_are_not_a_cut() {
    let p = plan(180, 60, 3);
    assert_eq!((p.n, p.cut), (3, false));
    assert_eq!(p.rows[2], (120, 180));
}

#[test]
fn text_beyond_the_last_row_is_cut_and_says_so() {
    let p = plan(400, 60, 3);
    assert_eq!((p.n, p.cut), (3, true));
    assert_eq!(p.rows[2], (120, 120 + 60 - ELLIPSIS), "the last row gives up room for the ellipsis");
    // no byte is shown twice and none is skipped before the cut
    assert_eq!((p.rows[0].1, p.rows[1].0, p.rows[1].1, p.rows[2].0), (60, 60, 120, 120));
}

#[test]
fn degenerate_widths_do_not_loop_or_panic() {
    assert_eq!(plan(10, 0, 3).n, 3, "0 columns is treated as 1");
    let p = plan(100, 2, 8);
    assert!(p.n <= MAX_ROWS && p.cut);
    assert_eq!(plan(5, 60, 0).n, 0, "zero rows plans nothing");
    assert!(plan(100, 60, 100).n <= MAX_ROWS, "max_rows is clamped");
}

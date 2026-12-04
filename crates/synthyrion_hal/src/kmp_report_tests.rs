// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Host tests for the `kmp` serial line's section field. Every INCOMPLETE shape is driven through the
//! real `KmpReport::section_walk` and the real `Display`, beside the COMPLETE control, so a formatter
//! that printed `COMPLETE` unconditionally (the pre-2026-09-13 behaviour, in effect) fails here.

use super::*;
use std::string::{String, ToString};

fn report(visited: u32, readable: u32, declared: u32, outside: u32) -> KmpReport {
    KmpReport {
        image_base: 0x1000_0000,
        sections: visited,
        sections_declared: declared,
        sections_readable: readable,
        sections_outside_image: outside,
        nxe: true,
        wp_before: true,
        wp_after: true,
        sweep: UsSweep::default(),
        text: RangeEdit::default(),
        rodata: RangeEdit::default(),
        data: RangeEdit::default(),
    }
}

fn line(r: &KmpReport) -> String {
    r.section_walk().to_string()
}

#[test]
fn a_complete_walk_says_complete_and_names_all_four_numbers() {
    let r = report(5, 5, 5, 0);
    assert!(r.section_walk().is_complete());
    assert_eq!(line(&r), "visited/readable/declared=5/5/5 outside_image=0 COMPLETE");
}

#[test]
fn a_section_table_running_off_the_proved_page_is_incomplete_by_name() {
    let r = report(3, 3, 7, 0);
    assert!(!r.section_walk().is_complete());
    assert_eq!(line(&r), "visited/readable/declared=3/3/7 outside_image=0 INCOMPLETE table-runs-off-page");
}

#[test]
fn a_walk_that_stopped_before_the_readable_entries_is_incomplete_by_name() {
    let r = report(2, 5, 5, 0);
    assert_eq!(line(&r), "visited/readable/declared=2/5/5 outside_image=0 INCOMPLETE walk-stopped-early");
}

#[test]
fn refused_sections_outside_the_image_are_named() {
    let r = report(5, 5, 5, 2);
    assert_eq!(line(&r), "visited/readable/declared=5/5/5 outside_image=2 INCOMPLETE sections-refused");
}

#[test]
fn every_condition_that_holds_is_printed_not_only_the_first() {
    let r = report(1, 3, 7, 1);
    assert_eq!(
        line(&r),
        "visited/readable/declared=1/3/7 outside_image=1 INCOMPLETE table-runs-off-page walk-stopped-early sections-refused"
    );
}

#[test]
fn an_impossible_overrun_is_a_named_counter_defect_never_complete() {
    let r = report(6, 5, 5, 0);
    assert!(!r.section_walk().is_complete());
    assert_eq!(line(&r), "visited/readable/declared=6/5/5 outside_image=0 INCOMPLETE counter-overran");
    let r = report(9, 9, 8, 0);
    assert_eq!(line(&r), "visited/readable/declared=9/9/8 outside_image=0 INCOMPLETE counter-overran");
}

#[test]
fn an_image_with_no_sections_is_complete_only_when_it_declares_none() {
    assert_eq!(line(&report(0, 0, 0, 0)), "visited/readable/declared=0/0/0 outside_image=0 COMPLETE");
    assert_eq!(line(&report(0, 0, 1, 0)), "visited/readable/declared=0/0/1 outside_image=0 INCOMPLETE table-runs-off-page");
}

#[test]
fn the_extremes_format_without_wrapping() {
    let r = report(u32::MAX, u32::MAX, u32::MAX, u32::MAX);
    assert_eq!(
        line(&r),
        "visited/readable/declared=4294967295/4294967295/4294967295 outside_image=4294967295 INCOMPLETE sections-refused"
    );
}

#[test]
fn section_walk_reads_each_counter_from_its_own_field() {
    // Four distinct values, so a swapped field cannot pass by coincidence.
    let w = report(11, 22, 33, 44).section_walk();
    assert_eq!(w, SectionWalk { visited: 11, readable: 22, declared: 33, outside_image: 44 });
}

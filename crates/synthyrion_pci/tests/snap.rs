// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DESKTOP-NIC-REGRESSION-1: the snapshot table's verdict, driven both ways. The kernel prints these sentences on the "no NIC" screen, so a wrong one would send the
//! investigation to the wrong boot step: every shape of table has a test, and the planted analyzer faults below are convicted by name.
#![forbid(unsafe_code)]
use synthyrion_pci::snap::*;

fn table(rows: &[(&str, u32)]) -> String {
    rows.iter()
        .enumerate()
        .map(|(i, (l, n))| format!("S{:02} {:<11} RTK={} |1:00/05/05 c0007 b0000 l0040/1011 D0 id00000000\r\n", i, l, n))
        .collect()
}

#[test]
fn a_row_is_parsed_and_noise_is_not() {
    let r = parse_row("S03 fb_init    RTK=1 |1:00/05/05 c0007").unwrap();
    assert_eq!((r.step, r.label, r.rtk), (3, "fb_init", 1));
    assert_eq!(parse_row("S12 no_nic_rpt RTK=0").unwrap().rtk, 0);
    for bad in ["", "hello", "S RTK=1", "Sxx a RTK=1", "S01 a RTK=", "S01 a RTX=1", "NIC-SNAPSHOTS (S<n> step"] {
        assert!(parse_row(bad).is_none(), "{bad:?}");
    }
}

#[test]
fn gone_at_the_very_first_row_means_the_firmware_handed_over_no_device() {
    let t = table(&[("entry", 0), ("regionmap", 0), ("reswd", 0), ("net_start", 0)]);
    assert_eq!(verdict(&t), Verdict::AbsentFromTheStart { first: "entry" });
    assert!(verdict(&t).sentence().contains("ALREADY ABSENT"));
}

#[test]
fn the_first_step_after_which_it_disappears_is_named() {
    let t = table(&[("entry", 1), ("regionmap", 1), ("reswd", 1), ("fb_init", 0), ("kernel_boot", 0), ("net_start", 0)]);
    assert_eq!(verdict(&t), Verdict::LostBetween { before: "reswd", after: "fb_init" });
    let s = verdict(&t).sentence();
    assert!(s.contains("after reswd") && s.contains("GONE after fb_init"), "{s}");
}

#[test]
fn a_device_present_throughout_is_reported_so() {
    let t = table(&[("entry", 1), ("reswd", 1), ("net_start", 1)]);
    assert_eq!(verdict(&t), Verdict::PresentThroughout);
}

#[test]
fn a_device_that_appears_late_was_not_removed() {
    let t = table(&[("entry", 0), ("reswd", 0), ("gui", 1), ("net_start", 1)]);
    assert_eq!(verdict(&t), Verdict::AppearedAt { at: "gui" });
}

#[test]
fn a_flap_is_not_a_removal() {
    let t = table(&[("entry", 1), ("reswd", 0), ("gui", 1)]);
    assert_eq!(verdict(&t), Verdict::Flapped { after: "reswd", back_at: "gui" });
}

#[test]
fn only_the_first_drop_counts_when_it_drops_again() {
    let t = table(&[("entry", 1), ("a", 0), ("b", 1), ("c", 0)]);
    assert_eq!(verdict(&t), Verdict::Flapped { after: "a", back_at: "b" });
}

#[test]
fn an_empty_or_noise_only_table_has_no_verdict() {
    assert_eq!(verdict(""), Verdict::Empty);
    assert_eq!(verdict("NIC-SNAPSHOTS header\nnothing here\n"), Verdict::Empty);
}

#[test]
fn rows_with_the_ports_detail_after_the_count_still_parse() {
    // the real row carries the 15.x port detail after RTK=
    let r = parse_row("S04 pre_boot    RTK=2 |1:00/05/05 c0007 b0000 l0040/1011 D0 id816810ec |3:00/07/07 c0007 b0000 l0040/1011 D0 id816810ec").unwrap();
    assert_eq!(r.rtk, 2);
}

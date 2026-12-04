// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! G-TSC step 2d HOST tests: parsing the probe guest's one output line `T r=<8 hex> m=<16 hex> d=<8 hex>` (the guest prints upper-case hex digits; the line ends with a newline).
//! The scene feeds the verdict ONLY what this parser accepts: anything else is None and the scene fails. Run: `cargo test -p synthyrion_vmhost --test tsc_probe_parse`.
use synthyrion_vmhost::timemodel::parse_tsc_probe_line;

#[test]
fn the_guests_line_parses_to_its_three_numbers() {
    // pairs = 20000 = 0x4E20; least delta = 2000 = 0x7D0; nonzero deltas = 20000
    assert_eq!(parse_tsc_probe_line(b"T r=00004E20 m=00000000000007D0 d=00004E20\n"), Some((20_000, 2_000, 20_000)));
    // lower-case digits are the same numbers
    assert_eq!(parse_tsc_probe_line(b"T r=00004e20 m=00000000000007d0 d=00004e20\n"), Some((20_000, 2_000, 20_000)));
    // a native control: a small least delta, and the all-ones "no nonzero delta seen" value survives intact
    assert_eq!(parse_tsc_probe_line(b"T r=00004E20 m=000000000000001C d=00004E1F\n"), Some((20_000, 28, 19_999)));
    assert_eq!(parse_tsc_probe_line(b"T r=00004E20 m=FFFFFFFFFFFFFFFF d=00000000\n"), Some((20_000, u64::MAX, 0)));
}

#[test]
fn a_line_that_is_not_exactly_the_format_is_refused() {
    assert_eq!(parse_tsc_probe_line(b""), None);
    assert_eq!(parse_tsc_probe_line(b"T r=00004E20 m=00000000000007D0\n"), None, "a missing field");
    assert_eq!(parse_tsc_probe_line(b"T r=4E20 m=00000000000007D0 d=00004E20\n"), None, "a short field");
    assert_eq!(parse_tsc_probe_line(b"T r=00004E20 m=00000000000007D0 d=00004E20 x=1\n"), None, "an extra field");
    assert_eq!(parse_tsc_probe_line(b"X r=00004E20 m=00000000000007D0 d=00004E20\n"), None, "the wrong tag");
    assert_eq!(parse_tsc_probe_line(b"T r=0000GE20 m=00000000000007D0 d=00004E20\n"), None, "a non-hex digit");
    assert_eq!(parse_tsc_probe_line(b"T d=00004E20 m=00000000000007D0 r=00004E20\n"), None, "fields out of order");
}

#[test]
fn every_parse_outcome_is_reachable_so_a_constant_answer_cannot_pass() {
    let some = parse_tsc_probe_line(b"T r=00000001 m=0000000000000002 d=00000003\n");
    assert_eq!(some, Some((1, 2, 3)));
    assert_ne!(some, parse_tsc_probe_line(b"nonsense"));
}

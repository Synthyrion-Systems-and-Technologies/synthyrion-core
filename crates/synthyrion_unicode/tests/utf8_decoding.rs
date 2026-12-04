// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use synthyrion_unicode::{nfc, nfd, nfkd, nfkc};
use std::str;

#[test]
fn test_overlong_encoding() {
    // Fault injection: C0 80 is an overlong encoding for U+0000
    let input = vec![0xC0, 0x80];
    let result = str::from_utf8(&input);
    assert!(result.is_err());
}

#[test]
fn test_surrogate_half() {
    // Fault injection: ED A0 80 is a surrogate half
    let input = vec![0xED, 0xA0, 0x80];
    let result = str::from_utf8(&input);
    assert!(result.is_err());
}

#[test]
fn test_truncated_sequence() {
    // Fault injection: E2 82 is a truncated sequence
    let input = vec![0xE2, 0x82];
    let result = str::from_utf8(&input);
    assert!(result.is_err());
}

#[test]
fn test_u20ac_decodes() {
    // Expected input: E2 82 AC
    let input = vec![0xE2, 0x82, 0xAC];
    let input_str = str::from_utf8(&input).unwrap().to_string();
    assert_eq!(nfc(&input_str), "€");
    assert_eq!(nfd(&input_str), "€");
    assert_eq!(nfkd(&input_str), "€");
    assert_eq!(nfkc(&input_str), "€");
}

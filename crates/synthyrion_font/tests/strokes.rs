// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! The scalable face's data (`synthyrion_font::strokes`): every printable ASCII byte has a drawing, every drawing is well-formed and inside the
//! design grid, no two bytes share a drawing, and the unknown stays blank. Each test names the table edit that would break it.

use synthyrion_font::strokes::{advance, covers, glyph, right_edge, strokes, ASCENT, DESCENT, MAX_X, SPACE_ADVANCE};

fn points(b: u8) -> Vec<(i32, i32)> {
    strokes(b).flat_map(|s| s.collect::<Vec<_>>()).collect()
}

#[test]
fn every_printable_ascii_byte_but_space_has_a_drawing() {
    for b in 0x21u8..=0x7E {
        assert!(covers(b), "{:?} has no strokes", b as char); // convicted by deleting any table row
    }
    assert!(!covers(b' '), "space draws nothing");
}

#[test]
fn every_point_parses_and_lies_inside_the_design_grid() {
    for b in 0x21u8..=0x7E {
        let spec = glyph(b);
        let tokens = spec.split(['|', ' ']).filter(|t| !t.is_empty()).count();
        assert_eq!(points(b).len(), tokens, "{:?}: a token failed to parse (a typo like `3;4` would vanish silently)", b as char);
        for (x, y) in points(b) {
            assert!((0..=MAX_X).contains(&x), "{:?}: x {x} outside 0..={MAX_X}", b as char);
            assert!((-DESCENT..=ASCENT).contains(&y), "{:?}: y {y} outside the line", b as char);
        }
    }
}

#[test]
fn no_two_bytes_share_a_drawing() {
    for a in 0x21u8..=0x7E {
        for b in (a + 1)..=0x7E {
            assert_ne!(glyph(a), glyph(b), "{:?} and {:?} are drawn identically", a as char, b as char);
        }
    }
}

#[test]
fn capitals_and_digits_stand_on_the_baseline_and_reach_the_cap_height() {
    for b in (b'A'..=b'Z').chain(b'0'..=b'9') {
        let ys: Vec<i32> = points(b).iter().map(|p| p.1).collect();
        assert_eq!(*ys.iter().min().unwrap(), 0, "{:?} baseline", b as char);
        assert_eq!(*ys.iter().max().unwrap(), ASCENT, "{:?} cap height", b as char);
    }
}

#[test]
fn lower_case_sits_at_the_x_height_and_only_the_descenders_go_below_the_baseline() {
    let descenders = b"gjpqy";
    let tall = b"bdfhijklt";
    for b in b'a'..=b'z' {
        let ys: Vec<i32> = points(b).iter().map(|p| p.1).collect();
        let (lo, hi) = (*ys.iter().min().unwrap(), *ys.iter().max().unwrap());
        assert_eq!(lo < 0, descenders.contains(&b), "{:?}: descender rule (lo {lo})", b as char);
        assert_eq!(hi, if tall.contains(&b) { ASCENT } else { 6 }, "{:?}: x-height / ascender (hi {hi})", b as char);
    }
}

#[test]
fn unknown_bytes_draw_nothing_and_advance_like_a_space() {
    for b in [0u8, 1, 0x1F, 0x7F, 0x80, 0xFF] {
        assert!(!covers(b));
        assert_eq!(advance(b), SPACE_ADVANCE);
    }
    assert_eq!(advance(b' '), SPACE_ADVANCE);
}

#[test]
fn the_advance_is_the_right_edge_plus_the_gap_so_narrow_letters_take_less_room() {
    assert_eq!(advance(b'i'), right_edge(b'i') + 3);
    assert!(advance(b'i') < advance(b'm'), "i is narrower than m");
    assert!(advance(b'.') < advance(b'W'));
}

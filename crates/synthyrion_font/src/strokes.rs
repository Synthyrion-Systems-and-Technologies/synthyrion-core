// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The **scalable face**: every printable ASCII character as a few centre-line strokes on a fixed design grid, so a renderer can draw
//! the same letter at ANY pixel size with anti-aliased, resolution-independent edges (`synthyrion_paint::vtext`). OS-GUI Phase 2, lane
//! SALVAGE-KERN, 2026-10-02.
//!
//! First-party and from first principles: these strokes were drawn for this table (letter *shapes* are facts about the Latin alphabet, not
//! anybody's expression), not converted from any font file.
//!
//! # The grid
//!
//! `x` runs `0..=6` left to right, `y` runs up from the BASELINE: capitals and digits are `0..=9` tall, lower-case bowls `0..=6`
//! (the x-height), ascenders reach `9`, descenders drop to `-3`. One design unit is `px / 12` pixels at a line height of `px` (9 above the
//! baseline + 3 below), so everything scales together and glyph proportions never change.
//!
//! A glyph is a `|`-separated list of strokes; a stroke is a space-separated list of `x,y` points joined by straight segments. A single
//! point is a dot. An unknown byte has NO strokes and the advance of a space — it draws as nothing, never as some other letter (the same
//! promise the bitmap face makes).

/// Units above the baseline that the face occupies (cap height / ascender).
pub const ASCENT: i32 = 9;
/// Units below the baseline (descenders).
pub const DESCENT: i32 = 3;
/// Line height in design units.
pub const LINE_UNITS: i32 = ASCENT + DESCENT;
/// Widest glyph extent in design units.
pub const MAX_X: i32 = 6;
/// Advance of a space, in units.
pub const SPACE_ADVANCE: i32 = 5;
/// Gap left after a glyph's right-most stroke, in units.
pub const SIDE_GAP: i32 = 3;

/// The stroke specification of byte `b` ("" for space and for any byte the face does not cover).
pub fn glyph(b: u8) -> &'static str {
    match b {
        b'A' => "0,0 3,9 6,0|1,3 5,3",
        b'B' => "0,0 0,9 4,9 6,8 6,6 4,5 0,5|4,5 6,4 6,1 4,0 0,0",
        b'C' => "6,7 5,9 3,9 1,8 0,6 0,3 1,1 3,0 5,0 6,2",
        b'D' => "0,0 0,9 3,9 5,8 6,6 6,3 5,1 3,0 0,0",
        b'E' => "6,9 0,9 0,0 6,0|0,5 4,5",
        b'F' => "6,9 0,9 0,0|0,5 4,5",
        b'G' => "6,7 5,9 3,9 1,8 0,6 0,3 1,1 3,0 5,0 6,1 6,4 3,4",
        b'H' => "0,0 0,9|6,0 6,9|0,5 6,5",
        b'I' => "1,9 5,9|3,9 3,0|1,0 5,0",
        b'J' => "5,9 5,2 4,0 2,0 1,1 0,3",
        b'K' => "0,0 0,9|6,9 0,4|2,5 6,0",
        b'L' => "0,9 0,0 6,0",
        b'M' => "0,0 0,9 3,4 6,9 6,0",
        b'N' => "0,0 0,9 6,0 6,9",
        b'O' => "1,1 0,3 0,6 1,8 3,9 5,8 6,6 6,3 5,1 3,0 1,1",
        b'P' => "0,0 0,9 4,9 6,8 6,6 4,5 0,5",
        b'Q' => "1,1 0,3 0,6 1,8 3,9 5,8 6,6 6,3 5,1 3,0 1,1|4,2 6,0",
        b'R' => "0,0 0,9 4,9 6,8 6,6 4,5 0,5|3,5 6,0",
        b'S' => "6,8 5,9 2,9 0,8 0,6 1,5 5,4 6,3 6,1 5,0 2,0 0,1",
        b'T' => "0,9 6,9|3,9 3,0",
        b'U' => "0,9 0,2 1,0 5,0 6,2 6,9",
        b'V' => "0,9 3,0 6,9",
        b'W' => "0,9 1,0 3,5 5,0 6,9",
        b'X' => "0,9 6,0|0,0 6,9",
        b'Y' => "0,9 3,4 6,9|3,4 3,0",
        b'Z' => "0,9 6,9 0,0 6,0",
        b'a' => "6,6 6,0|6,5 4,6 2,6 0,4 0,2 2,0 4,0 6,1",
        b'b' => "0,9 0,0|0,5 2,6 4,6 6,4 6,2 4,0 2,0 0,1",
        b'c' => "6,5 4,6 2,6 0,4 0,2 2,0 4,0 6,1",
        b'd' => "6,9 6,0|6,5 4,6 2,6 0,4 0,2 2,0 4,0 6,1",
        b'e' => "0,3 6,3 6,4 4,6 2,6 0,4 0,2 2,0 4,0 6,1",
        b'f' => "6,8 5,9 4,9 3,8 3,0|1,6 5,6",
        b'g' => "6,6 6,-2 5,-3 2,-3 1,-2|6,5 4,6 2,6 0,4 0,2 2,0 4,0 6,1",
        b'h' => "0,9 0,0|0,4 2,6 4,6 6,4 6,0",
        b'i' => "2,6 3,6 3,0|3,8 3,9",
        b'j' => "4,6 4,-2 3,-3 1,-3|4,8 4,9",
        b'k' => "0,9 0,0|5,6 0,2|2,3 5,0",
        b'l' => "2,9 3,9 3,0",
        b'm' => "0,6 0,0|0,4 1,6 2,6 3,4 3,0|3,4 4,6 5,6 6,4 6,0",
        b'n' => "0,6 0,0|0,4 2,6 4,6 6,4 6,0",
        b'o' => "2,0 0,2 0,4 2,6 4,6 6,4 6,2 4,0 2,0",
        b'p' => "0,6 0,-3|0,5 2,6 4,6 6,4 6,2 4,0 2,0 0,1",
        b'q' => "6,6 6,-3|6,5 4,6 2,6 0,4 0,2 2,0 4,0 6,1",
        b'r' => "0,6 0,0|0,4 2,6 4,6 5,5",
        b's' => "6,5 5,6 1,6 0,5 0,4 1,3 5,3 6,2 6,1 5,0 1,0 0,1",
        b't' => "3,9 3,1 4,0 5,0|1,6 5,6",
        b'u' => "0,6 0,2 2,0 4,0 6,2|6,6 6,0",
        b'v' => "0,6 3,0 6,6",
        b'w' => "0,6 1,0 3,4 5,0 6,6",
        b'x' => "0,6 6,0|0,0 6,6",
        b'y' => "0,6 3,0|6,6 3,0 1,-3",
        b'z' => "0,6 6,6 0,0 6,0",
        b'0' => "1,1 0,3 0,6 1,8 3,9 5,8 6,6 6,3 5,1 3,0 1,1|1,2 5,7",
        b'1' => "1,7 3,9 3,0|1,0 5,0",
        b'2' => "0,7 1,9 4,9 6,7 6,5 0,0 6,0",
        b'3' => "0,8 2,9 4,9 6,8 6,6 4,5 2,5|4,5 6,4 6,1 4,0 2,0 0,1",
        b'4' => "5,0 5,9 0,3 6,3",
        b'5' => "6,9 1,9 0,5 3,6 5,5 6,3 6,2 5,0 3,0 0,1",
        b'6' => "5,9 2,9 0,6 0,2 1,0 4,0 6,2 6,3 4,5 1,5 0,4",
        b'7' => "0,9 6,9 2,0",
        b'8' => "3,5 1,6 1,8 3,9 4,9 6,8 6,6 4,5 3,5 1,4 0,3 0,1 2,0 4,0 6,1 6,3 4,5",
        b'9' => "1,0 4,0 6,3 6,7 4,9 2,9 0,7 0,6 2,4 5,4 6,5",
        b'.' => "3,0 3,1",
        b',' => "3,1 3,0 2,-2",
        b':' => "3,0 3,1|3,5 3,6",
        b';' => "3,1 3,0 2,-2|3,5 3,6",
        b'!' => "3,9 3,3|3,0 3,1",
        b'?' => "0,7 1,9 4,9 6,7 6,5 3,3 3,2|3,0 3,1",
        b'-' => "1,4 5,4",
        b'_' => "0,-1 6,-1",
        b'+' => "1,4 5,4|3,2 3,6",
        b'=' => "1,3 5,3|1,5 5,5",
        b'/' => "0,0 6,9",
        b'\\' => "0,9 6,0",
        b'(' => "4,9 2,7 2,2 4,0",
        b')' => "2,9 4,7 4,2 2,0",
        b'[' => "4,9 2,9 2,0 4,0",
        b']' => "2,9 4,9 4,0 2,0",
        b'{' => "5,9 3,8 3,5 1,4 3,3 3,1 5,0",
        b'}' => "1,9 3,8 3,5 5,4 3,3 3,1 1,0",
        b'<' => "5,7 1,4 5,1",
        b'>' => "1,7 5,4 1,1",
        b'*' => "3,8 3,2|0,6 6,4|0,4 6,6",
        b'%' => "0,0 6,9|1,9 0,8 0,7 1,6 2,7 2,8 1,9|5,3 4,2 4,1 5,0 6,1 6,2 5,3",
        b'#' => "2,9 1,0|5,9 4,0|0,6 6,6|0,3 6,3",
        b'@' => "5,3 5,5 3,6 2,5 2,3 3,2 5,3 6,4 6,6 5,8 3,9 1,8 0,6 0,3 1,1 3,0 5,1",
        b'&' => "6,0 2,5 2,7 3,9 4,7 0,2 0,1 1,0 3,0 6,4",
        b'$' => "6,7 5,8 1,8 0,7 0,6 1,5 5,4 6,3 6,2 5,1 1,1 0,2|3,9 3,0",
        b'"' => "2,9 2,7|4,9 4,7",
        b'\'' => "3,9 3,7",
        b'`' => "2,9 4,7",
        b'|' => "3,9 3,-3",
        b'^' => "1,5 3,9 5,5",
        b'~' => "0,3 1,4 2,4 4,3 5,3 6,4",
        _ => "",
    }
}

/// Is `b` a byte this face draws something for (space and the unknown bytes are not).
pub fn covers(b: u8) -> bool {
    !glyph(b).is_empty()
}

/// The strokes of `b`: each stroke an iterator of `(x, y)` design-unit points.
pub fn strokes(b: u8) -> impl Iterator<Item = impl Iterator<Item = (i32, i32)>> {
    glyph(b).split('|').filter(|s| !s.is_empty()).map(|s| {
        s.split(' ').filter_map(|p| {
            let (x, y) = p.split_once(',')?;
            Some((x.parse::<i32>().ok()?, y.parse::<i32>().ok()?))
        })
    })
}

/// The right-most design-unit x of any stroke of `b` (0 for a blank).
pub fn right_edge(b: u8) -> i32 {
    strokes(b).flatten().map(|(x, _)| x).max().unwrap_or(0)
}

/// How far the pen advances after `b`, in design units: the glyph's right edge plus [`SIDE_GAP`]; a space (or an unknown byte) is
/// [`SPACE_ADVANCE`].
pub fn advance(b: u8) -> i32 {
    if covers(b) {
        right_edge(b) + SIDE_GAP
    } else {
        SPACE_ADVANCE
    }
}

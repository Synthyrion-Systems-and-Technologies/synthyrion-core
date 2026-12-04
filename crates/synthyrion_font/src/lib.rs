// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS bitmap font model (`synthyrion_font`).
//!
//! The safe *data model* half of "MAKE IT VISUAL" text rendering, in the same split as [`drv_console`]:
//! this crate is pure glyph lookup over fixed arrays — no `alloc`, no external deps, no `unsafe`
//! (`#![forbid(unsafe_code)]`). The `unsafe` framebuffer MMIO write that actually lights pixels lives in
//! `boot_uefi`'s GOP blitter, not here.
//!
//! Each glyph is a 5x7 monospace bitmap: enough to read short status lines (`SYNTHYRION OS: 58/58 OK (100%)`)
//! at small scale on a real framebuffer without needing a font file, a parser, or `alloc`. The covered set
//! was originally kernel-status-only (digits, uppercase, `:.-%/()`); it then took **lowercase a-z** and
//! common punctuation (`, ! ? ' " ; + = _ #`) so the browser could render real web text; it now also
//! carries the programming set (`[ ] { } | \ * @ $ & ^ ~`) that source code and the editor are made of.
//!
//! **Baseline (2026-09-07):** the four descender letters `g p q y` had their bowls pushed up to row 1
//! so the tail could use row 6. That put them a full row above every other x-height letter, and at
//! 5x7 a raised bowl reads as a different character entirely — `design.md` rendered as `desi9n.md` in
//! a window that was supposed to be showing a filename. It was caught by *looking at a rendered
//! desktop frame*, not by reading the table. They now all start on row 2 like every other x-height
//! letter, with the tail in rows 5-6, and `every_x_height_lowercase_letter_starts_on_the_same_row`
//! holds the whole alphabet to it — split into an x-height list and a tall/dotted list whose union is
//! checked to be exactly `a-z`, so a new glyph cannot be exempt by omission.
//!
//! Unsupported bytes still draw as a blank cell (see [`glyph`]) rather than a "missing glyph"
//! placeholder. That is the guarantee this crate actually makes, and it is the stronger one: a byte the
//! font does not know renders as **nothing**, never as some other character. At 5x7 the danger is not
//! the missing glyph — it is the confusable one, which is why `(`, `[` and `{` are held apart by test
//! and why `\` is checked to be the exact mirror of `/`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

pub mod strokes;

/// Wrapping a long status line over a few rows instead of clipping it (pure, no alloc).
pub mod wrap;

/// Columns per glyph.
pub const GLYPH_WIDTH: usize = 5;
/// Rows per glyph.
pub const GLYPH_HEIGHT: usize = 7;

/// One glyph: `GLYPH_HEIGHT` rows, each the low `GLYPH_WIDTH` bits of a byte. Bit `GLYPH_WIDTH - 1`
/// (`0b10000`, leftmost) is column 0; bit 0 (`0b00001`, rightmost) is column `GLYPH_WIDTH - 1`.
pub type Glyph = [u8; GLYPH_HEIGHT];

/// An all-off glyph — what unsupported characters and out-of-bounds columns draw as.
const BLANK: Glyph = [0; GLYPH_HEIGHT];

/// Look up the 5x7 bitmap for `ch`. Characters outside the covered set return [`BLANK`] rather than a
/// placeholder glyph, so "nothing was drawn" is always distinguishable from "something was drawn
/// wrong". Covered: space, `0-9`, `A-Z`, `a-z`, and ``:.-%/(),!?'";+=_#<>[]{}|\*@$&^~``.
pub fn glyph(ch: u8) -> Glyph {
    match ch {
        b'0' => [0b01110, 0b10001, 0b10011, 0b10101, 0b11001, 0b10001, 0b01110],
        b'1' => [0b00100, 0b01100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110],
        b'2' => [0b01110, 0b10001, 0b00001, 0b00010, 0b00100, 0b01000, 0b11111],
        b'3' => [0b01110, 0b10001, 0b00001, 0b00110, 0b00001, 0b10001, 0b01110],
        b'4' => [0b00010, 0b00110, 0b01010, 0b10010, 0b11111, 0b00010, 0b00010],
        b'5' => [0b11111, 0b10000, 0b10000, 0b11110, 0b00001, 0b10001, 0b01110],
        b'6' => [0b00110, 0b01000, 0b10000, 0b11110, 0b10001, 0b10001, 0b01110],
        b'7' => [0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b01000, 0b01000],
        b'8' => [0b01110, 0b10001, 0b10001, 0b01110, 0b10001, 0b10001, 0b01110],
        b'9' => [0b01110, 0b10001, 0b10001, 0b01111, 0b00001, 0b00010, 0b01100],
        b'A' => [0b00100, 0b01010, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001],
        b'B' => [0b11110, 0b10001, 0b10001, 0b11110, 0b10001, 0b10001, 0b11110],
        b'C' => [0b01110, 0b10001, 0b10000, 0b10000, 0b10000, 0b10001, 0b01110],
        b'D' => [0b11110, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b11110],
        b'E' => [0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b11111],
        b'F' => [0b11111, 0b10000, 0b10000, 0b11110, 0b10000, 0b10000, 0b10000],
        b'G' => [0b01110, 0b10001, 0b10000, 0b10111, 0b10001, 0b10001, 0b01110],
        b'H' => [0b10001, 0b10001, 0b10001, 0b11111, 0b10001, 0b10001, 0b10001],
        b'I' => [0b01110, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110],
        b'J' => [0b00001, 0b00001, 0b00001, 0b00001, 0b10001, 0b10001, 0b01110],
        b'K' => [0b10001, 0b10010, 0b10100, 0b11000, 0b10100, 0b10010, 0b10001],
        b'L' => [0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b10000, 0b11111],
        b'M' => [0b10001, 0b11011, 0b10101, 0b10001, 0b10001, 0b10001, 0b10001],
        b'N' => [0b10001, 0b11001, 0b10101, 0b10011, 0b10001, 0b10001, 0b10001],
        b'O' => [0b01110, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110],
        b'P' => [0b11110, 0b10001, 0b10001, 0b11110, 0b10000, 0b10000, 0b10000],
        b'Q' => [0b01110, 0b10001, 0b10001, 0b10001, 0b10101, 0b10010, 0b01101],
        b'R' => [0b11110, 0b10001, 0b10001, 0b11110, 0b10100, 0b10010, 0b10001],
        b'S' => [0b01111, 0b10000, 0b10000, 0b01110, 0b00001, 0b00001, 0b11110],
        b'T' => [0b11111, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100],
        b'U' => [0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01110],
        b'V' => [0b10001, 0b10001, 0b10001, 0b10001, 0b10001, 0b01010, 0b00100],
        b'W' => [0b10001, 0b10001, 0b10001, 0b10101, 0b10101, 0b11011, 0b10001],
        b'X' => [0b10001, 0b01010, 0b00100, 0b00100, 0b00100, 0b01010, 0b10001],
        b'Y' => [0b10001, 0b01010, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100],
        b'Z' => [0b11111, 0b00001, 0b00010, 0b00100, 0b01000, 0b10000, 0b11111],
        b':' => [0b00000, 0b00100, 0b00000, 0b00000, 0b00000, 0b00100, 0b00000],
        b'.' => [0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b00100, 0b00000],
        b'-' => [0b00000, 0b00000, 0b00000, 0b11111, 0b00000, 0b00000, 0b00000],
        b'%' => [0b10001, 0b00010, 0b00100, 0b00100, 0b01000, 0b10000, 0b10001],
        b'/' => [0b00001, 0b00010, 0b00100, 0b00100, 0b01000, 0b10000, 0b10000],
        b'(' => [0b00010, 0b00100, 0b01000, 0b01000, 0b01000, 0b00100, 0b00010],
        b')' => [0b01000, 0b00100, 0b00010, 0b00010, 0b00010, 0b00100, 0b01000],
        b'a' => [0b00000, 0b00000, 0b01110, 0b00001, 0b01111, 0b10001, 0b01111],
        b'b' => [0b10000, 0b10000, 0b10110, 0b11001, 0b10001, 0b10001, 0b11110],
        b'c' => [0b00000, 0b00000, 0b01110, 0b10000, 0b10000, 0b10001, 0b01110],
        b'd' => [0b00001, 0b00001, 0b01101, 0b10011, 0b10001, 0b10001, 0b01111],
        b'e' => [0b00000, 0b00000, 0b01110, 0b10001, 0b11111, 0b10000, 0b01110],
        b'f' => [0b00110, 0b01001, 0b01000, 0b11100, 0b01000, 0b01000, 0b01000],
        b'g' => [0b00000, 0b00000, 0b01111, 0b10001, 0b01111, 0b00001, 0b01110],
        b'h' => [0b10000, 0b10000, 0b10110, 0b11001, 0b10001, 0b10001, 0b10001],
        b'i' => [0b00100, 0b00000, 0b01100, 0b00100, 0b00100, 0b00100, 0b01110],
        b'j' => [0b00010, 0b00000, 0b00110, 0b00010, 0b00010, 0b10010, 0b01100],
        b'k' => [0b10000, 0b10000, 0b10010, 0b10100, 0b11000, 0b10100, 0b10010],
        b'l' => [0b01100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b01110],
        b'm' => [0b00000, 0b00000, 0b11010, 0b10101, 0b10101, 0b10001, 0b10001],
        b'n' => [0b00000, 0b00000, 0b10110, 0b11001, 0b10001, 0b10001, 0b10001],
        b'o' => [0b00000, 0b00000, 0b01110, 0b10001, 0b10001, 0b10001, 0b01110],
        b'p' => [0b00000, 0b00000, 0b11110, 0b10001, 0b11110, 0b10000, 0b10000],
        b'q' => [0b00000, 0b00000, 0b01111, 0b10001, 0b01111, 0b00001, 0b00011],
        b'r' => [0b00000, 0b00000, 0b10110, 0b11001, 0b10000, 0b10000, 0b10000],
        b's' => [0b00000, 0b00000, 0b01111, 0b10000, 0b01110, 0b00001, 0b11110],
        b't' => [0b01000, 0b01000, 0b11100, 0b01000, 0b01000, 0b01001, 0b00110],
        b'u' => [0b00000, 0b00000, 0b10001, 0b10001, 0b10001, 0b10011, 0b01101],
        b'v' => [0b00000, 0b00000, 0b10001, 0b10001, 0b10001, 0b01010, 0b00100],
        b'w' => [0b00000, 0b00000, 0b10001, 0b10001, 0b10101, 0b10101, 0b01010],
        b'x' => [0b00000, 0b00000, 0b10001, 0b01010, 0b00100, 0b01010, 0b10001],
        b'y' => [0b00000, 0b00000, 0b10001, 0b10001, 0b01111, 0b00001, 0b01110],
        b'z' => [0b00000, 0b00000, 0b11111, 0b00010, 0b00100, 0b01000, 0b11111],
        b',' => [0b00000, 0b00000, 0b00000, 0b00000, 0b00100, 0b00100, 0b01000],
        b'!' => [0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00000, 0b00100],
        b'?' => [0b01110, 0b10001, 0b00001, 0b00010, 0b00100, 0b00000, 0b00100],
        b'\'' => [0b00100, 0b00100, 0b01000, 0b00000, 0b00000, 0b00000, 0b00000],
        b'"' => [0b01010, 0b01010, 0b01010, 0b00000, 0b00000, 0b00000, 0b00000],
        b';' => [0b00000, 0b00100, 0b00000, 0b00000, 0b00100, 0b00100, 0b01000],
        b'+' => [0b00000, 0b00100, 0b00100, 0b11111, 0b00100, 0b00100, 0b00000],
        b'=' => [0b00000, 0b00000, 0b11111, 0b00000, 0b11111, 0b00000, 0b00000],
        b'_' => [0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b00000, 0b11111],
        b'#' => [0b01010, 0b01010, 0b11111, 0b01010, 0b11111, 0b01010, 0b01010],
        b'>' => [0b01000, 0b00100, 0b00010, 0b00001, 0b00010, 0b00100, 0b01000],
        b'<' => [0b00010, 0b00100, 0b01000, 0b10000, 0b01000, 0b00100, 0b00010],
        // --- brackets, braces and the remaining programming punctuation --------------------------
        // Added for the editor, whose output is mostly these. At 5x7 the risk is not a missing glyph
        // but a CONFUSABLE one: `(`, `[` and `{` differ by two pixels each, and a reader who cannot
        // tell them apart is worse off than one who sees a blank and knows something is missing. So
        // the round bracket stays curved, the square bracket gets full top and bottom bars, and the
        // brace gets a middle nub — and `brackets_are_mutually_distinct` holds them apart.
        b'[' => [0b01110, 0b01000, 0b01000, 0b01000, 0b01000, 0b01000, 0b01110],
        b']' => [0b01110, 0b00010, 0b00010, 0b00010, 0b00010, 0b00010, 0b01110],
        b'{' => [0b00110, 0b01000, 0b01000, 0b11000, 0b01000, 0b01000, 0b00110],
        b'}' => [0b01100, 0b00010, 0b00010, 0b00011, 0b00010, 0b00010, 0b01100],
        b'|' => [0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100, 0b00100],
        // The exact mirror of '/', so a path separator is never mistaken for its opposite.
        b'\\' => [0b10000, 0b01000, 0b00100, 0b00100, 0b00010, 0b00001, 0b00001],
        b'*' => [0b00000, 0b00100, 0b10101, 0b01110, 0b10101, 0b00100, 0b00000],
        b'@' => [0b01110, 0b10001, 0b10111, 0b10101, 0b10110, 0b10000, 0b01110],
        b'$' => [0b00100, 0b01111, 0b10100, 0b01110, 0b00101, 0b11110, 0b00100],
        b'&' => [0b01100, 0b10010, 0b10100, 0b01000, 0b10101, 0b10010, 0b01101],
        b'^' => [0b00100, 0b01010, 0b10001, 0b00000, 0b00000, 0b00000, 0b00000],
        b'~' => [0b00000, 0b00000, 0b01000, 0b10101, 0b00010, 0b00000, 0b00000],
        _ => BLANK,
    }
}

/// Is pixel `(row, col)` of `ch`'s glyph set? Out-of-range `row`/`col` return `false` rather than
/// panic — a caller scanning a fixed `GLYPH_HEIGHT` x `GLYPH_WIDTH` grid never needs to special-case
/// the glyph's own bounds.
pub fn pixel_on(ch: u8, row: usize, col: usize) -> bool {
    if row >= GLYPH_HEIGHT || col >= GLYPH_WIDTH {
        return false;
    }
    (glyph(ch)[row] >> (GLYPH_WIDTH - 1 - col)) & 1 == 1
}

/// **Every scaled pixel of one text cell, in scan order (K16, 2026-10-03).** The cell is `(GLYPH_WIDTH + 1) x
/// (GLYPH_HEIGHT + 1)` glyph pixels -- the glyph plus one blank column and row of gap -- each magnified `scale` times
/// in both axes. `f(x, y, on)` is called once per magnified pixel, row by row, with `(x, y)` the offset from the
/// cell's top-left corner in SCREEN pixels and `on` whether that glyph pixel is lit. The two framebuffer painters
/// (`kernel_legacy::fb::blit`, which writes both lit and unlit pixels, and `boot_uefi::gfx::blit_text`, which writes
/// only the lit ones and clips) used to carry this loop nest separately; they differ only in what `f` does.
/// No division in the loop nest: the glyph row/column advance by counters.
pub fn for_each_scaled_pixel(ch: u8, scale: usize, mut f: impl FnMut(usize, usize, bool)) {
    for gr in 0..=GLYPH_HEIGHT {
        for sy in 0..scale {
            let y = gr * scale + sy;
            for gc in 0..=GLYPH_WIDTH {
                let on = pixel_on(ch, gr, gc);
                for sx in 0..scale {
                    f(gc * scale + sx, y, on);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn space_is_blank() {
        assert_eq!(glyph(b' '), BLANK);
    }

    #[test]
    fn unsupported_byte_is_blank_not_placeholder() {
        // Bytes still outside the covered set draw blank, not a placeholder glyph. This test IS the
        // contract, so it has to keep naming characters that are genuinely uncovered: `~`, `^` and `\`
        // were listed here and are now drawn, so they were replaced rather than quietly deleted.
        assert_eq!(glyph(b'`'), BLANK);
        assert_eq!(glyph(0x01), BLANK);
        assert_eq!(glyph(0x7F), BLANK);
        assert_eq!(glyph(0xFF), BLANK);
    }

    #[test]
    fn every_covered_glyph_row_fits_in_five_bits() {
        let covered = COVERED;
        for &ch in covered {
            for row in glyph(ch) {
                assert!(row < (1 << GLYPH_WIDTH), "{ch} row {row:#07b} overflows {GLYPH_WIDTH} bits");
            }
        }
    }

    /// Every byte this font draws. Named once so a glyph cannot be added without the checks below
    /// seeing it — an unlisted glyph would be exempt from every property this module asserts.
    const COVERED: &[u8] =
        b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz:.-%/(),!?'\";+=_#<> []{}|\\*@$&^~";

    #[test]
    fn covered_set_and_glyph_table_agree() {
        // Anything in COVERED must draw; anything drawing must be in COVERED. Without the second half
        // a new glyph could be added and silently skip `brackets_are_mutually_distinct` below.
        for &ch in COVERED {
            if ch != b' ' {
                assert_ne!(glyph(ch), BLANK, "COVERED lists {:?} but it draws blank", ch as char);
            }
        }
        for byte in 0u8..=255 {
            if glyph(byte) != BLANK {
                assert!(COVERED.contains(&byte), "{:?} draws but is not in COVERED", byte as char);
            }
        }
    }

    #[test]
    fn programming_punctuation_is_covered() {
        for &ch in br#"[]{}|\*@$&^~"# {
            assert_ne!(glyph(ch), BLANK, "programming punctuation {} rendered blank", ch as char);
        }
    }

    #[test]
    fn brackets_are_mutually_distinct() {
        // The real hazard at 5x7 is not a missing glyph, it is a CONFUSABLE one. A reader who cannot
        // tell `(` from `[` from `{` is worse off than one who sees a blank and knows to look elsewhere.
        let family = [b'(', b'[', b'{', b')', b']', b'}', b'|', b'/', b'\\'];
        for (i, &a) in family.iter().enumerate() {
            for &b in &family[i + 1..] {
                assert_ne!(glyph(a), glyph(b), "{} and {} render identically", a as char, b as char);
            }
        }
        // …and the vertical bar must not collide with the characters it most resembles.
        for &look_alike in b"lI1" {
            assert_ne!(glyph(b'|'), glyph(look_alike));
        }
    }

    #[test]
    fn backslash_is_the_mirror_of_slash() {
        // A path separator mistaken for its opposite is precisely the "wrong glyph" failure this
        // font promises never to produce.
        for row in 0..GLYPH_HEIGHT {
            for col in 0..GLYPH_WIDTH {
                assert_eq!(
                    pixel_on(b'\\', row, col),
                    pixel_on(b'/', row, GLYPH_WIDTH - 1 - col),
                    "backslash({row},{col}) is not the mirror of slash"
                );
            }
        }
    }

    /// Every byte in the font, and the row its ink starts on. Named once so the alignment properties
    /// below cannot be dodged by adding a glyph.
    const X_HEIGHT_LOWERCASE: &[u8] = b"acegmnopqrsuvwxyz";
    /// The lowercase letters that reach above the x-height (`b d f h k l t`) or carry a dot
    /// (`i j`) — the ones legitimately exempt from the rule below.
    const TALL_OR_DOTTED_LOWERCASE: &[u8] = b"bdfhklt ij";

    /// The topmost row of `ch` with any pixel lit, or `None` for a blank glyph.
    fn first_lit_row(ch: u8) -> Option<usize> {
        glyph(ch).iter().position(|&row| row != 0)
    }

    #[test]
    fn every_x_height_lowercase_letter_starts_on_the_same_row() {
        // THE BUG THIS CATCHES, found by looking at a rendered desktop frame and not by reading code:
        // `g p q y` were drawn with their bowls pushed up to row 1 so the descender could use row 6.
        // That put them a full row above every other x-height letter, and at 5x7 a raised bowl reads
        // as a DIFFERENT CHARACTER — "design.md" rendered as "desi9n.md" in the window that was
        // supposed to be showing a filename. This crate's own doc comment says the danger at this size
        // "is not the missing glyph — it is the confusable one", and four letters were violating it.
        for &ch in X_HEIGHT_LOWERCASE {
            assert_eq!(
                first_lit_row(ch),
                Some(2),
                "lowercase {} starts on row {:?}, not the x-height row 2 — it will read as a capital or a digit",
                ch as char,
                first_lit_row(ch)
            );
        }
        // Positive control: the exempt letters really are exempt for a reason — each starts ABOVE row 2.
        for &ch in TALL_OR_DOTTED_LOWERCASE {
            if ch == b' ' {
                continue;
            }
            let r = first_lit_row(ch).expect("an exempt letter must still draw");
            assert!(r < 2, "{} is listed as tall/dotted but starts on row {r}", ch as char);
        }
        // …and the two lists together are exactly the lowercase alphabet, so none was quietly dropped.
        let mut seen: [bool; 26] = [false; 26];
        for &ch in X_HEIGHT_LOWERCASE.iter().chain(TALL_OR_DOTTED_LOWERCASE) {
            if ch.is_ascii_lowercase() {
                assert!(!seen[(ch - b'a') as usize], "{} is listed twice", ch as char);
                seen[(ch - b'a') as usize] = true;
            }
        }
        for (i, &s) in seen.iter().enumerate() {
            assert!(s, "{} is in neither alignment list", (b'a' + i as u8) as char);
        }
    }

    #[test]
    fn a_descender_letter_can_never_be_read_as_a_digit() {
        // Every digit is a full-height glyph: its ink starts on row 0. Every descender lowercase
        // starts on row 2. That two-row gap is the whole reason `g` stopped looking like `9`, so it
        // is asserted as a relationship rather than as four hard-coded bitmaps.
        for ch in b'0'..=b'9' {
            assert_eq!(first_lit_row(ch), Some(0), "digit {} does not start on row 0", ch as char);
        }
        for &ch in b"gpqy" {
            assert_eq!(first_lit_row(ch), Some(2), "descender {} does not start on the x-height row", ch as char);
        }
        // And no lowercase letter is bit-identical to any digit or to any capital.
        for lower in b'a'..=b'z' {
            for other in b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ" {
                assert_ne!(glyph(lower), glyph(*other), "{} and {} render identically", lower as char, *other as char);
            }
        }
    }

    #[test]
    fn the_four_descenders_stay_mutually_distinct_after_alignment() {
        // Aligning them pushed `g q y` onto very similar rows; they must still differ pairwise, and
        // `g` vs `q` (which now share rows 2-5) must differ in their TAIL.
        let family = [b'g', b'p', b'q', b'y', b'j'];
        for (i, &a) in family.iter().enumerate() {
            for &b in &family[i + 1..] {
                assert_ne!(glyph(a), glyph(b), "{} and {} render identically", a as char, b as char);
            }
        }
        assert_ne!(glyph(b'g')[6], glyph(b'q')[6], "g and q have the same tail and differ nowhere else");
    }

    #[test]
    fn lowercase_letters_are_now_covered_and_non_blank() {
        // every a-z must render something (the browser needs real lowercase text, not blanks)
        for ch in b'a'..=b'z' {
            assert_ne!(glyph(ch), BLANK, "lowercase {} rendered blank", ch as char);
        }
        // and lowercase differs from its uppercase form (they are distinct glyphs)
        assert_ne!(glyph(b'a'), glyph(b'A'));
        assert_ne!(glyph(b'e'), glyph(b'E'));
    }

    #[test]
    fn common_web_punctuation_is_covered() {
        for &ch in b",!?'\";+=_#" {
            assert_ne!(glyph(ch), BLANK, "punctuation {} rendered blank", ch as char);
        }
    }

    #[test]
    fn chevrons_render_and_point_opposite_ways() {
        // '>' is the omnibox prompt glyph; both chevrons must draw and mirror each other.
        assert_ne!(glyph(b'>'), BLANK);
        assert_ne!(glyph(b'<'), BLANK);
        // '>' apex is the rightmost column at the middle row; '<' apex is the leftmost.
        assert!(pixel_on(b'>', 3, 4));
        assert!(pixel_on(b'<', 3, 0));
    }

    #[test]
    fn a_has_a_single_apex_pixel_on_row_zero() {
        // "..#.." — only the center column lit on the top row.
        assert!(pixel_on(b'A', 0, 2));
        assert!(!pixel_on(b'A', 0, 0));
        assert!(!pixel_on(b'A', 0, 1));
        assert!(!pixel_on(b'A', 0, 3));
        assert!(!pixel_on(b'A', 0, 4));
    }

    #[test]
    fn a_crossbar_spans_the_full_row() {
        // Row 4 of 'A' ("#####") is the crossbar: every column lit.
        for col in 0..GLYPH_WIDTH {
            assert!(pixel_on(b'A', 4, col));
        }
    }

    #[test]
    fn out_of_range_pixel_is_off_not_panicking() {
        assert!(!pixel_on(b'A', GLYPH_HEIGHT, 0));
        assert!(!pixel_on(b'A', 0, GLYPH_WIDTH));
        assert!(!pixel_on(b'A', 100, 100));
    }

    #[test]
    fn colon_is_two_dots_vertically_centered() {
        assert!(pixel_on(b':', 1, 2));
        assert!(pixel_on(b':', 5, 2));
        assert!(!pixel_on(b':', 3, 2));
    }

    /// K16: the shared scan visits every pixel of the (W+1)x(H+1) cell, scaled, exactly once and in row order,
    /// and agrees with `pixel_on` at each one.
    #[test]
    fn scaled_scan_covers_the_cell_once_in_row_order_and_agrees_with_pixel_on() {
        for scale in [1usize, 2, 3] {
            let mut seen = 0usize;
            let mut last = (0usize, 0usize);
            for_each_scaled_pixel(b'A', scale, |x, y, on| {
                if seen > 0 {
                    assert!(y > last.1 || (y == last.1 && x == last.0 + 1), "order at ({x},{y}) after {last:?}");
                } else {
                    assert_eq!((x, y), (0, 0));
                }
                assert_eq!(on, pixel_on(b'A', y / scale, x / scale));
                last = (x, y);
                seen += 1;
            });
            assert_eq!(seen, (GLYPH_WIDTH + 1) * scale * (GLYPH_HEIGHT + 1) * scale);
        }
    }

    /// K16 equivalence: the shared scan reproduces, pixel for pixel and in order, BOTH loop nests it replaced --
    /// `kernel_legacy::fb::blit`'s (every pixel of the cell, lit or not, scan order) and `boot_uefi::gfx::blit_text`'s
    /// (only the lit pixels, per glyph pixel, any order). Reconstructed here from the old code's own arithmetic.
    #[test]
    fn the_shared_scan_equals_both_of_the_loop_nests_it_replaced() {
        for ch in [b'A', b'g', b'0', b' ', b'~'] {
            for scale in [1usize, 2, 3, 4] {
                // old kernel_legacy blit: for gr in 0..CELL_H { for sy { for gc in 0..CELL_W { for _ in 0..scale } } } }
                let mut old_fw: Vec<(usize, usize, bool)> = Vec::new();
                for gr in 0..GLYPH_HEIGHT + 1 {
                    for sy in 0..scale {
                        for gc in 0..GLYPH_WIDTH + 1 {
                            for k in 0..scale {
                                old_fw.push((gc * scale + k, gr * scale + sy, pixel_on(ch, gr, gc)));
                            }
                        }
                    }
                }
                let mut new_all: Vec<(usize, usize, bool)> = Vec::new();
                for_each_scaled_pixel(ch, scale, |x, y, on| new_all.push((x, y, on)));
                assert_eq!(old_fw, new_all, "firmware nest differs for {ch:?} at scale {scale}");
                // old boot_uefi blit_text: lit glyph pixels only, each a scale x scale block
                let mut old_uefi: Vec<(usize, usize)> = Vec::new();
                for row in 0..GLYPH_HEIGHT {
                    for col in 0..GLYPH_WIDTH {
                        if !pixel_on(ch, row, col) {
                            continue;
                        }
                        for dy in 0..scale {
                            for dx in 0..scale {
                                old_uefi.push((col * scale + dx, row * scale + dy));
                            }
                        }
                    }
                }
                let mut new_lit: Vec<(usize, usize)> = new_all.iter().filter(|p| p.2).map(|p| (p.0, p.1)).collect();
                old_uefi.sort_unstable();
                new_lit.sort_unstable();
                assert_eq!(old_uefi, new_lit, "UEFI nest differs for {ch:?} at scale {scale}");
            }
        }
    }
}

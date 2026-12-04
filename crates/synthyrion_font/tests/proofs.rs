// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_font` (the bitmap font model).
//!
//! P1-P2 are the original concrete cases; P3-P7 are the exhaustive tier-4 proofs added 2026-08-05,
//! driven by the `synthyrion_verify` engine over the CLOSED byte domain (all 256 values — the whole
//! input type, so the "unsupported byte" half is enumerated, never sampled):
//!
//!   P1 space and unmapped bytes are blank; a mapped glyph is non-blank.
//!   P2 pixel_on(ch,row,col) is EXACTLY the (row,col) bit of glyph(ch) for in-bounds coords, and any
//!      out-of-bounds coordinate is off.
//!   P3 [ALL 256 bytes] every glyph row fits in GLYPH_WIDTH bits — no stray high bit can smear a
//!      neighbouring cell on a real framebuffer.
//!   P4 [ALL 256 bytes] the covered/uncovered PARTITION holds against an oracle transcribed from
//!      the crate's own documented contract (doc header, not the match arms): every byte in the
//!      covered set except space draws, and every byte outside it is EXACTLY BLANK. The second
//!      half is the crate's central promise — an unknown byte renders as NOTHING, never as some
//!      other character — proven over the full domain, which is R5's negative twin done by closed
//!      enumeration.
//!   P5 [ALL 256 bytes x 10x10 coords] pixel_on is total, out-of-range is always off, and
//!      in-range agrees with the glyph row bit — 25,600 cases.
//!   P6 [confusable family, all pairs] `([{)]}|/\` are pairwise DISTINCT — at 5x7 the hazard is
//!      not a missing glyph but a confusable one; and `\` is the exact column-mirror of `/`.
//!   P7 reachability (synthyrion_reach): `glyph`'s one parameter is Free; the audit is asserted so a
//!      future wrapper that derives the byte from something else becomes a named finding.
//!
//! WHAT WOULD MAKE THESE RED (proven by planting the break and running):
//!   - an unmapped byte returning a placeholder glyph — P4 refutes naming the byte;
//!   - a glyph row with bit 5+ set — P3 refutes;
//!   - pixel_on panicking or reading out of range — P5 refutes;
//!   - two bracket forms drawn identical — P6 refutes naming the pair.

use synthyrion_font::{glyph, pixel_on, GLYPH_HEIGHT, GLYPH_WIDTH};
use synthyrion_verify::{for_all, for_all_pairs, for_all_u8, Verdict};

#[test]
fn proof_blank_and_mapped_glyphs() {
    assert_eq!(glyph(b' '), [0u8; GLYPH_HEIGHT], "space is blank");
    assert_eq!(glyph(0x01), [0u8; GLYPH_HEIGHT], "an unmapped control byte falls through to blank");
    assert_ne!(glyph(b'1'), [0u8; GLYPH_HEIGHT], "a mapped glyph has pixels");
}

#[test]
fn proof_pixel_on_matches_the_bitmap_and_bounds() {
    // For every in-bounds coordinate, pixel_on agrees with the raw bit of the glyph row.
    for ch in [b'0', b'1', b'8', b'A', b'Z', b' '] {
        for (row, &row_bits) in glyph(ch).iter().enumerate() {
            for col in 0..GLYPH_WIDTH {
                let bit = (row_bits >> (GLYPH_WIDTH - 1 - col)) & 1 == 1;
                assert_eq!(pixel_on(ch, row, col), bit, "ch={ch} row={row} col={col}");
            }
        }
    }
    // Out-of-bounds coordinates are always off (no panic, no wild read).
    assert!(!pixel_on(b'1', GLYPH_HEIGHT, 0), "row past the glyph is off");
    assert!(!pixel_on(b'1', 0, GLYPH_WIDTH), "col past the glyph is off");
}

// =====================================================================================
// THE ORACLE — the covered set, TRANSCRIBED FROM THE CRATE'S DOCUMENTED CONTRACT
// (the doc header: space, 0-9, A-Z, a-z, and :.-%/(),!?'";+=_#<>[]{}|\*@$&^~), written
// out here independently rather than read back out of the match arms. A glyph added to
// the implementation without updating the contract — or removed while the contract
// still lists it — goes RED naming the byte.
// =====================================================================================
const COVERED_ORACLE: &[u8] =
    b" 0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz:.-%/(),!?'\";+=_#<>[]{}|\\*@$&^~";

const BLANK: [u8; GLYPH_HEIGHT] = [0u8; GLYPH_HEIGHT];

/// P3 — over ALL 256 bytes: no glyph row has a bit outside the 5-bit cell.
#[test]
fn p3_every_row_of_every_byte_fits_the_cell() {
    let v = for_all_u8(|ch| glyph(ch).iter().all(|&row| row < (1 << GLYPH_WIDTH)));
    assert!(matches!(v, Verdict::Proven { cases: 256 }), "expected 256/256, got {v:?}");
}

/// P4 — over ALL 256 bytes: the covered/uncovered partition against the transcribed contract.
/// The uncovered half is the crate's central promise (blank, NEVER a placeholder), and it is
/// proven over every byte rather than at four convenient control codes.
#[test]
fn p4_partition_covered_draws_uncovered_is_exactly_blank_all_256() {
    let v = for_all_u8(|ch| {
        if COVERED_ORACLE.contains(&ch) {
            // Space is the one covered byte whose correct rendering IS blank.
            ch == b' ' || glyph(ch) != BLANK
        } else {
            glyph(ch) == BLANK
        }
    });
    assert!(matches!(v, Verdict::Proven { cases: 256 }), "expected 256/256, got {v:?}");
}

/// P5 — over ALL 256 bytes x a 10x10 coordinate grid (both sides of each bound): pixel_on is
/// total, out-of-range is always off, and in-range agrees with the glyph row bit.
#[test]
fn p5_pixel_on_total_bounds_off_inrange_matches_25600_cases() {
    let bytes: Vec<u8> = (0u8..=255).collect();
    let coords: Vec<(usize, usize)> =
        (0..GLYPH_HEIGHT + 3).flat_map(|r| (0..GLYPH_WIDTH + 5).map(move |c| (r, c))).collect();
    let v = for_all_pairs(&bytes, &coords, |&ch, &(row, col)| {
        let on = pixel_on(ch, row, col);
        if row >= GLYPH_HEIGHT || col >= GLYPH_WIDTH {
            !on // out of range is ALWAYS off
        } else {
            on == ((glyph(ch)[row] >> (GLYPH_WIDTH - 1 - col)) & 1 == 1)
        }
    });
    assert!(matches!(v, Verdict::Proven { cases: 25600 }), "expected 25600 cases, got {v:?}");
}

/// P6 — the confusable family is pairwise distinct (all ordered pairs, self-pairs excluded by
/// precondition — a CLOSED enumeration of exactly the pairs a reader can confuse), and backslash
/// is the exact column-mirror of slash over the full grid.
#[test]
fn p6_confusables_pairwise_distinct_and_backslash_mirrors_slash() {
    let family: Vec<u8> = b"([{)]}|/\\lI1".to_vec();
    let v = for_all_pairs(&family, &family, |&a, &b| a == b || glyph(a) != glyph(b));
    assert!(
        matches!(v, Verdict::Proven { cases: 144 }),
        "two family glyphs render identically: {v:?}"
    );
    let coords: Vec<(usize, usize)> =
        (0..GLYPH_HEIGHT).flat_map(|r| (0..GLYPH_WIDTH).map(move |c| (r, c))).collect();
    let m = for_all(coords, |&(row, col)| {
        pixel_on(b'\\', row, col) == pixel_on(b'/', row, GLYPH_WIDTH - 1 - col)
    });
    assert!(matches!(m, Verdict::Proven { cases: 35 }), "mirror broken: {m:?}");
}

/// P7 — reachability audited, not assumed. `glyph` takes one Free byte; nothing is derived.
#[test]
fn p7_reachability_of_the_byte_domain_is_audited() {
    use synthyrion_reach::{audit, Manifest, Param, Property, Reach, Route};
    let m = Manifest::new("synthyrion_font")
        .route(Route::public("glyph", vec![Param::free("ch")]))
        .property(Property::new(
            "uncovered-is-blank",
            "every byte outside the covered set renders exactly blank (P4)",
            &["ch"],
            &["glyph"],
        ));
    let a = audit(&m);
    assert!(a.denominator_holds(), "narrowed audit:\n{}", a.report());
    for (id, verdict) in &a.verdicts {
        assert!(matches!(verdict, Reach::Reachable { .. }), "{id}: {verdict:?}");
    }
}

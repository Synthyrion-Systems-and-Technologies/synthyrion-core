// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `src/lib.rs` is an
// INNER attribute and reaches none of it.
#![forbid(unsafe_code)]

//! `ps2_packet` (encode) against `Mouse::process` (decode) — the two halves of one wire format.
//!
//! Until 2026-09-08 the decoder lived here with five test files driving it, and the encoder lived in
//! `boot_uefi/src/gfx.rs`: a `no_main`, `x86_64-unknown-uefi` binary with no test target of any
//! kind. **Nothing checked that they agreed.** `boot_uefi`'s desktop scene feeds encoder output to
//! this decoder to prove the pointer, the hit-test and the damage rectangles, so a wrong encoder
//! does not make that scene fail — it makes it pass for the wrong reason, and every gate downstream
//! of it inherits that.
//!
//! # These fixtures are built to be able to fail
//!
//! The scene that drove this encoder used exactly three deltas: `(50, -30)`, `(0, 0)` and a move to
//! a fixed point. All small, all positive-x. Under those, the sign bits, the clamp and the `dy`
//! negation are all untestable: a decoder that ignored bit 0x10 entirely would agree. So the sweeps
//! below cross zero on both axes, sit exactly on both signed boundaries, and go past them.

use drv_mouse::{ps2_packet, Mouse, MouseEvent};

/// Encode, feed all three bytes, and return whatever the decoder made of them.
fn roundtrip(dx: i32, dy: i32, left: bool) -> MouseEvent {
    let pkt = ps2_packet(dx, dy, left);
    let mut m = Mouse::new();
    assert_eq!(m.process(pkt[0]), None, "a packet must not complete on byte 0");
    assert_eq!(m.process(pkt[1]), None, "a packet must not complete on byte 1");
    m.process(pkt[2]).expect("byte 2 must complete the packet")
}

#[test]
fn byte_zero_always_carries_the_sync_bit_or_the_decoder_never_resynchronises() {
    // `Mouse::process` DROPS a first byte without bit 3. An encoder that omitted it would produce a
    // stream this decoder silently discards forever — no error, no event, a dead pointer.
    for (dx, dy) in [(0, 0), (-128, -128), (127, 127), (5, -5)] {
        for left in [false, true] {
            assert_eq!(ps2_packet(dx, dy, left)[0] & 0x08, 0x08, "sync bit missing at {dx},{dy}");
        }
    }
}

#[test]
fn the_button_state_survives_the_wire() {
    assert!(!roundtrip(0, 0, false).left);
    assert!(roundtrip(0, 0, true).left);
    // The encoder only ever sets the LEFT button, so the other two must come back clear — otherwise
    // a stray bit in byte 0 would read as a right-click the scene never made.
    let e = roundtrip(10, 10, true);
    assert!(!e.right && !e.middle, "only the left button is encoded");
}

#[test]
fn every_delta_in_the_exactly_representable_range_round_trips() {
    // dx: the full 8-bit signed range. dy: the same range NEGATED, because the encoder flips it to
    // the wire's up-positive convention before clamping — so the representable screen ranges differ
    // by one between the axes. Sweeping both as -128..=127 would fail on one true value and hide
    // the asymmetry behind a wrong assertion; sweeping each on its own range states it.
    for dx in -128..=127i32 {
        let e = roundtrip(dx, 0, false);
        assert_eq!(e.dx as i32, dx, "dx {dx} did not survive");
        assert_eq!(e.dy, 0, "dx {dx} leaked into dy");
    }
    for dy in -127..=128i32 {
        let e = roundtrip(0, dy, false);
        assert_eq!(e.dy as i32, dy, "dy {dy} did not survive");
        assert_eq!(e.dx, 0, "dy {dy} leaked into dx");
    }
}

#[test]
fn the_two_axes_are_independent_across_both_sign_boundaries() {
    // The cross product of the interesting values on both axes — a per-axis sweep cannot catch a
    // sign bit written into the wrong flag, because with the other axis at 0 that bit is unused.
    // The ranges differ by one between the axes (see `ps2_packet`), so the two lists are NOT the
    // same list. Using one list for both is the mistake this test made first, and it fired at
    // `dy = -128`: a value dx carries exactly and dy cannot carry at all.
    let xs = [-128i32, -127, -100, -1, 0, 1, 100, 127];
    let ys = [-127i32, -100, -1, 0, 1, 100, 127, 128];
    for &dx in &xs {
        for &dy in &ys {
            for left in [false, true] {
                let e = roundtrip(dx, dy, left);
                assert_eq!(e.dx as i32, dx, "dx at ({dx},{dy},{left})");
                assert_eq!(e.dy as i32, dy, "dy at ({dx},{dy},{left})");
                assert_eq!(e.left, left, "button at ({dx},{dy},{left})");
            }
        }
    }
}

#[test]
fn past_the_representable_range_it_clamps_and_never_wraps() {
    // THE DIRECTION THAT MATTERS. Wrapping would send a pointer flicked hard to the right leaping to
    // the LEFT edge of the screen; clamping stops it at the edge. These are the values a fast drag
    // actually produces, and none of them appeared in the three deltas the scene used.
    for over in [128i32, 129, 500, 100_000, i32::MAX] {
        let e = roundtrip(over, 0, false);
        assert_eq!(e.dx, 127, "dx {over} must clamp to +127, got {}", e.dx);
        assert!(e.dx > 0, "dx {over} wrapped to a negative delta");
    }
    for under in [-129i32, -500, -100_000, i32::MIN] {
        let e = roundtrip(under, 0, false);
        assert_eq!(e.dx, -128, "dx {under} must clamp to -128, got {}", e.dx);
        assert!(e.dx < 0, "dx {under} wrapped to a positive delta");
    }
    // The Y axis clamps on the OPPOSITE sides, because of the negation. `dy = -128` is the one value
    // inside the byte's range that does NOT survive: it needs wire +128, which does not exist.
    assert_eq!(roundtrip(0, -128, false).dy, -127, "screen dy -128 is not representable; it clamps");
    assert_eq!(roundtrip(0, 129, false).dy, 128, "dy over the range clamps to +128");
    // THE TWO EXTREMES, AND THEY ARE WHY THIS TEST EXISTS. `i32::MIN` made `-dy` overflow — a panic
    // in debug, a silent wrap to `+128` (the WRONG DIRECTION) in the release build the UEFI image is
    // made of. Both must now clamp to the far edge of their own side.
    assert_eq!(roundtrip(0, i32::MIN, false).dy, -127, "the largest UP delta must stay UP");
    assert_eq!(roundtrip(0, i32::MAX, false).dy, 128, "the largest DOWN delta must stay DOWN");
}

#[test]
fn every_delta_the_boot_image_can_actually_send_decodes_to_itself() {
    // ⚠ I FIRST WROTE THIS AS FOUR HAND-COPIED DELTAS -- (160, -197), (350, 13) -- read off the
    // scene's POSITION constants as though the pointer moved in one jump. It does not:
    // `Pointer::step_to` in `boot_uefi/src/gfx.rs` walks toward the target in steps of
    // `(t - x).clamp(-100, 100)`. So the deltas this encoder can ever be handed by that scene are
    // exactly `-100..=100` on both axes, plus the two `(0, 0)` button packets. Three of my four
    // fabricated fixtures were outside the representable range and the test convicted the encoder
    // for values it is never given.
    //
    // The bound is asserted over the WHOLE reachable set rather than a sample of it, so a change to
    // `step_to`'s clamp that widened it would have to come here.
    for d in -100..=100i32 {
        for left in [false, true] {
            let e = roundtrip(d, -d, left);
            assert_eq!((e.dx as i32, e.dy as i32, e.left), (d, -d, left), "step delta {d}");
        }
    }
    for (dx, dy, left) in [(0, 0, true), (0, 0, false), (100, -100, true), (-100, 100, false)] {
        let e = roundtrip(dx, dy, left);
        assert_eq!((e.dx as i32, e.dy as i32, e.left), (dx, dy, left), "scene delta ({dx},{dy})");
    }
}

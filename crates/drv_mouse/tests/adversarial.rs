// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! ADVERSARIAL — `drv_mouse` under hostile input. These assert **CONTAINMENT, not correctness**: the
//! question is never "did it decode the right thing", it is "can any caller, feeding any bytes or
//! handing over any geometry, make this `no_std` driver **trap**". A panic here is a kernel halt, so
//! every assertion below is really the same assertion — *it returned*.
//!
//! Both `Mouse` and `Cursor` take input from outside the crate's control: `Mouse` from a PS/2 port
//! that drops bytes, `Cursor` from a GUI layer that computes its box from a framebuffer mode
//! (`synthyrion_desktop` builds it as `Cursor::new(W as i16, H as i16)` — a cast, and casts land anywhere).
//! `MouseEvent` and `Cursor` both have **public fields**, so nothing stops a caller constructing a
//! state the constructors would never produce.

use drv_mouse::{Cursor, Mouse, MouseEvent};

fn ev(dx: i16, dy: i16) -> MouseEvent {
    MouseEvent { dx, dy, left: false, right: false, middle: false }
}

/// A cursor whose box has no room in it. `Cursor::new(0, 0)` is a legal call and `w`/`h` are public,
/// so a zero-sized or negative box is constructible two different ways. The upper clamp bound is
/// `w - 1`, which is **negative** here — the driver must pin the cursor, not trap.
#[test]
fn a_degenerate_cursor_box_is_contained_and_does_not_trap() {
    for (w, h) in [(0i16, 0i16), (0, 50), (50, 0), (1, 1), (-1, -1), (-100, -100), (i16::MIN, i16::MIN)] {
        let mut c = Cursor { x: 0, y: 0, w, h };
        c.apply(&ev(7, 7));
        c.apply(&ev(-7, -7));
        c.apply(&ev(0, 0));
        assert!(c.x >= 0 && c.y >= 0, "a degenerate {w}x{h} box left the cursor at ({}, {})", c.x, c.y);
        assert!(c.x <= w.saturating_sub(1).max(0), "x escaped the {w}-wide box");
        assert!(c.y <= h.saturating_sub(1).max(0), "y escaped the {h}-tall box");
    }
    // The constructor path, not just the literal path.
    let mut c = Cursor::new(0, 0);
    c.apply(&ev(1, 1));
    assert_eq!((c.x, c.y), (0, 0), "an empty box pins the cursor at the origin");
}

/// `apply` adds `ev.dx` to `self.x` before clamping. `MouseEvent`'s fields are public and the type is
/// `i16`, so the sum is only in range if somebody upstream guaranteed it — and nobody does.
#[test]
fn a_hostile_delta_cannot_overflow_the_cursor_arithmetic() {
    for (x, dx) in [(i16::MAX, 1i16), (i16::MAX, i16::MAX), (i16::MIN, -1), (i16::MIN, i16::MIN), (0, i16::MAX)] {
        let mut c = Cursor { x, y: x, w: 640, h: 480, };
        c.apply(&MouseEvent { dx, dy: dx, left: false, right: false, middle: false });
        assert!((0..640).contains(&c.x), "x = {} escaped [0, 640)", c.x);
        assert!((0..480).contains(&c.y), "y = {} escaped [0, 480)", c.y);
    }
}

/// The sharp one: this needs **no hostile construction at all**. The box comes from the ordinary
/// constructor and the delta comes from a real decoded PS/2 packet — the largest a 9-bit signed field
/// can carry. It is reachable from `synthyrion_desktop`'s `Cursor::new(W as i16, H as i16)` the moment the
/// cast lands on a large width, which is exactly what a cast from a framebuffer dimension can do.
#[test]
fn a_wide_box_survives_ordinary_decoded_motion() {
    let mut m = Mouse::new();
    m.process(0x08); // sync only: positive dx, positive dy
    m.process(255); // the largest dx a 9-bit unsigned delta can carry
    let packet = m.process(0).expect("a complete packet");
    assert_eq!(packet.dx, 255);

    let mut c = Cursor::new(i16::MAX, 100);
    // `Cursor::new` starts the pointer CENTERED, at w/2 = 16383 — so it takes 65 moves of +255 to
    // park it against the right edge at w-1 = 32766, not one. From there every further move computes
    // 32766 + 255 = 33021, which does not fit in an i16. Nothing here is hostile: an ordinary user
    // pushing the mouse right for a couple of seconds produces this.
    for _ in 0..200 {
        c.apply(&packet);
    }
    assert!(c.x < i16::MAX, "the cursor stayed inside its own box");
}

/// The port hands over whatever is in the buffer. No byte, in any order, at any length, may trap the
/// decoder or leave `idx` pointing outside the 3-byte packet.
#[test]
fn no_byte_stream_can_trap_the_decoder() {
    let mut m = Mouse::new();
    let mut emitted = 0usize;
    // Every byte value, four laps, plus a pathological all-sync and all-zero run: 1,034 bytes.
    for lap in 0..4u32 {
        for b in 0..=255u8 {
            if m.process(b.wrapping_add(lap as u8)).is_some() {
                emitted += 1;
            }
        }
    }
    for _ in 0..5 {
        m.process(0xFF);
    }
    for _ in 0..5 {
        m.process(0x00);
    }
    // Containment, not correctness: at most one event per three bytes consumed, and it returned.
    assert!(emitted <= (4 * 256 + 10) / 3, "more events than bytes could possibly complete packets");
}

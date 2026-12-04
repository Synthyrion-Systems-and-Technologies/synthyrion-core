// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — PS/2 mouse packet **decoder** (`drv_mouse`).
//!
//! The legacy PS/2 mouse streams 3-byte packets. This is the pure decoder (the model): feed it raw bytes, get
//! a [`MouseEvent`] (relative motion + button state) once a full packet arrives. It resynchronizes on the
//! always-1 sync bit and drops overflowed deltas. No hardware, no `unsafe` — the port reads that feed it live
//! are `synthyrion_hal`'s job; this crate is the logic, testable byte-by-byte. Companion to [`drv_kbd`].
//!
//! **The byte SOURCE lives in [`i8042`]** (added 2026-09-07). Until then this crate's contract stopped
//! at "the port reads that feed it live are `synthyrion_hal`'s job" — and nothing in the tree did that job:
//! the only caller built its own three-byte packets in the guest. [`i8042`] is the controller
//! conversation that makes a real mouse produce those bytes, expressed against a `Port` trait so the
//! ordering stays testable here and the two `in`/`out` instructions stay in the HAL.
#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

pub mod i8042;

/// USB HID boot-protocol mouse reports -> the same [`MouseEvent`].
pub mod usb;

/// A decoded mouse packet: relative motion since the last packet + current button state.
///
/// `dy` is already flipped to **screen coordinates** (down = positive), unlike the PS/2 wire convention
/// (up = positive), so a consumer can add it straight to a cursor's Y.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct MouseEvent {
    pub dx: i16,
    pub dy: i16,
    pub left: bool,
    pub right: bool,
    pub middle: bool,
}

/// Accumulates the 3-byte PS/2 packet, emitting a [`MouseEvent`] on completion.
#[derive(Clone, Copy, Debug, Default)]
pub struct Mouse {
    buf: [u8; 4],
    idx: usize,
    /// IntelliMouse mode (device ID 3): packets are 4 bytes and the fourth is the wheel.
    wheel: bool,
    /// The wheel delta of the packet [`Mouse::process`] last completed (signed; positive = rolled toward the user).
    dz: i8,
}

impl Mouse {
    pub fn new() -> Self {
        Mouse { buf: [0; 4], idx: 0, wheel: false, dz: 0 }
    }

    /// Switch to the 4-byte IntelliMouse packet (call after the device reported ID 3). Resets any half-read packet.
    pub fn set_wheel(&mut self, on: bool) {
        self.wheel = on;
        self.idx = 0;
    }

    /// The wheel delta of the packet last completed by [`Mouse::process`]: positive = rolled toward the user (scroll content down),
    /// negative = away. Always 0 in plain 3-byte mode.
    pub fn wheel_delta(&self) -> i8 {
        self.dz
    }

    /// Feed one byte from the mouse. Returns `Some(event)` when the third byte completes a packet.
    ///
    /// Byte 0 carries the button + sign + overflow flags and MUST have the always-1 sync bit (bit 3) set; a
    /// first byte without it is out of sync and is dropped until sync is regained.
    pub fn process(&mut self, byte: u8) -> Option<MouseEvent> {
        // Resync: byte 0 always has bit 3 set. If it doesn't, we're mid-stream — discard and wait.
        if self.idx == 0 && byte & 0x08 == 0 {
            return None;
        }
        self.buf[self.idx] = byte;
        self.idx += 1;
        if self.idx < if self.wheel { 4 } else { 3 } {
            return None;
        }
        self.idx = 0;
        self.dz = if self.wheel { self.buf[3] as i8 } else { 0 };

        let flags = self.buf[0];
        let left = flags & 0x01 != 0;
        let right = flags & 0x02 != 0;
        let middle = flags & 0x04 != 0;
        let x_overflow = flags & 0x40 != 0;
        let y_overflow = flags & 0x80 != 0;

        // 9-bit signed deltas: the raw byte minus 256 when the corresponding sign bit is set.
        let dx = if x_overflow {
            0
        } else {
            self.buf[1] as i16 - if flags & 0x10 != 0 { 256 } else { 0 }
        };
        // PS/2 Y is up-positive; flip to screen (down-positive).
        let dy_wire = if y_overflow {
            0
        } else {
            self.buf[2] as i16 - if flags & 0x20 != 0 { 256 } else { 0 }
        };

        Some(MouseEvent { dx, dy: -dy_wire, left, right, middle })
    }
}

/// A screen cursor a consumer can drive with [`MouseEvent`]s, clamped to a bounding box. Convenience for the
/// GUI layer; the driver above stays pure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cursor {
    pub x: i16,
    pub y: i16,
    pub w: i16,
    pub h: i16,
}

impl Cursor {
    /// A cursor centred in a `w` x `h` box.
    ///
    /// **The centre is clamped into the box, by the same rule [`apply`](Self::apply) uses.** `w / 2`
    /// is NEGATIVE for every negative width — `Cursor::new(i16::MIN, i16::MIN)` centred at `-16384` —
    /// so a freshly constructed cursor sat outside the box it declares, before any event was applied.
    /// The crate's own contract on [`apply`] says a "zero-, one- or negative-sized box pins the cursor
    /// at the origin"; only `apply` honoured it, and a consumer that reads the public `x`/`y` to draw
    /// the pointer (the reason those fields are public) reads the out-of-box value first. Negative
    /// widths are reachable the same way the overflow was: `synthyrion_desktop` builds the box from a
    /// framebuffer mode by cast, `Cursor::new(W as i16, H as i16)`.
    ///
    /// For every box that was already well-formed the clamp is a no-op — `w / 2` is already inside
    /// `[0, w - 1]` for all `w >= 1` — so this changes nothing that was working and closes the case
    /// that was not. Found by `tests/proofs.rs` P8, which walks the whole reachable delta range
    /// against seven box widths; the hand-listed corner sweep in P6 constructs its cursors by struct
    /// literal and never calls this function, so it could not see it.
    pub fn new(w: i16, h: i16) -> Self {
        let hi_x = w.saturating_sub(1).max(0);
        let hi_y = h.saturating_sub(1).max(0);
        Cursor { x: (w / 2).clamp(0, hi_x), y: (h / 2).clamp(0, hi_y), w, h }
    }

    /// Apply a mouse event, clamping the cursor to `[0, w) × [0, h)`.
    ///
    /// **This may not trap.** Both halves of the input are outside this crate's control: `w`/`h` and
    /// `x`/`y` are public fields and the GUI layer computes the box from a framebuffer mode by cast
    /// (`synthyrion_desktop`: `Cursor::new(W as i16, H as i16)`), while `dx`/`dy` are public `i16`s that a
    /// caller may set to anything. Two things therefore have to be made impossible rather than
    /// assumed:
    ///
    /// - **the upper bound must be a legal bound.** `w - 1` is `-1` for an empty box, and
    ///   `clamp(0, -1)` *panics*. The bound is floored at 0 instead, so a zero-, one- or
    ///   negative-sized box pins the cursor at the origin. `saturating_sub` keeps `w == i16::MIN`
    ///   from wrapping on the way there.
    /// - **the step must not overflow.** `x + dx` is not representable once the cursor is parked at
    ///   the right edge of a wide box and a real packet carries the maximum 9-bit delta — no hostile
    ///   input needed, just a wide screen and a mouse pushed right. The add saturates; the clamp then
    ///   brings the saturated value back inside the box, so the visible behaviour for every box that
    ///   was already well-formed is bit-for-bit what it was.
    pub fn apply(&mut self, ev: &MouseEvent) {
        let hi_x = self.w.saturating_sub(1).max(0);
        let hi_y = self.h.saturating_sub(1).max(0);
        self.x = self.x.saturating_add(ev.dx).clamp(0, hi_x);
        self.y = self.y.saturating_add(ev.dy).clamp(0, hi_y);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_simple_move_decodes_after_three_bytes() {
        let mut m = Mouse::new();
        assert_eq!(m.process(0x08), None); // byte0: sync bit only, no buttons
        assert_eq!(m.process(5), None); // dx = +5
        let ev = m.process(3).expect("packet complete"); // dy wire +3 -> screen -3
        assert_eq!(ev, MouseEvent { dx: 5, dy: -3, left: false, right: false, middle: false });
    }

    #[test]
    fn buttons_and_negative_motion() {
        let mut m = Mouse::new();
        // byte0: sync(0x08) + left(0x01) + X sign(0x10) + Y sign(0x20) = 0x39
        m.process(0x39);
        m.process(0xFE); // 254 - 256 = -2
        let ev = m.process(0xFF).unwrap(); // 255 - 256 = -1 wire -> +1 screen
        assert_eq!(ev, MouseEvent { dx: -2, dy: 1, left: true, right: false, middle: false });
    }

    #[test]
    fn intellimouse_packets_are_four_bytes_and_carry_the_wheel() {
        let mut m = Mouse::new();
        m.set_wheel(true);
        assert_eq!(m.process(0x08), None);
        assert_eq!(m.process(0), None);
        assert_eq!(m.process(0), None);
        let ev = m.process(0xFF).expect("the fourth byte completes the packet");
        assert_eq!((ev.dx, ev.dy), (0, 0));
        assert_eq!(m.wheel_delta(), -1, "0xFF = one notch away from the user");
        m.process(0x08);
        m.process(0);
        m.process(0);
        m.process(0x02);
        assert_eq!(m.wheel_delta(), 2);
        // a plain 3-byte mouse never reports a wheel and never waits for a fourth byte
        let mut p = Mouse::new();
        assert!(p.process(0x08).is_none() && p.process(1).is_none());
        assert!(p.process(1).is_some());
        assert_eq!(p.wheel_delta(), 0);
    }

    #[test]
    fn overflow_zeroes_the_delta() {
        let mut m = Mouse::new();
        m.process(0x08 | 0x40); // X overflow
        m.process(200);
        let ev = m.process(0).unwrap();
        assert_eq!(ev.dx, 0, "an overflowed axis is dropped, not garbage");
    }

    #[test]
    fn resyncs_on_a_byte_without_the_sync_bit() {
        let mut m = Mouse::new();
        // A stray non-sync byte at packet start is discarded.
        assert_eq!(m.process(0x00), None);
        assert_eq!(m.process(0x00), None);
        // Now a real packet decodes cleanly.
        m.process(0x08);
        m.process(1);
        assert!(m.process(1).is_some());
    }

    #[test]
    fn cursor_clamps_to_bounds() {
        let mut c = Cursor::new(100, 50); // starts at (50, 25)
        c.apply(&MouseEvent { dx: 1000, dy: 1000, ..Default::default() });
        assert_eq!((c.x, c.y), (99, 49), "clamped to the box");
        c.apply(&MouseEvent { dx: -5000, dy: -5000, ..Default::default() });
        assert_eq!((c.x, c.y), (0, 0));
    }
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// THE ENCODER — moved here from `boot_uefi/src/gfx.rs` on 2026-09-08.
//
// This crate held the DECODER and had 5 test files driving it. The ENCODER that produces the bytes
// the decoder is driven with lived in `boot_uefi`, a `no_main`, `x86_64-unknown-uefi` binary with no
// test target of any kind — so the two halves of one wire format sat in two places and NOTHING
// CHECKED THEY AGREED. That is the same shape as `drv_rtl8168` vs `kernel_legacy`'s inline RTL8168
// driver, one layer up: an implementation with tests beside an implementation without them.
//
// It matters because of what the encoder is FOR. `boot_uefi`'s desktop scene feeds these bytes to
// `Mouse::process` to prove the pointer, the hit-test and the damage rectangles. If the encoder is
// wrong, that scene proves the decoder agrees with a mistake, and every gate downstream of it is
// green for the wrong reason.
// ─────────────────────────────────────────────────────────────────────────────────────────────────

/// Encode a three-byte PS/2 mouse packet for a relative move with the left button in state `left`.
///
/// The inverse of [`Mouse::process`], and `tests/wire_roundtrip.rs` is what holds them to that.
///
/// This is the wire format, not a shortcut around it: byte 0 carries the always-1 sync bit (0x08),
/// the button bits and the two sign bits, and bytes 1-2 are the low 8 bits of deltas whose sign
/// lives back in byte 0. `dy` is given in SCREEN coordinates (down positive) and negated here,
/// because the PS/2 wire convention is up-positive — [`Mouse::process`] flips it back, and if either
/// side of that pair is wrong the pointer walks the wrong way.
///
/// # The round-trip range is NOT symmetric, and that is two's complement, not a bug
///
/// The wire delta this encoder emits is 8-bit signed (`-128..=127`); the overflow bits byte 0 can
/// also carry are not used. `dy` is negated BEFORE it is clamped, so the exactly-representable
/// screen ranges differ by one between the axes:
///
/// * `dx` round-trips exactly on `-128..=127`
/// * `dy` round-trips exactly on `-127..=128` — screen `dy = -128` would need wire `+128`, which the
///   field cannot hold, so it clamps to `+127` and decodes as `-127`
///
/// Outside those ranges the value CLAMPS rather than wrapping, which is the safe direction: a
/// pointer that stops at the edge of a fast flick is a worse pointer, a pointer that jumps to the
/// other side of the screen is a wrong one. The bounds are asserted, both inside and outside, in
/// `tests/wire_roundtrip.rs` rather than left as a sentence here.
///
/// `#[inline]` because the caller is a bare-metal image. Measured on the sibling case (`synthyrion_net::
/// udp_in`, 2026-09-08): a plain `pub fn` moved into a dependency cost the ceiling-bound firmware disk
/// slot 176 bytes, because `opt-level = "z"` declines to inline it even with fat LTO available.
/// `boot_uefi` is not ceiling-bound the way that image is, but the reason applies to both and the
/// attribute costs nothing.
#[inline]
pub fn ps2_packet(dx: i32, dy: i32, left: bool) -> [u8; 3] {
    let wdx = dx.clamp(-128, 127);
    // CLAMP FIRST, THEN NEGATE — and that order is a defect fix, not a style choice.
    //
    // This read `(-dy).clamp(-128, 127)`. `-dy` OVERFLOWS for `dy == i32::MIN`: a panic in a debug
    // build, and in the release build the UEFI image is actually made of, a silent wrap back to
    // `i32::MIN`, which clamps to `-128` and decodes as screen `+128` — the pointer jumps DOWN in
    // response to the largest possible UP delta. Found by the first host test this encoder was ever
    // given (`past_the_representable_range_it_clamps_and_never_wraps`), which is precisely the range
    // the three deltas the boot scene sends never approach.
    //
    // Clamping the SCREEN value to the range the wire can carry (`-127..=128`) makes the negation
    // total: the result is always in `-128..=127`, and every value the old code handled correctly it
    // still handles identically.
    let wdy = -(dy.clamp(-127, 128));
    let mut flags = 0x08u8;
    if left {
        flags |= 0x01;
    }
    if wdx < 0 {
        flags |= 0x10;
    }
    if wdy < 0 {
        flags |= 0x20;
    }
    [flags, (wdx & 0xFF) as u8, (wdy & 0xFF) as u8]
}

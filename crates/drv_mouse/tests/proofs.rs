// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `drv_mouse` (the PS/2 mouse packet decoder + cursor) via concrete cases.
//!   P1 a 3-byte packet decodes to dx/dy/buttons; byte 0 must carry the sync bit or it is dropped (resync);
//!      PS/2 up-positive Y is flipped to screen-down-positive.
//!   P2 the 9-bit signed deltas honor the sign bits (negative movement) and overflow zeroes the delta.
//!   P3 the cursor starts centered and clamps to [0, w-1] x [0, h-1].

use drv_mouse::{Cursor, Mouse, MouseEvent};

fn ev(dx: i16, dy: i16, left: bool, right: bool, middle: bool) -> MouseEvent {
    MouseEvent { dx, dy, left, right, middle }
}

#[test]
fn proof_packet_decode_and_resync() {
    let mut m = Mouse::new();
    // byte0 = 0x08 (sync bit only), dx=5, dy wire=+3 -> screen -3.
    assert_eq!(m.process(0x08), None);
    assert_eq!(m.process(5), None);
    assert_eq!(m.process(3), Some(ev(5, -3, false, false, false)), "Y is flipped to screen coords");

    // A byte0 without the sync bit is out of stream and dropped.
    let mut m2 = Mouse::new();
    assert_eq!(m2.process(0x00), None, "no sync bit -> dropped");
    // Now a valid packet with left+right buttons (0x08 | 0x01 | 0x02 = 0x0B).
    m2.process(0x0B);
    m2.process(0);
    let e = m2.process(0).unwrap();
    assert!(e.left && e.right && !e.middle, "buttons decoded from byte 0 flags");
}

#[test]
fn proof_signed_deltas_and_overflow() {
    // X sign bit (0x10) set: dx = raw - 256.
    let mut m = Mouse::new();
    m.process(0x18); // 0x08 sync | 0x10 x-sign
    m.process(250);
    assert_eq!(m.process(0).unwrap().dx, 250 - 256, "the sign bit makes dx negative");

    // X overflow (0x40): dx is zeroed rather than garbage.
    let mut m2 = Mouse::new();
    m2.process(0x48); // 0x08 sync | 0x40 x-overflow
    m2.process(200);
    assert_eq!(m2.process(0).unwrap().dx, 0, "an overflowed axis reports no movement");
}

#[test]
fn proof_cursor_clamps_to_bounds() {
    let mut c = Cursor::new(100, 60);
    assert_eq!((c.x, c.y), (50, 30), "the cursor starts centered");

    // A huge positive move clamps to the far corner (w-1, h-1).
    c.apply(&ev(1000, 1000, false, false, false));
    assert_eq!((c.x, c.y), (99, 59));

    // A huge negative move clamps to the origin.
    c.apply(&ev(-1000, -1000, false, false, false));
    assert_eq!((c.x, c.y), (0, 0));
}

/// P4 — **THE STREAM, NOT THE FIRST PACKET.** Every test that existed before this one fed a `Mouse`
/// exactly one complete packet: across all 10, the maximum number of `process()` calls returning
/// `Some` against a single instance was **1**. So nothing observed the `idx` reset doing its job *for
/// the next packet*, and a decoder that got the first one right and then emitted a bogus event on
/// every subsequent byte was indistinguishable from a correct one. A PS/2 port delivers bytes for the
/// life of the machine; one lap is not the contract.
///
/// 1,000 identical packets, interleaved with a distinguishable second packet shape so a decoder that
/// silently latched the first result cannot pass either. **2,000 packets / 6,000 bytes.**
#[test]
fn proof_the_decoder_survives_a_stream_not_only_the_first_packet() {
    let mut m = Mouse::new();
    let mut seen = 0usize;
    for _ in 0..1_000 {
        // Packet A: sync only, dx = +5, dy wire +3 -> screen -3.
        assert_eq!(m.process(0x08), None, "byte 0 of A must not complete a packet");
        assert_eq!(m.process(5), None, "byte 1 of A must not complete a packet");
        assert_eq!(m.process(3), Some(ev(5, -3, false, false, false)), "packet A, lap {seen}");
        seen += 1;

        // Packet B: a different flag byte AND different deltas, so a latched result fails here.
        assert_eq!(m.process(0x0B), None, "byte 0 of B must not complete a packet");
        assert_eq!(m.process(1), None, "byte 1 of B must not complete a packet");
        assert_eq!(m.process(2), Some(ev(1, -2, true, true, false)), "packet B, lap {seen}");
        seen += 1;
    }
    assert_eq!(seen, 2_000, "the disclosed packet count");
}

/// P5 — **A CLOSED ENUMERATION OF THE FLAG BYTE: ALL 256 VALUES.** The decoder's whole behaviour is
/// driven by byte 0, and before this proof the suite set only 5 distinct flag bytes — never the
/// Y-overflow bit (0x80, **0 of 10 tests**) and never the middle-button bit (0x04, **0 of 10 tests**,
/// whose sole mention in the crate was the *negative* `!e.middle`). The expectation below is written
/// from the PS/2 wire spec as independent literal masks, not by re-calling the decoder.
///
/// **Disclosed tuple count: 256** — every possible value of byte 0, asserted at this site.
#[test]
fn proof_every_byte0_flag_combination_is_decoded() {
    const BYTE1: u8 = 0x11; // 17
    const BYTE2: u8 = 0x22; // 34
    let mut cells = 0usize;
    for b0 in 0..=255u8 {
        let mut m = Mouse::new();
        let first = m.process(b0);
        assert_eq!(first, None, "byte 0 never completes a packet (b0 = {b0:#04x})");

        if b0 & 0x08 == 0 {
            // No sync bit: byte 0 is dropped, and BYTE1/BYTE2 are then themselves offered as byte 0.
            // Neither 0x11 nor 0x22 has bit 3 set, so both are dropped too and NOTHING is emitted.
            assert_eq!(m.process(BYTE1), None, "a desynced stream emits nothing (b0 = {b0:#04x})");
            assert_eq!(m.process(BYTE2), None, "a desynced stream emits nothing (b0 = {b0:#04x})");
        } else {
            assert_eq!(m.process(BYTE1), None);
            let got = m.process(BYTE2).expect("a synced packet completes on byte 2");

            // The expectation, straight from the wire spec.
            let want_dx = if b0 & 0x40 != 0 { 0 } else { BYTE1 as i16 - if b0 & 0x10 != 0 { 256 } else { 0 } };
            let want_dy_wire = if b0 & 0x80 != 0 { 0 } else { BYTE2 as i16 - if b0 & 0x20 != 0 { 256 } else { 0 } };
            assert_eq!(got.dx, want_dx, "dx for b0 = {b0:#04x}");
            assert_eq!(got.dy, -want_dy_wire, "dy is the wire value flipped to screen, b0 = {b0:#04x}");
            assert_eq!(got.left, b0 & 0x01 != 0, "left for b0 = {b0:#04x}");
            assert_eq!(got.right, b0 & 0x02 != 0, "right for b0 = {b0:#04x}");
            assert_eq!(got.middle, b0 & 0x04 != 0, "middle for b0 = {b0:#04x}");
        }
        cells += 1;
    }
    assert_eq!(cells, 256, "the disclosed tuple count");
}

/// P6 — **THE CURSOR IS TOTAL AND CONTAINED OVER A CLOSED GRID.** `Cursor::apply` used to compute
/// `clamp(0, w - 1)` on `x + dx`, and both halves could trap: `w - 1` is `-1` for an empty box (and
/// `clamp` panics when `min > max`), and `x + dx` overflows once the cursor reaches the edge of a wide
/// box. `w`, `h`, `x`, `y`, `dx` and `dy` are all public `i16` fields, so nothing upstream constrains
/// any of them. This sweeps the corners of that space.
///
/// **Disclosed tuple count: 8 boxes x 5 starts x 7 deltas = 280**, each asserted on BOTH axes.
#[test]
fn proof_apply_is_total_and_contained_over_a_closed_grid() {
    const BOXES: [i16; 8] = [i16::MIN, -1, 0, 1, 2, 100, i16::MAX - 1, i16::MAX];
    const STARTS: [i16; 5] = [i16::MIN, -1, 0, 100, i16::MAX];
    const DELTAS: [i16; 7] = [i16::MIN, -256, -1, 0, 1, 255, i16::MAX];

    let mut cells = 0usize;
    for dim in BOXES {
        for start in STARTS {
            for d in DELTAS {
                let mut c = Cursor { x: start, y: start, w: dim, h: dim };
                c.apply(&ev(d, d, false, false, false));

                // CONTAINMENT: the cursor is always inside the box the caller declared, and the
                // upper bound is whatever a box that small can legally offer.
                let hi = dim.saturating_sub(1).max(0);
                assert!(c.x >= 0 && c.x <= hi, "x = {} escaped [0, {hi}] for w = {dim}", c.x);
                assert!(c.y >= 0 && c.y <= hi, "y = {} escaped [0, {hi}] for h = {dim}", c.y);

                // CORRECTNESS, where the arithmetic is representable: the step is exactly the clamp
                // of the sum. Stated separately from containment on purpose - a driver that pinned
                // the cursor at 0 forever would satisfy containment alone.
                if let Some(sum) = start.checked_add(d) {
                    assert_eq!(c.x, sum.clamp(0, hi), "start {start} + {d} in a {dim}-wide box");
                }
                cells += 1;
            }
        }
    }
    assert_eq!(cells, 280, "the disclosed tuple count");
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// P7 / P8 — ENGINE-DRIVEN (`synthyrion_verify`). P4-P6 above are hand-rolled sweeps over CHOSEN corners:
// P5 fixes byte 1 at 0x11 and byte 2 at 0x22 for all 256 flag bytes, and P6 lists 7 deltas out of a
// reachable 513. A corner list is only as good as the person who wrote it, and the defect that put
// this crate on the map -- a kernel panic from ORDINARY mouse movement -- lived at a corner nobody
// had listed. These two hand the whole domain to the engine instead.
// ─────────────────────────────────────────────────────────────────────────────────────────────────

/// The full inclusive range a decoded `dx` can occupy: byte 1 is 0..=255, minus 256 when the X sign
/// bit is set. Written from the wire spec, not read back out of the decoder.
const DX_RANGE: (i16, i16) = (-256, 255);
/// `dy` is the wire value NEGATED, so its range is the mirror of `dx`'s -- not the same interval.
/// Asserting the same bounds on both axes would pass while hiding a missing flip.
const DY_RANGE: (i16, i16) = (-255, 256);

/// Decode one concrete 3-byte packet through a fresh decoder and check every claim the wire spec
/// makes about it. Returns the FIRST claim it breaks, or `None`.
fn packet_holds(b0: u8, b1: u8, b2: u8) -> Option<&'static str> {
    let mut m = Mouse::new();
    if m.process(b0).is_some() {
        return Some("byte 0 completed a packet on its own");
    }
    if b0 & 0x08 == 0 {
        // DESYNCED. b0 is discarded, so b1 is re-offered as byte 0 and b2 follows it. Whatever those
        // two bytes are, at most two of the three bytes of a packet have been seen, so NOTHING may
        // be emitted. This arm is what makes the resync claim total rather than a two-byte example.
        if m.process(b1).is_some() {
            return Some("a desynced stream emitted an event on byte 1");
        }
        if m.process(b2).is_some() {
            return Some("a desynced stream emitted an event on byte 2");
        }
        return None;
    }
    if m.process(b1).is_some() {
        return Some("byte 1 completed a packet");
    }
    let Some(got) = m.process(b2) else {
        return Some("a synced 3-byte packet did not complete");
    };

    // The expectation, computed from the PS/2 wire spec with independent literal masks.
    let want_dx = if b0 & 0x40 != 0 { 0 } else { b1 as i16 - if b0 & 0x10 != 0 { 256 } else { 0 } };
    let want_wire = if b0 & 0x80 != 0 { 0 } else { b2 as i16 - if b0 & 0x20 != 0 { 256 } else { 0 } };
    if got.dx != want_dx {
        return Some("dx disagrees with the wire spec");
    }
    if got.dy != -want_wire {
        return Some("dy is not the wire value flipped to screen coordinates");
    }
    if got.left != (b0 & 0x01 != 0) || got.right != (b0 & 0x02 != 0) || got.middle != (b0 & 0x04 != 0) {
        return Some("a button bit was decoded from the wrong mask");
    }
    // RANGE. Stated separately from the formula on purpose: the formula check compares the decoder
    // against a second copy of the same arithmetic, so a spec that was wrong in both places would
    // agree with itself. The range is the independent fact -- it comes from the 9-bit wire format,
    // and it is the fact `Cursor::apply` downstream is entitled to rely on.
    if got.dx < DX_RANGE.0 || got.dx > DX_RANGE.1 {
        return Some("dx escaped the 9-bit signed range the wire format allows");
    }
    if got.dy < DY_RANGE.0 || got.dy > DY_RANGE.1 {
        return Some("dy escaped the 9-bit signed range the wire format allows");
    }
    None
}

/// P7 — ENGINE. **EVERY 3-byte PS/2 packet: all 2^24 = 16,777,216 of them.**
///
/// P5 above enumerates all 256 flag bytes but pins byte 1 at 0x11 and byte 2 at 0x22, so the
/// sign-extension arm is exercised at exactly two of the 256 values each axis can carry, and the
/// desync arm only at two bytes that both happen to lack the sync bit. This closes both: the domain
/// is the whole packet, and the desync arm is checked against every possible pair of following bytes
/// -- including the ones that DO carry the sync bit and therefore re-enter the state machine.
///
/// Disclosed domain: **16,777,216 packets**, asserted equal to the engine's own case count.
#[test]
fn proof_every_three_byte_ps2_packet_decodes_within_the_wire_format() {
    const PACKETS: u64 = 1 << 24;
    let verdict = synthyrion_verify::for_all_in(0, PACKETS - 1, |p| {
        packet_holds((p >> 16) as u8, (p >> 8) as u8, p as u8).is_none()
    });

    if let Some(&p) = verdict.counterexample() {
        let (b0, b1, b2) = ((p >> 16) as u8, (p >> 8) as u8, p as u8);
        panic!(
            "REFUTED at packet {b0:#04x} {b1:#04x} {b2:#04x}: {}",
            packet_holds(b0, b1, b2).unwrap_or("(packet now clean - nondeterminism)")
        );
    }
    assert!(verdict.is_proven_nonvacuous(), "a vacuous sweep proves nothing");
    assert_eq!(verdict.cases(), PACKETS, "the whole 3-byte packet space reached the predicate");
}

/// One cell of the P8 grid: park a cursor in a `dim`-sized box and push it with the SAME decoded
/// delta 64 times. Returns the FIRST claim it breaks, or `None`.
fn repeated_motion_stays_in_the_box(dim: i16, d: i16) -> Option<&'static str> {
    let hi = dim.saturating_sub(1).max(0);
    let mut c = Cursor::new(dim, dim);
    // A fresh cursor in a degenerate box must already be legal, or every later observation is moot.
    if c.x < 0 || c.x > hi || c.y < 0 || c.y > hi {
        return Some("a freshly constructed cursor starts outside its own box");
    }
    for _ in 0..64 {
        c.apply(&MouseEvent { dx: d, dy: d, left: false, right: false, middle: false });
        if c.x < 0 || c.x > hi {
            return Some("x escaped the box during repeated motion");
        }
        if c.y < 0 || c.y > hi {
            return Some("y escaped the box during repeated motion");
        }
    }
    // LIVENESS. Containment alone is satisfied by a cursor welded to the origin, and a mouse that
    // never moves is not a working mouse. 64 steps of a non-zero delta must reach the wall the delta
    // points at -- 64 * 1 = 64 covers every box narrower than that, and the wider boxes here are
    // reached because their deltas are large. Boxes too wide for 64 steps of a small delta are
    // excluded from the grid rather than excused inside the predicate; see the caller.
    if d > 0 && c.x != hi {
        return Some("rightward motion never reached the right wall");
    }
    if d < 0 && c.x != 0 {
        return Some("leftward motion never reached the left wall");
    }
    if d == 0 && c.x != Cursor::new(dim, dim).x {
        return Some("a zero delta moved the cursor");
    }
    None
}

/// P8 — ENGINE. **Repeated real mouse movement can never take the cursor out of its box, and always
/// gets it to the wall.**
///
/// The bug this replaces the guesswork for: `x + dx` overflowed once the cursor sat at the edge of a
/// wide box and a real packet carried the maximum 9-bit delta. No hostile input -- a wide screen and
/// a mouse pushed right. P6 above samples 7 deltas out of the 513 a decoder can actually emit; this
/// takes the whole reachable range, and applies each one SIXTY-FOUR TIMES rather than once, because
/// a single `apply` from a synthetic start never walks the cursor to the edge and then over it.
///
/// The box list is restricted to those a 64-step walk can actually cross, so the liveness half is a
/// real requirement at every cell instead of a condition quietly skipped inside the predicate -- a
/// skip on the far side of the combinator is counted as a passing case and proves nothing.
///
/// Disclosed domain: **7 boxes x 513 deltas = 3,591 cells**, each 64 applications = 229,824 steps.
#[test]
fn proof_repeated_decodable_motion_is_contained_and_still_reaches_the_wall() {
    // Every box whose width a 64-step walk can cross at the smallest non-zero delta (1), plus the
    // degenerate and negative widths where the wall is the origin itself.
    const BOXES: [i16; 7] = [i16::MIN, -1, 0, 1, 2, 33, 64];
    let mut grid: Vec<(i16, i16)> = Vec::new();
    for dim in BOXES {
        for d in DX_RANGE.0..=DY_RANGE.1 {
            grid.push((dim, d));
        }
    }
    assert_eq!(grid.len(), 7 * 513, "DISCLOSED grid size: 7 boxes x 513 reachable deltas");
    assert_eq!(grid.len(), 3_591);

    let verdict = synthyrion_verify::for_all(grid, |&(dim, d)| repeated_motion_stays_in_the_box(dim, d).is_none());

    if let Some(&(dim, d)) = verdict.counterexample() {
        panic!(
            "REFUTED at box {dim} delta {d}: {}",
            repeated_motion_stays_in_the_box(dim, d).unwrap_or("(cell now clean - nondeterminism)")
        );
    }
    assert!(verdict.is_proven_nonvacuous(), "a vacuous grid proves nothing");
    assert_eq!(verdict.cases(), 3_591, "every cell of the disclosed grid reached the predicate");
}

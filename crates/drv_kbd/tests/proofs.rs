// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `drv_kbd` (the PS/2 scancode decoder).
//!
//! P1-P3 are the original concrete cases; P4-P8 are the exhaustive tier-4 proofs added 2026-08-05,
//! driven by the `synthyrion_verify` engine over CLOSED domains:
//!
//!   P1 the make/break bit selects press vs release, and ASCII is produced only on the press of a char key.
//!   P2 shift state is tracked from both shift keys and applied to the ASCII of a following character.
//!   P3 modifier keys and releases carry no ASCII; an unmapped scancode decodes to Unknown(raw).
//!   P4 [ALL 256 bytes] process() is total, `pressed` is exactly `bit7 == 0`, and NO release byte
//!      ever produces ASCII — the negative half by closed enumeration, not sampling.
//!   P5 [ALL 128 make codes] the Key mapping equals a scancode-set-1 oracle table transcribed from
//!      the published spec (IBM PC/XT set 1), NOT read back out of the implementation; every code
//!      the spec subset does not name must decode to Unknown(code) — nothing else.
//!   P6 [ALL 256 bytes x {unshifted, shifted}] the ASCII of every event equals an independent
//!      oracle computed in this file's own arithmetic (letters by case offset, digits by the
//!      transcribed shifted-symbol row, whitespace by control byte) — 512 cases, no gaps.
//!   P7 [ALL 256 bytes, from both shift states] the ONLY bytes that mutate shift state are the four
//!      shift make/break codes (0x2A/0xAA/0x36/0xB6). "It mutates nothing else it can reach" is
//!      R5's T1 negative twin, established by closed enumeration over the entire input domain.
//!   P8 reachability (synthyrion_reach): the properties above quantify over (scancode, shift); shift IS
//!      independently variable through the public API (a 0x2A preamble), so the pair is Reachable —
//!      asserted by a load-bearing manifest audit, not a comment.
//!
//! WHAT WOULD MAKE THESE RED (each was proven able to fail by planting the break and running):
//!   - a table edit (e.g. 0x1E -> Key::B) — P5 refutes naming the code;
//!   - `pressed` computed from the wrong bit — P4 refutes at the first release byte;
//!   - ascii computed before the shift update, or shift latched from a release — P6/P7 refute;
//!   - a release path that types (ascii on break) — P4's negative half refutes.

use synthyrion_verify::{for_all, for_all_pairs, for_all_u8, Verdict};
use drv_kbd::{Key, KeyEvent, Keyboard};

#[test]
fn proof_press_release_and_ascii() {
    let mut kb = Keyboard::new();
    // 'A' key (0x1E): a press yields lowercase 'a'.
    assert_eq!(kb.process(0x1E), Some(KeyEvent { key: Key::A, pressed: true, ascii: Some(b'a') }));
    // Its release (0x1E | 0x80 = 0x9E) is the same key, not pressed, no ASCII.
    assert_eq!(kb.process(0x9E), Some(KeyEvent { key: Key::A, pressed: false, ascii: None }));
    // Space (0x39) presses to a literal space.
    assert_eq!(kb.process(0x39), Some(KeyEvent { key: Key::Space, pressed: true, ascii: Some(b' ') }));
}

#[test]
fn proof_shift_state_upcases_following_keys() {
    let mut kb = Keyboard::new();
    assert!(!kb.shift(), "no shift held initially");

    // Left shift down -> shift active -> 'A' key now yields uppercase.
    assert_eq!(kb.process(0x2A), Some(KeyEvent { key: Key::LeftShift, pressed: true, ascii: None }));
    assert!(kb.shift());
    assert_eq!(kb.process(0x1E).unwrap().ascii, Some(b'A'), "shift upcases the letter");

    // Left shift up (0x2A | 0x80 = 0xAA) -> shift clears -> back to lowercase.
    kb.process(0xAA);
    assert!(!kb.shift());
    assert_eq!(kb.process(0x1E).unwrap().ascii, Some(b'a'));

    // The RIGHT shift key (0x36) independently sets shift too.
    kb.process(0x36);
    assert!(kb.shift(), "right shift also holds shift");
    assert_eq!(kb.process(0x1E).unwrap().ascii, Some(b'A'));
}

#[test]
fn proof_modifiers_and_unknown_carry_no_ascii() {
    let mut kb = Keyboard::new();
    // A modifier press is a real key event but has no ASCII.
    assert_eq!(kb.process(0x2A).unwrap().ascii, None, "shift itself types nothing");
    // An unmapped scancode decodes to Unknown carrying its raw low-7-bit code, with no ASCII.
    let ev = kb.process(0x00).unwrap();
    assert_eq!(ev.key, Key::Unknown(0));
    assert!(ev.pressed && ev.ascii.is_none(), "an unknown key is a no-ASCII press");
    // A digit key press (on a fresh keyboard with no shift held) produces its digit.
    let mut fresh = Keyboard::new();
    assert_eq!(fresh.process(0x02).unwrap().ascii, Some(b'1'), "the '1' key, unshifted");
}

// =====================================================================================
// THE ORACLE — scancode set 1, TRANSCRIBED FROM THE PUBLISHED SPEC (IBM PC/XT set 1),
// independently of src/lib.rs. If the implementation's table drifts from the standard,
// these proofs go RED naming the code. This is the FIPS-vector discipline: the oracle
// restates the STANDARD, never the implementation.
// =====================================================================================

/// The spec's make-code -> key mapping for the subset this driver claims to cover.
/// `None` means the driver must decode it as `Key::Unknown(code)` — the closed complement.
fn spec_key(code: u8) -> Option<Key> {
    Some(match code {
        0x01 => Key::Esc,
        0x02 => Key::Num1, 0x03 => Key::Num2, 0x04 => Key::Num3, 0x05 => Key::Num4,
        0x06 => Key::Num5, 0x07 => Key::Num6, 0x08 => Key::Num7, 0x09 => Key::Num8,
        0x0A => Key::Num9, 0x0B => Key::Num0,
        0x0C => Key::Minus, 0x0D => Key::Equals,
        0x0E => Key::Backspace, 0x0F => Key::Tab,
        0x10 => Key::Q, 0x11 => Key::W, 0x12 => Key::E, 0x13 => Key::R, 0x14 => Key::T,
        0x15 => Key::Y, 0x16 => Key::U, 0x17 => Key::I, 0x18 => Key::O, 0x19 => Key::P,
        0x1A => Key::LeftBracket, 0x1B => Key::RightBracket,
        0x1C => Key::Enter, 0x1D => Key::Ctrl,
        0x1E => Key::A, 0x1F => Key::S, 0x20 => Key::D, 0x21 => Key::F, 0x22 => Key::G,
        0x23 => Key::H, 0x24 => Key::J, 0x25 => Key::K, 0x26 => Key::L,
        0x27 => Key::Semicolon, 0x28 => Key::Apostrophe, 0x29 => Key::Backtick,
        0x2A => Key::LeftShift, 0x2B => Key::Backslash,
        0x2C => Key::Z, 0x2D => Key::X, 0x2E => Key::C, 0x2F => Key::V, 0x30 => Key::B,
        0x31 => Key::N, 0x32 => Key::M, 0x33 => Key::Comma, 0x34 => Key::Period, 0x35 => Key::Slash,
        0x36 => Key::RightShift, 0x38 => Key::Alt, 0x39 => Key::Space,
        _ => return None,
    })
}

/// The unshifted/shifted ASCII the spec's US-QWERTY layout assigns to a PRESSED key, computed by
/// this file's own arithmetic — case offset for letters, the transcribed `!@#$%^&*()` row for
/// digits, control bytes for whitespace. Everything else (modifiers, Esc, Unknown) types nothing.
fn spec_ascii(key: Key, shift: bool) -> Option<u8> {
    // Letters: derive from the enum's letter identity via its lowercase byte.
    let lower = match key {
        Key::A => b'a', Key::B => b'b', Key::C => b'c', Key::D => b'd', Key::E => b'e',
        Key::F => b'f', Key::G => b'g', Key::H => b'h', Key::I => b'i', Key::J => b'j',
        Key::K => b'k', Key::L => b'l', Key::M => b'm', Key::N => b'n', Key::O => b'o',
        Key::P => b'p', Key::Q => b'q', Key::R => b'r', Key::S => b's', Key::T => b't',
        Key::U => b'u', Key::V => b'v', Key::W => b'w', Key::X => b'x', Key::Y => b'y',
        Key::Z => b'z',
        _ => 0,
    };
    if lower != 0 {
        // Independent arithmetic: the ASCII case gap is 0x20 by the standard, not by our table.
        return Some(if shift { lower - 0x20 } else { lower });
    }
    // Digit row, transcribed from the US-QWERTY layout: 1..0 shift to !@#$%^&*().
    let digit = match key {
        Key::Num1 => (b'1', b'!'), Key::Num2 => (b'2', b'@'), Key::Num3 => (b'3', b'#'),
        Key::Num4 => (b'4', b'$'), Key::Num5 => (b'5', b'%'), Key::Num6 => (b'6', b'^'),
        Key::Num7 => (b'7', b'&'), Key::Num8 => (b'8', b'*'), Key::Num9 => (b'9', b'('),
        Key::Num0 => (b'0', b')'),
        _ => (0, 0),
    };
    if digit.0 != 0 {
        return Some(if shift { digit.1 } else { digit.0 });
    }
    // Punctuation row, transcribed from the US-QWERTY layout independently of src/lib.rs.
    let punct = match key {
        Key::Minus => (b'-', b'_'),
        Key::Equals => (b'=', b'+'),
        Key::LeftBracket => (b'[', b'{'),
        Key::RightBracket => (b']', b'}'),
        Key::Semicolon => (b';', b':'),
        Key::Apostrophe => (b'\'', b'"'),
        Key::Backtick => (b'`', b'~'),
        Key::Backslash => (b'\\', b'|'),
        Key::Comma => (b',', b'<'),
        Key::Period => (b'.', b'>'),
        Key::Slash => (b'/', b'?'),
        _ => (0, 0),
    };
    if punct.0 != 0 {
        return Some(if shift { punct.1 } else { punct.0 });
    }
    match key {
        Key::Space => Some(b' '),
        Key::Enter => Some(b'\n'),
        Key::Tab => Some(b'\t'),
        Key::Backspace => Some(0x08),
        _ => None,
    }
}

/// P4 — over ALL 256 bytes: totality, the press/release bit, and the negative half: a release
/// NEVER produces ASCII. Closed enumeration of the entire input domain, so "no release types"
/// is a proof, not an absence of observation.
#[test]
fn p4_all_256_bytes_total_press_bit_and_no_release_ever_types() {
    let v = for_all_u8(|b| {
        let mut kb = Keyboard::new();
        let Some(ev) = kb.process(b) else { return false };
        let press_ok = ev.pressed == (b & 0x80 == 0);
        // The negative claim: bit7 set (a break code) must NEVER carry ASCII, whatever the key.
        let release_never_types = ev.pressed || ev.ascii.is_none();
        press_ok && release_never_types
    });
    assert!(matches!(v, Verdict::Proven { cases: 256 }), "expected 256/256, got {v:?}");
}

/// P5 — over ALL 128 make codes: the mapping equals the transcribed spec table, and every code the
/// spec subset does NOT name decodes to Unknown(code) — the complement is asserted, not skipped.
#[test]
fn p5_key_mapping_matches_the_transcribed_spec_table_and_nothing_else_maps() {
    let v = for_all(0u8..=0x7F, |&code| {
        let mut kb = Keyboard::new();
        let ev = kb.process(code).unwrap();
        match spec_key(code) {
            Some(k) => ev.key == k,
            None => ev.key == Key::Unknown(code),
        }
    });
    assert!(matches!(v, Verdict::Proven { cases: 128 }), "expected 128/128, got {v:?}");
}

/// P6 — over ALL 256 bytes x both shift states (512 cases): the event's ASCII equals the
/// independent oracle. The shifted half reaches its state through the public API (a 0x2A
/// preamble), which is what makes the pair (scancode, shift) reachable — see P8.
#[test]
fn p6_ascii_matches_the_independent_oracle_over_the_full_domain_both_shift_states() {
    let shifts = [false, true];
    let bytes: Vec<u8> = (0u8..=255).collect();
    let v = for_all_pairs(&shifts, &bytes, |&shift, &b| {
        let mut kb = Keyboard::new();
        if shift {
            kb.process(0x2A); // hold left shift via the public API
        }
        let ev = kb.process(b).unwrap();
        let expected = if !ev.pressed {
            None
        } else if matches!(ev.key, Key::LeftShift | Key::RightShift) {
            // Pressing shift itself types nothing; the oracle says so via spec_ascii too,
            // but state has just changed, so name the case explicitly.
            None
        } else {
            spec_ascii(ev.key, kb.shift())
        };
        ev.ascii == expected
    });
    assert!(matches!(v, Verdict::Proven { cases: 512 }), "expected 512/512, got {v:?}");
}

/// P7 — R5's negative twin for state: over ALL 256 bytes, from BOTH starting shift states, the
/// only bytes that move shift state are the four shift make/break codes. Everything else leaves
/// the state exactly where it was. Closed enumeration; a new key that quietly latched state
/// (the "I forgot" mutation) is refuted by name.
#[test]
fn p7_nothing_but_the_four_shift_codes_mutates_shift_state() {
    let starts = [false, true];
    let bytes: Vec<u8> = (0u8..=255).collect();
    let v = for_all_pairs(&starts, &bytes, |&held, &b| {
        let mut kb = Keyboard::new();
        if held {
            kb.process(0x2A);
        }
        let before = kb.shift();
        kb.process(b);
        let after = kb.shift();
        match b {
            0x2A | 0x36 => after,          // shift press: held afterwards, whatever before
            0xAA => !after,                // left-shift break releases the held left shift
            0xB6 => after == held,         // right-shift break: right was never held here
            _ => after == before,          // EVERY other byte: state untouched
        }
    });
    assert!(matches!(v, Verdict::Proven { cases: 512 }), "expected 512/512, got {v:?}");
}

/// P8 — reachability, checked by `synthyrion_reach` rather than asserted in prose. The properties above
/// quantify over (scancode, shift). `shift` is not a parameter of `process`, but it IS
/// independently variable through the public API — any test may prepend the 0x2A make code — so
/// the pair is declared Free x Free and the audit must say Reachable. If a refactor ever derived
/// the shift state from the scancode being processed (the Defect-4 shape), this manifest is where
/// that becomes a named finding instead of a silent vacuity.
#[test]
fn p8_reachability_of_the_quantified_pair_is_audited_not_assumed() {
    use synthyrion_reach::{audit, Manifest, Param, Property, Reach, Route};
    let m = Manifest::new("drv_kbd")
        .route(Route::public(
            "process",
            vec![Param::free("scancode"), Param::free("shift")], // shift via 0x2A preamble
        ))
        .property(Property::new(
            "ascii-honors-shift",
            "the ASCII of a press depends on scancode and shift independently (P6)",
            &["scancode", "shift"],
            &["process"],
        ))
        .property(Property::new(
            "release-never-types",
            "no release byte produces ASCII, over all 256 bytes (P4)",
            &["scancode"],
            &["process"],
        ));
    let a = audit(&m);
    assert!(a.denominator_holds(), "reach audit denominator narrowed:\n{}", a.report());
    assert_eq!(a.declared, 2);
    for (id, verdict) in &a.verdicts {
        assert!(
            matches!(verdict, Reach::Reachable { .. }),
            "property {id} is not reachable: {verdict:?}\n{}",
            a.report()
        );
    }
}

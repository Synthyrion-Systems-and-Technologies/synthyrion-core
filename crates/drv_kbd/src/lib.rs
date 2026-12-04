// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — PS/2 keyboard scancode **decoder** (`drv_kbd`).
//!
//! This is the *safe data model* of a PS/2 keyboard: it turns a stream of raw **scancode bytes**
//! (scancode set 1, US QWERTY) into typed [`KeyEvent`]s. It is deliberately **only** the decoder — no
//! hardware. The real driver reads the raw byte from the PS/2 data port (`0x60`); that `in`-instruction
//! is `unsafe` and lives in `synthyrion_hal` / the concrete driver, **not** here. This crate just interprets
//! the byte: it decodes press/release, maps the code to a [`Key`], tracks shift state, and yields an
//! optional ASCII byte. Everything is a small fixed match — **no `alloc`**, no external deps, no `unsafe`
//! (`#![forbid(unsafe_code)]`).
//!
//! ## Scancode set 1
//!
//! A *make* code (key press) is in the range `0x01..=0x58`. The matching *break* code (key release) is
//! `make | 0x80`. So a byte with bit 7 set is a **release** of `byte & 0x7F`; a byte with bit 7 clear is
//! a **press** of that same low-7-bit code.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

/// A key on the (subset of the) US QWERTY keyboard that this decoder recognizes. Codes it does not map
/// decode to [`Key::Unknown`] carrying the raw low-7-bit scancode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key {
    // Letters.
    A,
    B,
    C,
    D,
    E,
    F,
    G,
    H,
    I,
    J,
    K,
    L,
    M,
    N,
    O,
    P,
    Q,
    R,
    S,
    T,
    U,
    V,
    W,
    X,
    Y,
    Z,
    // Digit row (the number, not the shifted symbol).
    Num0,
    Num1,
    Num2,
    Num3,
    Num4,
    Num5,
    Num6,
    Num7,
    Num8,
    Num9,
    // Punctuation / symbol keys (unshifted glyph on the keycap; see `symbol_ascii` for the shifted
    // glyph each produces).
    Minus,        // '-' / '_'
    Equals,       // '=' / '+'
    LeftBracket,  // '[' / '{'
    RightBracket, // ']' / '}'
    Semicolon,    // ';' / ':'
    Apostrophe,   // '\'' / '"'
    Backtick,     // '`' / '~'
    Backslash,    // '\\' / '|'
    Comma,        // ',' / '<'
    Period,       // '.' / '>'
    Slash,        // '/' / '?'
    // Whitespace / control keys.
    Enter,
    Space,
    Backspace,
    Tab,
    Esc,
    // Modifiers.
    LeftShift,
    RightShift,
    Ctrl,
    Alt,
    /// A scancode this decoder does not map, carrying its raw low-7-bit value.
    Unknown(u8),
}

/// One decoded keyboard event: the [`Key`], whether this was a press (`true`) or a release (`false`),
/// and — only for a **press** of a character key — the ASCII byte it produces (honoring shift). Modifier
/// keys and all releases carry `ascii: None`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyEvent {
    pub key: Key,
    pub pressed: bool,
    pub ascii: Option<u8>,
}

/// Map a low-7-bit scancode-set-1 *make* code to the [`Key`] it names. Unmapped codes become
/// [`Key::Unknown`].
fn decode_key(code: u8) -> Key {
    match code {
        0x01 => Key::Esc,
        0x02 => Key::Num1,
        0x03 => Key::Num2,
        0x04 => Key::Num3,
        0x05 => Key::Num4,
        0x06 => Key::Num5,
        0x07 => Key::Num6,
        0x08 => Key::Num7,
        0x09 => Key::Num8,
        0x0A => Key::Num9,
        0x0B => Key::Num0,
        0x0C => Key::Minus,
        0x0D => Key::Equals,
        0x0E => Key::Backspace,
        0x0F => Key::Tab,
        0x10 => Key::Q,
        0x11 => Key::W,
        0x12 => Key::E,
        0x13 => Key::R,
        0x14 => Key::T,
        0x15 => Key::Y,
        0x16 => Key::U,
        0x17 => Key::I,
        0x18 => Key::O,
        0x19 => Key::P,
        0x1A => Key::LeftBracket,
        0x1B => Key::RightBracket,
        0x1C => Key::Enter,
        0x1D => Key::Ctrl,
        0x1E => Key::A,
        0x1F => Key::S,
        0x20 => Key::D,
        0x21 => Key::F,
        0x22 => Key::G,
        0x23 => Key::H,
        0x24 => Key::J,
        0x25 => Key::K,
        0x26 => Key::L,
        0x27 => Key::Semicolon,
        0x28 => Key::Apostrophe,
        0x29 => Key::Backtick,
        0x2A => Key::LeftShift,
        0x2B => Key::Backslash,
        0x2C => Key::Z,
        0x2D => Key::X,
        0x2E => Key::C,
        0x2F => Key::V,
        0x30 => Key::B,
        0x31 => Key::N,
        0x32 => Key::M,
        0x33 => Key::Comma,
        0x34 => Key::Period,
        0x35 => Key::Slash,
        0x36 => Key::RightShift,
        0x38 => Key::Alt,
        0x39 => Key::Space,
        other => Key::Unknown(other),
    }
}

/// The unshifted lowercase ASCII byte for a letter key, or `None` if `key` is not a letter.
fn letter_ascii(key: Key) -> Option<u8> {
    let b = match key {
        Key::A => b'a',
        Key::B => b'b',
        Key::C => b'c',
        Key::D => b'd',
        Key::E => b'e',
        Key::F => b'f',
        Key::G => b'g',
        Key::H => b'h',
        Key::I => b'i',
        Key::J => b'j',
        Key::K => b'k',
        Key::L => b'l',
        Key::M => b'm',
        Key::N => b'n',
        Key::O => b'o',
        Key::P => b'p',
        Key::Q => b'q',
        Key::R => b'r',
        Key::S => b's',
        Key::T => b't',
        Key::U => b'u',
        Key::V => b'v',
        Key::W => b'w',
        Key::X => b'x',
        Key::Y => b'y',
        Key::Z => b'z',
        _ => return None,
    };
    Some(b)
}

/// The digit-row ASCII for a number key: the plain digit when `shift` is false, or the shifted symbol
/// (`1..0` -> `!@#$%^&*()`) when `shift` is true. `None` if `key` is not a digit key.
fn digit_ascii(key: Key, shift: bool) -> Option<u8> {
    let b = match key {
        Key::Num1 => if shift { b'!' } else { b'1' },
        Key::Num2 => if shift { b'@' } else { b'2' },
        Key::Num3 => if shift { b'#' } else { b'3' },
        Key::Num4 => if shift { b'$' } else { b'4' },
        Key::Num5 => if shift { b'%' } else { b'5' },
        Key::Num6 => if shift { b'^' } else { b'6' },
        Key::Num7 => if shift { b'&' } else { b'7' },
        Key::Num8 => if shift { b'*' } else { b'8' },
        Key::Num9 => if shift { b'(' } else { b'9' },
        Key::Num0 => if shift { b')' } else { b'0' },
        _ => return None,
    };
    Some(b)
}

/// The unshifted/shifted ASCII pair for a punctuation key (`-=[];'`\,./` and backtick), or `None` if
/// `key` is not one of these. US QWERTY pairing.
fn symbol_ascii(key: Key, shift: bool) -> Option<u8> {
    let b = match key {
        Key::Minus => if shift { b'_' } else { b'-' },
        Key::Equals => if shift { b'+' } else { b'=' },
        Key::LeftBracket => if shift { b'{' } else { b'[' },
        Key::RightBracket => if shift { b'}' } else { b']' },
        Key::Semicolon => if shift { b':' } else { b';' },
        Key::Apostrophe => if shift { b'"' } else { b'\'' },
        Key::Backtick => if shift { b'~' } else { b'`' },
        Key::Backslash => if shift { b'|' } else { b'\\' },
        Key::Comma => if shift { b'<' } else { b',' },
        Key::Period => if shift { b'>' } else { b'.' },
        Key::Slash => if shift { b'?' } else { b'/' },
        _ => return None,
    };
    Some(b)
}

/// The ASCII byte a **pressed** `key` produces given the current `shift` state, or `None` for keys that
/// carry no ASCII (modifiers, Esc, unmapped codes). Letters lowercase unless shifted; digits give the
/// digit unless shifted; punctuation keys give their unshifted glyph unless shifted; Space/Enter/Tab/
/// Backspace give their control bytes.
fn ascii_for_press(key: Key, shift: bool) -> Option<u8> {
    if let Some(b) = letter_ascii(key) {
        return Some(if shift { b.to_ascii_uppercase() } else { b });
    }
    if let Some(b) = digit_ascii(key, shift) {
        return Some(b);
    }
    if let Some(b) = symbol_ascii(key, shift) {
        return Some(b);
    }
    match key {
        Key::Space => Some(b' '),
        Key::Enter => Some(b'\n'),
        Key::Tab => Some(b'\t'),
        Key::Backspace => Some(0x08),
        _ => None,
    }
}

/// A PS/2 keyboard decoder that tracks shift state across the byte stream. Feed it raw scancode bytes
/// via [`process`](Self::process); it yields decoded [`KeyEvent`]s.
#[derive(Clone, Copy, Debug, Default)]
pub struct Keyboard {
    left_shift: bool,
    right_shift: bool,
}

impl Keyboard {
    /// A fresh decoder with no keys held.
    pub fn new() -> Self {
        Keyboard { left_shift: false, right_shift: false }
    }

    /// `true` while either shift key is held down.
    pub fn shift(&self) -> bool {
        self.left_shift || self.right_shift
    }

    /// Feed one raw scancode byte and get the decoded event.
    ///
    /// - Bit 7 of the byte selects press (clear) vs release (set); the low 7 bits are the make code,
    ///   mapped to a [`Key`] via the scancode-set-1 table.
    /// - Shift state is updated when a shift key is pressed or released, so it is correct *before* the
    ///   ASCII of any following character key is computed.
    /// - `ascii` is `Some` only for a **press** of a character key (letters, digits, Space, Enter, Tab,
    ///   Backspace), honoring the current shift state. Modifier keys and every release give `None`.
    ///
    /// Always returns `Some` for the mapped key (including [`Key::Unknown`] for unmapped codes); the
    /// return is an `Option` to leave room for bytes that produce no event (e.g. future handling of the
    /// `0xE0` extended prefix).
    pub fn process(&mut self, scancode: u8) -> Option<KeyEvent> {
        let pressed = scancode & 0x80 == 0;
        let code = scancode & 0x7F;
        let key = decode_key(code);

        // Update shift state first, so a character key in the same or a following byte sees it.
        match key {
            Key::LeftShift => self.left_shift = pressed,
            Key::RightShift => self.right_shift = pressed,
            _ => {}
        }

        let ascii = if pressed { ascii_for_press(key, self.shift()) } else { None };

        Some(KeyEvent { key, pressed, ascii })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn press_a_is_lowercase() {
        let mut kb = Keyboard::new();
        let ev = kb.process(0x1E).unwrap();
        assert_eq!(ev, KeyEvent { key: Key::A, pressed: true, ascii: Some(b'a') });
    }

    #[test]
    fn shift_held_press_a_is_uppercase() {
        let mut kb = Keyboard::new();
        // LeftShift press first.
        let sh = kb.process(0x2A).unwrap();
        assert_eq!(sh, KeyEvent { key: Key::LeftShift, pressed: true, ascii: None });
        assert!(kb.shift());
        let ev = kb.process(0x1E).unwrap();
        assert_eq!(ev, KeyEvent { key: Key::A, pressed: true, ascii: Some(b'A') });
    }

    #[test]
    fn release_a_has_no_ascii() {
        let mut kb = Keyboard::new();
        let ev = kb.process(0x9E).unwrap(); // 0x1E | 0x80
        assert_eq!(ev, KeyEvent { key: Key::A, pressed: false, ascii: None });
    }

    #[test]
    fn shift_release_clears_state() {
        let mut kb = Keyboard::new();
        kb.process(0x2A); // shift down
        assert!(kb.shift());
        let rel = kb.process(0xAA).unwrap(); // 0x2A | 0x80 -> shift up
        assert_eq!(rel, KeyEvent { key: Key::LeftShift, pressed: false, ascii: None });
        assert!(!kb.shift());
        // Next A is lowercase again.
        let ev = kb.process(0x1E).unwrap();
        assert_eq!(ev.ascii, Some(b'a'));
    }

    #[test]
    fn right_shift_also_uppercases() {
        let mut kb = Keyboard::new();
        kb.process(0x36); // RightShift down
        assert!(kb.shift());
        let ev = kb.process(0x1E).unwrap();
        assert_eq!(ev.ascii, Some(b'A'));
    }

    #[test]
    fn digit_one_plain_and_shifted() {
        let mut kb = Keyboard::new();
        let ev = kb.process(0x02).unwrap();
        assert_eq!(ev, KeyEvent { key: Key::Num1, pressed: true, ascii: Some(b'1') });
        kb.process(0x2A); // shift down
        let ev = kb.process(0x02).unwrap();
        assert_eq!(ev.ascii, Some(b'!'));
    }

    #[test]
    fn all_shifted_digit_symbols() {
        let mut kb = Keyboard::new();
        kb.process(0x2A); // shift down
        // (make code, expected shifted symbol) for 1..9,0 = 0x02..0x0B.
        let cases = [
            (0x02u8, b'!'),
            (0x03, b'@'),
            (0x04, b'#'),
            (0x05, b'$'),
            (0x06, b'%'),
            (0x07, b'^'),
            (0x08, b'&'),
            (0x09, b'*'),
            (0x0A, b'('),
            (0x0B, b')'),
        ];
        for (code, sym) in cases {
            let ev = kb.process(code).unwrap();
            assert_eq!(ev.ascii, Some(sym));
        }
    }

    #[test]
    fn enter_space_tab_backspace_ascii() {
        let mut kb = Keyboard::new();
        assert_eq!(kb.process(0x1C).unwrap().ascii, Some(b'\n'));
        assert_eq!(kb.process(0x39).unwrap().ascii, Some(b' '));
        assert_eq!(kb.process(0x0F).unwrap().ascii, Some(b'\t'));
        assert_eq!(kb.process(0x0E).unwrap().ascii, Some(0x08));
    }

    #[test]
    fn modifier_press_has_no_ascii() {
        let mut kb = Keyboard::new();
        let ev = kb.process(0x2A).unwrap(); // LeftShift press
        assert_eq!(ev, KeyEvent { key: Key::LeftShift, pressed: true, ascii: None });
        let ctrl = kb.process(0x1D).unwrap(); // LeftCtrl press
        assert_eq!(ctrl, KeyEvent { key: Key::Ctrl, pressed: true, ascii: None });
        let alt = kb.process(0x38).unwrap(); // LeftAlt press
        assert_eq!(alt, KeyEvent { key: Key::Alt, pressed: true, ascii: None });
    }

    #[test]
    fn esc_has_no_ascii() {
        let mut kb = Keyboard::new();
        let ev = kb.process(0x01).unwrap();
        assert_eq!(ev, KeyEvent { key: Key::Esc, pressed: true, ascii: None });
    }

    #[test]
    fn unmapped_code_is_unknown_no_ascii() {
        let mut kb = Keyboard::new();
        // 0x56 is not in our table (still a valid make range but unmapped here).
        let ev = kb.process(0x56).unwrap();
        assert_eq!(ev, KeyEvent { key: Key::Unknown(0x56), pressed: true, ascii: None });
        // Its release: bit7 set, low bits 0x56.
        let rel = kb.process(0xD6).unwrap();
        assert_eq!(rel, KeyEvent { key: Key::Unknown(0x56), pressed: false, ascii: None });
    }

    #[test]
    fn minus_key_decodes_to_dash() {
        let mut kb = Keyboard::new();
        let ev = kb.process(0x0C).unwrap();
        assert_eq!(ev, KeyEvent { key: Key::Minus, pressed: true, ascii: Some(b'-') });
    }

    #[test]
    fn minus_key_shifted_is_underscore() {
        let mut kb = Keyboard::new();
        kb.process(0x2A); // shift down
        let ev = kb.process(0x0C).unwrap();
        assert_eq!(ev, KeyEvent { key: Key::Minus, pressed: true, ascii: Some(b'_') });
    }

    #[test]
    fn punctuation_row_maps() {
        let mut kb = Keyboard::new();
        // (make code, key, unshifted ascii)
        let cases = [
            (0x0Cu8, Key::Minus, b'-'),
            (0x0D, Key::Equals, b'='),
            (0x1A, Key::LeftBracket, b'['),
            (0x1B, Key::RightBracket, b']'),
            (0x27, Key::Semicolon, b';'),
            (0x28, Key::Apostrophe, b'\''),
            (0x29, Key::Backtick, b'`'),
            (0x2B, Key::Backslash, b'\\'),
            (0x33, Key::Comma, b','),
            (0x34, Key::Period, b'.'),
            (0x35, Key::Slash, b'/'),
        ];
        for (code, key, ascii) in cases {
            let ev = kb.process(code).unwrap();
            assert_eq!(ev, KeyEvent { key, pressed: true, ascii: Some(ascii) });
        }
    }

    /// General capability proof: an all-caps, dashed string (uppercase letters via held Shift, plus
    /// the `-` key) must be fully typeable end to end. `INSTALL-ERASE-NETBOOT` was literally the
    /// install-arm confirmation token until 2026-09, when it was found untypeable on real hardware --
    /// the decoder at the time mapped neither Shift-driven capitals' dash-key at all, only lowercase
    /// letters + space -- and the token was changed to the lowercase-only `eraseandinstallnetboot`
    /// (see `production_netboot_arm_token_is_typeable` below) rather than depend on this wider path.
    /// This test is kept because the underlying gap (Shift + `-` unmapped) was real and the decoder
    /// must still get it right for whatever else needs capitals and dashes.
    #[test]
    fn uppercase_and_dash_string_is_typeable() {
        const TOKEN: &str = "INSTALL-ERASE-NETBOOT";

        // Explicit (char, scancode) table covering every character in the token, in order.
        let table: &[(char, u8)] = &[
            ('I', 0x17),
            ('N', 0x31),
            ('S', 0x1F),
            ('T', 0x14),
            ('A', 0x1E),
            ('L', 0x26),
            ('L', 0x26),
            ('-', 0x0C),
            ('E', 0x12),
            ('R', 0x13),
            ('A', 0x1E),
            ('S', 0x1F),
            ('E', 0x12),
            ('-', 0x0C),
            ('N', 0x31),
            ('E', 0x12),
            ('T', 0x14),
            ('B', 0x30),
            ('O', 0x18),
            ('O', 0x18),
            ('T', 0x14),
        ];
        assert_eq!(table.len(), TOKEN.chars().count());

        // Model a real operator: LeftShift is held only while typing an uppercase letter, and released
        // for '-' (shift+'-' decodes to '_', not '-' -- correctly, since that is what a real keyboard
        // does). This is exactly how someone types capitals-and-dashes on physical hardware.
        let mut kb = Keyboard::new();
        let mut shift_down = false;
        let mut produced = String::new();
        for (expected_char, code) in table {
            let needs_shift = expected_char.is_ascii_uppercase();
            if needs_shift != shift_down {
                kb.process(0x2A | if needs_shift { 0x00 } else { 0x80 }); // press/release LeftShift
                shift_down = needs_shift;
            }
            assert_eq!(kb.shift(), needs_shift);
            let ev = kb.process(*code).unwrap();
            let ascii = ev.ascii.expect("every token character must decode to an ASCII byte");
            produced.push(ascii as char);
            assert_eq!(ascii as char, *expected_char);
        }
        assert_eq!(produced, TOKEN);
    }

    /// The ACTUAL production install-arm confirmation token as of 2026-09 (`main.rs`'s
    /// `eraseandinstallnetboot`, and the disk-index form `eraseandinstall<idx>`): lowercase letters
    /// only, no shift, no dash, no digit for the netboot form. Deliberately typeable from the smallest
    /// part of the keymap (the part that was already working before this decoder gained Shift/dash/
    /// symbol support), so it does not depend on the wider fix proven above.
    #[test]
    fn production_netboot_arm_token_is_typeable() {
        const TOKEN: &str = "eraseandinstallnetboot";
        // (scancode) for each letter of "eraseandinstallnetboot", no shift held anywhere.
        let scancodes: &[u8] = &[
            0x12, 0x13, 0x1E, 0x1F, 0x12, // e r a s e
            0x1E, 0x31, 0x20, // a n d
            0x17, 0x31, 0x1F, 0x14, 0x1E, 0x26, 0x26, // i n s t a l l
            0x31, 0x12, 0x14, 0x30, 0x18, 0x18, 0x14, // n e t b o o t
        ];
        let mut kb = Keyboard::new();
        assert!(!kb.shift(), "the production token needs no shift at all");
        let mut produced = String::new();
        for code in scancodes {
            let ev = kb.process(*code).unwrap();
            let ascii = ev.ascii.expect("every character of the production token must decode");
            produced.push(ascii as char);
        }
        assert_eq!(produced, TOKEN);
    }

    /// Weaker, more direct proof that the three character classes the (now-historical, all-caps)
    /// token needed -- letters, digits, and the dash -- all decode, independent of the exact token
    /// string. Digits are exercised too since the brief requires the full printable set to work.
    #[test]
    fn letters_digits_and_dash_all_decode() {
        let mut kb = Keyboard::new();
        assert_eq!(kb.process(0x1E).unwrap().ascii, Some(b'a')); // A
        assert_eq!(kb.process(0x02).unwrap().ascii, Some(b'1')); // Num1
        assert_eq!(kb.process(0x0C).unwrap().ascii, Some(b'-')); // Minus
    }

    #[test]
    fn qwerty_row_maps() {
        let mut kb = Keyboard::new();
        let cases = [
            (0x10u8, Key::Q, b'q'),
            (0x11, Key::W, b'w'),
            (0x12, Key::E, b'e'),
            (0x13, Key::R, b'r'),
            (0x14, Key::T, b't'),
            (0x15, Key::Y, b'y'),
            (0x16, Key::U, b'u'),
            (0x17, Key::I, b'i'),
            (0x18, Key::O, b'o'),
            (0x19, Key::P, b'p'),
        ];
        for (code, key, ascii) in cases {
            let ev = kb.process(code).unwrap();
            assert_eq!(ev, KeyEvent { key, pressed: true, ascii: Some(ascii) });
        }
    }
}

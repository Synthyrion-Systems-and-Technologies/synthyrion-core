// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `drv_mouse` + `drv_kbd` — the legacy input subsystem.
//!
//! The GUI's input comes from two legacy devices; this proves they decode into one shared event stream: a
//! keystroke becomes an ASCII key event and a mouse packet becomes a motion+button event, side by side.

use drv_kbd::Keyboard;
use drv_mouse::{Mouse, MouseEvent};

#[derive(Debug, PartialEq)]
enum Input {
    Key(u8),
    Mouse(MouseEvent),
}

#[test]
fn keyboard_and_mouse_share_one_input_stream() {
    let mut kb = Keyboard::new();
    let mut ms = Mouse::new();
    let mut stream: Vec<Input> = Vec::new();

    // A keystroke: scancode 0x12 = 'e'.
    if let Some(ev) = kb.process(0x12) {
        if let Some(a) = ev.ascii {
            stream.push(Input::Key(a));
        }
    }
    // A left-click while moving +4 in X.
    ms.process(0x09); // sync + left button
    ms.process(4);
    if let Some(m) = ms.process(0) {
        stream.push(Input::Mouse(m));
    }

    assert_eq!(stream.len(), 2, "both devices produced an event");
    assert_eq!(stream[0], Input::Key(b'e'));
    match stream[1] {
        Input::Mouse(m) => assert!(m.left && m.dx == 4, "the click-move decoded"),
        _ => panic!("expected a mouse event"),
    }
}

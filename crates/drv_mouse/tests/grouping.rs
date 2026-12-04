// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: input subsystem → omnibox — `drv_mouse` + `drv_kbd` + `synthyrion_omni`.
//!
//! The whole human-facing loop in miniature: a click focuses the bar, keystrokes fill it, and the typed line
//! is routed to the right faculty by the omnibox. One search bar, driven by the real input devices.

use synthyrion_omni::{Intent, Router};
use drv_kbd::Keyboard;
use drv_mouse::Mouse;

#[test]
fn click_to_focus_type_a_command_and_route_it() {
    let mut router = Router::new();
    router.register_command("help");
    let mut kb = Keyboard::new();
    let mut ms = Mouse::new();

    // Left-click focuses the search bar.
    ms.process(0x09);
    ms.process(0);
    let click = ms.process(0).expect("a packet");
    assert!(click.left, "the click is detected → bar focused");

    // Type "help" (scancodes h e l p).
    let mut line = String::new();
    for sc in [0x23u8, 0x12, 0x26, 0x19] {
        if let Some(ev) = kb.process(sc) {
            if let Some(a) = ev.ascii {
                line.push(a as char);
            }
        }
    }
    assert_eq!(line, "help");

    // Submit → the omnibox routes it to the help command.
    match router.route(&line) {
        Intent::Command { name, .. } => assert_eq!(name, "help"),
        other => panic!("expected Command, got {other:?}"),
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! USB HID **boot-protocol mouse** report decoder (OS-GUI-1, 2026-10-01).
//!
//! A boot-protocol mouse report is 3 bytes (4 with a wheel): byte 0 = button bits (bit0 left, bit1
//! right, bit2 middle), bytes 1 and 2 = signed 8-bit relative X and Y (Y positive = DOWN, already the
//! screen convention, unlike PS/2), optional byte 3 = signed wheel. Facts from the public USB HID 1.11
//! boot-interface description; nothing ported. The result is the same [`MouseEvent`] the PS/2 decoder
//! produces, so everything above (cursor, window manager) is blind to which bus the mouse is on.
//!
//! This module is the decoder only. Enumerating the boot-protocol mouse interface and polling its
//! interrupt endpoint is `xhci.rs`'s job (phase 2 of the GUI design).

use crate::MouseEvent;

/// Decode one report. `None` for a report shorter than 3 bytes (a truncated transfer is not a mouse
/// event). Extra bytes beyond the first three (wheel, vendor data) are ignored.
pub fn decode(report: &[u8]) -> Option<MouseEvent> {
    if report.len() < 3 {
        return None;
    }
    let b = report[0];
    Some(MouseEvent {
        dx: report[1] as i8 as i16,
        dy: report[2] as i8 as i16,
        left: b & 0x01 != 0,
        right: b & 0x02 != 0,
        middle: b & 0x04 != 0,
    })
}

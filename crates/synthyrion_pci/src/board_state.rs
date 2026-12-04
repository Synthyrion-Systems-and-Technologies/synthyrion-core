// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Board-state policy: what SYNTHYRION may do to CMOS and to the board's persistent registers** (lane DOM-RTL8168, DESKTOP-NIC-REGRESSION-1, 2026-10-19).
//!
//! The owner's desktop lost its onboard LAN (and the firmware's network-boot option) across a restart, and only removing the CMOS coin battery brought it back: the state
//! was in CMOS NVRAM or in the southbridge's RTC/VBAT well. The kernel never lost the NIC while RUNNING; the bad write, whatever it was, happened during a session and
//! showed at the next POST. This module is the rule that makes the question closed from now on, in safe code the host tests drive both ways:
//!
//! * **CMOS is read-only to SYNTHYRION.** [`cmos_write_allowed`] is always an error. The kernel's single accessor (`hw_regions::cmos_read_time`) reads only the RTC TIME
//!   registers ([`cmos_time_index_ok`]); the board-state dump (`boarddump`) reads the whole 128-byte banks through [`cmos_diag_index_ok`] (everything except register 0x0C,
//!   whose read clears the RTC's interrupt flags). Port 0x70's bit 7 is the NMI mask, not storage: the accessor always sends it SET, which is how stage 2 left it.
//! * [`Refusal`] names every refusal so the serial line says which rule stopped it.
//! * [`render`] / [`checksum`] are the dump's fixed format and the AT-compatible CMOS checksum (bytes 0x10..=0x2D summed, stored big-endian at 0x2E/0x2F), so a diff of two
//!   dumps is a diff of text.

use alloc::format;
use alloc::string::String;

/// Why a board-state access was refused. Stable names for the log.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// Any write to CMOS (ports 0x71 / 0x73) is forbidden.
    CmosWrite,
    /// A CMOS INDEX outside the RTC time registers was selected by a non-diagnostic caller.
    CmosIndexNotTime,
    /// A diagnostic read of an index that has a read side effect (0x0C) or lies outside the 128-byte bank.
    CmosDiagIndex,
}

impl Refusal {
    pub fn label(self) -> &'static str {
        match self {
            Refusal::CmosWrite => "cmos-write-forbidden",
            Refusal::CmosIndexNotTime => "cmos-index-not-rtc-time",
            Refusal::CmosDiagIndex => "cmos-diag-index-refused",
        }
    }
}

/// The RTC time registers the kernel actually reads (seconds, minutes, hours, weekday, day, month, year) and Status A (the update-in-progress bit).
pub const fn cmos_time_index_ok(idx: u8) -> bool {
    matches!(idx & 0x7F, 0x00 | 0x02 | 0x04 | 0x06 | 0x07 | 0x08 | 0x09 | 0x0A)
}

/// A diagnostic read: any index of the 128-byte bank except 0x0C (Status C: reading it clears the interrupt flags -- a side effect).
pub const fn cmos_diag_index_ok(idx: u8) -> bool {
    idx < 0x80 && idx != 0x0C
}

/// Check an index for the time-register accessor.
pub fn check_time_read(idx: u8) -> Result<(), Refusal> {
    if cmos_time_index_ok(idx) {
        Ok(())
    } else {
        Err(Refusal::CmosIndexNotTime)
    }
}

/// Check an index for the diagnostic dump.
pub fn check_diag_read(idx: u8) -> Result<(), Refusal> {
    if cmos_diag_index_ok(idx) {
        Ok(())
    } else {
        Err(Refusal::CmosDiagIndex)
    }
}

/// CMOS is never written by SYNTHYRION, for any index, value or caller.
pub fn cmos_write_allowed(_idx: u8, _value: u8) -> Result<(), Refusal> {
    Err(Refusal::CmosWrite)
}

/// The AT-compatible CMOS checksum: the sum of bytes 0x10..=0x2D (16 bits), as the firmware stores it big-endian at 0x2E/0x2F.
pub fn checksum(bank: &[u8; 128]) -> u16 {
    bank[0x10..=0x2D].iter().fold(0u16, |a, &b| a.wrapping_add(u16::from(b)))
}

/// One 16-byte row of the dump: `<label> <offset hex 2>: bb bb ... bb` (a missing byte -- an index the dump refused to read -- is `--`). Fixed format, diffable.
pub fn render(label: &str, offset: u16, bytes: &[Option<u8>]) -> String {
    let mut s = format!("{label} {offset:03x}:");
    for b in bytes {
        match b {
            Some(v) => s.push_str(&format!(" {v:02x}")),
            None => s.push_str(" --"),
        }
    }
    s.push('\n');
    s
}

/// The CMOS checksum line: `CMOS-SUM bank=<n> computed=<xxxx> stored=<xxxx> ok=<0|1>`.
pub fn sum_line(bank: u8, data: &[u8; 128]) -> String {
    let computed = checksum(data);
    let stored = (u16::from(data[0x2E]) << 8) | u16::from(data[0x2F]);
    format!("CMOS-SUM bank={bank} computed={computed:04x} stored={stored:04x} ok={}\n", u8::from(computed == stored))
}

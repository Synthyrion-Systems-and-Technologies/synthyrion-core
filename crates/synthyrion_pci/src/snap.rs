// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Reading the boot-step snapshot table** (lane DOM-RTL8168, DESKTOP-NIC-REGRESSION-1, 2026-10-19). `kernel_legacy/src/nic_snap.rs` takes one row per boot step,
//! `S<nn> <label> RTK=<n> |...`, where `RTK` counts the Realtek functions on the bus at that moment. [`verdict`] reads the rows in order and says, in words the
//! screen can print, WHERE the Realtek device was lost (the first row with none after a row with some), or that it was already absent at the very first row (so
//! nothing SYNTHYRION did could have removed it), or that it was present throughout, or that it appeared late. Pure and safe so a table is judged both ways on the host.

/// One parsed row: its step number, its label and its Realtek count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row<'a> {
    pub step: u32,
    pub label: &'a str,
    pub rtk: u32,
}

/// Parse `S<nn> <label> RTK=<n> ...`. `None` for any other line.
pub fn parse_row(line: &str) -> Option<Row<'_>> {
    let rest = line.strip_prefix('S')?;
    let (num, rest) = rest.split_once(' ')?;
    let step: u32 = num.parse().ok()?;
    let rest = rest.trim_start();
    let (label, rest) = rest.split_once(' ')?;
    let rest = rest.trim_start().strip_prefix("RTK=")?;
    let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
    let rtk: u32 = rest[..end].parse().ok()?;
    Some(Row { step, label, rtk })
}

/// What the table says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict<'a> {
    /// No rows.
    Empty,
    /// A Realtek device on every row.
    PresentThroughout,
    /// None on the FIRST row and never any later: the firmware handed over a bus with no Realtek device on it; nothing SYNTHYRION ran could have removed it.
    AbsentFromTheStart { first: &'a str },
    /// Present on `before`, absent on `after` (the FIRST row without it) and not back since: the step between those two rows is the culprit.
    LostBetween { before: &'a str, after: &'a str },
    /// None on the first row(s), present from `at` on: it appeared late (the link trained after hand-off), and nothing removed it.
    AppearedAt { at: &'a str },
    /// Present, lost at `after`, and back by `back_at`: a flap, not a removal.
    Flapped { after: &'a str, back_at: &'a str },
}

/// Judge a table (the lines of `nic_snap::table()`), ignoring any line that is not a row.
pub fn verdict<'a>(table: &'a str) -> Verdict<'a> {
    let mut first: Option<Row<'a>> = None;
    let mut first_loss: Option<(Row<'a>, Row<'a>)> = None; // (the row before, the first row without) -- the first drop
    let mut back: Option<Row<'a>> = None; // a row with a device AFTER the first drop
    let mut first_present: Option<Row<'a>> = None;
    let mut prev: Option<Row<'a>> = None;
    for line in table.lines() {
        let Some(r) = parse_row(line) else { continue };
        if first.is_none() {
            first = Some(r);
        }
        if r.rtk > 0 {
            if first_present.is_none() {
                first_present = Some(r);
            }
            if first_loss.is_some() && back.is_none() {
                back = Some(r);
            }
        } else if let (Some(p), None) = (prev, first_loss) {
            if p.rtk > 0 {
                first_loss = Some((p, r));
            }
        }
        prev = Some(r);
    }
    let Some(f) = first else { return Verdict::Empty };
    match (first_loss, back, first_present) {
        (Some((_, a)), Some(k), _) => Verdict::Flapped { after: a.label, back_at: k.label },
        (Some((b, a)), None, _) => Verdict::LostBetween { before: b.label, after: a.label },
        (None, _, None) => Verdict::AbsentFromTheStart { first: f.label },
        (None, _, Some(p)) if p.step == f.step => Verdict::PresentThroughout,
        (None, _, Some(p)) => Verdict::AppearedAt { at: p.label },
    }
}

impl<'a> Verdict<'a> {
    /// A line for the screen.
    pub fn sentence(&self) -> alloc::string::String {
        use alloc::format;
        match *self {
            Verdict::Empty => "NIC-VERDICT no snapshot rows".into(),
            Verdict::PresentThroughout => "NIC-VERDICT the Realtek device was present at every step".into(),
            Verdict::AbsentFromTheStart { first } => format!("NIC-VERDICT the Realtek device was ALREADY ABSENT at the first snapshot ({first}): nothing SYNTHYRION ran before it could have removed it"),
            Verdict::LostBetween { before, after } => format!("NIC-VERDICT the Realtek device was present after {before} and GONE after {after}: the step between them is the culprit"),
            Verdict::AppearedAt { at } => format!("NIC-VERDICT the Realtek device was absent at first and APPEARED at {at} (late link training), nothing removed it"),
            Verdict::Flapped { after, back_at } => format!("NIC-VERDICT the Realtek device was lost after {after} and came back at {back_at}: a flap, not a removal"),
        }
    }
}

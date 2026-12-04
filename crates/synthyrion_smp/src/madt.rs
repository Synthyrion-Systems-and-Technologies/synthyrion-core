// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! ACPI MADT ("APIC" table) parser. The table is firmware input and is treated as hostile: every offset is bounds-checked, an entry shorter than its own
//! header ends the walk with an error (it would otherwise loop forever), and the count of CPUs is capped.

use alloc::vec::Vec;

/// Hard cap on how many processor entries are kept (a table claiming more is truncated and says so).
pub const MAX_ENTRIES: usize = 512;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cpu {
    pub apic_id: u32,
    pub acpi_uid: u32,
    /// Enabled by firmware (flags bit 0). A CPU that is only "online capable" (bit 1) is NOT started: it is not present yet.
    pub usable: bool,
    /// Came from a type-9 (x2APIC) entry.
    pub x2apic: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Madt {
    pub lapic_base: u64,
    pub cpus: Vec<Cpu>,
    /// More entries existed than `MAX_ENTRIES`.
    pub truncated: bool,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum MadtError {
    TooShort,
    BadSignature,
    LengthOutsideBuffer,
    BadChecksum,
    EntryTooShort,
    EntryOutsideTable,
}

fn le32(b: &[u8], o: usize) -> Option<u32> {
    let s = b.get(o..o.checked_add(4)?)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}
fn le64(b: &[u8], o: usize) -> Option<u64> {
    let s = b.get(o..o.checked_add(8)?)?;
    Some(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}

/// Parse the MADT in `t` (the whole table as the firmware published it; `t.len()` may exceed the table's own length field).
pub fn parse_madt(t: &[u8]) -> Result<Madt, MadtError> {
    if t.len() < 44 {
        return Err(MadtError::TooShort);
    }
    if &t[0..4] != b"APIC" {
        return Err(MadtError::BadSignature);
    }
    let len = le32(t, 4).ok_or(MadtError::TooShort)? as usize;
    if len < 44 || len > t.len() {
        return Err(MadtError::LengthOutsideBuffer);
    }
    let sum = t[..len].iter().fold(0u8, |a, &b| a.wrapping_add(b));
    if sum != 0 {
        return Err(MadtError::BadChecksum);
    }
    let mut lapic_base = le32(t, 36).ok_or(MadtError::TooShort)? as u64;
    let mut cpus = Vec::new();
    let mut truncated = false;
    let mut off = 44usize;
    while off < len {
        // an entry header is two bytes; fewer left than that is a malformed tail
        if off + 2 > len {
            return Err(MadtError::EntryOutsideTable);
        }
        let ty = t[off];
        let elen = t[off + 1] as usize;
        // PLANT (`plant_madt_trust_len`): believe the length byte as written (zero loops forever, a huge one reads past the table).
        if !cfg!(feature = "plant_madt_trust_len") {
            if elen < 2 {
                return Err(MadtError::EntryTooShort);
            }
            if off + elen > len {
                return Err(MadtError::EntryOutsideTable);
            }
        }
        match ty {
            0 if elen >= 8 => {
                let flags = le32(t, off + 4).ok_or(MadtError::EntryOutsideTable)?;
                let usable = if cfg!(feature = "plant_madt_ignore_enabled") { true } else { flags & 1 != 0 };
                if cpus.len() < MAX_ENTRIES {
                    cpus.push(Cpu { apic_id: t[off + 3] as u32, acpi_uid: t[off + 2] as u32, usable, x2apic: false });
                } else {
                    truncated = true;
                }
            }
            9 if elen >= 16 => {
                let id = le32(t, off + 4).ok_or(MadtError::EntryOutsideTable)?;
                let flags = le32(t, off + 8).ok_or(MadtError::EntryOutsideTable)?;
                let uid = le32(t, off + 12).ok_or(MadtError::EntryOutsideTable)?;
                let usable = if cfg!(feature = "plant_madt_ignore_enabled") { true } else { flags & 1 != 0 };
                if cpus.len() < MAX_ENTRIES {
                    cpus.push(Cpu { apic_id: id, acpi_uid: uid, usable, x2apic: true });
                } else {
                    truncated = true;
                }
            }
            5 if elen >= 12 => {
                lapic_base = le64(t, off + 4).ok_or(MadtError::EntryOutsideTable)?;
            }
            _ => {}
        }
        off += elen.max(2);
    }
    Ok(Madt { lapic_base, cpus, truncated })
}

/// The APIC IDs to send INIT-SIPI-SIPI to when the BSP runs in x2APIC mode: every usable CPU except the one running this code, once each. The x2APIC ICR takes a 32-bit destination, so
/// no id is left out except the reserved broadcast value `0xFFFF_FFFF`.
pub fn ap_targets_x2apic(m: &Madt, bsp_apic_id: u32) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    for c in &m.cpus {
        if !c.usable || c.apic_id == bsp_apic_id || c.apic_id == 0xFFFF_FFFF || out.contains(&c.apic_id) {
            continue;
        }
        out.push(c.apic_id);
    }
    out
}

/// The APIC IDs to send INIT-SIPI-SIPI to: every usable CPU except the one running this code, once each, and only IDs the xAPIC-mode ICR can address (< 255).
/// The second value counts usable CPUs that were left out because their ID needs x2APIC.
pub fn ap_targets(m: &Madt, bsp_apic_id: u32) -> (Vec<u32>, usize) {
    let mut out: Vec<u32> = Vec::new();
    let mut skipped = 0usize;
    for c in &m.cpus {
        if !c.usable || c.apic_id == bsp_apic_id || out.contains(&c.apic_id) {
            continue;
        }
        if c.apic_id >= 255 {
            skipped += 1;
            continue;
        }
        out.push(c.apic_id);
    }
    (out, skipped)
}

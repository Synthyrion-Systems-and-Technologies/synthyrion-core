// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Data- and instruction-abort classification and the W^X attribute combinations (B17, AArch64 port).
//!
//! Facts from the Arm Architecture Reference Manual: ESR_ELx.EC (0x20/0x21 instruction abort from a lower/the same EL, 0x24/0x25 data abort), ISS.WnR (bit 6) for a data abort,
//! the fault status code (ISS bits 5:0: 0b0001LL translation, 0b0011LL access flag, 0b0011.. permission is 0b0011LL? -- see [`FaultStatus`]). Pure values; no `unsafe`.

/// What the faulting access was trying to do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
    Exec,
}

/// Why the translation refused it (the fault status code's family).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultStatus {
    /// No valid descriptor at that level (FSC 0b0001LL).
    Translation { level: u8 },
    /// The access flag was clear (FSC 0b0010LL).
    AccessFlag { level: u8 },
    /// The descriptor forbids this access (FSC 0b0011LL).
    Permission { level: u8 },
    /// Anything else (alignment, external abort, ...), carrying the raw code.
    Other(u8),
}

/// A decoded abort.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Abort {
    pub access: Access,
    pub status: FaultStatus,
    /// True when it came from a lower exception level (EC 0x20 / 0x24).
    pub from_lower_el: bool,
}

/// Decode ESR_ELx of a synchronous exception that is a data or instruction abort; `None` for any other class.
pub const fn decode_abort(esr: u64) -> Option<Abort> {
    let ec = ((esr >> 26) & 0x3f) as u8;
    let (is_inst, lower) = match ec {
        0x20 => (true, true),
        0x21 => (true, false),
        0x24 => (false, true),
        0x25 => (false, false),
        _ => return None,
    };
    let fsc = (esr & 0x3f) as u8;
    let level = fsc & 3;
    let status = match fsc >> 2 {
        0b0001 => FaultStatus::Translation { level },
        0b0010 => FaultStatus::AccessFlag { level },
        0b0011 => FaultStatus::Permission { level },
        _ => FaultStatus::Other(fsc),
    };
    // PLANT (`plant_abort_wrong`, proofs only): a write is reported as a read.
    let write = esr & (1 << 6) != 0 && !cfg!(feature = "plant_abort_wrong");
    let access = if is_inst {
        Access::Exec
    } else if write {
        Access::Write
    } else {
        Access::Read
    };
    Some(Abort { access, status, from_lower_el: lower })
}

use crate::{Ap, Attrs, ATTR_NORMAL, Sh};

/// Attributes of ordinary RAM in the translation regime of the running exception level: `el2` selects the EL2 spelling (one execute-never bit, AP[1] RES1), `writable` and
/// `executable` are the two permissions; a page is never both writable and executable (W^X): asking for both returns `None`.
pub const fn normal(el2: bool, writable: bool, executable: bool) -> Option<Attrs> {
    if writable && executable {
        return None;
    }
    Some(if el2 {
        // EL2 regime: AP[2] = read-only, AP[1] RES1 (kept 1); one XN bit = bit 54, which `uxn` spells.
        Attrs { attr_index: ATTR_NORMAL, ap: if writable { Ap::AllRw } else { Ap::AllRo }, sh: Sh::Inner, pxn: false, uxn: !executable }
    } else {
        // EL1&0 regime: AP[2:1] = 0b00 EL1 RW, 0b10 EL1 RO; PXN = privileged execute-never; UXN always set (no EL0 code here).
        Attrs { attr_index: ATTR_NORMAL, ap: if writable { Ap::El1Rw } else { Ap::El1Ro }, sh: Sh::Inner, pxn: !executable, uxn: true }
    })
}

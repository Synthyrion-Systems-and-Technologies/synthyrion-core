// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! EL0 (user task) facts for the AArch64 port (B17): the page attributes a user mapping carries, the SPSR a task starts with, and the SVC immediate decoder.
//!
//! Facts from the Arm Architecture Reference Manual: stage-1 attributes in the EL1&0 regime (AP[2:1] = 0b01 read/write at EL1 and EL0, 0b11 read-only at both, UXN bit 54 forbids
//! EL0 execution, PXN bit 53 forbids EL1 execution of the page), SPSR_ELx.M = 0b0000 is EL0t, ESR EC 0x15 is an SVC from AArch64. Pure values; no `unsafe`.
use crate::{Ap, Attrs, Sh, ATTR_NORMAL};

/// SPSR_EL1 value that `eret` turns into "AArch64 EL0t, all of D, A, I, F unmasked": a user task runs with interrupts enabled.
pub const SPSR_EL0T: u64 = 0;

/// Attributes of a user page. `writable` and `executable` are never both set (W^X): asking for both returns `None`. Always `PXN`: the kernel never executes user memory.
/// A user code page is read-only for EL0 too (`AllRo`), executable only at EL0 (`UXN` clear); a user data page is read-write at EL0 and never executable.
pub const fn user_attrs(writable: bool, executable: bool) -> Option<Attrs> {
    if writable && executable {
        return None;
    }
    // PLANT (`plant_user_attrs_wrong`, proofs only): a user DATA page is also executable at EL0.
    Some(Attrs { attr_index: ATTR_NORMAL, ap: if writable { Ap::AllRw } else { Ap::AllRo }, sh: Sh::Inner, pxn: true, uxn: !executable && !cfg!(feature = "plant_user_attrs_wrong") })
}

/// The 16-bit immediate of an `svc` instruction, or `None` when the syndrome is not an AArch64 SVC.
pub const fn decode_svc(esr: u64) -> Option<u16> {
    if (esr >> 26) & 0x3f == 0x15 {
        Some((esr & 0xffff) as u16)
    } else {
        None
    }
}

/// The vector index (0..15) of an exception taken from a LOWER exception level using AArch64: 8 synchronous, 9 IRQ, 10 FIQ, 11 SError.
pub const fn is_lower_el_a64_vector(index: u64) -> bool {
    index >= 8 && index <= 11
}

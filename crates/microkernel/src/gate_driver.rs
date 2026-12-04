// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The kernel gate's driver report rows** (ROWS lane, F28a U5): the CPL-3 driver report channels as ABI rows instead of three private syscall numbers outside the table.
//!
//! A ring-3 driver reports a word at the end of its run (the serial driver's access count, the DMA driver's descriptor address, the hardware drivers' flag words); the boot reads it back to judge the
//! driver. `driver_report` 150 stores a word in one of [`DRIVER_REPORT_SLOTS`] kernel-held slots; `driver_report_read` 151 returns it (`u64::MAX` when the slot was never written). The authority is a
//! Device capability held in the caller's own CSpace (WRITE to store, READ to read), the ABI 2.0 presentation: `rdi` = its cptr, `r9` = its depth. A report carries no authority and changes no
//! other kernel state. Exact range checks; no allocation, no unchecked arithmetic.
use super::*;
use crate::gate::{lookup_status, st, After, GateCall, GateReturn};
use synthyrion_caps::{ObjKind, Rights};

/// The selectors this file serves (all are in `gate::WIRED`).
pub const DRIVER_SELECTORS: [u32; 2] = [150, 151];
/// How many report words the kernel holds.
pub const DRIVER_REPORT_SLOTS: usize = 16;

/// The kernel's report latch: the stored words and which of them were ever written.
#[derive(Default)]
pub(crate) struct DriverReports {
    words: [u64; DRIVER_REPORT_SLOTS],
    written: u16,
}

fn ret(status: u64, value: u64) -> GateReturn {
    GateReturn { status, value, after: After::Return }
}

impl Kernel {
    /// Serve selectors 150 and 151 for `caller`, resolving the Device capability in `caller`'s own CSpace.
    pub(crate) fn gate_driver(&mut self, caller: u64, call: &GateCall) -> GateReturn {
        let depth = match u8::try_from(call.depth) {
            Ok(d) if (1..=64).contains(&d) => d,
            _ => return ret(st::INVALID, 0),
        };
        let need = if call.selector == 150 { Rights::WRITE } else { Rights::READ };
        match self.cs_cap(caller, call.cptr, depth) {
            Ok((ObjKind::Device, _, r, _)) if cfg!(feature = "plant_gate_driver_norights") || r.contains(need) => {}
            Ok(_) => return ret(st::DENIED, 0),
            Err(e) => return ret(lookup_status(e), 0),
        }
        let Ok(slot) = usize::try_from(call.args[0]) else { return ret(st::INVALID, 0) };
        match call.selector {
            150 => {
                let stored = match self.b.reports.as_deref_mut() {
                    Some(l) => l.set(slot, call.args[1]),
                    None => false,
                };
                if stored { ret(st::OK, 0) } else { ret(st::INVALID, 0) }
            }
            151 => match self.b.reports.as_deref().map(|l| l.get(slot)) {
                Some(Some(word)) => ret(st::OK, word.unwrap_or(u64::MAX)),
                // no latch yet: every slot in range reads as never written
                None if slot < DRIVER_REPORT_SLOTS => ret(st::OK, u64::MAX),
                _ => ret(st::INVALID, 0),
            },
            _ => ret(st::NOT_WIRED, 0),
        }
    }

    /// The word a driver reported in `slot`, or `None` when the slot is out of range or was never written (for the boot, which judges the driver by it).
    pub fn driver_report(&self, slot: usize) -> Option<u64> {
        self.b.reports.as_deref().and_then(|l| l.get(slot)).flatten()
    }

    /// Forget the word in `slot` (the boot clears a slot before it runs the next driver). A slot out of range is ignored.
    pub fn driver_report_clear(&mut self, slot: usize) {
        if let Some(l) = self.b.reports.as_deref_mut() {
            l.clear(slot);
        }
    }

    /// Store a report word WITHOUT presenting a capability: only for a boot whose root task never booted (the legacy fallback shape), where no CSpace exists to present one from. The booted shape
    /// reports through the gate row (`driver_report` 150) and this is not called. A slot out of range is ignored.
    pub fn driver_report_set(&mut self, slot: usize, value: u64) {
        if let Some(l) = self.b.reports.as_deref_mut() {
            let _ = l.set(slot, value);
        }
    }
}

impl DriverReports {
    /// The bit of `slot` in `written`, `None` when the slot is out of range (a checked shift: no computed index, no unchecked arithmetic).
    fn bit(slot: usize) -> Option<u16> {
        u32::try_from(slot).ok().and_then(|s| 1u16.checked_shl(s))
    }

    /// Store `value` in `slot`; `false` (nothing stored) when the slot is out of range.
    fn set(&mut self, slot: usize, value: u64) -> bool {
        match (Self::bit(slot), self.words.get_mut(slot)) {
            (Some(b), Some(w)) => {
                *w = value;
                self.written |= b;
                true
            }
            _ => false,
        }
    }

    /// `Some(None)` = in range but never written, `Some(Some(word))` = written, `None` = out of range.
    fn get(&self, slot: usize) -> Option<Option<u64>> {
        let (b, w) = (Self::bit(slot)?, self.words.get(slot)?);
        Some((self.written & b != 0).then_some(*w))
    }

    fn clear(&mut self, slot: usize) {
        if let Some(b) = Self::bit(slot) {
            self.written &= !b;
        }
    }
}

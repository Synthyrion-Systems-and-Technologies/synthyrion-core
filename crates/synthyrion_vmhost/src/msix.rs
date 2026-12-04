// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! MSI-X (PCI Local Bus Specification 3.0 section 6.8.2; PCI Express base spec 7.7.2): the capability in configuration space, the vector table and the pending-bit array
//! that live in a memory BAR, and the decision "may this vector's message be sent now". Written from the layout tables (facts, not ported source).
//!
//! Layout used here: one 32-bit memory BAR of [`BAR_SIZE`] bytes; the table at offset [`TABLE_OFF`] (16 bytes per entry: message address low / high, message data, vector
//! control with bit 0 = masked), the pending-bit array at [`PBA_OFF`]. Every table entry starts MASKED (spec: the reset value of the vector-control mask bit is 1). The
//! capability's function-mask bit (14) holds back every vector; the enable bit (15) turns MSI-X on. A vector that fires while masked sets its pending bit and is delivered when
//! it is unmasked. A vector that fires while MSI-X is disabled is dropped (the device then uses its INTx line).
//!
//! Every value is guest-controlled (the table is written by the guest): a vector number past the table is refused, the message address must be the x86 interrupt window
//! (`0xFEExxxxx`, checked by the APIC platform on delivery).

use alloc::vec::Vec;

/// The size of the memory BAR that holds the table and the pending-bit array.
pub const BAR_SIZE: u32 = 0x1000;
pub const TABLE_OFF: u32 = 0x000;
pub const PBA_OFF: u32 = 0x800;
/// The most vectors one function offers (the table is 16 bytes per entry and must end before the PBA).
pub const MAX_VECTORS: u16 = 128;
/// Bytes of the capability in configuration space (id, next, control, table offset / BIR, PBA offset / BIR).
pub const CAP_LEN: usize = 12;
/// `Capability ID` of MSI-X.
pub const CAP_ID: u8 = 0x11;
/// The BAR indicator both structures use (BAR 1 = configuration offset 0x14).
pub const BIR: u32 = 1;

/// A message to deliver: the address and the data the guest programmed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    pub addr: u64,
    pub data: u32,
}

/// A defect to plant so a named test can convict it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MsixPlant {
    None,
    /// The per-vector mask bit is ignored: a masked vector is delivered.
    MaskIgnored,
    /// The function mask is ignored.
    FunctionMaskIgnored,
    /// A vector that fires while masked is forgotten (no pending bit, no later delivery).
    PendingNotKept,
    /// Entries start UNMASKED instead of masked.
    EntriesStartUnmasked,
    /// A vector number past the table is not refused (it aliases an entry of the table instead).
    NoVectorBound,
}

#[derive(Clone, Copy, Debug)]
struct Entry {
    addr: u64,
    data: u32,
    masked: bool,
}

/// The MSI-X state of one function.
#[derive(Clone, Debug)]
pub struct Msix {
    nvec: u16,
    enabled: bool,
    ever_enabled: bool,
    function_mask: bool,
    entries: Vec<Entry>,
    pending: Vec<bool>,
    plant: MsixPlant,
    /// Messages handed out so far (a counter for the Linux scene: the guest really used MSI-X).
    pub sent: u64,
    /// Fires that were held back by a mask (counted when they fire, not when delivered later).
    pub held: u64,
}

impl Msix {
    /// `nvec` vectors (1..=[`MAX_VECTORS`]).
    pub fn new(nvec: u16) -> Option<Msix> {
        if nvec == 0 || nvec > MAX_VECTORS {
            return None;
        }
        Some(Msix {
            nvec,
            enabled: false,
            ever_enabled: false,
            function_mask: false,
            entries: alloc::vec![Entry { addr: 0, data: 0, masked: true }; usize::from(nvec)],
            pending: alloc::vec![false; usize::from(nvec)],
            plant: MsixPlant::None,
            sent: 0,
            held: 0,
        })
    }

    pub fn with_plant(mut self, p: MsixPlant) -> Msix {
        self.plant = p;
        if p == MsixPlant::EntriesStartUnmasked {
            for e in &mut self.entries {
                e.masked = false;
            }
        }
        self
    }

    pub fn vectors(&self) -> u16 {
        self.nvec
    }

    pub fn enabled(&self) -> bool {
        self.enabled
    }

    /// Whether the guest has EVER enabled MSI-X on this function (sticky: the guest disables it again at shutdown; evidence for the Linux scene).
    pub fn ever_enabled(&self) -> bool {
        self.ever_enabled
    }

    pub fn function_masked(&self) -> bool {
        self.function_mask
    }

    /// The capability's dword at `reg` (0, 4 or 8 bytes into it), `cap_next` being the next-capability offset to report.
    pub fn cap_dword(&self, reg: usize, cap_next: u8) -> u32 {
        match reg {
            0 => {
                let ctrl = u32::from(self.nvec - 1) | u32::from(self.function_mask) << 14 | u32::from(self.enabled) << 15;
                u32::from(CAP_ID) | u32::from(cap_next) << 8 | ctrl << 16
            }
            4 => TABLE_OFF | BIR,
            8 => PBA_OFF | BIR,
            _ => 0,
        }
    }

    /// A write of `value` under byte mask `m` to the capability's dword at `reg`: only the function-mask and enable bits of the control word are writable.
    pub fn cap_write(&mut self, reg: usize, m: u32, value: u32) {
        if reg == 0 && m & 0xC000_0000 != 0 {
            let ctrl = value >> 16;
            if m & 0x4000_0000 != 0 {
                self.function_mask = ctrl & (1 << 14) != 0;
            }
            if m & 0x8000_0000 != 0 {
                self.enabled = ctrl & (1 << 15) != 0;
                self.ever_enabled |= self.enabled;
            }
        }
    }

    /// A read of `size` bytes at `off` in the BAR (table or pending-bit array); anything else reads zero.
    pub fn bar_read(&self, off: u32, size: u8) -> u32 {
        let dw = off & !3;
        let v = if (TABLE_OFF..TABLE_OFF + 16 * u32::from(self.nvec)).contains(&dw) {
            let i = ((dw - TABLE_OFF) / 16) as usize;
            let e = self.entries[i];
            match (dw - TABLE_OFF) % 16 {
                0 => e.addr as u32,
                4 => (e.addr >> 32) as u32,
                8 => e.data,
                _ => u32::from(e.masked),
            }
        } else if (PBA_OFF..PBA_OFF + 8 * ((u32::from(self.nvec) + 63) / 64)).contains(&dw) {
            // the pending-bit array is 64 bits per qword, read here as dwords
            let first = (dw - PBA_OFF) * 8;
            (0..32u32).filter(|b| self.pending.get((first + b) as usize).copied().unwrap_or(false)).fold(0, |a, b| a | 1 << b)
        } else {
            0
        };
        let shift = 8 * (off & 3);
        let mask = match size {
            1 => 0xFF,
            2 => 0xFFFF,
            _ => u32::MAX,
        };
        (v >> shift) & mask
    }

    /// A write of `size` bytes at `off`: table entries are writable (the pending-bit array is read-only).
    pub fn bar_write(&mut self, off: u32, size: u8, value: u32) {
        let dw = off & !3;
        if !(TABLE_OFF..TABLE_OFF + 16 * u32::from(self.nvec)).contains(&dw) {
            return;
        }
        let i = ((dw - TABLE_OFF) / 16) as usize;
        let shift = 8 * (off & 3);
        let mask = match size {
            1 => 0xFF,
            2 => 0xFFFF,
            _ => u32::MAX,
        } << shift;
        let merge = |old: u32| (old & !mask) | ((value << shift) & mask);
        let e = &mut self.entries[i];
        match (dw - TABLE_OFF) % 16 {
            0 => e.addr = (e.addr & !0xFFFF_FFFF) | u64::from(merge(e.addr as u32)),
            4 => e.addr = (e.addr & 0xFFFF_FFFF) | u64::from(merge((e.addr >> 32) as u32)) << 32,
            8 => e.data = merge(e.data),
            _ => e.masked = merge(u32::from(e.masked)) & 1 != 0,
        }
    }

    fn blocked(&self, v: usize) -> bool {
        let entry_masked = self.entries[v].masked && self.plant != MsixPlant::MaskIgnored;
        let func_masked = self.function_mask && self.plant != MsixPlant::FunctionMaskIgnored;
        entry_masked || func_masked
    }

    /// Vector `v` fires. `Some(message)` when it may be sent now; `None` when MSI-X is off (the device must use INTx), the vector is past the table, or it is held by a mask
    /// (then its pending bit is set and [`Msix::release`] delivers it once unmasked).
    pub fn fire(&mut self, v: u16) -> Option<Message> {
        if !self.enabled {
            return None;
        }
        if v >= self.nvec && self.plant != MsixPlant::NoVectorBound {
            return None;
        }
        let i = usize::from(v) % self.entries.len(); // (in range, except under the NoVectorBound plant, which wraps)
        if self.blocked(i) {
            self.held += 1;
            if self.plant != MsixPlant::PendingNotKept {
                self.pending[i] = true;
            }
            return None;
        }
        self.sent += 1;
        let e = self.entries[i];
        Some(Message { addr: e.addr, data: e.data })
    }

    /// Messages of pending vectors that are no longer masked (their pending bits clear).
    pub fn release(&mut self) -> Vec<Message> {
        let mut out = Vec::new();
        if !self.enabled {
            return out;
        }
        for i in 0..self.entries.len() {
            if self.pending[i] && !self.blocked(i) {
                self.pending[i] = false;
                self.sent += 1;
                let e = self.entries[i];
                out.push(Message { addr: e.addr, data: e.data });
            }
        }
        out
    }
}

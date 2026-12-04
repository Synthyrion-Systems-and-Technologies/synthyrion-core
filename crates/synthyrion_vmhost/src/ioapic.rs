// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The I/O APIC (indirect register window at 0xFEC00000), F27a U7b-2: from the Intel 82093AA datasheet and the SDM's description of redirection entries -- facts, not ported
//! source. Registers: IOREGSEL at +0x00 selects, IOWIN at +0x10 reads / writes the selected one; ID (0), VERSION (1: 24 entries), ARBITRATION (2), and one 64-bit redirection
//! entry per pin at 0x10 + 2*pin (low, high). ONE processor: the destination field is stored but every delivery goes to the one local APIC.
//!
//! [`IoApic::set_line`] is a device raising or lowering an interrupt line; it returns the vector to hand the local APIC when the entry says to deliver now.
//! [`IoApic::eoi`] is the local APIC's EOI broadcast for a level-triggered vector: it clears that entry's remote IRR and, if the line is still asserted, delivers again.

pub const IOAPIC_BASE: u64 = 0xFEC0_0000;
pub const IOAPIC_PAGE: u64 = 0x1000;
pub const PINS: usize = 24;

const MASKED: u64 = 1 << 16;
const LEVEL: u64 = 1 << 15;
const REMOTE_IRR: u64 = 1 << 14;
const POLARITY_LOW: u64 = 1 << 13;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// The mask bit is ignored.
    IgnoreMask,
    /// A level entry keeps delivering while its remote IRR is set (an interrupt storm until the line drops).
    IgnoreRemoteIrr,
    /// The EOI broadcast does not clear the remote IRR: a level interrupt is delivered once and never again.
    EoiLost,
    /// Pin polarity is ignored (an active-low line is read as active-high).
    IgnorePolarity,
}

#[derive(Clone, Debug)]
pub struct IoApic {
    plant: Plant,
    id: u32,
    sel: u32,
    red: [u64; PINS],
    /// The electrical level of each pin, after polarity (`true` = asserted).
    asserted: [bool; PINS],
    pub delivered: u64,
}

impl Default for IoApic {
    fn default() -> Self {
        IoApic::new()
    }
}

impl IoApic {
    /// A reset I/O APIC: every entry masked.
    pub fn new() -> IoApic {
        IoApic { plant: Plant::None, id: 0, sel: 0, red: [MASKED; PINS], asserted: [false; PINS], delivered: 0 }
    }

    pub fn with_plant(mut self, plant: Plant) -> IoApic {
        self.plant = plant;
        self
    }

    /// The redirection entry of `pin` (0 for a pin that does not exist). No indexing: an out-of-range pin cannot panic.
    fn e(&self, pin: usize) -> u64 {
        self.red.get(pin).copied().unwrap_or(0)
    }

    fn red_set(&mut self, pin: usize, v: u64) {
        if let Some(x) = self.red.get_mut(pin) {
            *x = v;
        }
    }

    fn red_or(&mut self, pin: usize, m: u64) {
        if let Some(x) = self.red.get_mut(pin) {
            *x |= m;
        }
    }

    fn red_and(&mut self, pin: usize, m: u64) {
        if let Some(x) = self.red.get_mut(pin) {
            *x &= m;
        }
    }

    fn is_asserted(&self, pin: usize) -> bool {
        self.asserted.get(pin).copied().unwrap_or(false)
    }

    fn set_asserted(&mut self, pin: usize, v: bool) {
        if let Some(x) = self.asserted.get_mut(pin) {
            *x = v;
        }
    }

    fn deliverable(&self, pin: usize) -> Option<u8> {
        let e = self.e(pin);
        if e & MASKED != 0 && self.plant != Plant::IgnoreMask {
            return None;
        }
        (e as u8 >= 16).then_some(e as u8)
    }

    /// Device `pin` goes to `level` (raw electrical level: `true` = high). Returns the vector to deliver now, if any.
    pub fn set_line(&mut self, pin: usize, level: bool) -> Option<u8> {
        if pin >= PINS {
            return None;
        }
        let low_active = self.e(pin) & POLARITY_LOW != 0 && self.plant != Plant::IgnorePolarity;
        let active = level != low_active;
        let rising = active && !self.is_asserted(pin);
        self.set_asserted(pin, active);
        let e = self.e(pin);
        if e & LEVEL == 0 {
            // edge: one delivery per rising edge
            if rising {
                let v = self.deliverable(pin)?;
                self.delivered = self.delivered.saturating_add(1); // a diagnostic counter
                return Some(v);
            }
            return None;
        }
        // level: deliver while asserted and the previous delivery has been EOI'd
        if active && (e & REMOTE_IRR == 0 || self.plant == Plant::IgnoreRemoteIrr) {
            let v = self.deliverable(pin)?;
            self.red_or(pin, REMOTE_IRR);
            self.delivered = self.delivered.saturating_add(1); // a diagnostic counter
            return Some(v);
        }
        None
    }

    /// The local APIC retired level-triggered `vector`: clear the matching entries' remote IRR; an entry whose line is still asserted delivers again (returned).
    pub fn eoi(&mut self, vector: u8) -> Option<u8> {
        let mut again = None;
        for pin in 0..PINS {
            let e = self.e(pin);
            if e & LEVEL != 0 && e as u8 == vector && e & REMOTE_IRR != 0 {
                if self.plant != Plant::EoiLost {
                    self.red_and(pin, !REMOTE_IRR);
                }
                if self.is_asserted(pin) && self.plant != Plant::EoiLost {
                    if let Some(v) = self.deliverable(pin) {
                        self.red_or(pin, REMOTE_IRR);
                        self.delivered = self.delivered.saturating_add(1); // a diagnostic counter
                        again = Some(v);
                    }
                }
            }
        }
        again
    }

    /// Read the 32-bit register at byte offset `off` (0x00 IOREGSEL, 0x10 IOWIN).
    pub fn read(&self, off: u32) -> u32 {
        match off {
            0x00 => self.sel,
            0x10 => match self.sel {
                0 => self.id << 24,
                1 => ((PINS as u32 - 1) << 16) | 0x11,
                2 => self.id << 24,
                s @ 0x10..=0x3F => {
                    let pin = (s.wrapping_sub(0x10) >> 1) as usize; // s is in 0x10..=0x3F here
                    let e = self.e(pin);
                    if s & 1 == 0 { e as u32 } else { (e >> 32) as u32 }
                }
                _ => 0,
            },
            _ => 0,
        }
    }

    /// Write the 32-bit register at byte offset `off`.
    pub fn write(&mut self, off: u32, value: u32) {
        match off {
            0x00 => self.sel = value & 0xFF,
            0x10 => match self.sel {
                0 => self.id = (value >> 24) & 0xF,
                s @ 0x10..=0x3F => {
                    let pin = (s.wrapping_sub(0x10) >> 1) as usize; // s is in 0x10..=0x3F here
                    if s & 1 == 0 {
                        // delivery status (12) and remote IRR (14) are read-only
                        let keep = self.e(pin) & (REMOTE_IRR | (1 << 12));
                        let new = u64::from(value) & !(REMOTE_IRR | (1 << 12));
                        self.red_set(pin, (self.e(pin) & 0xFFFF_FFFF_0000_0000) | new | keep);
                        // an edge entry that becomes a level entry (or unmasks) with its line asserted delivers on the next set_line; nothing is replayed here
                    } else {
                        self.red_set(pin, (self.e(pin) & 0xFFFF_FFFF) | (u64::from(value) << 32));
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    /// The entry for `pin` (tests and the driver's diagnostics).
    pub fn entry(&self, pin: usize) -> u64 {
        self.red.get(pin).copied().unwrap_or(0)
    }
}

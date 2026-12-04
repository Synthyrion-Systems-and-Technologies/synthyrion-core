// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A PC CMOS real-time clock (ports 0x70 index, 0x71 data), from the MC146818 programming model (F27a, item smp_virtual_tsc, 2026-11-16).
//! Facts used: port 0x70 selects a register (bit 7 is the NMI mask, not part of the index); port 0x71 reads or writes it; register 0x0A bit 7 is UIP, "update in progress"
//! (set while the chip refreshes its time registers; a reader waits for it to clear); register 0x0B bit 2 is binary (not BCD) data, bit 1 is 24-hour mode; register 0x0C holds the
//! interrupt flags and clears on read; register 0x0D bit 7 is VRT, "the battery is good"; registers 0..9 are seconds, seconds alarm, minutes, minutes alarm, hours, hours alarm,
//! day of week, day of month, month, year (two digits).
//!
//! WHY THIS EXISTS. Without a device on 0x70/0x71 the bus answers every read with all ones, so register 0x0A reads UIP set FOREVER and a Linux guest waits out its whole
//! one-second timeout on every RTC access (three of them during boot, "Unable to read current time from RTC"). On a clock that runs by itself that is one second of waiting; on
//! the trapped virtual TSC (one exit per 2,000 cycles) it is about 750,000 exits per access, which is more than a nested-KVM host can serve inside the scene's limit.
//!
//! DETERMINISTIC AND CONFIDENTIAL. The clock is FROZEN at one fixed instant ([`FIXED_YEAR`] and the constants below); nothing here reads a host clock, so a guest cannot learn the host's
//! wall time from it and two runs read the same value. UIP is never set: the update is modelled as instantaneous.

use crate::bus::PortDevice;

/// The index port.
pub const CMOS_INDEX: u16 = 0x70;
/// The data port.
pub const CMOS_DATA: u16 = 0x71;
/// Ports claimed (0x70 and 0x71).
pub const CMOS_PORTS: u16 = 2;

/// The frozen instant: 2026-01-01 00:00:00, a Thursday.
pub const FIXED_YEAR: u8 = 26;
pub const FIXED_MONTH: u8 = 1;
pub const FIXED_DAY: u8 = 1;
pub const FIXED_WEEKDAY: u8 = 5;

/// Register 0x0A: divider 010 (32.768 kHz), rate 0110, UIP clear.
const REG_A: u8 = 0x26;
/// Register 0x0B: 24-hour mode, binary data, no interrupts enabled.
const REG_B: u8 = 0x06;
/// Register 0x0D: VRT set (the battery is good).
const REG_D: u8 = 0x80;
/// UIP, bit 7 of register 0x0A.
pub const UIP: u8 = 0x80;

/// A defect to plant so a named test must turn RED.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum CmosPlant {
    #[default]
    None,
    /// Register 0x0A reads UIP set forever (what the unclaimed bus gave): the guest waits out its timeout on every access.
    UipStuck,
}

/// The CMOS RTC.
pub struct Cmos {
    index: u8,
    ram: [u8; 128],
    plant: CmosPlant,
}

impl Default for Cmos {
    fn default() -> Cmos {
        Cmos::new()
    }
}

impl Cmos {
    pub fn new() -> Cmos {
        let mut ram = [0u8; 128];
        let init: [(usize, u8); 10] = [
            (0x06, FIXED_WEEKDAY),
            (0x07, FIXED_DAY),
            (0x08, FIXED_MONTH),
            (0x09, FIXED_YEAR),
            (0x0A, REG_A),
            (0x0B, REG_B),
            (0x0D, REG_D),
            (0x32, 20),
            (0x00, 0),
            (0x02, 0),
        ];
        for (i, v) in init {
            if let Some(slot) = ram.get_mut(i) {
                *slot = v;
            }
        }
        Cmos { index: 0, ram, plant: CmosPlant::None }
    }

    pub fn with_plant(mut self, plant: CmosPlant) -> Cmos {
        self.plant = plant;
        self
    }

    fn read_reg(&self, reg: u8) -> u8 {
        let v = self.ram.get(usize::from(reg)).copied().unwrap_or(0);
        match reg {
            0x0A if self.plant == CmosPlant::UipStuck => v | UIP,
            0x0A => v & !UIP,
            // the interrupt flags: nothing is ever pending, and a read clears them anyway
            0x0C => 0,
            _ => v,
        }
    }
}

impl PortDevice for Cmos {
    fn port_read(&mut self, port: u16, _size: u8) -> u32 {
        match port {
            CMOS_DATA => u32::from(self.read_reg(self.index)),
            // the index port is write-only on real hardware; the latched index is the harmless answer
            _ => u32::from(self.index),
        }
    }

    fn port_write(&mut self, port: u16, _size: u8, value: u32) {
        let byte = (value & 0xFF) as u8;
        match port {
            // bit 7 is the NMI mask, not part of the index
            CMOS_INDEX => self.index = byte & 0x7F,
            CMOS_DATA => {
                // the flags (0x0C) and the battery bit (0x0D) are read-only; UIP (bit 7 of 0x0A) is read-only
                let keep = match self.index {
                    0x0C | 0x0D => return,
                    0x0A => byte & !UIP,
                    _ => byte,
                };
                if let Some(slot) = self.ram.get_mut(usize::from(self.index)) {
                    *slot = keep;
                }
            }
            _ => {}
        }
    }
}

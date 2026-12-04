// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! An Intel 8259A programmable interrupt controller PAIR (master at 0x20/0x21, slave at 0xA0/0xA1, slave cascaded on master IRQ2), from the 8259A datasheet's
//! programming model (F27a U3). Facts used: ICW1..ICW4 initialisation (ICW2 = vector base, ICW3 = cascade wiring, ICW4 = mode), OCW1 = interrupt mask, OCW2 = end-of-interrupt
//! (non-specific `0x20`, specific `0x60|n`), OCW3 = read IRR (`0x0A`) / read ISR (`0x0B`), fixed priority IRQ0 highest, edge-triggered, a masked line never delivered, and a line
//! whose ISR bit is set blocks itself and every lower priority line until EOI.
//!
//! Scope: edge-triggered, fixed priority, non-buffered, non-AEOI. Special-mask mode, rotating priorities and level-triggered operation are NOT modelled; ICW4 AEOI is stored
//! and honoured (the interrupt acknowledge clears the ISR bit at once), the rest of ICW4 is accepted and ignored. The CPU-side acknowledge is [`PicPair::ack`].

use crate::bus::PortDevice;
use alloc::rc::Rc;
use core::cell::RefCell;

/// First port of the master controller; the slave is at [`SLAVE_BASE`].
pub const MASTER_BASE: u16 = 0x20;
/// First port of the slave controller.
pub const SLAVE_BASE: u16 = 0xA0;

/// A defect to plant so a named test must turn RED.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum PicPlant {
    #[default]
    None,
    /// An end-of-interrupt command does not clear the in-service bit: the line is blocked forever.
    EoiIgnored,
    /// The mask register is ignored on delivery.
    MaskIgnored,
}

#[derive(Clone, Copy, Debug, Default)]
struct Chip {
    irr: u8,
    isr: u8,
    imr: u8,
    /// Vector base (ICW2, with the low three bits forced to 0).
    base: u8,
    /// Where in the ICW sequence this chip is (0 = initialised/operating).
    icw_step: u8,
    icw4_needed: bool,
    auto_eoi: bool,
    /// OCW3: the next read of the command port returns ISR (true) or IRR (false).
    read_isr: bool,
}

impl Chip {
    /// The highest priority (lowest number) line that is requested, not masked and not blocked by a higher-or-equal in-service line. `None` if there is none.
    fn deliverable(&self, plant: PicPlant, extra_irr: u8) -> Option<u8> {
        let mask = if plant == PicPlant::MaskIgnored { 0 } else { self.imr };
        let pending = (self.irr | extra_irr) & !mask;
        for line in 0..8u8 {
            let bit = 1u8 << line;
            if self.isr & bit != 0 {
                // an in-service line blocks itself and every lower priority line
                return None;
            }
            if pending & bit != 0 {
                return Some(line);
            }
        }
        None
    }
}

/// The two controllers.
#[derive(Clone, Debug, Default)]
pub struct PicPair {
    chips: [Chip; 2],
    plant: PicPlant,
    /// How many interrupts the CPU has acknowledged (a counter the tests and the scene read).
    pub acked: u64,
}

impl PicPair {
    pub fn new() -> PicPair {
        PicPair::default()
    }

    pub fn with_plant(mut self, plant: PicPlant) -> PicPair {
        self.plant = plant;
        self
    }

    /// Raise system IRQ line `irq` (0..=15). Edge-triggered: a line already requested stays requested.
    pub fn raise(&mut self, irq: u8) {
        if irq < 8 {
            self.chips[0].irr |= 1 << irq;
        } else if irq < 16 {
            self.chips[1].irr |= 1 << (irq - 8);
        }
    }

    /// The slave's INT output is wired to master IRQ2: the master sees line 2 requested while the slave has something deliverable.
    fn cascade_request(&self) -> u8 {
        if self.chips[1].deliverable(self.plant, 0).is_some() {
            1 << 2
        } else {
            0
        }
    }

    /// The vector the CPU would receive now, or `None` when nothing is deliverable. Does not change state (see [`PicPair::ack`]).
    pub fn peek(&self) -> Option<u8> {
        let m = &self.chips[0];
        let s = &self.chips[1];
        let line = m.deliverable(self.plant, self.cascade_request())?;
        if line == 2 {
            // the cascade input: ask the slave
            let sl = s.deliverable(self.plant, 0)?;
            return Some(s.base | sl);
        }
        Some(m.base | line)
    }

    /// The CPU acknowledges the interrupt [`PicPair::peek`] shows: the line leaves IRR and (unless AEOI) enters ISR. Returns the vector.
    pub fn ack(&mut self) -> Option<u8> {
        let v = self.peek()?;
        let m_line = self.chips[0].deliverable(self.plant, self.cascade_request())?;
        if m_line == 2 {
            let s_line = self.chips[1].deliverable(self.plant, 0)?;
            self.chips[1].irr &= !(1 << s_line);
            if !self.chips[1].auto_eoi {
                self.chips[1].isr |= 1 << s_line;
            }
        }
        self.chips[0].irr &= !(1 << m_line);
        if !self.chips[0].auto_eoi {
            self.chips[0].isr |= 1 << m_line;
        }
        self.acked += 1;
        Some(v)
    }

    pub fn irr(&self, chip: usize) -> u8 {
        self.chips[chip & 1].irr
    }

    pub fn isr(&self, chip: usize) -> u8 {
        self.chips[chip & 1].isr
    }

    pub fn imr(&self, chip: usize) -> u8 {
        self.chips[chip & 1].imr
    }

    pub fn vector_base(&self, chip: usize) -> u8 {
        self.chips[chip & 1].base
    }

    fn eoi(&mut self, chip: usize, specific: Option<u8>) {
        if self.plant == PicPlant::EoiIgnored {
            return;
        }
        let c = &mut self.chips[chip];
        match specific {
            Some(n) => c.isr &= !(1 << (n & 7)),
            None => {
                // non-specific: clear the highest priority (lowest numbered) in-service line
                if c.isr != 0 {
                    c.isr &= c.isr - 1;
                }
            }
        }
    }

    fn cmd_write(&mut self, chip: usize, v: u8) {
        if v & 0x10 != 0 {
            // ICW1: starts initialisation. IMR is cleared, ISR/IRR cleared, priority reset (datasheet).
            let c = &mut self.chips[chip];
            c.icw_step = 2;
            c.icw4_needed = v & 1 != 0;
            c.imr = 0;
            c.irr = 0;
            c.isr = 0;
            c.auto_eoi = false;
            c.read_isr = false;
        } else if v & 0x08 != 0 {
            // OCW3
            if v & 0x02 != 0 {
                self.chips[chip].read_isr = v & 0x01 != 0;
            }
        } else {
            // OCW2
            match v >> 5 {
                0b001 => self.eoi(chip, None),
                0b011 => self.eoi(chip, Some(v & 7)),
                _ => {} // rotate / set-priority commands: not modelled
            }
        }
    }

    fn data_write(&mut self, chip: usize, v: u8) {
        let c = &mut self.chips[chip];
        match c.icw_step {
            2 => {
                c.base = v & 0xF8;
                c.icw_step = 3;
            }
            3 => {
                // ICW3 (cascade wiring): accepted
                c.icw_step = if c.icw4_needed { 4 } else { 0 };
            }
            4 => {
                c.auto_eoi = v & 0x02 != 0;
                c.icw_step = 0;
            }
            _ => c.imr = v,
        }
    }

    fn cmd_read(&self, chip: usize) -> u8 {
        let c = &self.chips[chip];
        if c.read_isr {
            c.isr
        } else {
            c.irr
        }
    }

    fn data_read(&self, chip: usize) -> u8 {
        self.chips[chip].imr
    }
}

/// The ports of a [`PicPair`] on the bus: register one of these at [`MASTER_BASE`] (2 ports) and one at [`SLAVE_BASE`] (2 ports). Both share the same pair.
pub struct PicPorts {
    pair: Rc<RefCell<PicPair>>,
    chip: usize,
    base: u16,
}

impl PicPorts {
    pub fn master(pair: Rc<RefCell<PicPair>>) -> PicPorts {
        PicPorts { pair, chip: 0, base: MASTER_BASE }
    }

    pub fn slave(pair: Rc<RefCell<PicPair>>) -> PicPorts {
        PicPorts { pair, chip: 1, base: SLAVE_BASE }
    }
}

impl PortDevice for PicPorts {
    fn port_read(&mut self, port: u16, _size: u8) -> u32 {
        let p = self.pair.borrow();
        u32::from(if port.wrapping_sub(self.base) == 0 { p.cmd_read(self.chip) } else { p.data_read(self.chip) })
    }

    fn port_write(&mut self, port: u16, _size: u8, value: u32) {
        let mut p = self.pair.borrow_mut();
        if port.wrapping_sub(self.base) == 0 {
            p.cmd_write(self.chip, value as u8);
        } else {
            p.data_write(self.chip, value as u8);
        }
    }
}

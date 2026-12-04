// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A 16550 UART (COM1 at 0x3F8..=0x3FF), from the datasheet's register map. U1 scope: the transmit path (THR -> an output buffer the host reads), the line-status
//! register a polling guest spins on (THR empty, plus data-ready when input is queued), the receive path (RBR pops queued input), and the registers a driver reads and
//! writes back (IER, LCR with DLAB, MCR, SCR, the divisor latch). No interrupts yet (IIR always reads "none pending"); that is U3, with the interrupt controller.

use crate::bus::PortDevice;
use alloc::collections::VecDeque;
use alloc::vec::Vec;

/// First port of COM1.
pub const COM1: u16 = 0x3F8;
/// Ports a 16550 occupies.
pub const COM1_PORTS: u16 = 8;

const LSR_DR: u8 = 0x01;
const LSR_THRE_TEMT: u8 = 0x60;

#[derive(Debug, Default)]
pub struct Uart16550 {
    base: u16,
    dll: u8,
    dlm: u8,
    ier: u8,
    lcr: u8,
    mcr: u8,
    scr: u8,
    rx: VecDeque<u8>,
    out: Vec<u8>,
    /// The transmit-holding-register-empty condition is raised (IER bit 1): cleared by an IIR read that reports it or by a THR write, raised again at once (transmit is instant).
    thre_pending: bool,
    /// A new interrupt assertion happened since the last [`Uart16550::take_irq_edge`].
    edge: bool,
    plant: Plant,
}

/// A defect to plant.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Plant {
    #[default]
    None,
    /// The THRE interrupt is never raised (a tty write that waits for it hangs: the guest's userspace output never appears).
    NoThreInterrupt,
}

impl Uart16550 {
    pub fn new(base: u16) -> Uart16550 {
        Uart16550 { base, ..Uart16550::default() }
    }

    pub fn with_plant(mut self, plant: Plant) -> Uart16550 {
        self.plant = plant;
        self
    }

    /// Queue a byte for the guest to read.
    pub fn push_input(&mut self, b: u8) {
        self.rx.push_back(b);
        if self.ier & 1 != 0 {
            self.edge = true;
        }
    }

    /// Whether the interrupt line (gated by MCR OUT2, as on the real part) is high.
    pub fn irq_line(&self) -> bool {
        self.mcr & 0x08 != 0 && ((self.ier & 1 != 0 && !self.rx.is_empty()) || (self.ier & 2 != 0 && self.thre_pending))
    }

    /// `true` once per new assertion of the interrupt line: the VMM raises IRQ4 on the 8259A when this returns `true`.
    pub fn take_irq_edge(&mut self) -> bool {
        let e = self.edge && self.irq_line();
        self.edge = false;
        e
    }

    /// Everything the guest has transmitted since the last call.
    pub fn take_output(&mut self) -> Vec<u8> {
        core::mem::take(&mut self.out)
    }

    pub fn output(&self) -> &[u8] {
        &self.out
    }

    fn dlab(&self) -> bool {
        self.lcr & 0x80 != 0
    }
}

impl PortDevice for Uart16550 {
    fn port_read(&mut self, port: u16, _size: u8) -> u32 {
        let v = match port.wrapping_sub(self.base) {
            0 if self.dlab() => self.dll,
            0 => self.rx.pop_front().unwrap_or(0),
            1 if self.dlab() => self.dlm,
            1 => self.ier,
            2 => {
                // IIR: bit 0 clear = an interrupt is pending; 0x04 receive data (higher priority), 0x02 transmitter empty (reading IIR clears it)
                if self.ier & 1 != 0 && !self.rx.is_empty() {
                    0x04
                } else if self.ier & 2 != 0 && self.thre_pending {
                    self.thre_pending = false;
                    0x02
                } else {
                    0x01
                }
            }
            3 => self.lcr,
            4 => self.mcr,
            5 => LSR_THRE_TEMT | if self.rx.is_empty() { 0 } else { LSR_DR },
            6 => 0, // MSR
            7 => self.scr,
            _ => 0xFF,
        };
        u32::from(v)
    }

    fn port_write(&mut self, port: u16, _size: u8, value: u32) {
        let v = value as u8;
        match port.wrapping_sub(self.base) {
            0 if self.dlab() => self.dll = v,
            0 => {
                self.out.push(v);
                // transmit is instant: THR is empty again, which re-raises the condition if the guest asked for it
                self.thre_pending = self.plant != Plant::NoThreInterrupt;
                if self.thre_pending && self.ier & 2 != 0 {
                    self.edge = true;
                }
            }
            1 if self.dlab() => self.dlm = v,
            1 => {
                let was = self.ier;
                self.ier = v & 0x0F;
                // enabling the THRE interrupt while the holding register is empty raises it (the part's behaviour the 8250 driver relies on to start a transmit)
                if self.ier & 2 != 0 && was & 2 == 0 && self.plant != Plant::NoThreInterrupt {
                    self.thre_pending = true;
                    self.edge = true;
                }
                if self.ier & 1 != 0 && was & 1 == 0 && !self.rx.is_empty() {
                    self.edge = true;
                }
            }
            3 => self.lcr = v,
            4 => self.mcr = v & 0x1F,
            7 => self.scr = v,
            _ => {} // FCR (offset 2) is accepted and ignored; LSR/MSR are read-only
        }
    }
}

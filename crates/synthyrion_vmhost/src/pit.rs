// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! An Intel 8254 programmable interval timer (ports 0x40..=0x43) plus the PC's system-control port B (0x61), from the 8254 datasheet's programming model (F27a U3).
//! Facts used: the input clock is 1,193,182 Hz; port 0x43 is the control word (bits 7:6 channel, 11 = read-back; 5:4 access: 00 counter latch, 01 low byte, 10 high byte, 11 low
//! then high; 3:1 mode; 0 BCD); a count of 0 means 65536; channel 0 drives IRQ0, channel 2 is gated by port 0x61 bit 0 and its OUT is port 0x61 bit 5 (the firmware-era calibration
//! idiom); port 0x61 bit 4 toggles with the DRAM refresh (about every 15 microseconds).
//!
//! Modelled: modes 0 (interrupt on terminal count) and 2 / 3 (rate generator / square wave; both fire IRQ0 once per period, the read-back count of mode 3 is shown as mode 2's),
//! binary counting, counter latch, the lobyte/hibyte/word access flip-flop, the gate of channel 2. NOT modelled (refused by being treated as mode 0 / mode 2): modes 1, 4, 5,
//! BCD counting, the read-back command (accepted and ignored).
//!
//! TIME is virtual: the VMM calls [`Pit::advance`] with the nanoseconds it decides have passed; nothing here reads a host clock, so a host test is deterministic.

use crate::bus::PortDevice;
use alloc::rc::Rc;
use core::cell::RefCell;

/// First port of the timer.
pub const PIT_BASE: u16 = 0x40;
/// The system-control port B.
pub const PORT_B: u16 = 0x61;
/// The input clock, Hz.
pub const PIT_HZ: u64 = 1_193_182;

/// A defect to plant so a named test must turn RED.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum PitPlant {
    #[default]
    None,
    /// A periodic mode does not reload: it fires once like mode 0.
    NoReload,
    /// A reload value of 0 is taken as 0 (fires every clock) instead of 65536.
    ZeroIsZero,
    /// F27a SMP: the one-shot modes (0, and 4 which Linux's tickless clock event uses) never fire (a tickless idle is never woken).
    OneShotIgnored,
}

#[derive(Clone, Copy, Debug, Default)]
struct Chan {
    mode: u8,
    access: u8,
    reload: u32,
    armed: bool,
    /// PIT clock at which the current count was loaded.
    start: u64,
    fired: bool,
    gate: bool,
    latch: Option<u16>,
    /// Access flip-flops: next read / next write is the high byte.
    rd_hi: bool,
    wr_lo: Option<u8>,
}

impl Chan {
    fn period(&self, plant: PitPlant) -> u64 {
        if self.reload == 0 && plant != PitPlant::ZeroIsZero {
            65_536
        } else {
            u64::from(self.reload).max(1)
        }
    }

    fn periodic(&self, plant: PitPlant) -> bool {
        matches!(self.mode, 2 | 3 | 6 | 7) && plant != PitPlant::NoReload
    }

    /// Edges fired on this channel in `(from, to]` PIT clocks.
    fn edges(&self, from: u64, to: u64, plant: PitPlant) -> u64 {
        if !self.armed || !self.gate || to <= from {
            return 0;
        }
        if plant == PitPlant::OneShotIgnored && !self.periodic(PitPlant::None) {
            return 0;
        }
        let p = self.period(plant);
        let done = |t: u64| t.saturating_sub(self.start) / p;
        if matches!(self.mode, 2 | 3 | 6 | 7) {
            if self.periodic(plant) {
                done(to) - done(from)
            } else if !self.fired && done(to) >= 1 {
                1
            } else {
                0
            }
        } else if !self.fired && done(to) >= 1 {
            1
        } else {
            0
        }
    }

    fn count_at(&self, now: u64, plant: PitPlant) -> u16 {
        if !self.armed {
            return 0xFFFF;
        }
        let p = self.period(plant);
        let elapsed = now.saturating_sub(self.start);
        let v = if self.periodic(plant) { p - (elapsed % p) } else { p.wrapping_sub(elapsed) & 0xFFFF };
        v as u16
    }

    fn out_at(&self, now: u64, plant: PitPlant) -> bool {
        if !self.armed || !self.gate {
            return self.mode != 0;
        }
        let p = self.period(plant);
        let elapsed = now.saturating_sub(self.start);
        match self.mode {
            0 => elapsed >= p,
            3 | 7 => (elapsed % p) < p.div_ceil(2),
            _ => (elapsed % p) != p - 1,
        }
    }
}

/// The timer and port B.
#[derive(Clone, Debug)]
pub struct Pit {
    ch: [Chan; 3],
    /// PIT clocks since the VMM started.
    now: u64,
    /// Nanoseconds not yet converted to a whole PIT clock, scaled by `PIT_HZ` (so `rem < 1_000_000_000`).
    rem: u64,
    speaker: u8,
    plant: PitPlant,
    /// IRQ0 edges produced by the channel 0 since the last [`Pit::take_irq0`].
    pending_irq0: u64,
}

impl Default for Pit {
    fn default() -> Pit {
        Pit::new()
    }
}

impl Pit {
    pub fn new() -> Pit {
        let mut ch = [Chan::default(); 3];
        ch[0].gate = true;
        ch[1].gate = true;
        Pit { ch, now: 0, rem: 0, speaker: 0, plant: PitPlant::None, pending_irq0: 0 }
    }

    pub fn with_plant(mut self, plant: PitPlant) -> Pit {
        self.plant = plant;
        self
    }

    /// Let `ns` nanoseconds of virtual time pass. Channel 0 edges accumulate for [`Pit::take_irq0`].
    pub fn advance(&mut self, ns: u64) {
        let total = u128::from(self.rem) + u128::from(ns) * u128::from(PIT_HZ);
        let clocks = (total / 1_000_000_000) as u64;
        self.rem = (total % 1_000_000_000) as u64;
        let from = self.now;
        let to = from.saturating_add(clocks);
        self.pending_irq0 += self.ch[0].edges(from, to, self.plant);
        if !self.ch[0].periodic(self.plant) && self.ch[0].armed && self.ch[0].edges(from, to, self.plant) > 0 {
            self.ch[0].fired = true;
        }
        for c in 1..3 {
            if self.ch[c].edges(from, to, self.plant) > 0 && !self.ch[c].periodic(self.plant) {
                self.ch[c].fired = true;
            }
        }
        self.now = to;
    }

    /// How many IRQ0 edges happened since the last call (the VMM raises IRQ0 on the interrupt controller for them).
    pub fn take_irq0(&mut self) -> u64 {
        core::mem::take(&mut self.pending_irq0)
    }

    /// Diagnostics (lost-wake hunt): channel 0 as `(armed, gate, fired, periodic, ns to the next edge)`.
    pub fn debug_ch0(&self) -> (bool, bool, bool, bool, Option<u64>) {
        let c = &self.ch[0];
        (c.armed, c.gate, c.fired, c.periodic(self.plant), self.ns_to_next_irq0())
    }

    /// Nanoseconds until channel 0's next IRQ0 edge, or `None` when channel 0 will not fire again (not armed, or a spent one-shot).
    pub fn ns_to_next_irq0(&self) -> Option<u64> {
        let c = &self.ch[0];
        if !c.armed || !c.gate {
            return None;
        }
        let p = c.period(self.plant);
        let elapsed = self.now.saturating_sub(c.start);
        if self.plant == PitPlant::OneShotIgnored && !c.periodic(PitPlant::None) {
            return None;
        }
        let to_edge = if c.periodic(self.plant) {
            p - (elapsed % p)
        } else if !c.fired && elapsed < p {
            p - elapsed
        } else {
            return None;
        };
        // clocks -> ns, rounded UP so that advancing by the result always reaches the edge; the carried remainder is credited
        let need = u128::from(to_edge) * 1_000_000_000;
        let have = u128::from(self.rem);
        let ns = (need.saturating_sub(have)).div_ceil(u128::from(PIT_HZ));
        Some(ns.min(u128::from(u64::MAX)) as u64)
    }

    fn control(&mut self, v: u8) {
        let chn = usize::from(v >> 6);
        if chn == 3 {
            return; // read-back: not modelled
        }
        let acc = (v >> 4) & 3;
        if acc == 0 {
            // counter latch
            let n = self.now;
            let plant = self.plant;
            let c = &mut self.ch[chn];
            if c.latch.is_none() {
                c.latch = Some(c.count_at(n, plant));
            }
            return;
        }
        let c = &mut self.ch[chn];
        c.access = acc;
        c.mode = match (v >> 1) & 7 {
            6 => 2,
            7 => 3,
            m => m,
        };
        c.armed = false;
        c.fired = false;
        c.rd_hi = false;
        c.wr_lo = None;
        c.latch = None;
    }

    fn load(&mut self, chn: usize, value: u16) {
        let now = self.now;
        let c = &mut self.ch[chn];
        c.reload = u32::from(value);
        c.armed = true;
        c.fired = false;
        c.start = now;
    }

    fn data_write(&mut self, chn: usize, v: u8) {
        let access = self.ch[chn].access;
        match access {
            1 => self.load(chn, u16::from(v)),
            2 => self.load(chn, u16::from(v) << 8),
            3 => match self.ch[chn].wr_lo.take() {
                None => self.ch[chn].wr_lo = Some(v),
                Some(lo) => self.load(chn, u16::from(lo) | (u16::from(v) << 8)),
            },
            _ => {}
        }
    }

    fn data_read(&mut self, chn: usize) -> u8 {
        let now = self.now;
        let plant = self.plant;
        let c = &mut self.ch[chn];
        let value = c.latch.unwrap_or_else(|| c.count_at(now, plant));
        let byte = match c.access {
            2 => (value >> 8) as u8,
            3 => {
                if c.rd_hi {
                    (value >> 8) as u8
                } else {
                    value as u8
                }
            }
            _ => value as u8,
        };
        if c.access == 3 {
            if c.rd_hi {
                c.latch = None;
            }
            c.rd_hi = !c.rd_hi;
        } else {
            c.latch = None;
        }
        byte
    }

    fn port_b_read(&self) -> u8 {
        // bit 4: the refresh toggle (every 15.085 us = 18 PIT clocks); bit 5: OUT of channel 2; bits 0-1 as written
        let refresh = ((self.now / 18) & 1) as u8;
        let out2 = u8::from(self.ch[2].out_at(self.now, self.plant));
        (self.speaker & 0x03) | (refresh << 4) | (out2 << 5)
    }

    fn port_b_write(&mut self, v: u8) {
        self.speaker = v & 0x03;
        let gate = v & 1 != 0;
        let now = self.now;
        let c = &mut self.ch[2];
        if gate && !c.gate {
            // the rising edge reloads the count
            c.start = now;
            c.fired = false;
        }
        c.gate = gate;
    }
}

/// Which window of the timer a bus registration serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PitWindow {
    /// Ports 0x40..=0x43.
    Timer,
    /// Port 0x61.
    PortB,
}

/// The timer's ports on the bus.
pub struct PitPorts {
    pit: Rc<RefCell<Pit>>,
    window: PitWindow,
}

impl PitPorts {
    pub fn new(pit: Rc<RefCell<Pit>>, window: PitWindow) -> PitPorts {
        PitPorts { pit, window }
    }
}

impl PortDevice for PitPorts {
    fn port_read(&mut self, port: u16, _size: u8) -> u32 {
        let mut p = self.pit.borrow_mut();
        match self.window {
            PitWindow::PortB => u32::from(p.port_b_read()),
            PitWindow::Timer => match port.wrapping_sub(PIT_BASE) {
                n @ 0..=2 => u32::from(p.data_read(usize::from(n))),
                _ => 0xFF, // the control word register is write-only
            },
        }
    }

    fn port_write(&mut self, port: u16, _size: u8, value: u32) {
        let mut p = self.pit.borrow_mut();
        match self.window {
            PitWindow::PortB => p.port_b_write(value as u8),
            PitWindow::Timer => match port.wrapping_sub(PIT_BASE) {
                n @ 0..=2 => p.data_write(usize::from(n), value as u8),
                _ => p.control(value as u8),
            },
        }
    }
}

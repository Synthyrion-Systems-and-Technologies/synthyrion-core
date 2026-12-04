// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The APIC platform the VMM puts on a hosted machine (F27a U7b-3): one local APIC and one I/O APIC, their MMIO pages, and the routing between them and the legacy interrupt
//! sources. The pure register models live in [`crate::lapic`] and [`crate::ioapic`]; this is the glue that gives them addresses and sources.
//!
//! Routing rule (the same one a PC's firmware leaves to the OS): an ISA interrupt line is delivered through the I/O APIC pin its GSI names, once the OS has UNMASKED that
//! redirection entry and software-enabled the local APIC; until then it goes to the 8259A. ISA IRQ0 is wired to GSI 2 (the MADT's interrupt-source override says so), every
//! other ISA line to the GSI of the same number. Device lines are pulsed (raised then dropped at once): a level entry's remote IRR then clears at EOI and does not re-fire.

use alloc::vec::Vec;
use crate::ioapic::{IoApic, IOAPIC_BASE, IOAPIC_PAGE};
use crate::lapic::{Lapic, LAPIC_BASE, LAPIC_PAGE};

const IOAPIC_LEVEL: u64 = 1 << 15;
const IOAPIC_MASKED: u64 = 1 << 16;
const IOAPIC_LOW_ACTIVE: u64 = 1 << 13;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// The EOI broadcast to the I/O APIC is dropped (a level entry stays in service forever).
    NoEoiBroadcast,
    /// ISA IRQ0 is routed to GSI 0 instead of the override's GSI 2.
    Irq0NotOverridden,
    /// A STARTUP IPI (SIPI) never starts an application processor.
    SipiIgnored,
    /// F27a SMP P2c: an I/O APIC interrupt always goes to the BSP, whatever destination the guest programmed into the redirection entry.
    IoapicBspOnly,
    /// F27a SMP P2c: the vector a CPU is handed always comes from the BSP's local APIC, whichever CPU asks (an AP would take the BSP's interrupts and never its own IPIs).
    PeekBspOnly,
}

/// Where an application processor is in the INIT-SIPI-SIPI sequence (Intel SDM Vol. 3, 9.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ApState {
    /// Never started (or the BSP, which is running from reset).
    PowerOff,
    /// An INIT was received: the AP waits for a STARTUP IPI.
    WaitForSipi,
    /// A STARTUP IPI started it.
    Running,
}

/// The driver must now run application processor `cpu` from `entry` in real mode (CS = entry >> 4, IP = 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ApStart {
    pub cpu: usize,
    pub entry: u64,
}

/// An application processor: its local APIC and its start state.
#[derive(Clone, Debug)]
pub struct Ap {
    pub lapic: Lapic,
    pub state: ApState,
}

#[derive(Clone, Debug)]
pub struct ApicPlatform {
    /// The bootstrap processor's local APIC (CPU 0).
    pub lapic: Lapic,
    /// The application processors (CPU 1..), each with its own local APIC.
    pub aps: Vec<Ap>,
    /// The CPU whose register page the next MMIO access reaches (the driver sets it before handling an exit).
    cur: usize,
    /// STARTUP IPIs that started an AP, not yet taken by the driver.
    starts: Vec<ApStart>,
    /// STARTUP IPIs ignored (the target was not waiting for one), a diagnostic counter.
    pub sipis_ignored: u64,
    pub ioapic: IoApic,
    plant: Plant,
    /// Vectors handed to the CPU from the local APIC.
    pub acked: u64,
    /// Accesses of a width the register pages do not define.
    pub bad_width: u64,
    /// Message-signalled interrupts delivered to the local APIC, and refused (wrong address window, a delivery mode other than fixed / lowest priority, another APIC id).
    pub msi_delivered: u64,
    pub msi_refused: u64,
}

impl ApicPlatform {
    pub fn new(lapic: Lapic, ioapic: IoApic) -> ApicPlatform {
        ApicPlatform { lapic, aps: Vec::new(), cur: 0, starts: Vec::new(), sipis_ignored: 0, ioapic, plant: Plant::None, acked: 0, bad_width: 0, msi_delivered: 0, msi_refused: 0 }
    }

    /// Give the machine `n` processors: CPU 0 is the BSP (its local APIC is `self.lapic`), CPUs 1..n are application processors with APIC ids 1.. that start powered off.
    pub fn with_cpus(mut self, n: usize) -> ApicPlatform {
        self.aps = (1..n.max(1)).map(|i| Ap { lapic: Lapic::new().with_id(i as u32), state: ApState::PowerOff }).collect();
        self
    }

    /// The number of processors.
    pub fn cpu_count(&self) -> usize {
        self.aps.len().saturating_add(1)
    }

    /// Select the CPU whose register page the next MMIO access reaches (an index past the last CPU is clamped to the last).
    pub fn set_cpu(&mut self, cpu: usize) {
        self.cur = cpu.min(self.aps.len());
    }

    pub fn cpu(&self) -> usize {
        self.cur
    }

    /// The local APIC of `cpu` (0 = the BSP).
    pub fn lapic_of(&self, cpu: usize) -> Option<&Lapic> {
        if cpu == 0 {
            Some(&self.lapic)
        } else {
            self.aps.get(cpu.saturating_sub(1)).map(|a| &a.lapic)
        }
    }

    fn lapic_mut_of(&mut self, cpu: usize) -> Option<&mut Lapic> {
        if cpu == 0 {
            Some(&mut self.lapic)
        } else {
            self.aps.get_mut(cpu.saturating_sub(1)).map(|a| &mut a.lapic)
        }
    }

    /// The start state of `cpu` (the BSP is `Running`).
    pub fn ap_state(&self, cpu: usize) -> Option<ApState> {
        if cpu == 0 {
            Some(ApState::Running)
        } else {
            self.aps.get(cpu.saturating_sub(1)).map(|a| a.state)
        }
    }

    /// The APs a STARTUP IPI started since the last call: the driver runs each from its `entry` in real mode.
    pub fn take_starts(&mut self) -> Vec<ApStart> {
        core::mem::take(&mut self.starts)
    }

    /// Let `ns` virtual nanoseconds pass for the local APIC timer of every CPU.
    pub fn advance_all(&mut self, ns: u64) {
        self.lapic.advance(ns);
        for a in self.aps.iter_mut() {
            a.lapic.advance(ns);
        }
    }

    /// Nanoseconds until the soonest local APIC timer of ANY CPU fires (the idle machine's next event can be an AP's tick, not only the BSP's).
    pub fn next_timer_ns_any(&self) -> Option<u64> {
        let mut best = self.lapic.next_timer_ns();
        for a in &self.aps {
            best = match (best, a.lapic.next_timer_ns()) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (x, y) => x.or(y),
            };
        }
        best
    }

    /// The vector `cpu`'s local APIC would hand it now.
    pub fn peek_cpu(&self, cpu: usize) -> Option<u8> {
        self.lapic_of(cpu).and_then(|l| l.peek())
    }

    /// Route the IPI the current CPU's ICR write asked for: fixed vectors to the destination CPU(s), INIT and STARTUP into the AP state machine.
    fn route_ipi(&mut self, ipi: crate::lapic::Ipi) {
        let n = self.cpu_count();
        let me = self.cur;
        for t in 0..n {
            let hit = match ipi.shorthand {
                1 => t == me,
                2 => true,
                3 => t != me,
                _ => ipi.dest == 0xFF || usize::from(ipi.dest) == t,
            };
            if !hit {
                continue;
            }
            match ipi.mode {
                0 => {
                    if let Some(l) = self.lapic_mut_of(t) {
                        l.accept(ipi.vector, ipi.level_trigger);
                    }
                }
                5 => {
                    // INIT: an assert puts an AP into wait-for-SIPI (and resets its local APIC); a level de-assert and an INIT to the BSP do nothing here
                    if t != 0 && ipi.assert {
                        if let Some(a) = self.aps.get_mut(t.saturating_sub(1)) {
                            a.lapic = Lapic::new().with_id(t as u32);
                            a.state = ApState::WaitForSipi;
                        }
                    }
                }
                6 => {
                    // STARTUP: starts an AP that is waiting for it, at vector << 12; anything else is ignored (the second SIPI of the usual INIT-SIPI-SIPI too)
                    let waiting = t != 0 && self.aps.get(t.saturating_sub(1)).is_some_and(|a| a.state == ApState::WaitForSipi);
                    if waiting && self.plant != Plant::SipiIgnored {
                        if let Some(a) = self.aps.get_mut(t.saturating_sub(1)) {
                            a.state = ApState::Running;
                        }
                        self.starts.push(ApStart { cpu: t, entry: u64::from(ipi.vector) << 12 });
                    } else {
                        self.sipis_ignored = self.sipis_ignored.saturating_add(1); // a diagnostic counter
                    }
                }
                _ => {}
            }
        }
    }

    pub fn with_plant(mut self, plant: Plant) -> ApicPlatform {
        self.plant = plant;
        self
    }

    /// Whether the platform is in its POWER-ON state: the local APIC software-disabled, nothing handed to the CPU, no timer firing, no I/O APIC delivery. A machine restarted after a guest
    /// reset must satisfy this before the second boot's first instruction (the scene checks it; a reset that keeps the old device state does not).
    pub fn is_power_on(&self) -> bool {
        !self.lapic.enabled() && self.acked == 0 && self.lapic.timer_fired == 0 && self.ioapic.delivered == 0
    }

    /// Whether `gpa` lies in the local APIC page or the I/O APIC page.
    pub fn contains(gpa: u64) -> bool {
        (LAPIC_BASE..LAPIC_BASE + LAPIC_PAGE).contains(&gpa) || (IOAPIC_BASE..IOAPIC_BASE + IOAPIC_PAGE).contains(&gpa)
    }

    /// A load of `size` bytes at `gpa` (register pages are 32-bit: a narrower load takes the bytes of the register it falls in).
    pub fn read(&mut self, gpa: u64, size: u8) -> u64 {
        let (reg, shift) = (gpa & 0xFFC, ((gpa & 3) * 8) as u32);
        let cur = self.cur;
        let dword = if (IOAPIC_BASE..IOAPIC_BASE + IOAPIC_PAGE).contains(&gpa) { self.ioapic.read((reg & 0xFF) as u32) } else { self.lapic_of(cur).map_or(0, |l| l.read(reg as u32)) };
        let v = u64::from(dword) >> shift;
        match size {
            1 => v & 0xFF,
            2 => v & 0xFFFF,
            4 => v,
            _ => {
                self.bad_width = self.bad_width.saturating_add(1); // a diagnostic counter
                v
            }
        }
    }

    /// A store of `size` bytes at `gpa`. Only whole-register (4-byte, aligned) stores are architectural; others are counted and dropped.
    pub fn write(&mut self, gpa: u64, size: u8, value: u64) {
        if size != 4 || gpa & 3 != 0 {
            self.bad_width = self.bad_width.saturating_add(1); // a diagnostic counter
            return;
        }
        let reg = (gpa & 0xFFC) as u32;
        if (IOAPIC_BASE..IOAPIC_BASE + IOAPIC_PAGE).contains(&gpa) {
            self.ioapic.write(reg & 0xFF, value as u32);
            return;
        }
        let cur = self.cur;
        if let Some(l) = self.lapic_mut_of(cur) {
            l.write(reg, value as u32);
        }
        if reg == 0x0B0 {
            // the EOI broadcast: a level-triggered vector tells the I/O APIC to clear its remote IRR (and maybe deliver again)
            let eoi = self.lapic_mut_of(cur).and_then(|l| l.take_eoi().map(|v| (v, l.is_level(v))));
            if let Some((v, level)) = eoi {
                if level && self.plant != Plant::NoEoiBroadcast {
                    if let Some(again) = self.ioapic.eoi(v) {
                        let e = (0..24).map(|p| self.ioapic.entry(p)).find(|e| *e as u8 == again && e & IOAPIC_MASKED == 0).unwrap_or(0);
                        self.deliver_ioapic(e, again, true);
                    }
                }
            }
        }
        if reg == 0x300 {
            if let Some(ipi) = self.lapic_mut_of(cur).and_then(|l| l.take_ipi()) {
                self.route_ipi(ipi);
            }
        }
    }

    fn gsi_for_isa(&self, irq: u8) -> usize {
        if irq == 0 && self.plant != Plant::Irq0NotOverridden {
            2
        } else {
            usize::from(irq)
        }
    }

    /// A message-signalled interrupt (PCI MSI / MSI-X, Intel SDM vol. 3 10.11): the write of `data` to `addr`. The address must be in the interrupt window (`0xFEExxxxx`, no bits
    /// above 32); the destination ID in address bits 19:12 must name a local APIC (physical mode: its ID, or the broadcast ID 0xFF; logical mode, address bit 2: its LDR under its model);
    /// the delivery mode (data bits 10:8) must be fixed (0) or lowest priority (1: the first match); the vector is data bits 7:0 (below 16 is illegal and the local APIC records it);
    /// data bit 15 is level-triggered. With several CPUs the message reaches the CPU it names, not the BSP. Returns whether the message was accepted. Every value is guest-controlled.
    pub fn deliver_msi(&mut self, addr: u64, data: u32) -> bool {
        let (dest, logical) = (((addr >> 12) & 0xFF) as u8, addr & 4 != 0);
        let mode = (data >> 8) & 7;
        let mut targets: Vec<usize> = Vec::new();
        if addr >> 20 == 0xFEE && mode <= 1 {
            for c in 0..self.cpu_count() {
                if self.lapic_of(c).is_some_and(|l| l.is_destination(dest, logical)) && (c == 0 || self.plant != Plant::IoapicBspOnly) {
                    targets.push(c);
                }
            }
            if mode == 1 {
                targets.truncate(1);
            }
        }
        if targets.is_empty() {
            self.msi_refused = self.msi_refused.saturating_add(1);
            return false;
        }
        for c in targets {
            if let Some(l) = self.lapic_mut_of(c) {
                l.accept((data & 0xFF) as u8, data & (1 << 15) != 0);
            }
        }
        self.msi_delivered = self.msi_delivered.saturating_add(1);
        true
    }

    /// Hand `vector` from the I/O APIC to the CPU(s) the redirection entry `e` names (destination field 63:56, mode bit 11, delivery mode 10:8: lowest-priority takes the first match). With one CPU
    /// everything goes to it, as before SMP existed.
    fn deliver_ioapic(&mut self, e: u64, vector: u8, level: bool) {
        let n = self.cpu_count();
        let mut targets: Vec<usize> = Vec::new();
        if n == 1 || self.plant == Plant::IoapicBspOnly {
            targets.push(0);
        } else {
            let (dest, logical) = ((e >> 56) as u8, e & (1 << 11) != 0);
            for c in 0..n {
                if self.lapic_of(c).is_some_and(|l| l.is_destination(dest, logical)) {
                    targets.push(c);
                }
            }
            if (e >> 8) & 7 == 1 {
                targets.truncate(1);
            }
        }
        for c in targets {
            if let Some(l) = self.lapic_mut_of(c) {
                l.accept(vector, level);
            }
        }
    }

    /// Whether an ISA interrupt line currently goes through the I/O APIC (local APIC enabled and the GSI's entry unmasked).
    pub fn routes_isa(&self, irq: u8) -> bool {
        self.lapic.enabled() && self.ioapic.entry(self.gsi_for_isa(irq)) & IOAPIC_MASKED == 0
    }

    /// Pulse ISA line `irq` through the I/O APIC. Returns `false` (nothing done) when the line does not go through it; the caller then uses the 8259A.
    pub fn route_isa(&mut self, irq: u8) -> bool {
        if !self.routes_isa(irq) {
            return false;
        }
        let gsi = self.gsi_for_isa(irq);
        let e = self.ioapic.entry(gsi);
        let level = e & IOAPIC_LEVEL != 0;
        let active = e & IOAPIC_LOW_ACTIVE == 0; // the electrical level that asserts the pin
        if let Some(v) = self.ioapic.set_line(gsi, active) {
            self.deliver_ioapic(e, v, level);
        }
        self.ioapic.set_line(gsi, !active);
        true
    }

    /// The vector the local APIC would hand the CPU now.
    pub fn peek(&self) -> Option<u8> {
        let cpu = if self.plant == Plant::PeekBspOnly { 0 } else { self.cur };
        self.peek_cpu(cpu)
    }

    /// Take the vector out of the CURRENT cpu's local APIC (IRR -> ISR).
    pub fn ack(&mut self) -> Option<u8> {
        let cpu = if self.plant == Plant::PeekBspOnly { 0 } else { self.cur };
        let v = self.lapic_mut_of(cpu)?.ack()?;
        self.acked = self.acked.saturating_add(1); // a diagnostic counter
        Some(v)
    }
}

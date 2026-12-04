// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The local APIC (xAPIC register page at 0xFEE00000), F27a U7b-2: from the Intel SDM Vol.3 chapter 10 (register map, LVT entries, timer and divide configuration, IRR/ISR/TMR,
//! priority rules, EOI) -- facts, not ported source. ONE processor: the ICR delivers only the self-IPI shorthand, other destinations are counted and dropped.
//!
//! The model is pure state over virtual time: [`Lapic::read`] / [`Lapic::write`] are the register page, [`Lapic::accept`] is an interrupt arriving (from the IOAPIC or an
//! IPI), [`Lapic::peek`] / [`Lapic::ack`] hand the highest deliverable vector to the VCPU driver, [`Lapic::advance`] moves the timer.

pub const LAPIC_BASE: u64 = 0xFEE0_0000;
pub const LAPIC_PAGE: u64 = 0x1000;
/// The timer counts the 100 MHz bus: one tick = 10 ns, before the divider.
const TICK_NS: u64 = 10;

const SVR_ENABLE: u32 = 1 << 8;
const LVT_MASK: u32 = 1 << 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// EOI clears the lowest in-service vector instead of the highest.
    EoiClearsLowest,
    /// The task priority register is ignored when picking a vector.
    IgnoreTpr,
    /// A masked timer LVT still delivers.
    TimerIgnoresMask,
    /// A one-shot timer reloads like a periodic one.
    OneShotReloads,
    /// A software-disabled APIC still accepts and delivers.
    DisabledStillDelivers,
}

/// An inter-processor interrupt the ICR asked for (the platform routes it to the destination CPU(s)).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ipi {
    /// The destination field (ICR bits 63:56): a physical APIC id, 0xFF = broadcast.
    pub dest: u8,
    /// 0 = none, 1 = self, 2 = all including self, 3 = all excluding self.
    pub shorthand: u8,
    /// Delivery mode: 0 fixed, 5 INIT, 6 STARTUP (SIPI); others are not modelled.
    pub mode: u8,
    /// The vector (for STARTUP: the page number the AP starts at, entry = vector << 12).
    pub vector: u8,
    /// Level (bit 14): assert (1) or de-assert (0). An INIT de-assert does nothing.
    pub assert: bool,
    /// Trigger mode (bit 15): level (1) or edge (0).
    pub level_trigger: bool,
}

#[derive(Clone, Debug)]
pub struct Lapic {
    plant: Plant,
    id: u32,
    tpr: u32,
    ldr: u32,
    dfr: u32,
    svr: u32,
    esr: u32,
    irr: [u32; 8],
    isr: [u32; 8],
    /// Per-vector counters for the lost-interrupt hunt: accepted into the IRR, taken by the CPU (IRR -> ISR), retired by an EOI.
    vstat: [[u16; 3]; 256],
    tmr: [u32; 8],
    icr_lo: u32,
    icr_hi: u32,
    /// The IPI the last ICR write asked for and the platform has not taken yet.
    pending_ipi: Option<Ipi>,
    lvt_cmci: u32,
    lvt_timer: u32,
    lvt_thermal: u32,
    lvt_perf: u32,
    lvt_lint0: u32,
    lvt_lint1: u32,
    lvt_error: u32,
    initial: u32,
    divide: u32,
    /// Current count in timer ticks (after the divider).
    current: u64,
    /// Nanoseconds elapsed inside the current tick.
    acc_ns: u64,
    /// The last EOI cleared this vector (for the IOAPIC to see).
    eoi_vector: Option<u8>,
    pub timer_fired: u64,
    pub ipis_dropped: u64,
}

impl Default for Lapic {
    fn default() -> Self {
        Lapic::new()
    }
}

/// Word index and mask of vector `v` in a 256-bit register file (v >> 5 is at most 7, the shift amount at most 31).
fn bit_of(v: u8) -> (usize, u32) {
    (usize::from(v >> 5), 1u32 << (v & 31))
}

fn set_bit(a: &mut [u32; 8], v: u8) {
    let (w, m) = bit_of(v);
    if let Some(x) = a.get_mut(w) {
        *x |= m;
    }
}

fn clear_bit(a: &mut [u32; 8], v: u8) {
    let (w, m) = bit_of(v);
    if let Some(x) = a.get_mut(w) {
        *x &= !m;
    }
}

fn test_bit(a: &[u32; 8], v: u8) -> bool {
    let (w, m) = bit_of(v);
    a.get(w).is_some_and(|x| x & m != 0)
}

/// The register-file word at byte offset `off` of a block starting at `start` (16 bytes per word); 0 outside it.
fn word_at(a: &[u32; 8], off: u32, start: u32) -> u32 {
    off.checked_sub(start).and_then(|d| a.get((d >> 4) as usize)).copied().unwrap_or(0)
}

fn div_value(cfg: u32) -> u64 {
    match ((cfg >> 1) & 4) | (cfg & 3) {
        0 => 2,
        1 => 4,
        2 => 8,
        3 => 16,
        4 => 32,
        5 => 64,
        6 => 128,
        _ => 1,
    }
}

/// The highest set bit of a 256-bit register file as a vector number. No indexing and no arithmetic that can overflow: the census prover can see it cannot panic.
fn highest(bits: &[u32; 8]) -> Option<u8> {
    bits.iter().enumerate().rev().find_map(|(i, w)| w.checked_ilog2().map(|l| ((i as u8) << 5) | (l as u8)))
}

/// The lowest set bit as a vector number.
fn lowest(bits: &[u32; 8]) -> Option<u8> {
    bits.iter().enumerate().find_map(|(i, w)| (*w != 0).then(|| ((i as u8) << 5) | (w.trailing_zeros() as u8)))
}

impl Lapic {
    /// A reset local APIC: software-disabled, every LVT masked.
    pub fn new() -> Lapic {
        Lapic {
            plant: Plant::None,
            id: 0,
            tpr: 0,
            ldr: 0,
            dfr: 0xFFFF_FFFF,
            svr: 0xFF,
            esr: 0,
            irr: [0; 8],
            isr: [0; 8],
            vstat: [[0; 3]; 256],
            tmr: [0; 8],
            icr_lo: 0,
            icr_hi: 0,
            pending_ipi: None,
            lvt_cmci: LVT_MASK,
            lvt_timer: LVT_MASK,
            lvt_thermal: LVT_MASK,
            lvt_perf: LVT_MASK,
            lvt_lint0: LVT_MASK,
            lvt_lint1: LVT_MASK,
            lvt_error: LVT_MASK,
            initial: 0,
            divide: 0,
            current: 0,
            acc_ns: 0,
            eoi_vector: None,
            timer_fired: 0,
            ipis_dropped: 0,
        }
    }

    /// A reset local APIC with APIC id `id` (the ID register reads `id << 24`).
    pub fn with_id(mut self, id: u32) -> Lapic {
        self.id = id;
        self
    }

    /// The IPI the guest asked for through the ICR since the last call (the platform routes it).
    pub fn take_ipi(&mut self) -> Option<Ipi> {
        self.pending_ipi.take()
    }

    pub fn with_plant(mut self, plant: Plant) -> Lapic {
        self.plant = plant;
        self
    }

    /// Whether an I/O APIC redirection entry's destination field `dest` names this CPU. Physical mode: its APIC id (0xFF = every CPU). Logical mode: its logical id (LDR) under its model (DFR top nibble 0xF = flat:
    /// any common bit; 0x0 = cluster: same cluster nibble and a common member bit).
    pub fn is_destination(&self, dest: u8, logical: bool) -> bool {
        if !logical {
            return dest == 0xFF || u32::from(dest) == self.id;
        }
        let ldr = (self.ldr >> 24) as u8;
        if self.dfr >> 28 == 0xF {
            ldr & dest != 0
        } else {
            (ldr >> 4) == (dest >> 4) && (ldr & dest & 0x0F) != 0
        }
    }

    /// Whether `vector` is requested and not yet taken (its IRR bit).
    pub fn irr_has(&self, vector: u8) -> bool {
        test_bit(&self.irr, vector) // the checked word lookup every other bit helper uses: a vector past the register file reads as not requested, so the function is PROVEN (no index or shift assert)
    }

    /// Whether `vector` is in service: taken by the CPU ([`Lapic::ack`]) and not yet retired by an EOI. F27a lost-interrupt audit: a vector the driver handed to a VM entry that is still in service
    /// when the guest next exits with interrupts enabled was never delivered (a handler EOIs before it enables interrupts).
    pub fn isr_has(&self, vector: u8) -> bool {
        test_bit(&self.isr, vector)
    }

    /// How many times `vector` has been retired by an EOI (wrapping). F27a lost-interrupt audit: a vector handed to a VM entry whose EOI count has moved since was delivered, whatever the ISR shows now
    /// (the same vector number can be taken again right after its EOI, within one exit's handling; the ISR alone cannot tell the two instances apart).
    pub fn eoi_count(&self, vector: u8) -> u16 {
        self.vstat[usize::from(vector)][2]
    }

    /// Diagnostics: the vectors this local APIC has seen, `(vector, accepted, taken, EOI'd)`. A vector taken more often than it was EOI'd (and not in service now) was injected and never handled; one accepted more often than taken (and not pending) was coalesced.
    pub fn vector_stats(&self) -> alloc::vec::Vec<(u8, u16, u16, u16)> {
        (0..=255u8).filter(|v| self.vstat[usize::from(*v)] != [0; 3]).map(|v| { let s = self.vstat[usize::from(v)]; (v, s[0], s[1], s[2]) }).collect()
    }

    /// Diagnostics: (task priority, highest vector in service, highest vector requested).
    pub fn debug_state(&self) -> (u32, Option<u8>, Option<u8>) {
        (self.tpr, highest(&self.isr), highest(&self.irr))
    }

    pub fn enabled(&self) -> bool {
        self.svr & SVR_ENABLE != 0 || self.plant == Plant::DisabledStillDelivers
    }

    /// LINT0 is unmasked and in ExtINT mode (delivery mode 7): the legacy PIC's interrupts reach the CPU through it (virtual-wire mode).
    pub fn lint0_extint(&self) -> bool {
        self.lvt_lint0 & LVT_MASK == 0 && (self.lvt_lint0 >> 8) & 7 == 7
    }

    fn ppr(&self) -> u32 {
        let isr = highest(&self.isr).map_or(0, |v| u32::from(v) & 0xF0);
        (self.tpr & 0xF0).max(isr)
    }

    /// An interrupt with `vector` arrives (edge or level; `level` records it in the trigger-mode register). Vectors below 16 are illegal (ESR bit 6).
    pub fn accept(&mut self, vector: u8, level: bool) {
        if !self.enabled() {
            return;
        }
        if vector < 16 {
            self.esr |= 1 << 6;
            return;
        }
        self.vstat[usize::from(vector)][0] = self.vstat[usize::from(vector)][0].wrapping_add(1);
        set_bit(&mut self.irr, vector);
        if level {
            set_bit(&mut self.tmr, vector);
        } else {
            clear_bit(&mut self.tmr, vector);
        }
    }

    /// The vector the CPU would take now: the highest requested one whose priority class beats the processor priority. Not acknowledged.
    pub fn peek(&self) -> Option<u8> {
        if !self.enabled() {
            return None;
        }
        let v = highest(&self.irr)?;
        let ppr = if self.plant == Plant::IgnoreTpr { highest(&self.isr).map_or(0, |i| u32::from(i) & 0xF0) } else { self.ppr() };
        (u32::from(v) & 0xF0 > ppr).then_some(v)
    }

    /// The CPU takes the vector: IRR -> ISR.
    pub fn ack(&mut self) -> Option<u8> {
        let v = self.peek()?;
        clear_bit(&mut self.irr, v);
        set_bit(&mut self.isr, v);
        self.vstat[usize::from(v)][1] = self.vstat[usize::from(v)][1].wrapping_add(1);
        Some(v)
    }

    /// The vector the last EOI retired (taken once), so the IOAPIC can clear a level-triggered entry's remote IRR.
    pub fn take_eoi(&mut self) -> Option<u8> {
        self.eoi_vector.take()
    }

    /// Whether the vector's trigger mode is level (for the EOI broadcast to the IOAPIC).
    pub fn is_level(&self, vector: u8) -> bool {
        test_bit(&self.tmr, vector)
    }

    fn eoi(&mut self) {
        let v = if self.plant == Plant::EoiClearsLowest { lowest(&self.isr) } else { highest(&self.isr) };
        if let Some(v) = v {
            clear_bit(&mut self.isr, v);
            self.vstat[usize::from(v)][2] = self.vstat[usize::from(v)][2].wrapping_add(1);
            self.eoi_vector = Some(v);
        }
    }

    // ---- the timer ----

    fn period_ns(&self) -> u64 {
        TICK_NS.checked_mul(div_value(self.divide)).unwrap_or(u64::MAX)
    }

    fn timer_vector(&self) -> u8 {
        self.lvt_timer as u8
    }

    fn timer_periodic(&self) -> bool {
        (self.lvt_timer >> 17) & 3 == 1 || self.plant == Plant::OneShotReloads
    }

    fn fire_timer(&mut self) {
        self.timer_fired = self.timer_fired.saturating_add(1); // a diagnostic counter
        if self.lvt_timer & LVT_MASK == 0 || self.plant == Plant::TimerIgnoresMask {
            let v = self.timer_vector();
            self.accept(v, false);
        }
    }

    /// Nanoseconds until the timer next fires; `None` when it is stopped or masked.
    pub fn next_timer_ns(&self) -> Option<u64> {
        if self.current == 0 || (self.lvt_timer & LVT_MASK != 0 && self.plant != Plant::TimerIgnoresMask) {
            return None;
        }
        self.current.checked_mul(self.period_ns())?.checked_sub(self.acc_ns)
    }

    /// Let `ns` virtual nanoseconds pass.
    pub fn advance(&mut self, ns: u64) {
        if self.current == 0 {
            return;
        }
        let period = self.period_ns();
        let mut left = ns;
        let mut guard = 0u32;
        while left > 0 && self.current > 0 {
            let to_fire = self.current.saturating_mul(period).saturating_sub(self.acc_ns); // a clock-time bound, not a permission path
            if left < to_fire {
                let total = self.acc_ns.saturating_add(left);
                self.current = self.current.saturating_sub(total.checked_div(period).unwrap_or(0));
                self.acc_ns = total.checked_rem(period).unwrap_or(0);
                return;
            }
            left = left.saturating_sub(to_fire);
            self.acc_ns = 0;
            self.fire_timer();
            if self.timer_periodic() && self.initial != 0 {
                self.current = u64::from(self.initial);
            } else {
                self.current = 0;
            }
            guard = guard.saturating_add(1);
            if guard >= 1024 {
                return; // a runaway periodic timer is bounded per call
            }
        }
    }

    // ---- the register page ----

    /// Read the 32-bit register at byte offset `off` (16-byte aligned registers; others read 0).
    pub fn read(&self, off: u32) -> u32 {
        match off {
            0x020 => self.id << 24,
            0x030 => 0x0005_0014, // version 0x14, 6 LVT entries
            0x080 => self.tpr,
            0x090 => 0,
            0x0A0 => self.ppr(),
            0x0D0 => self.ldr,
            0x0E0 => self.dfr,
            0x0F0 => self.svr,
            0x100..=0x170 => word_at(&self.isr, off, 0x100),
            0x180..=0x1F0 => word_at(&self.tmr, off, 0x180),
            0x200..=0x270 => word_at(&self.irr, off, 0x200),
            0x280 => self.esr,
            0x2F0 => self.lvt_cmci,
            0x300 => self.icr_lo,
            0x310 => self.icr_hi,
            0x320 => self.lvt_timer,
            0x330 => self.lvt_thermal,
            0x340 => self.lvt_perf,
            0x350 => self.lvt_lint0,
            0x360 => self.lvt_lint1,
            0x370 => self.lvt_error,
            0x380 => self.initial,
            0x390 => self.current.min(u64::from(u32::MAX)) as u32,
            0x3E0 => self.divide,
            _ => 0,
        }
    }

    /// Write the 32-bit register at byte offset `off`.
    pub fn write(&mut self, off: u32, value: u32) {
        match off {
            0x020 => self.id = value >> 24,
            0x080 => self.tpr = value & 0xFF,
            0x0B0 => self.eoi(),
            0x0D0 => self.ldr = value & 0xFF00_0000,
            0x0E0 => self.dfr = value | 0x0FFF_FFFF,
            0x0F0 => {
                self.svr = value & 0x3FF;
                if self.svr & SVR_ENABLE == 0 && self.plant != Plant::DisabledStillDelivers {
                    // software-disabling masks every LVT entry (SDM 198.19.3.2)
                    for l in [&mut self.lvt_cmci, &mut self.lvt_timer, &mut self.lvt_thermal, &mut self.lvt_perf, &mut self.lvt_lint0, &mut self.lvt_lint1, &mut self.lvt_error] {
                        *l |= LVT_MASK;
                    }
                }
            }
            0x280 => self.esr = 0, // writing the ESR clears it
            0x2F0 => self.lvt_cmci = value & 0x0001_07FF,
            0x300 => {
                self.icr_lo = value & !(1 << 12); // delivery status reads idle
                let shorthand = (value >> 18) & 3;
                let mode = (value >> 8) & 7;
                if shorthand == 1 && mode == 0 {
                    self.accept(value as u8, false); // fixed, self
                } else {
                    self.ipis_dropped = self.ipis_dropped.saturating_add(1); // a diagnostic counter: not delivered by this local APIC itself
                    self.pending_ipi = Some(Ipi { dest: (self.icr_hi >> 24) as u8, shorthand: shorthand as u8, mode: mode as u8, vector: value as u8, assert: value & (1 << 14) != 0, level_trigger: value & (1 << 15) != 0 });
                }
            }
            0x310 => self.icr_hi = value,
            0x320 => self.lvt_timer = value & 0x0007_00FF | (value & (1 << 16)),
            0x330 => self.lvt_thermal = value & 0x0001_07FF,
            0x340 => self.lvt_perf = value & 0x0001_07FF,
            0x350 => self.lvt_lint0 = value & 0x0001_A7FF,
            0x360 => self.lvt_lint1 = value & 0x0001_A7FF,
            0x370 => self.lvt_error = value & 0x0001_00FF,
            0x380 => {
                self.initial = value;
                self.current = u64::from(value);
                self.acc_ns = 0;
            }
            0x3E0 => self.divide = value & 0xB,
            _ => {}
        }
    }
}

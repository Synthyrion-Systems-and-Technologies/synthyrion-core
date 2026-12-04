// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! GICv2 + the physical generic timer (B18, AArch32 port). Facts: Arm GIC architecture specification v2 (IHI 0048), Arm ARM ARMv7-A (generic timer CP15 c14, CPSR.I), the QEMU `virt`
//! memory map; the register map and acknowledge decode are `synthyrion_a32::gic` (the one GICv2 copy, host-tested). Single core, so the shared counters need no lock.
//!
//! What this proves when it runs (see `a32_main`): an interrupt really arrives from the timer through the distributor and the CPU interface, is acknowledged, handled in IRQ mode,
//! ended with EOIR and returned from, at the timer's cadence. Plants (cargo features, never shipped) switch off the enable or the EOI and the self-test must go RED.
use synthyrion_a32::gic::{self, Ack};
use core::arch::asm;
use core::sync::atomic::{AtomicU32, AtomicU64, AtomicU8, Ordering};

static VERSION: AtomicU8 = AtomicU8::new(0);
static TICKS: AtomicU64 = AtomicU64::new(0);
static LAST_KERNEL: AtomicU32 = AtomicU32::new(0);
static SPURIOUS: AtomicU64 = AtomicU64::new(0);
static OTHER: AtomicU64 = AtomicU64::new(0);
/// Interrupt ids seen since the last [`take_pending`] (bit n = id n, ids below 64): what the thread of control turns into kernel signals.
static PENDING: AtomicU64 = AtomicU64::new(0);
/// Reload value (in counter ticks) each core's handler writes back to its CNTP_TVAL (the timer is banked per core).
static RELOAD: [AtomicU32; 4] = [const { AtomicU32::new(0) }; 4];
/// Timer interrupts taken on each core, and software-generated interrupts received per core and id (SMP, smp.rs). Core 0's timer ticks also feed `TICKS`/`PENDING` (the single-core layers).
static CORE_TICKS: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static SGI_SEEN: [[AtomicU64; 16]; 4] = [const { [const { AtomicU64::new(0) }; 16] }; 4];

#[allow(unsafe_code)]
fn rd(base: usize, off: usize) -> u32 {
    // SAFETY: `base + off` is a GICv2 register of the QEMU virt machine (Device memory in the boot identity map); a 32-bit volatile read.
    unsafe { core::ptr::read_volatile((base + off) as *const u32) }
}

#[allow(unsafe_code)]
fn wr(base: usize, off: usize, v: u32) {
    // SAFETY: as `rd`; a 32-bit volatile write to a GICv2 register.
    unsafe { core::ptr::write_volatile((base + off) as *mut u32, v) }
}

/// Bring up the distributor and this core's CPU interface and enable the physical-timer PPI. `false` when the controller does not look like a GICv2 (type register reads 0 or all-ones,
/// or the identification register is not ArchRev 2: a GICv3 would need the system-register interface this image does not drive).
pub fn gic_init() -> bool {
    let typer = rd(gic::GICD_BASE, gic::GICD_TYPER);
    if typer == 0 || typer == 0xFFFF_FFFF {
        return false;
    }
    if gic::arch_rev(rd(gic::GICD_BASE, gic::GICD_PIDR2_V2)) != Some(2) {
        return false;
    }
    VERSION.store(2, Ordering::SeqCst);
    wr(gic::GICD_BASE, gic::GICD_CTLR, 1);
    gic_init_cpu();
    true
}

/// This core's banked part of the GICv2: the priorities and enables of the SGIs (0..15) and the timer PPI, and this core's CPU interface. Every core runs it (in GICv2
/// `GICD_ISENABLER0` and `GICD_IPRIORITYR0..7` are banked per CPU interface; Arm GIC architecture specification v2).
pub fn gic_init_cpu() {
    // priority of the timer PPI and the SGIs: byte registers, written as part of their aligned words
    for id in (0..16u32).chain(core::iter::once(gic::INTID_TIMER_PHYS)) {
        let word = gic::GICD_IPRIORITYR + (id as usize & !3);
        let shift = (id % 4) * 8;
        let cur = rd(gic::GICD_BASE, word);
        wr(gic::GICD_BASE, word, (cur & !(0xff << shift)) | (0x80 << shift));
    }
    // PLANT (`plant_no_timer_irq`, proofs only): the timer's interrupt is never enabled at the distributor, so no tick can arrive.
    let mut en = 0xFFFFu32;
    if !cfg!(feature = "plant_no_timer_irq") {
        en |= 1 << gic::INTID_TIMER_PHYS;
    }
    wr(gic::GICD_BASE, gic::GICD_ISENABLER, en);
    wr(gic::GICC_BASE, gic::GICC_PMR, 0xF0);
    wr(gic::GICC_BASE, gic::GICC_CTLR, 1);
}

/// 2 once `gic_init` found a GICv2 (0 before it ran or when none was found).
pub fn version() -> u8 {
    VERSION.load(Ordering::SeqCst)
}

/// Arm the physical timer (CNTP) to fire every `ms` milliseconds (the handler reloads it).
#[allow(unsafe_code)]
pub fn timer_start(freq: u64, ms: u64) {
    let t = gic::tval_for_ms(freq, ms);
    RELOAD[core_id()].store(t, Ordering::Relaxed);
    // SAFETY: CNTP_TVAL (p15, 0, c14, c2, 0) and CNTP_CTL (c14, c2, 1) are the PL1 physical timer registers; writing them has no memory effect.
    unsafe {
        asm!("mcr p15, 0, {t}, c14, c2, 0", "mcr p15, 0, {c}, c14, c2, 1", "isb", t = in(reg) t, c = in(reg) synthyrion_a32::TIMER_CTL_ENABLE, options(nostack));
    }
}

/// Stop the timer (ENABLE = 0).
#[allow(unsafe_code)]
pub fn timer_stop() {
    // SAFETY: as `timer_start`.
    unsafe {
        asm!("mov {z}, #0", "mcr p15, 0, {z}, c14, c2, 1", "isb", z = out(reg) _, options(nostack));
    }
}

/// Unmask IRQs at this core (CPSR.I = 0).
#[allow(unsafe_code)]
pub fn irq_enable() {
    // SAFETY: `cpsie i` clears the I bit; the vectors are installed and the handler returns through the SPSR restore.
    unsafe {
        asm!("cpsie i", "isb", options(nostack));
    }
}

/// Mask IRQs at this core (CPSR.I = 1).
#[allow(unsafe_code)]
pub fn irq_disable() {
    // SAFETY: `cpsid i` sets the I bit.
    unsafe {
        asm!("cpsid i", "isb", options(nostack));
    }
}

/// This core's number (MPIDR Aff0, p15 c0 c0 5).
#[allow(unsafe_code)]
pub fn core_id() -> usize {
    let m: u32;
    // SAFETY: reading MPIDR has no side effects.
    unsafe {
        asm!("mrc p15, 0, {m}, c0, c0, 5", m = out(reg) m, options(nomem, nostack, preserves_flags));
    }
    gic::core_of_mpidr(u64::from(m)).min(3)
}

/// Send software-generated interrupt `id` to the cores in `targets` (bit n = core n) through the distributor (GICv2 `GICD_SGIR`).
#[cfg(feature = "scenarios")]
pub fn send_sgi(targets: u8, id: u8) -> bool {
    match gic::sgir(targets, id) {
        Some(v) => {
            data_sync(); // the stores the receivers will read must be visible before the signal
            wr(gic::GICD_BASE, gic::GICD_SGIR, v);
            true
        }
        None => false,
    }
}

#[cfg(feature = "scenarios")]
#[allow(unsafe_code)]
fn data_sync() {
    // SAFETY: a data synchronisation barrier has no other effect.
    unsafe { asm!("dsb", options(nostack)) };
}

/// Timer interrupts core `core` has taken.
#[cfg(feature = "scenarios")]
pub fn core_ticks(core: usize) -> u64 {
    CORE_TICKS[core.min(3)].load(Ordering::Relaxed)
}

/// SGIs with id `id` core `core` has received.
#[cfg(feature = "scenarios")]
pub fn sgi_count(core: usize, id: u8) -> u64 {
    SGI_SEEN[core.min(3)][usize::from(id).min(15)].load(Ordering::Relaxed)
}

/// The interrupt ids noted since the last call (the service routine only notes; it touches no kernel state).
#[allow(dead_code)] // read by the live scenarios
pub fn take_pending() -> u64 {
    PENDING.swap(0, Ordering::SeqCst)
}

pub fn ticks() -> u64 {
    TICKS.load(Ordering::Relaxed)
}
/// Was the last tick taken while the CPU was in kernel (privileged) mode? (The self-test interrupts kernel code.)
pub fn last_mode_was_kernel() -> bool {
    LAST_KERNEL.load(Ordering::Relaxed) == 1
}
pub fn spurious() -> u64 {
    SPURIOUS.load(Ordering::Relaxed)
}
pub fn other() -> u64 {
    OTHER.load(Ordering::Relaxed)
}

/// The IRQ vector's body: acknowledge, handle, end. `kernel` is 1 when the interrupted context was privileged, 0 for user mode.
#[allow(unsafe_code)]
pub fn on_irq(kernel: u32) {
    let iar = rd(gic::GICC_BASE, gic::GICC_IAR);
    match gic::decode_iar(iar) {
        Ack::Spurious => {
            SPURIOUS.fetch_add(1, Ordering::Relaxed);
        }
        Ack::Irq { id, .. } => {
            let core = core_id();
            if id == gic::INTID_TIMER_PHYS {
                CORE_TICKS[core].fetch_add(1, Ordering::Relaxed);
                // the single-core layers' counters belong to the boot core alone: a worker core's tick must not feed them
                if core == 0 {
                    TICKS.fetch_add(1, Ordering::Relaxed);
                    // PLANT (`plant_irq_dropped`, proofs only): the line is never noted, so the kernel is never told.
                    if !cfg!(feature = "plant_irq_dropped") {
                        PENDING.fetch_or(1u64 << id, Ordering::SeqCst);
                    }
                    LAST_KERNEL.store(kernel, Ordering::Relaxed);
                }
                // SAFETY: reload the countdown, which also drops the timer's condition so the level-sensitive line deasserts.
                unsafe {
                    asm!("mcr p15, 0, {t}, c14, c2, 0", "isb", t = in(reg) RELOAD[core].load(Ordering::Relaxed), options(nostack));
                }
            } else if id < 16 {
                SGI_SEEN[core][id as usize].fetch_add(1, Ordering::Relaxed);
            } else {
                OTHER.fetch_add(1, Ordering::Relaxed);
            }
            // PLANT (`plant_no_eoi`, proofs only): the interrupt is never ended, so the controller never signals the next one.
            if !cfg!(feature = "plant_no_eoi") {
                wr(gic::GICC_BASE, gic::GICC_EOIR, iar);
            }
        }
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! GICv2 + the EL1 physical generic timer (B17, AArch64 port). Facts: Arm GIC architecture specification v2 (IHI 0048), Arm ARM (generic timer, DAIF), the QEMU `virt`
//! memory map; the encodings are `synthyrion_a64::gic` (host-tested). Single core: the secondary cores are parked, so the shared counters need no lock.
//!
//! What this proves when it runs (see `a64_main`): an interrupt really arrives from the timer through the distributor and the CPU interface, is acknowledged, handled at the
//! current exception level, ended with EOIR and returned from, at the timer's cadence. Plants (cargo features, never shipped) switch off the enable or the EOI and the
//! self-test must go RED.
use synthyrion_a64::gic::{self, Ack};
use core::arch::asm;
use core::sync::atomic::{AtomicU64, AtomicU8, Ordering};

/// The interrupt controller generation found at boot (2 or 3; 0 before `gic_init`). GICv2 is memory-mapped (distributor + CPU interface); GICv3 adds a redistributor per core and a
/// system-register CPU interface (`ICC_*`), selected at run time from the distributor's `GICD_PIDR2`.
static VERSION: AtomicU8 = AtomicU8::new(0);
static TICKS: AtomicU64 = AtomicU64::new(0);
/// Timer ticks and software-generated interrupts (ids 1 and 2) seen BY EACH CORE (index = MPIDR Aff0, 4 cores).
static CORE_TICKS: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static SGI1: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static SGI2: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static LAST_EL: AtomicU64 = AtomicU64::new(0);
static SPURIOUS: AtomicU64 = AtomicU64::new(0);
static OTHER: AtomicU64 = AtomicU64::new(0);
/// Interrupt ids seen since the last [`take_pending`] (bit n = id n, ids below 64): what the thread of control turns into kernel signals.
static PENDING: AtomicU64 = AtomicU64::new(0);
/// The kernel tick of this image, in Hz (SELFHEAL-UNSCHEDULED-1). The live kernel scenario arms the EL1 physical timer every 5 ms (`timer_start(freq, 5)`), so the tick is 200 Hz and the kernel
/// runs one `scrub_on_tick` per tick: a full pass of 2,048 steps takes 2,048 / 200 = 10.24 s. The tick exists only while that scenario (or another that arms the timer) runs: this image is a test
/// harness, not a long-running kernel, so there is no tick outside those windows.
pub const TICK_HZ: u64 = 200;
/// Reload value (in counter ticks) the handler writes back to CNTP_TVAL.
static RELOAD: AtomicU64 = AtomicU64::new(0);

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

/// Bring up the distributor and this core's CPU interface and enable the physical-timer PPI. `false` when the controller does not look like a GIC (type register reads 0 or all-ones).
pub fn gic_init() -> bool {
    let typer = rd(gic::GICD_BASE, gic::GICD_TYPER);
    if typer == 0 || typer == 0xFFFF_FFFF {
        return false;
    }
    // The generation is what the distributor says it is (GICD_PIDR2.ArchRev); a QEMU `virt` without gic-version reports a GICv2 here.
    let v = if gic::arch_rev(rd(gic::GICD_BASE, gic::GICD_PIDR2_V2)) == Some(2) {
        2
    } else {
        gic::arch_rev(rd(gic::GICD_BASE, gic::GICD_PIDR2)).unwrap_or(2)
    };
    VERSION.store(if v >= 3 { 3 } else { 2 }, Ordering::SeqCst);
    if v >= 3 {
        // Affinity routing first (ARE), wait for the write to take effect (RWP), then enable group 1.
        wr(gic::GICD_BASE, gic::GICD_CTLR, gic::GICD_CTLR_ARE);
        wait_rwp();
        wr(gic::GICD_BASE, gic::GICD_CTLR, gic::GICD_CTLR_ARE | gic::GICD_CTLR_ENABLE_GRP1);
        wait_rwp();
    } else {
        wr(gic::GICD_BASE, gic::GICD_CTLR, 1);
    }
    gic_init_cpu(0)
}

/// 2 or 3: the controller generation `gic_init` found (0 before it ran).
pub fn version() -> u8 {
    VERSION.load(Ordering::SeqCst)
}

/// Wait (bounded) until the distributor has applied the last control write (GICD_CTLR.RWP clear).
fn wait_rwp() {
    for _ in 0..1_000_000 {
        if rd(gic::GICD_BASE, gic::GICD_CTLR) & gic::GICD_CTLR_RWP == 0 {
            return;
        }
    }
}

/// This core's share of the interrupt setup (all of it is BANKED per core): the CPU interface, the priorities and enables of the private interrupts (SGIs 0..15 and the timer PPI),
/// and at EL2 the routing of physical IRQs to EL2. Every core runs it once, the boot core from `gic_init` and each secondary when PSCI starts it.
pub fn gic_init_cpu(core: usize) -> bool {
    // Running at EL2: physical IRQs are taken at EL2 only when HCR_EL2.IMO (bit 4) routes them there; otherwise they stay pending for an EL1 that never runs.
    route_irqs_to_el2_if_needed();
    if VERSION.load(Ordering::SeqCst) >= 3 {
        return gic_init_cpu_v3(core);
    }
    // priority of the timer PPI and the SGIs: byte registers, written as part of their aligned words
    for id in (0..16u32).chain(core::iter::once(gic::INTID_TIMER_PHYS)) {
        let word = gic::GICD_IPRIORITYR + (id as usize & !3);
        let shift = (id % 4) * 8;
        let cur = rd(gic::GICD_BASE, word);
        wr(gic::GICD_BASE, word, (cur & !(0xff << shift)) | (0x80 << shift));
    }
    // PLANT (`plant_no_timer_irq`, proofs only): the timer's interrupt is never enabled at the distributor, so no tick can arrive.
    let mut en = 0u32;
    if !cfg!(feature = "plant_no_timer_irq") {
        en |= 1 << gic::INTID_TIMER_PHYS;
    }
    en |= 0xFFFF; // (GICv2 SGIs are always enabled; QEMU ignores these bits -- a plant on them cannot fail, so the plant is the CPU interface below)
    wr(gic::GICD_BASE, gic::GICD_ISENABLER, en);
    wr(gic::GICC_BASE, gic::GICC_PMR, 0xF0);
    // PLANT (`plant_cpu_interface_off`, proofs only): a secondary core never enables its CPU interface, so no interrupt (an inter-core signal included) can reach it.
    if !(cfg!(feature = "plant_cpu_interface_off") && core != 0) {
        wr(gic::GICC_BASE, gic::GICC_CTLR, 1);
    }
    true
}

#[allow(unsafe_code)]
fn mpidr() -> u64 {
    let m: u64;
    // SAFETY: reading MPIDR_EL1 has no side effects.
    unsafe {
        asm!("mrs {m}, mpidr_el1", m = out(reg) m, options(nomem, nostack, preserves_flags));
    }
    m
}

#[allow(unsafe_code)]
fn rd64(addr: usize) -> u64 {
    // SAFETY: `addr` is a GICv3 redistributor register of the QEMU virt machine (Device memory in the boot identity map); a 64-bit volatile read.
    unsafe { core::ptr::read_volatile(addr as *const u64) }
}

/// GICv3: this core's share of the setup. Find THIS core's redistributor by affinity, wake it, put the private interrupts (SGIs, the timer PPI) in group 1 with a priority and enable
/// them there, then bring up the system-register CPU interface (`ICC_SRE`, priority mask, group-1 enable). `false` if the core has no redistributor.
#[allow(unsafe_code)]
fn gic_init_cpu_v3(core: usize) -> bool {
    let Some(found) = gic::find_redistributor(mpidr(), 16, |i| rd64(gic::GICR_BASE + i * gic::GICR_STRIDE + gic::GICR_TYPER)) else {
        return false;
    };
    // PLANT (`plant_gicr_wrong_frame`, proofs only): every core sets up the FIRST core's redistributor, so a secondary's own private interrupts (its timer, the SGIs) stay disabled.
    let idx = if cfg!(feature = "plant_gicr_wrong_frame") && core != 0 { 0 } else { found };
    let rdb = gic::GICR_BASE + idx * gic::GICR_STRIDE;
    let sgi = rdb + gic::GICR_SGI_FRAME;
    // wake the redistributor: ProcessorSleep = 0, then wait until ChildrenAsleep reads 0
    {
        let w = rd(rdb, gic::GICR_WAKER);
        wr(rdb, gic::GICR_WAKER, w & !gic::GICR_WAKER_PROCESSOR_SLEEP);
        for _ in 0..1_000_000 {
            if rd(rdb, gic::GICR_WAKER) & gic::GICR_WAKER_CHILDREN_ASLEEP == 0 {
                break;
            }
        }
    }
    // all private interrupts in group 1, the SGIs and the timer PPI at priority 0x80
    wr(sgi, gic::GICR_IGROUPR0, 0xFFFF_FFFF);
    for id in (0..16u32).chain(core::iter::once(gic::INTID_TIMER_PHYS)) {
        let word = gic::GICR_IPRIORITYR + (id as usize & !3);
        let shift = (id % 4) * 8;
        let cur = rd(sgi, word);
        wr(sgi, word, (cur & !(0xff << shift)) | (0x80 << shift));
    }
    let mut en = 0xFFFFu32; // SGIs 0..15
    if !cfg!(feature = "plant_no_timer_irq") {
        en |= 1 << gic::INTID_TIMER_PHYS;
    }
    wr(sgi, gic::GICR_ISENABLER0, en);
    // the CPU interface: system registers (encodings as generic S3_op1_Cn_Cm_op2 names, so no assembler extension is needed)
    // SAFETY: ICC_SRE_EL2 (at EL2 only), ICC_SRE_EL1, ICC_PMR_EL1, ICC_BPR1_EL1, ICC_IGRPEN1_EL1 are the GICv3 CPU-interface registers; the writes only configure this core's interface.
    unsafe {
        let el: u64;
        asm!("mrs {e}, CurrentEL", e = out(reg) el, options(nomem, nostack, preserves_flags));
        if (el >> 2) & 3 == 2 {
            asm!("msr S3_4_C12_C9_5, {v}", "isb", v = in(reg) 0xFu64, options(nostack)); // ICC_SRE_EL2: SRE | DFB | DIB | Enable
        }
        asm!("mrs {t}, S3_0_C12_C12_5", "orr {t}, {t}, #1", "msr S3_0_C12_C12_5, {t}", "isb", t = out(reg) _, options(nostack)); // ICC_SRE_EL1.SRE
        asm!("msr S3_0_C4_C6_0, {v}", v = in(reg) 0xF0u64, options(nostack)); // ICC_PMR_EL1
        asm!("msr S3_0_C12_C12_3, xzr", options(nostack)); // ICC_BPR1_EL1 = 0
        // PLANT (`plant_cpu_interface_off`, proofs only): a secondary core never enables group 1 at its CPU interface, so nothing reaches it.
        if !(cfg!(feature = "plant_cpu_interface_off") && core != 0) {
            asm!("msr S3_0_C12_C12_7, {v}", "isb", v = in(reg) 1u64, options(nostack)); // ICC_IGRPEN1_EL1
        }
    }
    true
}

/// Send software-generated interrupt `id` to the cores in `targets` (bit n = core n).
#[allow(unsafe_code)]
pub fn send_sgi(targets: u8, id: u8) -> bool {
    if VERSION.load(Ordering::SeqCst) >= 3 {
        // ICC_SGI1R_EL1: the cores are Aff0 values of cluster 0.0.0 on QEMU virt
        return match gic::sgi1r((0, 0, 0), u16::from(targets), id) {
            Some(v) => {
                // SAFETY: ICC_SGI1R_EL1 is write-only and signals the named cores; the DSB orders the stores the receivers will read before the signal.
                unsafe { asm!("dsb ish", "msr S3_0_C12_C11_5, {v}", "isb", v = in(reg) v, options(nostack)) };
                true
            }
            None => false,
        };
    }
    match gic::sgir(targets, id) {
        Some(v) => {
            wr(gic::GICD_BASE, gic::GICD_SGIR, v);
            true
        }
        None => false,
    }
}

/// This core's number (MPIDR Aff0).
#[allow(unsafe_code)]
pub fn core_id() -> usize {
    let m: u64;
    // SAFETY: reading MPIDR_EL1 has no side effects.
    unsafe {
        asm!("mrs {m}, mpidr_el1", m = out(reg) m, options(nomem, nostack, preserves_flags));
    }
    gic::core_of_mpidr(m).min(3)
}

pub fn core_ticks(core: usize) -> u64 {
    CORE_TICKS[core.min(3)].load(Ordering::Relaxed)
}
pub fn sgi_count(core: usize, id: u8) -> u64 {
    match id {
        1 => SGI1[core.min(3)].load(Ordering::Relaxed),
        _ => SGI2[core.min(3)].load(Ordering::Relaxed),
    }
}

#[allow(unsafe_code)]
fn route_irqs_to_el2_if_needed() {
    let el: u64;
    // SAFETY: reading CurrentEL has no side effect; HCR_EL2 is read-modify-written only when running at EL2 (the access is UNDEFINED below EL2).
    unsafe {
        asm!("mrs {e}, CurrentEL", e = out(reg) el, options(nomem, nostack, preserves_flags));
        if (el >> 2) & 3 == 2 {
            asm!("mrs {t}, hcr_el2", "orr {t}, {t}, #(1 << 4)", "msr hcr_el2, {t}", "isb", t = out(reg) _, options(nostack));
        }
    }
}

/// Arm the EL1 physical timer to fire every `ms` milliseconds (the handler reloads it).
#[allow(unsafe_code)]
pub fn timer_start(freq: u64, ms: u64) {
    let t = u64::from(gic::tval_for_ms(freq, ms));
    RELOAD.store(t, Ordering::Relaxed);
    // SAFETY: CNTP_TVAL_EL0 / CNTP_CTL_EL0 are the EL1 physical timer registers, accessible at EL1 and from EL2; writing them has no memory effect.
    unsafe {
        asm!("msr cntp_tval_el0, {t}", "msr cntp_ctl_el0, {c}", "isb", t = in(reg) t, c = in(reg) gic::TIMER_CTL_ENABLE, options(nostack));
    }
}

/// Stop the timer (ENABLE=0).
#[allow(unsafe_code)]
pub fn timer_stop() {
    // SAFETY: as `timer_start`.
    unsafe {
        asm!("msr cntp_ctl_el0, xzr", "isb", options(nostack));
    }
}

/// Unmask IRQs at this core (DAIF.I = 0).
#[allow(unsafe_code)]
pub fn irq_enable() {
    // SAFETY: `daifclr #2` clears the I bit; the vectors are installed and the handler returns with `eret`.
    unsafe {
        asm!("msr daifclr, #2", "isb", options(nostack));
    }
}

/// Mask IRQs at this core (DAIF.I = 1).
#[allow(unsafe_code)]
pub fn irq_disable() {
    // SAFETY: `daifset #2` sets the I bit.
    unsafe {
        asm!("msr daifset, #2", "isb", options(nostack));
    }
}

/// Wait for an interrupt (low power until one is pending; returns at once if one already is).
#[allow(unsafe_code)]
#[allow(dead_code)] // used by the scheduler scenarios
pub fn wfi() {
    // SAFETY: `wfi` is a hint instruction.
    unsafe {
        asm!("wfi", options(nomem, nostack));
    }
}

/// The interrupt ids noted since the last call (the service routine only notes; it touches no kernel state).
#[allow(dead_code)] // read by the live scenarios
pub fn take_pending() -> u64 {
    PENDING.swap(0, Ordering::SeqCst)
}

pub fn ticks() -> u64 {
    TICKS.load(Ordering::Relaxed)
}
pub fn last_el() -> u64 {
    LAST_EL.load(Ordering::Relaxed)
}
pub fn spurious() -> u64 {
    SPURIOUS.load(Ordering::Relaxed)
}
pub fn other() -> u64 {
    OTHER.load(Ordering::Relaxed)
}

/// The IRQ vector's body: acknowledge, handle, end. Called from `a64_exception` for vector indices 5 and 9.
#[allow(unsafe_code)]
pub fn on_irq(el: u64) {
    let v3 = VERSION.load(Ordering::SeqCst) >= 3;
    let iar = if v3 { iar_v3() } else { u64::from(rd(gic::GICC_BASE, gic::GICC_IAR)) };
    let ack = if v3 { gic::decode_iar_v3(iar) } else { gic::decode_iar(iar as u32) };
    match ack {
        Ack::Spurious => {
            SPURIOUS.fetch_add(1, Ordering::Relaxed);
        }
        Ack::Irq { id, .. } => {
            let core = core_id();
            if id == 1 {
                SGI1[core].fetch_add(1, Ordering::SeqCst);
            } else if (2..=5).contains(&id) {
                SGI2[core].fetch_add(1, Ordering::SeqCst);
            } else if id == gic::INTID_TIMER_PHYS {
                CORE_TICKS[core].fetch_add(1, Ordering::Relaxed);
                TICKS.fetch_add(1, Ordering::Relaxed);
                // PLANT (`plant_irq_dropped`, proofs only): the line is never noted, so the kernel is never told.
                if !cfg!(feature = "plant_irq_dropped") {
                    PENDING.fetch_or(1u64 << id, Ordering::SeqCst);
                }
                LAST_EL.store(el, Ordering::Relaxed);
                // SAFETY: reload the countdown, which also drops the timer's condition so the level-sensitive line deasserts.
                unsafe {
                    asm!("msr cntp_tval_el0, {t}", "isb", t = in(reg) RELOAD.load(Ordering::Relaxed), options(nostack));
                }
            } else {
                OTHER.fetch_add(1, Ordering::Relaxed);
            }
            // PLANT (`plant_no_eoi`, proofs only): the interrupt is never ended, so the controller never signals the next one.
            if !cfg!(feature = "plant_no_eoi") {
                if v3 {
                    eoi_v3(iar);
                } else {
                    wr(gic::GICC_BASE, gic::GICC_EOIR, iar as u32);
                }
            }
        }
    }
}

/// Read ICC_IAR1_EL1 (acknowledge the highest-priority pending group-1 interrupt).
#[allow(unsafe_code)]
fn iar_v3() -> u64 {
    let v: u64;
    // SAFETY: ICC_IAR1_EL1 is the GICv3 acknowledge register; the read changes the interrupt's state to active, which `eoi_v3` ends.
    unsafe { asm!("mrs {v}, S3_0_C12_C12_0", v = out(reg) v, options(nostack)) };
    v
}

/// Write ICC_EOIR1_EL1 (priority drop and deactivation, EOImode 0).
#[allow(unsafe_code)]
fn eoi_v3(iar: u64) {
    // SAFETY: ICC_EOIR1_EL1 ends the interrupt read from ICC_IAR1_EL1.
    unsafe { asm!("msr S3_0_C12_C12_1, {v}", "isb", v = in(reg) iar, options(nostack)) };
}

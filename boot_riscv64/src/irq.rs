// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Supervisor timer interrupts through the SBI TIME extension (F25d). Facts: RISC-V Privileged spec (`sie.STIE`, `sip.STIP`, `scause` interrupt 5) and the SBI spec
//! (`sbi_set_timer(stime_value)` arms the next timer interrupt of the CALLING hart at that `time` value and clears its pending bit; a value in the far future stops it).
//!
//! The interrupt service routine touches no kernel state: it counts the tick, notes the line in a pending mask and re-arms the timer. The thread of control turns the note into
//! `irq_fired` (see live.rs), as the x86 and AArch64 domain wiring does. State is per hart (the hart id lives in `tp`, set by the entry stubs).
use crate::{rdtime, sbi_call};
use synthyrion_rv64::{sbi, SIE_STIE, SSTATUS_SIE};
use core::arch::asm;
use core::sync::atomic::{AtomicU64, Ordering};

/// The interrupt line number the kernel's `bind_irq` uses for the supervisor timer: the interrupt cause code (5).
pub const LINE_TIMER: u64 = 5;
pub const MAX_HARTS: usize = 8;

static TICKS: [AtomicU64; MAX_HARTS] = [const { AtomicU64::new(0) }; MAX_HARTS];
/// Re-arm period in `time` units per hart (0 = one-shot / stopped).
static PERIOD: [AtomicU64; MAX_HARTS] = [const { AtomicU64::new(0) }; MAX_HARTS];
static SPURIOUS: AtomicU64 = AtomicU64::new(0);
/// Bit `n` set = line `n` fired on the boot hart and the kernel has not been told yet.
static PENDING: AtomicU64 = AtomicU64::new(0);

/// This hart's id (the entry stubs put it in `tp`; the trap stub restores it on a trap from U-mode).
pub fn hart_id() -> usize {
    (crate::csr_tp() as usize).min(MAX_HARTS - 1)
}

fn set_timer(at: u64) {
    let _ = sbi_call(sbi::EID_TIME, sbi::TIME_SET_TIMER, at, 0, 0);
}

/// Arm a periodic timer on THIS hart every `ms` milliseconds at `freq` Hz and enable the interrupt in `sie`.
#[allow(unsafe_code)]
pub fn timer_start(freq: u64, ms: u64) {
    let h = hart_id();
    let period = freq * ms / 1000;
    PERIOD[h].store(period, Ordering::SeqCst);
    TICKS[h].store(0, Ordering::SeqCst);
    set_timer(rdtime() + period);
    // PLANT (`plant_no_timer_irq`, proofs only): the interrupt is never enabled in `sie`, so the timer fires into nothing.
    // PLANT (`plant_hart_timer_off`, proofs only): the same for every hart but the boot hart.
    let off = cfg!(feature = "plant_no_timer_irq") || (cfg!(feature = "plant_hart_timer_off") && h as u64 != crate::RV_BOOT_HART.load(Ordering::SeqCst));
    if !off {
        // SAFETY: setting sie.STIE only unmasks the supervisor timer interrupt; the trap vector is installed before this is called.
        unsafe {
            asm!("csrs sie, {}", in(reg) SIE_STIE, options(nostack));
        }
    }
}

/// Stop this hart's timer and mask the interrupt.
#[allow(unsafe_code)]
pub fn timer_stop() {
    PERIOD[hart_id()].store(0, Ordering::SeqCst);
    set_timer(u64::MAX);
    // SAFETY: clearing sie.STIE only masks the supervisor timer interrupt.
    unsafe {
        asm!("csrc sie, {}", in(reg) SIE_STIE, options(nostack));
    }
}

#[allow(unsafe_code)]
pub fn irq_enable() {
    // SAFETY: sets sstatus.SIE; the trap vector is installed before any caller reaches this.
    unsafe {
        asm!("csrs sstatus, {}", in(reg) SSTATUS_SIE, options(nostack));
    }
}

#[allow(unsafe_code)]
pub fn irq_disable() {
    // SAFETY: clears sstatus.SIE.
    unsafe {
        asm!("csrc sstatus, {}", in(reg) SSTATUS_SIE, options(nostack));
    }
}

/// The timer interrupt service routine (runs on the hart that took the interrupt).
pub fn on_timer() {
    let h = hart_id();
    let p = PERIOD[h].load(Ordering::SeqCst);
    if p == 0 {
        // a timer interrupt nobody armed (or one that raced timer_stop): quiet it and count it
        SPURIOUS.fetch_add(1, Ordering::SeqCst);
        set_timer(u64::MAX);
        return;
    }
    TICKS[h].fetch_add(1, Ordering::SeqCst);
    if h as u64 == crate::RV_BOOT_HART.load(Ordering::SeqCst) {
        PENDING.fetch_or(1 << LINE_TIMER, Ordering::SeqCst);
    }
    // The pending bit stays set until the next sbi_set_timer: re-arming IS the end-of-interrupt. PLANT (`plant_no_rearm`, proofs only): it is never re-armed, so exactly one tick arrives.
    if cfg!(feature = "plant_no_rearm") {
        set_timer(u64::MAX);
    } else {
        set_timer(rdtime() + p);
    }
}

/// Ticks this hart has taken since its last `timer_start`.
pub fn ticks() -> u64 {
    TICKS[hart_id()].load(Ordering::SeqCst)
}

/// Ticks hart `h` has taken.
pub fn hart_ticks(h: usize) -> u64 {
    TICKS[h.min(MAX_HARTS - 1)].load(Ordering::SeqCst)
}

pub fn spurious() -> u64 {
    SPURIOUS.load(Ordering::SeqCst)
}

/// Take (and clear) the mask of lines that fired since the last call.
pub fn take_pending() -> u64 {
    let p = PENDING.swap(0, Ordering::SeqCst);
    // PLANT (`plant_irq_dropped`, proofs only): the line is dropped before the kernel hears it, so a driver bound to it never wakes.
    if cfg!(feature = "plant_irq_dropped") {
        0
    } else {
        p
    }
}

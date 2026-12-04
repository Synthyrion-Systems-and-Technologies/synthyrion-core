// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The RISC-V Platform-Level Interrupt Controller (F25d item c): device interrupts reach the kernel. Facts: the RISC-V PLIC specification (priority registers at base + 4 * source,
//! the enable bits of a context at base + 0x2000 + 0x80 * context, its threshold at base + 0x200000 + 0x1000 * context, claim / complete at threshold + 4) and the QEMU `virt` memory
//! map (PLIC at 0x0c00_0000, NS16550 UART0 at 0x1000_0000 raising source 10). The S-mode context of hart h is 2 * h + 1 on `virt`. Facts, not code from anywhere.
//!
//! The service routine claims the source, MASKS it at the PLIC (the device is level-triggered: leaving it enabled would re-fire at once), notes the kernel line, and completes. The thread of
//! control turns the note into `irq_fired` (live.rs), then services the device and re-enables the source with [`enable`]. A completion that is never written leaves the source
//! in service forever (the PLIC delivers it to nobody), which is the shape plant `plant_plic_no_complete` makes.
use synthyrion_rv64::SIE_SEIE;
use core::arch::asm;
use core::sync::atomic::{AtomicU64, Ordering};

pub const PLIC_BASE: u64 = 0x0c00_0000;
/// NS16550 UART0 on QEMU `virt`, and the PLIC source it raises.
pub const UART0_BASE: u64 = 0x1000_0000;
pub const UART0_SRC: u32 = 10;
/// Kernel line numbers of PLIC sources: `LINE_PLIC_BASE + source`, inside the 64-bit pending mask (sources 0..31).
pub const LINE_PLIC_BASE: u64 = 32;
const MAX_SRC: u32 = 31;

/// Interrupts claimed (one count per claim that named a real source).
static CLAIMS: AtomicU64 = AtomicU64::new(0);
/// Bit `n` set = source `n` fired and the kernel has not been told yet.
static PENDING_SRC: AtomicU64 = AtomicU64::new(0);

fn ctx() -> u64 {
    2 * crate::irq::hart_id() as u64 + 1
}

#[allow(unsafe_code)]
fn w32(addr: u64, v: u32) {
    // SAFETY: a 32-bit MMIO register of the PLIC / UART window (identity-mapped read-write, never executable, by mmu.rs); the address is built from the fixed QEMU `virt` map above.
    unsafe { core::ptr::write_volatile(addr as *mut u32, v) }
}

#[allow(unsafe_code)]
fn r32(addr: u64) -> u32 {
    // SAFETY: as `w32`.
    unsafe { core::ptr::read_volatile(addr as *const u32) }
}

#[allow(unsafe_code)]
fn w8(addr: u64, v: u8) {
    // SAFETY: a byte register of the UART window, as `w32`.
    unsafe { core::ptr::write_volatile(addr as *mut u8, v) }
}

/// Give this hart's S-mode context a zero threshold (every priority above 0 is delivered).
pub fn init() {
    w32(PLIC_BASE + 0x20_0000 + 0x1000 * ctx(), 0);
}

/// Enable source `src` with priority 1 for this hart's S-mode context. PLANT (`plant_plic_no_enable`, proofs only): the enable bit is never set, so the source can never interrupt.
pub fn enable(src: u32) {
    if src == 0 || src > MAX_SRC {
        return;
    }
    w32(PLIC_BASE + 4 * u64::from(src), 1);
    if cfg!(feature = "plant_plic_no_enable") {
        return;
    }
    let at = PLIC_BASE + 0x2000 + 0x80 * ctx();
    w32(at, r32(at) | (1 << src));
}

/// Disable source `src` for this hart's S-mode context.
pub fn disable(src: u32) {
    if src == 0 || src > MAX_SRC {
        return;
    }
    let at = PLIC_BASE + 0x2000 + 0x80 * ctx();
    w32(at, r32(at) & !(1 << src));
}

/// Unmask the supervisor external interrupt (`sie.SEIE`).
#[allow(unsafe_code)]
pub fn ext_enable(on: bool) {
    // SAFETY: sets or clears sie.SEIE only; the trap vector is installed before this is called.
    unsafe {
        if on {
            asm!("csrs sie, {}", in(reg) SIE_SEIE, options(nostack));
        } else {
            asm!("csrc sie, {}", in(reg) SIE_SEIE, options(nostack));
        }
    }
}

/// The external interrupt service routine: claim, mask at the PLIC, note, complete.
pub fn on_external() {
    let claim_at = PLIC_BASE + 0x20_0000 + 0x1000 * ctx() + 4;
    let src = r32(claim_at);
    if src == 0 || src > MAX_SRC {
        return; // nothing claimed (another hart took it): spurious
    }
    CLAIMS.fetch_add(1, Ordering::SeqCst);
    disable(src);
    PENDING_SRC.fetch_or(1 << src, Ordering::SeqCst);
    // PLANT (`plant_plic_no_complete`, proofs only): the completion is never written, so the source stays in service and is never delivered again.
    if !cfg!(feature = "plant_plic_no_complete") {
        w32(claim_at, src);
    }
}

/// Take (and clear) the mask of sources that fired since the last call, as kernel-line bits (`LINE_PLIC_BASE + source`).
pub fn take_pending_lines() -> u64 {
    PENDING_SRC.swap(0, Ordering::SeqCst) << LINE_PLIC_BASE
}

pub fn claims() -> u64 {
    CLAIMS.load(Ordering::SeqCst)
}

/// Make the UART raise its transmit-holding-register-empty interrupt (IER bit 1): an empty THR with the interrupt enabled asserts the line at once. Writing 0 first re-arms it.
pub fn uart_thre_irq(on: bool) {
    w8(UART0_BASE + 1, 0);
    if on {
        w8(UART0_BASE + 1, 0x02);
    }
}

/// The PLIC self-test: two separate device interrupts, each claimed, masked, noted and completed, and a third wait that must see none while the source is masked. Returns true when
/// both interrupts arrived and the masked source stayed quiet.
pub fn self_test(freq: u64) -> bool {
    init();
    ext_enable(true);
    crate::irq::irq_enable();
    let _ = take_pending_lines();
    let before = claims();
    let mut got = 0u32;
    for _ in 0..2 {
        enable(UART0_SRC);
        uart_thre_irq(true);
        let t0 = crate::rdtime();
        let mut seen = false;
        while crate::rdtime() < t0 + freq / 4 && !seen {
            seen = take_pending_lines() & (1u64 << (LINE_PLIC_BASE + u64::from(UART0_SRC))) != 0;
            core::hint::spin_loop();
        }
        uart_thre_irq(false);
        if seen {
            got += 1;
        }
    }
    // the source is masked now (the ISR disabled it): with the device asserting again, nothing may arrive
    uart_thre_irq(true);
    let t0 = crate::rdtime();
    while crate::rdtime() < t0 + freq / 20 {
        core::hint::spin_loop();
    }
    uart_thre_irq(false);
    let quiet = take_pending_lines() == 0;
    crate::irq::irq_disable();
    ext_enable(false);
    disable(UART0_SRC);
    got == 2 && quiet && claims() == before + 2
}

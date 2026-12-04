// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The kernel stack the ring-3 gate scenes' hook runs on (shared by `gate_scene`, `gate_table`, `ring_scene`, `bootinfo_scene`).
//!
//! `synthyrion_hal::demo_own_gdt` leaves the gate stub a 2 KiB kernel stack: enough for `kernel_gate` alone, not for a hook that builds a kernel (`Kernel::init_in`'s placer alone is about
//! 62 KB). `gate_table` always gave itself a deep stack; the other three scenes ran on the 2 KiB one, and the overflow landed in whatever static sat below it. That was invisible in the
//! full loader's image layout and corrupted the stub's saved boot context in the lean release loader's layout (the return from ring 3 jumped to a zero page: `#UD` at 0xB0000, found
//! 2026-10-31 by the release_lean QEMU run). One stack, set by every scene after `demo_own_gdt` and before `run_ring3_gate`.
//!
//! F28a follow-up (ROWS lane): the stack is PAINTED with a known word when it is installed, so a scene can read back how deep the kernel actually wrote (`high_water`; `gate_kstack.rs` judges it).
//! The words are atomics in one `static`, so the CPU's writes through the stub cannot be assumed away by the compiler and no `unsafe` is needed to paint or read it.
use core::sync::atomic::{AtomicU64, Ordering::SeqCst};

/// 192 KiB, 16-aligned: the largest hook (the table scene's per-script kernel build) with room to spare.
pub(crate) const STACK_BYTES: usize = 192 * 1024;
const STACK_WORDS: usize = STACK_BYTES / 8;
const PATTERN: u64 = 0xA5A5_5A5A_A5A5_5A5A;

#[repr(C, align(16))]
struct KStack([AtomicU64; STACK_WORDS]);

static KSTACK: KStack = KStack([const { AtomicU64::new(PATTERN) }; STACK_WORDS]);

/// Paint the stack and point the gate stub at it. Call after `synthyrion_hal::demo_own_gdt` and before `synthyrion_hal::run_ring3_gate`.
pub(crate) fn install() {
    for w in &KSTACK.0 {
        w.store(PATTERN, SeqCst);
    }
    let base = &KSTACK.0 as *const [AtomicU64; STACK_WORDS] as u64;
    synthyrion_hal::set_gate_kstack_top(base + STACK_BYTES as u64 - 16, STACK_BYTES as u64);
}

/// How many bytes below the top the kernel has written since `install` (the lowest changed painted word), 0 if nothing was.
pub(crate) fn high_water() -> usize {
    match KSTACK.0.iter().position(|w| w.load(SeqCst) != PATTERN) {
        Some(i) => STACK_BYTES - i * 8,
        None => 0,
    }
}

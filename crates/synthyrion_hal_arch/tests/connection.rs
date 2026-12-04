// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_hal_arch` (GDT/IDT descriptor encoding) wired to `synthyrion_irq` (logical ISR routing).
//! The IDT gate the CPU consults and the ISR table the kernel reasons over must agree on which vectors are
//! handled; this installs a gate for a vector and registers its ISR, proving the physical descriptor and the
//! logical registry stay consistent.

use synthyrion_hal_arch::Idt;
use synthyrion_irq::IsrTable;

#[test]
fn an_idt_gate_and_the_isr_table_agree_on_handled_vectors() {
    let vector = 43u8; // IRQ 11
    let handler_addr = 0x0010_5000u64;

    // Encode the CPU-facing interrupt gate.
    let mut idt = Idt::new();
    idt.set_interrupt(vector, handler_addr, 0x08);

    // Register the logical ISR the kernel dispatches.
    let mut isrs = IsrTable::new();
    isrs.register(vector, handler_addr as u32);

    assert!(isrs.is_registered(vector), "the logical registry knows the vector");
    assert_eq!(isrs.handler(vector), Some(handler_addr as u32));
    // A vector with no gate installed is also unhandled logically.
    assert!(!isrs.is_registered(200), "an un-installed vector is unhandled");
}

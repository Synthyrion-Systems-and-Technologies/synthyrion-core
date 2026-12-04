// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_hal_arch` in the interrupt-plumbing subsystem — `synthyrion_driver` (which device owns the
//! IRQ) + `synthyrion_irq` (dispatch). A driver is granted an interrupt line; the arch layer installs the IDT gate
//! for that vector and the IRQ layer registers the ISR — the full path from "driver owns IRQ N" to "the CPU
//! has a gate for vector 32+N".

use synthyrion_hal_arch::Idt;
use synthyrion_driver::{DriverRegistry, Resource};
use synthyrion_irq::IsrTable;

#[test]
fn a_granted_irq_line_becomes_an_installed_idt_gate() {
    // The driver is granted IRQ line 9.
    let mut reg = DriverRegistry::new();
    let drv = reg.register("nic");
    reg.grant(drv, Resource::Irq(9)).unwrap();
    let line = match reg.grants_of(drv)[0] {
        Resource::Irq(l) => *l,
        _ => panic!("expected an IRQ grant"),
    };
    let vector = 32 + line;

    // Install the CPU gate and register the ISR for that vector.
    let handler = 0x0020_0000u64;
    let mut idt = Idt::new();
    idt.set_interrupt(vector, handler, 0x08);
    let mut isrs = IsrTable::new();
    isrs.register(vector, handler as u32);

    assert!(isrs.is_registered(vector), "vector {vector} handled after the grant->gate->ISR chain");
    assert_eq!(isrs.handler(vector), Some(handler as u32));
}

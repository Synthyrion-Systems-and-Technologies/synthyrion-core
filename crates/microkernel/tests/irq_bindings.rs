// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 (WCET): the legacy interrupt-line table is FIXED-CAPACITY. A bind of a new line past `MAX_IRQ_BINDINGS` is refused with `WouldBlock`, nothing is bound, the refusal is
//! COUNTED (`Limit::IrqBindings`), every earlier binding survives, and an unbind frees a slot again. The planted fault `plant_f29_irqbind_uncounted` drops the count and turns the
//! counter assertion RED (`90_support/parity/sel4test/plants_ipcx.py`-style: run this file with `--features plant_f29_irqbind_uncounted`).
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{Kernel, Limit, MAX_IRQ_BINDINGS};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001")
}

#[test]
fn a_full_irq_table_refuses_a_new_line_counts_it_and_frees_a_slot_on_unbind() {
    let mut k = kernel();
    let n = k.create_notification();
    let s = k.sealed_signal_cap(n, 1).unwrap();
    for line in 0..MAX_IRQ_BINDINGS as u64 {
        assert_eq!(k.bind_irq(&k.sealed_irq_cap(line, Rights::WRITE), &s), SysResult::Ok(0), "below capacity a bind must succeed (line {line})");
    }
    assert_eq!(k.limit_refusals(Limit::IrqBindings), 0, "filling the table to capacity is not a refusal");

    let extra = MAX_IRQ_BINDINGS as u64;
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(extra, Rights::WRITE), &s), SysResult::WouldBlock, "a new line past the capacity is refused");
    assert!(!k.irq_bound(extra), "a refused bind binds nothing");
    assert_eq!(k.limit_refusals(Limit::IrqBindings), 1, "the refusal is counted");

    // a line that is already bound stays `Invalid` and is not a capacity refusal
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(0, Rights::WRITE), &s), SysResult::Invalid);
    assert_eq!(k.limit_refusals(Limit::IrqBindings), 1);

    // the refusal disturbed nobody
    for line in 0..MAX_IRQ_BINDINGS as u64 {
        assert!(k.irq_bound(line), "line {line} is still bound");
    }

    // capacity is not a one-way door
    assert_eq!(k.unbind_irq(&k.sealed_irq_cap(3, Rights::WRITE)), SysResult::Ok(0));
    assert!(!k.irq_bound(3));
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(extra, Rights::WRITE), &s), SysResult::Ok(0), "the freed slot takes the new line");
    assert!(k.irq_fired(extra), "and the interrupt on it signals");
    assert_eq!(k.limit_refusals(Limit::IrqBindings), 1, "no further refusal");
}

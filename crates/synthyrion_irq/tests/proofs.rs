// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party bounded/exhaustive PROOFS of `synthyrion_irq` via `synthyrion_verify`. The interrupt policy is
//! finite (256 vectors, a fixed ISR table, a 64-slot softirq ring), so the guarantees are enumerable:
//!
//!   P1 IRQ↔VECTOR ROUND-TRIP — every legacy IRQ maps to its vector and back.
//!   P2 vector_to_irq IS EXACTLY THE LEGACY WINDOW — over all 256 vectors, Some iff in [IRQ_BASE, IRQ_BASE+16).
//!   P3 ISR-TABLE COUNT — count() always equals the number of distinct registered vectors; membership +
//!      handler lookups agree; overwrite keeps the count; unregister reports and adjusts correctly.
//!   P4 SOFTIRQ FIFO + BOUNDED — schedule fails only when full, take fails only when empty, items come out in
//!      FIFO order, and FIFO survives the ring wrap-around.

use synthyrion_irq::{irq_to_vector, vector_to_irq, IsrTable, SoftirqQueue, IRQ_BASE, SOFTIRQ_CAPACITY};
use synthyrion_verify::for_all_in;

const IRQ_COUNT: u64 = 16; // legacy IRQ lines (private in the crate)

#[test]
fn proof_irq_vector_mapping_round_trips() {
    let v = for_all_in(0, IRQ_COUNT - 1, |irq| {
        let vec = irq_to_vector(irq as u8);
        vec == IRQ_BASE + irq as u8 && vector_to_irq(vec) == Some(irq as u8)
    });
    assert!(v.is_proven_nonvacuous(), "irq round-trip broke at {:?}", v.counterexample());
    assert_eq!(v.cases(), 16);
}

#[test]
fn proof_vector_to_irq_is_exactly_the_legacy_window() {
    let v = for_all_in(0, 255, |vec| {
        let in_window = vec >= IRQ_BASE as u64 && vec < IRQ_BASE as u64 + IRQ_COUNT;
        match vector_to_irq(vec as u8) {
            Some(irq) => in_window && irq as u64 == vec - IRQ_BASE as u64,
            None => !in_window,
        }
    });
    assert!(v.is_proven_nonvacuous(), "vector_to_irq disagreed with the window at vector {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);
}

#[test]
fn proof_isr_table_count_tracks_registered_vectors() {
    // Register a subset (per bit of `mask`) of 5 representative vectors; count == popcount, and every
    // membership + handler lookup agrees with the mask.
    let vectors = [0u8, 1, 2, 100, 255];
    let v = for_all_in(0, 31, |mask| {
        let mut t = IsrTable::new();
        for (i, &vec) in vectors.iter().enumerate() {
            if (mask >> i) & 1 == 1 {
                t.register(vec, vec as u32 * 10 + 1);
            }
        }
        let mut ok = t.count() == mask.count_ones() as usize;
        for (i, &vec) in vectors.iter().enumerate() {
            let want = (mask >> i) & 1 == 1;
            ok &= t.is_registered(vec) == want;
            ok &= t.handler(vec) == if want { Some(vec as u32 * 10 + 1) } else { None };
        }
        ok
    });
    assert!(v.is_proven_nonvacuous(), "ISR count/membership wrong for mask {:?}", v.counterexample());
    assert_eq!(v.cases(), 32);
}

#[test]
fn proof_isr_overwrite_keeps_count_and_unregister_is_exact() {
    let v = for_all_in(0, 255, |vec| {
        let vec = vec as u8;
        let mut t = IsrTable::new();
        let empty_unreg = !t.unregister(vec); // nothing to remove yet
        t.register(vec, 7);
        let after_reg = t.count() == 1 && t.handler(vec) == Some(7);
        t.register(vec, 9); // overwrite
        let after_overwrite = t.count() == 1 && t.handler(vec) == Some(9);
        let after_unreg = t.unregister(vec) && t.count() == 0 && !t.is_registered(vec);
        let double_unreg = !t.unregister(vec);
        empty_unreg && after_reg && after_overwrite && after_unreg && double_unreg
    });
    assert!(v.is_proven_nonvacuous(), "ISR overwrite/unregister wrong at vector {:?}", v.counterexample());
    assert_eq!(v.cases(), 256);
}

#[test]
fn proof_softirq_is_fifo_and_bounded() {
    // For every fill level N in 0..=capacity: schedule N ids, one more succeeds iff not full, then drain in
    // FIFO order and confirm the queue empties.
    let cap = SOFTIRQ_CAPACITY as u64;
    let v = for_all_in(0, cap, |n| {
        let mut q = SoftirqQueue::new();
        let mut ok = true;
        for id in 0..n {
            ok &= q.schedule(id as u32);
        }
        ok &= q.pending() == n as usize;
        ok &= q.schedule(9999) == (n < cap); // accepted iff there was room
        for id in 0..n {
            ok &= q.take() == Some(id as u32); // FIFO
        }
        if n < cap {
            ok &= q.take() == Some(9999);
        }
        ok && q.take().is_none()
    });
    assert!(v.is_proven_nonvacuous(), "softirq FIFO/bound wrong at fill {:?}", v.counterexample());
    assert_eq!(v.cases(), cap + 1);
}

#[test]
fn proof_softirq_fifo_survives_ring_wraparound() {
    // Fill, take K (head advances), schedule K more (tail wraps past the end), then everything drains in FIFO
    // order across the wrap.
    let cap = SOFTIRQ_CAPACITY as u64;
    let v = for_all_in(1, cap / 2, |k| {
        let mut q = SoftirqQueue::new();
        for id in 0..cap {
            q.schedule(id as u32); // full: 0..64
        }
        let mut ok = true;
        for id in 0..k {
            ok &= q.take() == Some(id as u32); // take first k
        }
        for j in 0..k {
            ok &= q.schedule(1000 + j as u32); // schedule k more, tail wraps
        }
        for id in k..cap {
            ok &= q.take() == Some(id as u32); // remaining originals, in order
        }
        for j in 0..k {
            ok &= q.take() == Some(1000 + j as u32); // then the wrapped-in ids, in order
        }
        ok && q.take().is_none()
    });
    assert!(v.is_proven_nonvacuous(), "softirq wrap-around FIFO wrong at k={:?}", v.counterexample());
    assert_eq!(v.cases(), cap / 2);
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_irq` wired to `synthyrion_driver`. An interrupt line granted to a driver is what
//! authorizes it to register an ISR for that vector; this proves the two compose — a granted IRQ becomes a
//! registered handler, and a vector the driver was NOT granted stays unhandled.

use synthyrion_driver::{DriverRegistry, Resource};
use synthyrion_irq::IsrTable;

#[test]
fn a_granted_irq_line_authorizes_an_isr() {
    let mut reg = DriverRegistry::new();
    let drv = reg.register("nic");
    reg.grant(drv, Resource::Irq(11)).unwrap();

    // The driver holds IRQ 11 -> it may hook vector 43 (32 + 11).
    let granted_line = match reg.grants_of(drv)[0] {
        Resource::Irq(l) => *l,
        _ => panic!("expected an IRQ grant"),
    };
    let vector = 32 + granted_line;

    let mut isrs = IsrTable::new();
    isrs.register(vector, 0xABCD);
    assert!(isrs.is_registered(vector));
    assert_eq!(isrs.handler(vector), Some(0xABCD));

    // A vector it was never granted has no handler.
    assert!(!isrs.is_registered(32 + 5), "an un-granted line is unhandled");
    assert_eq!(isrs.count(), 1);
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// THE NEGATIVE HALF — "it refused" and "it left the table alone" are TWO claims.
//
// The positive half above proves a granted line becomes a handler. It says nothing about what a
// REFUSAL does, and the crate's existing refusal evidence measures the wrong noun:
//
//   * `src/lib.rs:237` — after a refused `unregister`, the ONLY assertion is `t.count() == 1`.
//     `count` is a `usize` FIELD maintained alongside the table; it is not the table. A refused
//     unregister that clears some OTHER vector's handler without touching `count` satisfies it.
//   * `tests/proofs.rs:68`/`:74` — the two refused `unregister` calls in P4 both run against a
//     table that is EMPTY at that instant (before the single `register`, and after the single
//     successful `unregister`). There is no other entry present for a refusal to disturb, so the
//     proof is structurally unable to express the claim regardless of how many vectors it sweeps.
//
// THE NOUN ASSERTED HERE: **the 256-entry handler array itself**, read back slot by slot through
// `handler(v)` — the words the trap entry consults to decide what code runs for a taken vector.
// That is where an interrupt is dispatched from; `count()` is a report about it, and the two are
// independent fields that a defect can move separately.
//
// SCOPE CONJUNCTS (WD-18.2), enumerated, with exactly one violated per arm and NO crypto:
//   channel  — the registry/table pair the positive half already fixes;
//   authority— WHICH DRIVER asks (arm A: a second driver asks for a line another driver holds);
//   right    — grant vs. unregister, the two operations;
//   object   — WHICH VECTOR / WHICH LINE (arm A and arm B both).
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// The legacy IRQ lines this fixture's driver is granted, and the CPU-exception vector it also hooks.
const GRANTED_LINES: [u8; 4] = [0, 1, 5, 11];
const EXCEPTION_VECTOR: u8 = 14; // #PF — a hooked vector outside the legacy IRQ window

/// Every vector this fixture registers a handler for, with the handler id it registers.
fn wired_vectors() -> Vec<(u8, u32)> {
    let mut v: Vec<(u8, u32)> = GRANTED_LINES.iter().map(|l| (32 + *l, 0xAA00 + *l as u32)).collect();
    v.push((EXCEPTION_VECTOR, 0xDEAD));
    v
}

/// A registry with `drv` holding exactly `GRANTED_LINES`, and an ISR table wired to match.
fn wired() -> (DriverRegistry, synthyrion_driver::DriverId, IsrTable) {
    let mut reg = DriverRegistry::new();
    let drv = reg.register("nic");
    for l in GRANTED_LINES {
        reg.grant(drv, Resource::Irq(l)).expect("the fixture's own grants must succeed");
    }
    let mut isrs = IsrTable::new();
    for (v, h) in wired_vectors() {
        isrs.register(v, h);
    }
    (reg, drv, isrs)
}

/// The full 256-slot handler array, as the trap entry would see it.
fn snapshot(t: &IsrTable) -> Vec<Option<u32>> {
    (0..=255u8).map(|v| t.handler(v)).collect()
}

#[test]
fn a_refused_unregister_leaves_every_one_of_the_256_handler_slots_exactly_as_it_found_them() {
    // ── PREMISE: the fixture is populated and its refusals really are refusals. ──────────────────
    let (_reg, _drv, base) = wired();
    assert_eq!(base.count(), 5, "PREMISE: five vectors are wired");
    let baseline = snapshot(&base);
    assert_eq!(baseline.iter().filter(|h| h.is_some()).count(), 5, "PREMISE: five occupied slots");

    // ── THE CANDIDATE SET, enumerated and disclosed: every vector with NO handler — i.e. every
    //    line this driver was not granted, plus every un-hooked exception vector. ────────────────
    let candidates: Vec<u8> = (0..=255u8).filter(|v| baseline[*v as usize].is_none()).collect();
    assert_eq!(candidates.len(), 251, "DISCLOSED DENOMINATOR: 256 vectors - 5 wired = 251");

    let mut violations: Vec<String> = Vec::new();
    for v in &candidates {
        let (_r, _d, mut t) = wired(); // a fresh fixture per candidate: each refusal tested alone
        let refused = t.unregister(*v);
        if refused {
            violations.push(format!("vector {v}: unregister of an unhandled vector RETURNED TRUE"));
            continue;
        }
        let after = snapshot(&t);
        for (slot, (was, now)) in baseline.iter().zip(after.iter()).enumerate() {
            if was != now {
                violations.push(format!(
                    "unregister({v}) refused, yet handler slot {slot} moved {was:?} -> {now:?}"
                ));
            }
        }
        if t.count() != 5 {
            violations.push(format!("unregister({v}) refused, yet count() moved 5 -> {}", t.count()));
        }
    }
    assert!(
        violations.is_empty(),
        "a REFUSED unregister disturbed the interrupt dispatch table: {violations:?}"
    );

    // ── CONTROL: without this, "it refused and changed nothing" is satisfied by a table that
    //    refuses everything. A vector that IS wired unregisters, and removes exactly itself. ─────
    let (_r, _d, mut t) = wired();
    assert!(t.unregister(32 + GRANTED_LINES[2]), "CONTROL: a wired vector really does unregister");
    assert_eq!(t.count(), 4);
    assert_eq!(t.handler(32 + GRANTED_LINES[2]), None);
    for (v, h) in wired_vectors() {
        if v != 32 + GRANTED_LINES[2] {
            assert_eq!(t.handler(v), Some(h), "CONTROL: sibling vector {v} survived the removal");
        }
    }
}

#[test]
fn a_refused_conflicting_irq_grant_leaves_both_drivers_and_the_isr_table_untouched() {
    // ── PREMISE ─────────────────────────────────────────────────────────────────────────────────
    let (mut reg, holder, isrs) = wired();
    let intruder = reg.register("rogue");
    assert_eq!(reg.grants_of(holder).len(), 4, "PREMISE: the holder owns four lines");
    assert_eq!(reg.grants_of(intruder).len(), 0, "PREMISE: the intruder owns nothing");
    let baseline = snapshot(&isrs);

    // ── THE CANDIDATE SET: every one of the 16 legacy lines, asked for by the WRONG DRIVER.
    //    The four the holder owns must be refused (OBJECT conjunct violated); the twelve free ones
    //    are the control arm in the same sweep. ───────────────────────────────────────────────────
    let candidates: Vec<u8> = (0..16u8).collect();
    assert_eq!(candidates.len(), 16, "DISCLOSED DENOMINATOR: the 16 legacy IRQ lines");

    let mut violations: Vec<String> = Vec::new();
    for line in &candidates {
        let (mut r, h, t) = wired();
        let rogue = r.register("rogue");
        let held = GRANTED_LINES.contains(line);
        let outcome = r.grant(rogue, Resource::Irq(*line));
        if held {
            if outcome.is_ok() {
                violations.push(format!("line {line} is held, yet a second driver was granted it"));
                continue;
            }
            // The refusal must not have moved anything: not the holder's grants, not the
            // intruder's, and not the dispatch table the grants authorize.
            if r.grants_of(h).len() != 4 {
                violations.push(format!("refused grant of line {line} cost the holder a grant"));
            }
            if !r.grants_of(rogue).is_empty() {
                violations.push(format!("refused grant of line {line} still gave the rogue {} grant(s)", r.grants_of(rogue).len()));
            }
            if r.total_lifecycle_violations() != 0 {
                violations.push(format!(
                    "refused grant of line {line} manufactured {} lifecycle violation(s) out of a correctly refused request",
                    r.total_lifecycle_violations()
                ));
            }
            // A refused grant must not authorize an ISR either: the dispatch table the grants
            // authorize is byte-identical, so the rogue gained no vector to hook.
            let after = snapshot(&t);
            for (slot, (was, now)) in baseline.iter().zip(after.iter()).enumerate() {
                if was != now {
                    violations.push(format!("refused grant of line {line} moved handler slot {slot}: {was:?} -> {now:?}"));
                }
            }
        } else if outcome.is_err() {
            violations.push(format!("line {line} is free, yet the grant was refused — a component that refuses everything"));
        }
    }
    assert!(
        violations.is_empty(),
        "a REFUSED IRQ grant disturbed the registry or the dispatch table: {violations:?}"
    );
}

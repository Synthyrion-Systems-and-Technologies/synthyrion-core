// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Rows (the big lock itself, F23 unit 1). The correct lock keeps L1..L6 over every interleaving of the stated domains; each model fault is convicted by the NAMED invariant.
//! Code-side faults: run this file with `--features synthyrion_smp/plant_ticket_take_dup` (or `_ready_always`, `_release_stall`, `_release_skip`, `_unlock_wrapper_stall`,
//! `plant_lock_noop`): `the_real_ticket_lock_keeps_every_invariant_in_every_interleaving` must then FAIL.
use super::*;

fn holds(p: Plant) -> (usize, usize, usize, u8) {
    match prove_lock(p) {
        LockOutcome::Holds { states, edges, finals, max_wait } => (states, edges, finals, max_wait),
        LockOutcome::Violation { invariant, detail, trace } => panic!("{invariant}: {detail}\n  {}", trace.join("\n  ")),
    }
}

fn convicted(p: Plant) -> (&'static str, String, Vec<String>) {
    match prove_lock(p) {
        LockOutcome::Violation { invariant, detail, trace } => (invariant, detail, trace),
        LockOutcome::Holds { states, .. } => panic!("PLANT {p:?} was NOT convicted over {states} states: the model cannot fail on this property"),
    }
}

#[test]
fn the_real_ticket_lock_keeps_every_invariant_in_every_interleaving() {
    let (states, edges, finals, max_wait) = holds(Plant::None);
    eprintln!("SMPLOCK: {} domains x {} starting counters: {states} states, {edges} edges, {finals} final states, max overtaking {max_wait}", DOMAINS.len(), STARTS.len());
    assert!(states > 10_000 && finals > 100, "the stated domain was not covered: {states} states, {finals} finals");
    // L3's bound is TIGHT: it is reached, so the check can fail.
    assert_eq!(max_wait as usize, 3, "4 cores: a core waits behind exactly 3 others (cores - 1) and no more");
}

#[test]
fn the_wraparound_is_crossed_in_every_domain() {
    // Starting at u32::MAX with 2 cores x 3 rounds takes at least 3 tickets past the wrap; the sweep from that start holds and has final states.
    for d in DOMAINS {
        match sweep(d, u32::MAX, Plant::None) {
            LockOutcome::Holds { finals, .. } => assert!(finals > 0),
            LockOutcome::Violation { invariant, detail, .. } => panic!("{invariant}: {detail}"),
        }
    }
}

#[test]
fn a_core_that_does_not_wait_is_convicted_by_exclusion_or_order() {
    let (inv, detail, trace) = convicted(Plant::SkipWait);
    eprintln!("SkipWait: {inv}: {detail}\n  {}", trace.join("\n  "));
    assert!(inv.starts_with("L1") || inv.starts_with("L4") || inv.starts_with("L2"), "{inv}");
}

#[test]
fn a_double_unlock_is_convicted_by_counter_consistency() {
    let (inv, detail, _) = convicted(Plant::DoubleUnlock);
    eprintln!("DoubleUnlock: {inv}: {detail}");
    assert!(inv.starts_with("L4"), "{inv}");
}

#[test]
fn a_holder_that_never_leaves_is_a_deadlock_and_is_named_one() {
    let (inv, detail, trace) = convicted(Plant::HoldForever);
    eprintln!("HoldForever: {inv}: {detail}\n  {}", trace.join("\n  "));
    assert!(inv.starts_with("L5"), "{inv}");
}

/// The model is not vacuous about the real lock: driving `TicketLock` by hand reproduces what the model reasons about (a ticket is served in take order, `try_lock` refuses while held).
#[test]
fn the_real_lock_serves_in_take_order_and_try_lock_refuses_while_held() {
    let l = TicketLock::from_parts(u32::MAX, u32::MAX);
    let (a, b) = (l.take(), l.take());
    assert_eq!((a, b), (u32::MAX, 0));
    assert!(l.ready(a) && !l.ready(b));
    assert_eq!(l.try_lock(), None, "held and waited for");
    l.unlock();
    assert!(l.ready(b) && !l.ready(a.wrapping_add(5)));
    l.unlock();
    assert_eq!(l.snapshot(), (1, 1));
    assert_eq!(l.try_lock(), Some(1));
}

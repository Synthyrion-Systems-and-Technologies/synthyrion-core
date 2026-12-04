// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Rows (TLB shootdown, F23 unit 2). The real protocol keeps T1, T3, T4 and L5 over every interleaving of the stated domains, and keeps T1, T3 and L5 WITHOUT the T4 lemma
//! (so a plant is convicted by the user-visible property, not only by the lemma that mirrors the mask). Code-side plants: run this file with
//! `--features synthyrion_smp/plant_shoot_<name>`; `the_shootdown_protocol_keeps_every_invariant_in_every_interleaving` must then FAIL, naming the invariant in `PLANTS`.
use super::*;

const ALL: Checks = Checks { mask_covers: true };
const NO_LEMMA: Checks = Checks { mask_covers: false };

/// Which invariant must convict which plant (with the lemma on; and, where it differs, with the lemma off).
const PLANTS: &[(&str, &str, &str)] = &[
    // (plant, convicted by with T4 on, convicted by with T4 off)
    ("no_post", "T1", "T1"),
    ("no_local_flush", "T1", "T1"),
    ("release_before_acks", "T1", "T1"),
    ("free_before_acks", "T3", "T3"),
    ("ack_before_flush", "T1", "T1"),
    ("targets_empty", "T1", "T1"),
    ("mask_enter_forgotten", "T1", "T1"),
    ("mask_leave_unflushed", "T4", "T1"),
    ("complete_early", "T1", "T1"),
    ("spin_irq_off", "L5", "L5"),
];

fn holds(ck: Checks) -> (usize, usize, usize) {
    match prove_tlb(ck) {
        TlbOutcome::Holds { states, edges, quiescent } => (states, edges, quiescent),
        TlbOutcome::Violation { invariant, detail, trace } => panic!("{invariant}: {detail}\n  {}", trace.join("\n  ")),
    }
}

#[test]
fn the_shootdown_protocol_keeps_every_invariant_in_every_interleaving() {
    for ck in [ALL, NO_LEMMA] {
        let (states, edges, quiescent) = holds(ck);
        eprintln!("SMPTLB (lemma T4 {}): {} domains: {states} states, {edges} edges, {quiescent} quiescent states", if ck.mask_covers { "on" } else { "off" }, DOMAINS.len());
        assert!(states > 5_000 && quiescent > 50, "the stated domain was not covered: {states} states, {quiescent} quiescent");
    }
}

/// Every plant feature of `synthyrion_smp::shootdown` has a row in `PLANTS` (a new plant without an expectation is a test failure, not a silent gap).
#[test]
fn every_shootdown_plant_has_a_named_expectation() {
    let toml = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../synthyrion_smp/Cargo.toml")).expect("synthyrion_smp Cargo.toml");
    let declared: Vec<&str> = toml.lines().filter_map(|l| l.strip_prefix("plant_shoot_")).filter_map(|l| l.split(' ').next()).collect();
    assert_eq!(declared.len(), PLANTS.len(), "declared {declared:?}");
    for d in &declared {
        assert!(PLANTS.iter().any(|p| p.0 == *d), "plant_shoot_{d} has no expected invariant");
    }
}

/// The user-visible properties alone (T1, T3, L5; the T4 lemma off): a plant must be convicted by THEM, not only by the lemma that mirrors the mask.
/// Run with `--features synthyrion_smp/plant_shoot_mask_enter_forgotten` (or `_mask_leave_unflushed`): this test must go RED with a `T1` line.
#[test]
fn the_user_visible_properties_hold_without_the_lemma() {
    let (states, _, _) = holds(NO_LEMMA);
    assert!(states > 5_000);
}

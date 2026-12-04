// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — PROOFS OF THE **SECURITY** ADMISSION GATE ON `microkernel::Kernel::spawn_admitted`.
//!
//! This crate already refused plenty: `synthyrion_sched_rt::admit_for_execution` proves a real-time set is
//! SCHEDULABLE, and `spawn_rt` documents that "admission is the caller's job". But that admission is
//! about TIMING — can this set meet its deadlines — and has nothing to say about whether the artifact
//! was permitted to run at all. The two words collided, and the presence of a rigorous schedulability
//! admission is precisely what made the missing SECURITY admission easy to miss: the crate looked like
//! it already had a gate.

use synthyrion_appreg::KernelAdmit;
use synthyrion_appreg::Admitted;
use microkernel::Kernel;

/// **THE REFUSAL, EXHAUSTIVE OVER THE DISPOSITION SPACE.** No token for a non-running disposition, so a
/// refused artifact cannot produce the argument `spawn_admitted` demands and cannot reach the run queue.
#[test]
fn no_token_exists_for_any_disposition_that_does_not_run() {
    // KERNEL7 (2026-09-13): this looped over `Admitted::from_disposition(runs, sandbox)` — the caller's
    // own booleans. The token is now built only from a grant, so the proof is over the REAL gate: for
    // both origins, the genuine artifact yields a grant and one changed byte yields none.
    use synthyrion_admit::{fixture, Origin};
    for origin in [Origin::SynthyrionFirstParty, Origin::ThirdParty] {
        let (d, g) = fixture::decide_image(origin, fixture::IMAGE);
        assert!(d.runs() && g.is_some(), "the verified artifact must yield a grant ({origin:?}, {d:?})");
        let (d, g) = fixture::tampered(origin);
        assert!(!d.runs() && g.is_none(), "a refused artifact must yield NO grant ({origin:?}, {d:?})");
    }
    let _: fn(synthyrion_admit::AdmissionGrant) -> Admitted = Admitted::from_grant; // the only constructor
}

/// **THE CONFINEMENT ANSWER REACHES THE TASK, AND IS NOT A CONSTANT.**
#[test]
fn the_confinement_bit_reaches_the_task_and_is_not_a_constant() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let fp = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::first_party()), 1);
    let sb = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);

    assert_eq!(k.requires_sandbox(fp), Some(false), "a first-party admission is not confined");
    assert_eq!(k.requires_sandbox(sb), Some(true), "a sandboxed admission MUST be confined");
    assert_ne!(
        k.requires_sandbox(fp),
        k.requires_sandbox(sb),
        "the two dispositions must differ, or the field is a constant and this proof is vacuous"
    );
    assert_eq!(k.requires_sandbox(9999), None, "an unknown task has no answer, not a default of false");
}

/// **THE ADMITTED SPAWN IS A REAL SPAWN — IT REACHES THE RUN QUEUE AND IS SCHEDULED.**
///
/// The control for the refusal proofs: a `spawn_admitted` that inserted nothing would satisfy every
/// "cannot be constructed" assertion, because refusal and doing-nothing look identical from outside.
/// The admitted task must actually be dispatchable.
#[test]
fn an_admitted_spawn_actually_reaches_the_run_queue() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let tok = Admitted::from_grant(synthyrion_admit::fixture::sandboxed());
    let id = k.spawn_admitted(&tok, 1);
    assert_eq!(k.schedule(), Some(id), "an admitted task must actually be dispatchable");
}

/// **THE PROPORTIONAL SHARE STILL WORKS THROUGH THE GATE.**
///
/// A weight is a Governor allocation, not an admission question, so routing a spawn through the gate
/// must not have flattened it. A heavier admitted task must get more quanta than a lighter one — if
/// `spawn_admitted` dropped `weight` on the floor, both would run equally and this fails.
#[test]
fn an_admitted_spawn_keeps_its_proportional_share() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let tok = Admitted::from_grant(synthyrion_admit::fixture::sandboxed());
    let heavy = k.spawn_admitted(&tok, 8);
    let light = k.spawn_admitted(&tok, 1);

    let mut h = 0u32;
    let mut l = 0u32;
    for _ in 0..90 {
        match k.schedule_weighted() {
            Some(id) if id == heavy => h += 1,
            Some(id) if id == light => l += 1,
            _ => {}
        }
    }
    assert!(h > l, "the weight the caller passed must survive the gate: heavy={h} light={l}");
    assert!(l > 0, "and the light task is not starved — the control on the assertion above");
}

/// **A TOKEN UNDER A KEY OUTSIDE THE ANCHOR REGISTRY NEVER REACHES THE RUN QUEUE (KERNEL8).**
///
/// Before 256da4434 a key the caller generated and trusted minted a grant and `spawn_admitted` scheduled an
/// UNCONFINED task from it (`kernel8_probe` S1: `requires_sandbox=Some(false)`), and the app self-test key
/// claiming first-party origin did the same (S4). Policy for this consumer: the registry's (any registered,
/// provisioned anchor; first-party only under an anchor that may carry it) — the scheduler has no deployment
/// of its own to narrow it. No token exists to pass, under either origin. PAIR: registered grants schedule.
#[test]
fn a_token_under_an_unregistered_key_never_reaches_the_run_queue() {
    use synthyrion_admit::{fixture, Origin};
    for origin in [Origin::SynthyrionFirstParty, Origin::ThirdParty] {
        let (d, g) = fixture::unregistered(origin);
        assert!(g.is_none() && !d.runs(), "{origin:?}: a key the caller made minted a token ({d:?})");
    }
    let (d, g) = fixture::app_key_claiming_first_party();
    assert!(g.is_none() && !d.runs(), "an app-store-class key bought first-party privilege by claim ({d:?})");

    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let fp = k.spawn_admitted(&Admitted::from_grant(fixture::first_party()), 1);
    let sb = k.spawn_admitted(&Admitted::from_grant(fixture::sandboxed()), 1);
    assert_eq!((k.requires_sandbox(fp), k.requires_sandbox(sb)), (Some(false), Some(true)), "CONTROL");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — PROOFS OF THE ADMISSION GATE ON `synthyrion_task::spawn_admitted`.
//!
//! Split out of `proofs.rs` deliberately: these prove a SECURITY refusal and must stay runnable even
//! when the symbolic-execution engine (`synthyrion_verify`) is mid-change. A proof that the gate refuses is
//! worth nothing if it can only be run on a good day.

use synthyrion_task::{TaskState, TaskTable};

// ══ P4 — THE ADMISSION GATE ON `spawn_admitted` ═══════════════════════════════════════════════════
//
// `spawn` sets `rip = entry` and hands the id to the scheduler: the moment foreign code becomes the
// instruction pointer. It consulted nothing. `spawn_admitted` requires an `&synthyrion_appreg::Admitted`,
// which has a private field and no public constructor, so the requirement is discharged by the type
// checker rather than by a programmer remembering an `if`.
//
// These proofs cover the REFUSAL path — that the token cannot be obtained for a non-running
// disposition — not merely that the happy path spawns.

use synthyrion_appreg::Admitted;

/// **P4a — THE REFUSAL IS EXHAUSTIVE OVER THE DISPOSITION SPACE.**
///
/// ⚠ Superseded 2026-09-13 (KERNEL7): this was stated over `Admitted::from_disposition`'s
/// `(runs, requires_sandbox)` pair — two booleans the CALLER supplied, so "a token exists IFF runs" was
/// a property of what the caller typed. The token is now built only from an `synthyrion_admit::AdmissionGrant`,
/// and the proof is over the real gate: over both origins, the verified artifact yields a grant (and the
/// privilege bit the origin earns) and one changed byte yields `BlockAndAnalyse`/`Refuse` and NO grant —
/// so neither refusing disposition can produce the argument `spawn_admitted` demands.
#[test]
fn p4a_no_token_exists_for_any_disposition_that_does_not_run() {
    use synthyrion_admit::{fixture, Disposition, Origin};
    for (origin, first_party) in [(Origin::SynthyrionFirstParty, true), (Origin::ThirdParty, false)] {
        let (d, g) = fixture::decide_image(origin, fixture::IMAGE);
        let tok = g.map(Admitted::from_grant);
        assert!(d.runs(), "{origin:?}: {d:?}");
        assert_eq!(tok.map(|t| t.is_first_party()), Some(first_party), "the privilege bit tracks the origin");
        let (d, g) = fixture::tampered(origin);
        assert!(g.is_none(), "a refused artifact must yield NO grant ({origin:?}, {d:?})");
    }
    // The two refusing dispositions, named, so a change that started handing out grants for refusals
    // fails here with the reason.
    let (d, g) = fixture::tampered(Origin::ThirdParty);
    assert!(matches!(d, Disposition::Refuse(_)) && g.is_none(), "Refuse yields no token: {d:?}");
    let (d, g) = fixture::tampered(Origin::SynthyrionFirstParty);
    assert!(matches!(d, Disposition::BlockAndAnalyse(_)) && g.is_none(), "BlockAndAnalyse yields no token: {d:?}");
}

/// **P4b — THE GATE'S CONFINEMENT ANSWER SURVIVES ONTO THE TASK.**
///
/// A `requires_sandbox` bit the gate computes and the task table discards is a decision nobody can act
/// on. Both runnable dispositions are checked, and they must DIFFER — without the inequality this test
/// passes against a `spawn_admitted` that hardcodes the field to a constant.
#[test]
fn p4b_the_confinement_bit_reaches_the_task_and_is_not_a_constant() {
    let mut tt = TaskTable::new();
    let first_party = Admitted::from_grant(synthyrion_admit::fixture::first_party());
    let sandboxed = Admitted::from_grant(synthyrion_admit::fixture::sandboxed());

    let a = tt.spawn_admitted(&first_party, 0x1000, 0x9000, 0x10_0000);
    let b = tt.spawn_admitted(&sandboxed, 0x2000, 0x9000, 0x20_0000);

    assert!(!tt.get(a).expect("spawned").requires_sandbox, "a first-party admission is not confined");
    assert!(tt.get(b).expect("spawned").requires_sandbox, "a sandboxed admission MUST be confined");
    assert_ne!(
        tt.get(a).expect("spawned").requires_sandbox,
        tt.get(b).expect("spawned").requires_sandbox,
        "the two dispositions must produce DIFFERENT confinement, or the field is a constant and \
         this whole proof is vacuous"
    );
}

/// **P4c — THE ADMITTED SPAWN IS A REAL SPAWN, NOT A STUB.**
///
/// The control for P4a/P4b. Without it, a `spawn_admitted` that did nothing at all — never inserting a
/// task — would satisfy every assertion above about refusal, because refusal and doing-nothing look
/// identical from outside. The admitted task must actually exist, start at the entry it was given, and
/// be schedulable.
///
/// # CHANGED 2026-08-05 (G-B), with the reason written out
///
/// This proof previously used the SANDBOXED token and asserted `address_space == 0x30_0000` — i.e. it
/// pinned the exact behaviour `SYNTHYRION_SANDBOX_EXECUTION_STANDARD.md` §3.7 names as the hole: a confined
/// admission running at a caller-chosen cr3 with no box. The control's purpose (a real spawn, not a
/// stub) is preserved on the FIRST-PARTY token, whose behaviour is unchanged; the confined path now
/// has its own proofs in `tests/confinement_enforced.rs`, where "schedulable immediately" is asserted
/// to be FALSE.
#[test]
fn p4c_an_admitted_spawn_actually_starts_the_task_at_its_entry() {
    let mut tt = TaskTable::new();
    let tok = Admitted::from_grant(synthyrion_admit::fixture::first_party());
    let id = tt.spawn_admitted(&tok, 0xDEAD_0000, 0x9000, 0x30_0000);
    let t = tt.get(id).expect("an admitted spawn must produce a real task");
    assert_eq!(t.regs.rip, 0xDEAD_0000, "the task begins at the entry it was admitted for");
    assert_eq!(t.address_space, 0x30_0000);
    assert_eq!(t.state, TaskState::New);
    assert_eq!(tt.len(), 1, "exactly one task, so the spawn was neither skipped nor doubled");
}

/// **P4d — A TOKEN UNDER A KEY OUTSIDE THE ANCHOR REGISTRY NEVER REACHES `spawn_admitted` (KERNEL8).**
///
/// Before 256da4434 a genuine signature under a key the CALLER generated and trusted minted a grant, and this
/// crate spawned an UNCONFINED task from it (`kernel8_probe` S1: `task_exists=true requires_sandbox=Some(false)`);
/// the committed app self-test key claiming first-party origin did the same (S4). The policy for this consumer
/// is the registry's: any registered, provisioned anchor, with first-party privilege only under an anchor that
/// may carry it — `synthyrion_task` schedules whatever the embedder hands it and has no deployment of its own to
/// narrow further (the ring-3 entries in `kernel_legacy` name the anchor they require). The refusal is where
/// every token comes from, so the proof is that NO token exists to pass. PAIR: the registered grants spawn.
#[test]
fn p4d_a_token_under_an_unregistered_key_never_reaches_spawn_admitted() {
    use synthyrion_admit::{fixture, Origin};
    for origin in [Origin::SynthyrionFirstParty, Origin::ThirdParty] {
        let (d, g) = fixture::unregistered(origin);
        assert!(g.is_none() && !d.runs(), "{origin:?}: a key the caller made minted a token ({d:?})");
    }
    let (d, g) = fixture::app_key_claiming_first_party();
    assert!(g.is_none() && !d.runs(), "an app-store-class key bought first-party privilege by claim ({d:?})");

    // THE CONTROL: registered grants still reach the task table, with the privilege their anchor carries.
    let mut tt = TaskTable::new();
    let fp = Admitted::from_grant(fixture::first_party());
    let sb = Admitted::from_grant(fixture::sandboxed());
    assert_eq!((fp.role(), sb.role()), (synthyrion_admit::Anchor::BootSelfTest, synthyrion_admit::Anchor::AppSelfTest));
    let a = tt.spawn_admitted(&fp, 0x1000, 0x9000, 0x10_0000);
    let b = tt.spawn_admitted(&sb, 0x2000, 0x9000, 0x20_0000);
    assert!(!tt.get(a).expect("spawned").requires_sandbox && tt.get(b).expect("spawned").requires_sandbox);
}

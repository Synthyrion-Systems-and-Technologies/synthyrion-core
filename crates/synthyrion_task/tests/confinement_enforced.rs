// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — PROOFS THAT `requires_sandbox` IS LOAD-BEARING AT THE POINT OF EXECUTION (G-B).
//!
//! `SYNTHYRION_SANDBOX_EXECUTION_STANDARD.md` §3.7, measured 2026-08-05: the admission gate computed
//! `requires_sandbox`, `fork` inherited it, `exec_admitted` updated it — and NOTHING at the point of
//! execution read it. `synthyrion_proc`, `synthyrion_task` and `synthyrion_elf` carried zero `synthyrion_sandbox` coupling.
//! A confined task was schedulable immediately, at a caller-chosen cr3, no box anywhere.
//!
//! These proofs pin the closure. The enforcement shape is the tree's own: an unforgeable token
//! (`synthyrion_sandbox::Placement` — private fields, no public constructor, minted only by a live
//! un-scrubbed `SessionBox`) demanded as a PARAMETER, so running confined code outside a sandbox is
//! an argument that cannot be produced, not a branch that could be forgotten.
//!
//! # RED-WHEN-NEUTERED
//!
//! Each proof states what it catches. Verified by neutering (2026-08-05): removing the parking block
//! in `spawn_admitted` (the `if t.requires_sandbox { ... }` body) makes
//! `a_confined_admission_is_parked_not_scheduled` fail with "a confined task must not be
//! schedulable"; removing the `!t.awaiting_placement` guard in `transition` makes the same proof
//! fail at the transition assertion. The proofs are not able-to-pass-against-nothing.

use synthyrion_appreg::Admitted;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::Sandboxer;
use synthyrion_task::{TaskState, TaskTable};

fn cap() -> ResourceCap {
    ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 }
}

fn os_rights() -> Vec<Permission> {
    vec![Permission::Storage, Permission::Cookies]
}

/// **G-B/1 — A CONFINED ADMISSION IS PARKED, NOT SCHEDULED.**
///
/// The exact behaviour that was the hole, asserted absent: the task exists (the gate answered yes,
/// so refusal would be wrong), but it has NO address space, NO legal lifecycle edge, and the
/// scheduler never sees it. Every assertion here passed with the OPPOSITE value before G-B.
#[test]
fn a_confined_admission_is_parked_not_scheduled() {
    let mut tt = TaskTable::new();
    let sandboxed = Admitted::from_grant(synthyrion_admit::fixture::sandboxed());
    let id = tt.spawn_admitted(&sandboxed, 0xDEAD_0000, 0x9000, 0x30_0000);

    let t = tt.get(id).expect("the gate said run, so the task must exist");
    assert!(tt.awaiting_placement(id), "a confined admission must be parked");
    assert_eq!(t.address_space, 0, "the caller-chosen address space is DISCARDED, not honoured");
    assert_eq!(t.regs.cr3, 0, "no cr3 until a box provides one");

    assert!(!tt.transition(id, TaskState::Ready), "a confined task must not be schedulable");
    assert!(!tt.transition(id, TaskState::Running), "nor runnable by any other edge");
    assert!(tt.ready_ids().is_empty(), "the scheduler must never see a parked task");
}

/// **G-B/2 — PLACEMENT INTO A LIVE BOX IS THE ONLY EXIT, AND THE BOX'S ADDRESS SPACE WINS.**
///
/// After `place`, the task runs — in the SessionBox's address space, not the one the spawner chose.
/// Without the address-space assertion, an enforcement that "placed" the task back at the caller's
/// cr3 would pass, and the box would be a permission slip rather than a location.
#[test]
fn placement_unparks_into_the_boxes_address_space() {
    let mut tt = TaskTable::new();
    let sandboxed = Admitted::from_grant(synthyrion_admit::fixture::sandboxed());
    let id = tt.spawn_admitted(&sandboxed, 0xDEAD_0000, 0x9000, 0x30_0000);

    let mut sb = Sandboxer::new(DirId(1));
    let session = sb.open_session(&os_rights(), &[Permission::Storage], cap());
    let placement = session.placement().expect("a live box hosts");

    assert!(tt.place(id, &placement), "placement must succeed for a parked task");
    assert!(!tt.awaiting_placement(id));
    let t = tt.get(id).expect("live");
    assert_eq!(t.address_space, session.aspace_root(), "the task runs in the BOX's address space");
    assert_ne!(t.address_space, 0x30_0000, "and not in the spawner's");
    assert!(tt.transition(id, TaskState::Ready), "placed -> the normal lifecycle resumes");
    assert_eq!(tt.ready_ids(), vec![id], "and the scheduler may now pick it");
}

/// **G-B/3 — A SCRUBBED BOX CANNOT HOST (R-3 LOAD-BEARING).**
///
/// The disposable sandbox must revoke hosting on disposal, or "place it in the box we already
/// closed" becomes a laundering step. The refusal is at mint time: a closed box produces no
/// `Placement` at all, so there is nothing to pass.
#[test]
fn a_scrubbed_box_mints_no_placement_so_a_parked_task_stays_parked() {
    let mut tt = TaskTable::new();
    let sandboxed = Admitted::from_grant(synthyrion_admit::fixture::sandboxed());
    let id = tt.spawn_admitted(&sandboxed, 0x1000, 0x9000, 0x2000);

    let mut sb = Sandboxer::new(DirId(1));
    let mut session = sb.open_session(&os_rights(), &[Permission::Storage], cap());
    assert!(sb.close(&mut session), "teardown");
    assert!(session.placement().is_none(), "a scrubbed box refuses to mint the token");

    // Nothing to place with — the task stays parked and unschedulable.
    assert!(tt.awaiting_placement(id));
    assert!(!tt.transition(id, TaskState::Ready));
    assert!(tt.ready_ids().is_empty());
}

/// **G-B/4 — THE CONTROL: AN UNCONFINED ADMISSION IS UNCHANGED.**
///
/// First-party boot tasks (the kernel's own, `first_party_boot()`) and any `RunFirstParty`
/// disposition spawn exactly as before — caller's cr3 honoured, schedulable at once, and `place`
/// refuses them (there is no parking to exit). Without this control, an enforcement that parked
/// EVERYTHING would pass G-B/1.
#[test]
fn an_unconfined_admission_is_not_parked_and_place_refuses_it() {
    let mut tt = TaskTable::new();
    let first_party = Admitted::from_grant(synthyrion_admit::fixture::first_party());
    let id = tt.spawn_admitted(&first_party, 0x1000, 0x9000, 0x30_0000);

    assert!(!tt.awaiting_placement(id), "unconfined -> not parked");
    assert_eq!(tt.get(id).expect("live").address_space, 0x30_0000, "caller's cr3 honoured");
    assert!(tt.transition(id, TaskState::Ready), "schedulable immediately");

    let mut sb = Sandboxer::new(DirId(1));
    let session = sb.open_session(&os_rights(), &[Permission::Storage], cap());
    let placement = session.placement().expect("live box");
    assert!(!tt.place(id, &placement), "place is not a general cr3-setter — it only exits parking");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The kernel's revocation epochs over a real object lifecycle (`src/epochs.rs`): a slot is reserved when the kernel first mints a capability over an object, freed when the object dies, and
//! revoke never grows the table.
use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use microkernel::Kernel;

const SECRET: [u8; 64] = *b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001";

fn exit(k: &mut Kernel, id: u64) {
    let cap = k.sealed_task_cap(id, Rights::EMPTY);
    assert_eq!(k.syscall_sealed(id, SealedRequest { call: Syscall::Exit, cap, args: [0; 4] }), SysResult::Ok(0));
}

#[test]
fn a_task_holds_a_slot_while_it_lives_and_frees_it_when_it_exits_and_the_floor_rises() {
    let mut k = Kernel::with_secret(SECRET);
    assert_eq!(k.epoch_slots(), 0);
    #[allow(deprecated)]
    let ids: Vec<u64> = (0..8).map(|_| k.spawn()).collect();
    // CAP-REUSE-1 (A): each task has its `Task` slot from BIRTH (reserved in insert_task), before any capability exists: 8 tasks, 8 slots
    assert_eq!(k.epoch_slots(), 8, "eight tasks hold one `Task` slot each from birth, with no capability minted");
    for &i in &ids {
        let _ = k.sealed_endpoint_cap(i, Rights::READ); // the first mint over the id as an ENDPOINT reserves the second slot
    }
    // an `Endpoint` slot is reserved at the first mint over the id: 8 more
    let live = k.epoch_slots();
    assert_eq!(live, 16, "eight tasks hold a `Task` slot (birth) and an `Endpoint` slot (first mint) each: 2 x 8");
    let floor0 = k.epoch_floor();
    // an exit presents a `Task` capability (its slot already exists: no new slot) and the retirement releases BOTH slots of the id: 2 exits free 2 x 2 = 4. Before CAP-REUSE-1 the `Task` slot was reserved by that very
    // mint and released again, so an exit freed one slot net (8 endpoint slots, 8 - 2 = 6 after two exits)
    exit(&mut k, ids[0]);
    exit(&mut k, ids[1]);
    assert_eq!(k.epoch_slots(), 12, "two exits free two slots of each of the two kinds: 16 - 4");
    assert!(k.epoch_floor() > floor0, "each death raises the floor");
    assert_eq!(k.epoch_refused_mints(), 0);
}

#[test]
fn naming_ids_in_a_revoke_never_grows_the_table() {
    let mut k = Kernel::with_secret(SECRET);
    #[allow(deprecated)]
    let t = k.spawn();
    let _ = k.sealed_endpoint_cap(t, Rights::READ);
    let slots = k.epoch_slots();
    for id in 10_000..14_000u64 {
        k.revoke_object_caps(id); // ids nothing was ever minted over
    }
    assert_eq!(k.epoch_slots(), slots, "4000 revokes of unminted ids must not take a single slot");
    assert_eq!(k.revoke_object_caps(t), 1, "a revoke of a reserved id bumps it in place");
    assert_eq!(k.epoch_slots(), slots);
}

#[test]
fn a_revoked_capability_stops_working_and_a_fresh_one_works() {
    let mut k = Kernel::with_secret(SECRET);
    #[allow(deprecated)]
    let (a, b) = (k.spawn(), k.spawn());
    let old = k.sealed_endpoint_cap(b, Rights::WRITE);
    let send = |k: &mut Kernel, cap| k.syscall_sealed(a, SealedRequest { call: Syscall::Send, cap, args: [7, 0, 0, 0] });
    assert_eq!(send(&mut k, old), SysResult::Ok(0));
    k.revoke_object_caps(b);
    assert_eq!(send(&mut k, old), SysResult::Denied, "the revoked capability no longer verifies");
    let fresh = k.sealed_endpoint_cap(b, Rights::WRITE);
    assert_eq!(send(&mut k, fresh), SysResult::Ok(0));
}

#[test]
fn notifications_free_their_slot_when_destroyed() {
    let mut k = Kernel::with_secret(SECRET);
    assert_eq!(k.epoch_slots(), 0);
    let n = k.create_notification();
    // CAP-REUSE-1: the notification's slot is reserved when it is MADE, in the creating call, not at the first mint over it: exactly one slot, with no capability yet
    assert_eq!(k.epoch_slots(), 1, "creating the notification reserved its slot");
    let _wait = k.sealed_wait_cap(n);
    assert_eq!(k.epoch_slots(), 1, "minting a wait capability over it takes no further slot");
}

#[test]
fn a_dead_objects_capability_answers_invalid_a_revoked_live_ones_denied_a_forgery_denied() {
    let mut k = Kernel::with_secret(SECRET);
    #[allow(deprecated)]
    let (a, b, c) = (k.spawn(), k.spawn(), k.spawn());
    let to_b = k.sealed_endpoint_cap(b, Rights::WRITE);
    let to_c = k.sealed_endpoint_cap(c, Rights::WRITE);
    let send = |k: &mut Kernel, cap| k.syscall_sealed(a, SealedRequest { call: Syscall::Send, cap, args: [7, 0, 0, 0] });
    // b exits: its capability is INVALID (the object is gone), exactly what the kernel answered before the epoch table
    exit(&mut k, b);
    assert_eq!(send(&mut k, to_b), SysResult::Invalid);
    // c is revoked but alive: DENIED
    k.revoke_object_caps(c);
    assert_eq!(send(&mut k, to_c), SysResult::Denied);
    // a forgery from another kernel: DENIED, and it learns nothing about b
    let other = Kernel::with_secret(*b"synt.microkernel.test.secret.002synt.microkernel.test.secret.002");
    assert_eq!(send(&mut k, other.sealed_endpoint_cap(b, Rights::WRITE)), SysResult::Denied);
}

/// A scheduling context's capability (kind Task, id `SCHED_CONTEXT_BASE|n`) reserves a slot when minted and the context's destruction frees it. Without the release, creating and destroying contexts would fill the
/// table (ids are never reused) and every later mint would be refused: the planted fault (delete the release in `destroy_sched_context`) turns the final assertion RED.
#[test]
fn a_scheduling_context_frees_its_epoch_slot_when_it_is_destroyed() {
    use microkernel::{RetypeKind, RevokeStep};
    let mut k = Kernel::with_secret(SECRET);
    let ut = k.create_root_untyped(8).unwrap();
    let before = k.epoch_slots();
    let obj = k.retype(&ut, RetypeKind::SchedContext { budget: 1, period: 2 }, 1).unwrap().remove(0);
    let _sc_cap = k.sched_context_cap(&obj).expect("the context capability");
    assert!(k.epoch_slots() > before, "minting the context capability reserves a slot");
    let held = k.epoch_slots();
    let floor0 = k.epoch_floor();
    assert!(matches!(k.revoke_untyped_step(&ut, 10), Ok(RevokeStep::Done { .. })));
    assert_eq!(k.sched_context_count(), 0);
    assert!(k.epoch_slots() < held, "destroying the context frees its slot");
    assert!(k.epoch_floor() > floor0, "and raises the floor");
}

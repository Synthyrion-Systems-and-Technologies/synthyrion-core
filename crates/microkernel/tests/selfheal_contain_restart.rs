// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! F29-CONTAIN-PREEMPT-1 + the progress obligation: containment is leaf-first, fuel-limited and RESTARTABLE. Proven here, each with a plant:
//!
//! 1. CNODE: the restartable CNode job leaves exactly the tree the old finish-in-call version leaves (the old one kept as `selfheal_contain_cnode_oracle`).
//! 2. CONVERGENCE WITH AN ADVERSARY: a task tries to derive a capability under the containment cursor on EVERY step; each is refused with `Busy`, and the job still finishes inside the stated step
//!    bound. Plants: `plant_contain_no_progress` (a step that moves nothing) and `plant_contain_restart_on_insert` (the insert restarts the scan instead of being refused).
//! 3. NO CYCLE: the deferred ring completely full and a long work stack; the containment still converges and pushes nothing (K = 0). Plant `plant_contain_needs_ring_room` (a step waits for ring room).
//! 4. BUSY: while a job holds a record, a derivation under it is refused with the typed `Busy`; another tree is unaffected; a CNode being condemned refuses every call that names it.
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{CsError, Kernel, RetypeKind};

fn rwg() -> Rights {
    Rights::READ.union(Rights::WRITE).union(Rights::GRANT)
}

const SECRET: [u8; 64] = *b"synt.microkernel.contain.restartsynt.microkernel.contain.restart";

/// A 16-slot CNode with TWO trees: slot 0 is a root with a chain 1<-0, 2<-1, 3<-2, 4<-3, 5<-4, 6<-5 and a fan-out 7<-0, 8<-0, 9<-0, 10<-1; slot 11 is a second root with 12 <- 11 (never touched).
fn world() -> (Kernel, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(SECRET);
    let srv = k.spawn();
    let ut = k.create_root_untyped(16).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    k.cnode_install_initial(&auth, &cn, 11, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    for (slot, parent) in [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 0), (8, 0), (9, 0), (10, 1), (12, 11)] {
        k.cnode_copy((&cn, slot), (&cn, parent), Rights::ALL).unwrap();
    }
    k.cspace_invariants().unwrap();
    (k, cn)
}

/// A 64-slot CNode: slot 0 a root with a CHAIN 1<-0, 2<-1 ... 60<-59 (depth 60), slot 61 left free (the adversary's destination), slot 62 a second root with 63 <- 62 (never touched).
/// 63 records, 61 in the tree being contained: a containment needs dozens of steps, so an adversary acting on every step acts dozens of times.
fn world_big() -> (Kernel, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(SECRET);
    let srv = k.spawn();
    let ut = k.create_root_untyped(32).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 6 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    k.cnode_install_initial(&auth, &cn, 62, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    for slot in 1..=60usize {
        k.cnode_copy((&cn, slot), (&cn, slot - 1), Rights::ALL).unwrap();
    }
    k.cnode_copy((&cn, 63), (&cn, 62), Rights::ALL).unwrap();
    k.cspace_invariants().unwrap();
    (k, cn)
}

fn id_at(k: &Kernel, slot: usize) -> u64 {
    k.selfheal_node_ids().into_iter().find(|id| k.selfheal_node_slot(*id).is_some_and(|(_, s)| s == slot)).expect("a record in that slot")
}

fn dangling_parents(k: &Kernel) -> Vec<u64> {
    let live = k.selfheal_node_ids();
    live.iter().copied().filter(|id| k.selfheal_node_links(*id).is_some_and(|(p, ..)| p != 0 && !live.contains(&p))).collect()
}

fn links(k: &Kernel) -> Vec<(u64, Option<(u64, u64, u64, u64)>)> {
    k.selfheal_node_ids().into_iter().map(|id| (id, k.selfheal_node_links(id))).collect()
}

/// 1. THE RESTARTABLE CNODE CONTAINMENT equals the old finish-in-call one: a second CNode holds capabilities derived from the first's tree and one tree of its own.
fn world_two_cnodes() -> (Kernel, synthyrion_capauth::SealedCap, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(SECRET);
    let srv = k.spawn();
    let ut = k.create_root_untyped(32).unwrap();
    let a = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let b = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &a, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    k.cnode_install_initial(&auth, &b, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    for (slot, parent) in [(1, 0), (2, 1), (3, 0), (4, 3)] {
        k.cnode_copy((&a, slot), (&a, parent), Rights::ALL).unwrap();
    }
    // capabilities in B derived from A's tree (they must go with it) and B's own tree (it must survive)
    k.cnode_copy((&b, 1), (&a, 2), Rights::ALL).unwrap();
    k.cnode_copy((&b, 2), (&a, 3), Rights::ALL).unwrap();
    k.cnode_copy((&b, 3), (&b, 0), Rights::ALL).unwrap();
    k.cnode_copy((&b, 4), (&b, 3), Rights::ALL).unwrap();
    k.cspace_invariants().unwrap();
    (k, a, b)
}

#[test]
fn the_restartable_cnode_containment_leaves_the_tree_the_old_in_call_one_leaves() {
    let (mut old, a_old, b_old) = world_two_cnodes();
    let (mut new, a_new, b_new) = world_two_cnodes();
    old.selfheal_contain_cnode_oracle(a_old.object());
    new.selfheal_contain_cnode_job(a_new.object());
    assert!(!new.selfheal_contain_running(), "the job finished");
    assert_eq!(links(&old), links(&new), "the surviving records and their link words differ from the old in-call version");
    assert_eq!(old.cnode_dump(&b_old), new.cnode_dump(&b_new), "the second CNode's slots differ from the old in-call version");
    assert_eq!(old.selfheal_cnode_ids(), new.selfheal_cnode_ids(), "the CNodes that remain differ");
    let ids_b = new.selfheal_node_ids();
    assert_eq!(ids_b.len(), 3, "only B's own tree (slots 0, 3, 4) survives; everything derived from A's tree went: {}", ids_b.len());
    assert_eq!(dangling_parents(&new), Vec::<u64>::new());
    new.cspace_invariants().unwrap();
}

/// 2. CONVERGENCE WITH AN ADVERSARY. The bound on the steps (stated): each call spends at most `FUEL` = 256 units and ends after a heavy one (>= 64); the walk is one scan of the records (N + 1 units)
/// per descent and per leaf, so at most (2m + 1) scans for a subtree of m records among N; the ring rebuild of the target's parent adds (children + 4) scans; the withdrawals add 4 * 64 units per record.
fn step_bound(n_records: usize, subtree: usize, siblings: usize) -> usize {
    let scans = (2 * subtree + 1) + (siblings + 4);
    let fuel = scans * (n_records + 1) + 4 * 64 * (subtree + 2);
    fuel.div_ceil(256) + subtree + 4
}

#[test]
fn a_task_that_derives_under_the_cursor_on_every_step_cannot_stop_the_containment() {
    let (mut k, cn) = world_big();
    let n = k.selfheal_node_ids().len();
    let subtree = 61; // slots 0..=60 hang from slot 0
    let bound = step_bound(n, subtree, 1);
    let _ = &cn;
    let root = id_at(&k, 0);
    assert!(k.selfheal_contain_start(root));
    let (mut steps, mut busy, mut other) = (0usize, 0usize, 0usize);
    while k.selfheal_contain_running() && steps <= bound {
        // the adversary: derive a capability under the cursor (the target by place, else the record the cursor is on) into slot 15
        if let Some((_, _, _, _, x_target, x)) = k.selfheal_contain_state() {
            let slot = if x_target { 0 } else { k.selfheal_node_slot(x).map_or(0, |(_, s)| s) };
            match k.cnode_copy((&cn, 61), (&cn, slot), Rights::ALL) {
                Err(CsError::Busy) => busy += 1,
                Err(CsError::Empty) => {}
                Ok(()) => {
                    other += 1;
                    let _ = k.cnode_delete(&cn, 61);
                }
                Err(_) => other += 1,
            }
        }
        k.selfheal_contain_step();
        steps += 1;
    }
    println!("ADVERSARY: {steps} steps (bound {bound}), {busy} derivations under the cursor refused with Busy, {other} not refused");
    assert!(!k.selfheal_contain_running(), "the containment did not finish within {bound} steps although a task derived under its cursor every step ({steps} taken)");
    assert!(steps <= bound, "{steps} steps exceed the bound {bound}");
    assert_eq!(other, 0, "a derivation under the cursor was not refused with Busy");
    assert!(busy > 0, "the adversary never reached the cursor: the test proves nothing");
    assert_eq!(dangling_parents(&k), Vec::<u64>::new());
    assert_eq!(k.selfheal_node_ids().len(), 2, "the second tree (slots 62, 63) is untouched");
    assert!(steps >= 12, "the containment took only {steps} steps: too few for the adversary to act on 'every step' in any meaningful sense");
    k.cspace_invariants().unwrap();
}

/// 3. NO CYCLE: the deferred ring completely full and a long work stack. The containment needs no ring room (K = 0): it finishes and leaves the ring exactly as full as it found it.
#[test]
fn containment_converges_with_both_queues_completely_full() {
    let (mut k, _cn) = world_big();
    let full = k.selfheal_fill_deferred();
    let stack = k.selfheal_queue_roots(2000);
    assert!(full >= 16, "the deferred ring holds {full} entries: full");
    let n = k.selfheal_node_ids().len();
    let bound = step_bound(n, 61, 1);
    assert!(k.selfheal_contain_start(id_at(&k, 0)));
    let mut steps = 0usize;
    while k.selfheal_contain_running() && steps <= bound {
        k.selfheal_contain_step();
        steps += 1;
    }
    assert!(!k.selfheal_contain_running(), "the containment stalled with both queues full ({steps} steps, bound {bound}): it waited for room");
    assert_eq!(k.selfheal_contain_deferred(), full, "containment queued nothing (K = 0): the deferred ring is exactly as full as before");
    assert!(k.selfheal_pending_total() >= stack, "and nothing was taken from the work stack either");
    assert_eq!(dangling_parents(&k), Vec::<u64>::new());
}

/// 4. BUSY, behaviourally.
#[test]
fn a_derivation_under_a_held_record_is_refused_and_another_tree_is_not() {
    let (mut k, cn) = world();
    let root = id_at(&k, 0);
    assert!(k.selfheal_contain_start(root));
    assert_eq!(k.cnode_copy((&cn, 15), (&cn, 0), Rights::ALL), Err(CsError::Busy), "under the target being contained");
    assert_eq!(k.cnode_mint((&cn, 15), (&cn, 0), Rights::ALL, 5), Err(CsError::Busy), "a mint is a derivation too");
    assert_eq!(k.cnode_copy((&cn, 14), (&cn, 11), Rights::ALL), Ok(()), "another tree is not affected");
    let mut steps = 0;
    while k.selfheal_contain_running() && steps < 100_000 {
        k.selfheal_contain_step();
        steps += 1;
    }
    assert!(!k.selfheal_contain_running());
    assert_eq!(k.cnode_copy((&cn, 15), (&cn, 11), Rights::ALL), Ok(()), "once the job is done the same call goes through");
    assert_eq!(k.cnode_copy((&cn, 13), (&cn, 0), Rights::ALL), Err(CsError::Empty), "the withdrawn slot names nothing");
}

#[test]
fn a_cnode_being_condemned_refuses_every_call_that_names_it() {
    let (mut k, cn) = world();
    k.selfheal_contain_cnode_start(cn.object());
    assert_eq!(k.cnode_dump(&cn).err(), Some(CsError::Busy), "a call through the CNode's capability is refused while its slots are withdrawn");
    assert_eq!(k.cnode_copy((&cn, 15), (&cn, 11), Rights::ALL), Err(CsError::Busy));
    let mut steps = 0;
    while k.selfheal_contain_running() && steps < 200_000 {
        k.selfheal_contain_step();
        steps += 1;
    }
    assert!(!k.selfheal_contain_running(), "the CNode job finished");
    assert!(k.selfheal_node_ids().is_empty(), "every capability in it is gone");
    assert!(k.cnode_dump(&cn).is_err(), "and the CNode no longer exists");
}

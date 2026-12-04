// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **OBJSCRUB-IDFLIP-1: a repairable single-bit flip of the id word of an object header is REPAIRED, never condemned.**
//!
//! The world: sixteen notifications made from one region, their headers dense in two header frames, so each header's ring neighbours sit in adjacent slots. A flip of bit 0 of the id word (word 0) of
//! a header slot makes that header not read (a read fails closed) until the scrubber heals it. The scrubber walks the slots in order, so it reaches the NEIGHBOUR of the damaged header first; that
//! neighbour's local link check used to read the unreadable header as a CONTRADICTION and REBUILD the region's ring without it, which dropped the damaged child from its ring and condemned it with
//! the capabilities that named it, although its slot was repairable from its own parity (a pre-existing defect of main found by the F29 destruction-queue coverage test, which walks the same dense world).
//!
//! The fix (`objheal.rs`, `obj_heal_neighbour`): a neighbour that does not read is healed in place FIRST and the check looks again. Planted fault `plant_objscrub_no_neighbour_heal` (the old behaviour) turns the
//! test RED: run `cargo test -p microkernel --lib --features fault_injection,plant_objscrub_no_neighbour_heal idflip`.
use super::*;
use synthyrion_caps::{ObjKind, Rights};

const fn in_d(i: u64) -> u64 {
    (1 << 3) | i
}

/// A task whose CSpace holds the region (slot 0) and a destination CNode D (slot 1); D slot 0 holds a 16-slot CNode E holding 16 notifications.
#[allow(deprecated)] // the kernel's own test spawn: a first-party task on a kernel that is never booted (as the other lib tests)
fn plain16() -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.selfheal.aux.t1synt.microkernel.selfheal.aux.t1");
    let t = k.spawn();
    let ut = k.create_root_untyped(64).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 4 }, 1, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 16, (in_d(0), 7), 0), Ok(()));
    (k, t)
}

/// Every object header of the world, by id (a read-free listing: the ids are what the headers' slots verify as).
fn ids_of(k: &Kernel) -> Vec<u64> {
    k.selfheal_obj_ids()
}

#[cfg(feature = "fault_injection")]
#[test]
fn a_flipped_id_word_is_repaired_in_every_header_never_condemned_with_its_capabilities() {
    let (k0, _) = plain16();
    let ids = ids_of(&k0);
    drop(k0);
    assert!(ids.len() >= 20, "the world has its dense headers ({} ids)", ids.len());
    let mut cells = 0u64;
    for &id in &ids {
        let (mut k, t) = plain16();
        let caps_before = k.selfheal_node_ids().len();
        assert!(k.selfheal_inject_obj_slot(id, 0, 0), "the injection into the id word of {id:#x} is refused");
        // NO read of the header here: a read would report it to the scrubber (`last_bad`) and heal it on the reader's path; the scrubber's own walk is what is under test
        let mut steps = 0;
        while k.selfheal_obj_passes() < 3 && steps < 400 {
            let _ = k.selfheal_step(8192);
            steps += 1;
        }
        assert!(steps < 400, "{id:#x}: three object passes did not finish");
        let (detected, repaired, contained) = k.selfheal_counters();
        assert_eq!((detected, repaired, contained), (1, 1, 0), "{id:#x}: a repairable id-word flip is detected once, repaired once, contained never");
        assert!(k.selfheal_obj_reads(id), "{id:#x}: the header reads again after the repair");
        assert_eq!(ids_of(&k), ids, "{id:#x}: no object was lost");
        assert_eq!(k.selfheal_node_ids().len(), caps_before, "{id:#x}: no capability was contained");
        assert!(k.cspace_invariants().is_ok() && k.untyped_invariants().is_ok(), "{id:#x}: the trees are consistent");
        let _ = t;
        cells += 1;
    }
    std::eprintln!("OBJSCRUB-IDFLIP-1: {cells} headers, an id-word flip each: all repaired in place, nothing contained");
}

/// **The same for EVERY data word and bit positions across the word**: a repairable one-word flip anywhere in a header slot is repaired in place, whichever neighbour the walk reaches first.
#[cfg(feature = "fault_injection")]
#[test]
fn a_flip_in_any_data_word_of_any_header_is_repaired_never_condemned() {
    let (k0, _) = plain16();
    let ids = ids_of(&k0);
    drop(k0);
    let mut cells = 0u64;
    for &id in &ids {
        for word in 0..13usize {
            for bit in [0u32, 5, 31, 32, 63] {
                let (mut k, _) = plain16();
                let caps_before = k.selfheal_node_ids().len();
                assert!(k.selfheal_inject_obj_slot(id, word, bit));
                let mut steps = 0;
                while k.selfheal_obj_passes() < 3 && steps < 400 {
                    let _ = k.selfheal_step(8192);
                    steps += 1;
                }
                assert!(steps < 400, "{id:#x} word {word} bit {bit}: three passes did not finish");
                let (detected, repaired, contained) = k.selfheal_counters();
                assert!(detected >= 1 && repaired >= 1 && contained == 0, "{id:#x} word {word} bit {bit}: counters {detected} {repaired} {contained}");
                assert!(k.selfheal_obj_reads(id), "{id:#x} word {word} bit {bit}: the header reads again");
                assert_eq!(ids_of(&k), ids, "{id:#x} word {word} bit {bit}: no object lost");
                assert_eq!(k.selfheal_node_ids().len(), caps_before, "{id:#x} word {word} bit {bit}: no capability contained");
                cells += 1;
            }
        }
    }
    std::eprintln!("OBJSCRUB-IDFLIP-1: {cells} (header, word, bit) flips repaired in place");
}

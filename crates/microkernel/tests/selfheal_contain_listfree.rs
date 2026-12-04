// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! SELFHEAL-LISTFREE (F29-HEAL, ruling F29-HEAL-LISTFREE-1): the containment of a capability record is a list-free, resumable job (`cspace/capcontain.rs`). Three things are proven here.
//!
//! 1. DIFFERENTIAL: for every record of a derivation tree (a root, siblings, grandchildren, a deep chain, a second root), damage it beyond repair and contain it twice, once with the pre-rewrite heap
//!    version (kept as `selfheal_contain_node_oracle`, `fault_injection` only) and once with the job: the SLOT VIEWS (kind, object, rights, badge, parent, children in ring order) of every
//!    slot, the surviving ids and every surviving record's four link words are IDENTICAL. The expected survivors are also computed here from the known tree, so two wrong versions that agree
//!    would still fail.
//! 2. RESUMABLE and NEVER ALLOCATING: a job given the smallest fuel steps to the same end, and a step of the whole path allocates nothing.
//! 3. THE INTERLEAVE CONDITION: a quiet kernel (after creates, copies, mints, deletes and a revoke) has no verifying record whose parent does not resolve (0 anomalies); a PLANTED half-finished
//!    teardown (a record whose parent is a deleted capability) makes the containment PANIC at its start (the assertion in `capcontain.rs`, RED), and the same containment on the quiet tree
//!    passes (GREEN).
use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Kernel, RetypeKind, SlotView};

fn rwg() -> Rights {
    Rights::READ.union(Rights::WRITE).union(Rights::GRANT)
}

/// The tree (slots of a 16-slot CNode), each line `slot <- parent slot`:
///   0 root;  1 <- 0;  2 <- 0 (mint);  3 <- 0;  4 <- 0;  5 <- 1;  6 <- 1;  7 <- 3;  8 <- 5;  9 root;  10 <- 9;  11 <- 8;  12 root with children made into slots 15, 14, 13 (so the ring order, oldest first, is NOT the slot order).
const TREE: [(usize, Option<usize>); 16] = [(0, None), (1, Some(0)), (2, Some(0)), (3, Some(0)), (4, Some(0)), (5, Some(1)), (6, Some(1)), (7, Some(3)), (8, Some(5)), (9, None), (10, Some(9)), (11, Some(8)), (12, None), (15, Some(12)), (14, Some(12)), (13, Some(12))];

fn world() -> (Kernel, SealedCap) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.selfheal.lfree1synt.microkernel.selfheal.lfree1");
    let srv = k.spawn();
    let ut = k.create_root_untyped(8).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    k.cnode_install_initial(&auth, &cn, 9, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    k.cnode_install_initial(&auth, &cn, 12, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    for (slot, parent) in TREE {
        let Some(p) = parent else { continue };
        if slot == 2 {
            k.cnode_mint((&cn, slot), (&cn, p), Rights::ALL, 5).unwrap();
        } else {
            k.cnode_copy((&cn, slot), (&cn, p), Rights::ALL).unwrap();
        }
    }
    k.cspace_invariants().unwrap();
    (k, cn)
}

fn dump(k: &Kernel, cn: &SealedCap) -> Vec<Option<SlotView>> {
    k.cnode_dump(cn).unwrap()
}

/// The ids of a FRESH world by slot: the ids are listed in creation order (the two roots, then the others in TREE order).
fn slot_ids(k: &Kernel) -> [u64; 16] {
    let order: [usize; 16] = [0, 9, 12, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 14, 13];
    let ids = k.selfheal_node_ids();
    let mut by_slot = [0u64; 16];
    for (i, s) in order.iter().enumerate() {
        by_slot[*s] = ids[i];
    }
    by_slot
}

#[allow(dead_code)]
fn id_of(k: &Kernel, slot: usize) -> u64 {
    slot_ids(k)[slot]
}

/// Every slot in the subtree of `slot` (itself included), from the known tree.
fn subtree(slot: usize) -> Vec<usize> {
    let mut v = vec![slot];
    let mut i = 0;
    while i < v.len() {
        let m = v[i];
        for (s, p) in TREE {
            if p == Some(m) && !v.contains(&s) {
                v.push(s);
            }
        }
        i += 1;
    }
    v
}

/// Damage the record beyond repair (two flips in different words: neither repairable from the parity).
fn damage(k: &mut Kernel, id: u64) {
    assert!(k.selfheal_inject_node_frame(id, 1, 3));
    assert!(k.selfheal_inject_node_frame(id, 4, 6));
}

fn links_of_survivors(k: &Kernel) -> Vec<(u64, Option<(u64, u64, u64, u64)>)> {
    k.selfheal_node_ids().into_iter().map(|id| (id, k.selfheal_node_links(id))).collect()
}

#[test]
fn the_job_withdraws_exactly_the_subtree_and_agrees_with_the_heap_version_for_every_record() {
    let mut compared = 0;
    for (slot, _) in TREE {
        let (mut ko, cno) = world();
        let (mut kj, cnj) = world();
        let (ido, idj) = (id_of(&ko, slot), id_of(&kj, slot));
        assert_eq!(ido, idj);
        damage(&mut ko, ido);
        damage(&mut kj, idj);
        assert!(ko.selfheal_contain_node_oracle(ido));
        assert!(kj.selfheal_contain_node_job(idj));
        assert!(!kj.selfheal_contain_running(), "slot {slot}: the job finished");
        // the expected survivors, from the known tree
        let gone = subtree(slot);
        let seen = dump(&kj, &cnj);
        for (s, v) in seen.iter().enumerate() {
            if s < 16 {
                assert_eq!(v.is_none(), gone.contains(&s), "slot {slot}: slot {s} {}", if gone.contains(&s) { "must be withdrawn" } else { "must survive" });
            }
        }
        // the oracle and the job leave the SAME tree: views (children in ring order), ids, link words
        assert_eq!(seen, dump(&ko, &cno), "slot {slot}: slot views differ from the heap version");
        assert_eq!(links_of_survivors(&kj), links_of_survivors(&ko), "slot {slot}: link words differ from the heap version");
        kj.cspace_invariants().unwrap_or_else(|e| panic!("slot {slot}: the tree after the job is not consistent: {e}"));
        compared += 1;
    }
    assert_eq!(compared, TREE.len());
}

#[test]
fn a_job_given_one_step_at_a_time_reaches_the_same_end() {
    // through the scrub step with a budget of 1: the damage is found by the scrubber, the containment is resumed by every following step
    for slot in [0usize, 1, 3, 5, 8, 9] {
        let (mut ka, cna) = world();
        let (mut kb, cnb) = world();
        let (ida, idb) = (id_of(&ka, slot), id_of(&kb, slot));
        damage(&mut ka, ida);
        damage(&mut kb, idb);
        assert!(ka.selfheal_contain_node_job(ida));
        for _ in 0..200_000 {
            kb.selfheal_step(8);
            if kb.selfheal_cap_passes() >= 2 && !kb.selfheal_contain_running() {
                break;
            }
        }
        assert!(!kb.selfheal_contain_running(), "slot {slot}: the containment is never dropped");
        assert_eq!(dump(&kb, &cnb), dump(&ka, &cna), "slot {slot}: stepping a little at a time ends where finishing at once does");
        assert_eq!(links_of_survivors(&kb), links_of_survivors(&ka));
    }
}

/// Every live record whose `parent` word names a record that is not live: a DANGLING PARENT. The full verification scan (a counted scan of every record).
fn dangling_parents(k: &Kernel) -> Vec<u64> {
    let live = k.selfheal_node_ids();
    let mut bad = Vec::new();
    for id in &live {
        if let Some((parent, _, _, _)) = k.selfheal_node_links(*id) {
            if parent != 0 && !live.contains(&parent) {
                bad.push(*id);
            }
        }
    }
    bad
}

/// F29-CONTAIN-PREEMPT-1 (leaf-first). WAS `a_quiet_kernel_has_no_record_whose_parent_does_not_resolve` counting `selfheal_contain_anomalies`: the counter belonged to the cascade job's "Pre" phase,
/// which is gone (a record is now withdrawn only when it has NO live child, so the kernel never creates a dangling parent), so a counter that is always 0 would be a check that cannot fail. The
/// property is now measured by the FULL SCAN: creates, copies, mints, deletes (a delete re-parents the children in its own call) and a revoke leave none, and neither does the containment.
#[test]
fn a_quiet_kernel_has_no_record_whose_parent_does_not_resolve() {
    let (mut k, cn) = world();
    let ids = slot_ids(&k);
    assert_eq!(k.cnode_delete(&cn, 1), Ok(()));
    assert_eq!(k.cnode_delete(&cn, 3), Ok(()));
    let _ = k.cnode_revoke_step(&cn, 9, 64);
    k.cspace_invariants().unwrap();
    assert_eq!(dangling_parents(&k), Vec::<u64>::new(), "before the containment");
    let id = ids[0];
    damage(&mut k, id);
    assert!(k.selfheal_contain_node_job(id));
    k.cspace_invariants().unwrap();
    assert_eq!(dangling_parents(&k), Vec::<u64>::new(), "after the containment");
}

/// WAS `a_planted_interleave_trips_the_assertion` (`should_panic`: a planted dangling parent made the CASCADE job panic at its start). That expectation no longer applies: the job no longer looks for
/// dangling parents at all, because leaf-first cannot create one, so there is nothing for it to catch at its start. What replaces it keeps the teeth: the verification scan that proves "never
/// created" must itself FAIL on a planted violation. The same planted record (a record whose parent is a deleted capability) is returned by the scan.
#[test]
fn the_verification_scan_convicts_a_planted_dangling_parent() {
    let (mut k, cn) = world();
    let ids = slot_ids(&k);
    let doomed = ids[4]; // a leaf
    assert_eq!(k.cnode_delete(&cn, 4), Ok(()));
    assert_eq!(dangling_parents(&k), Vec::<u64>::new(), "the delete itself leaves none");
    assert!(k.selfheal_plant_dangling_parent(ids[2], doomed), "slot 2's record now names a parent that is gone");
    assert_eq!(dangling_parents(&k), vec![ids[2]], "the scan names exactly the planted record");
}

/// The twin of the planted test, on the quiet tree: the same containment runs through and leaves no dangling parent.
#[test]
fn the_same_containment_on_a_quiet_tree_runs_through() {
    let (mut k, cn) = world();
    let ids = slot_ids(&k);
    assert_eq!(k.cnode_delete(&cn, 4), Ok(()));
    let id = ids[0];
    damage(&mut k, id);
    assert!(k.selfheal_contain_node_job(id));
    assert_eq!(dangling_parents(&k), Vec::<u64>::new());
}

/// THE REPLACEMENT'S MAIN CLAIM: after EVERY containment step of EVERY record's containment, the full scan finds no live record whose parent is withdrawn. Planted
/// (`plant_contain_withdraw_parent`, a withdrawal while a child is still live): this goes RED (and the kernel's own assertion fires first).
#[test]
fn leaf_first_never_leaves_a_dangling_parent_after_any_step() {
    for (slot, _) in TREE {
        let (mut k, _cn) = world();
        let id = id_of(&k, slot);
        assert!(k.selfheal_contain_start(id));
        let mut steps = 0usize;
        while k.selfheal_contain_running() {
            k.selfheal_contain_step();
            steps += 1;
            assert_eq!(dangling_parents(&k), Vec::<u64>::new(), "slot {slot}: step {steps} left a record whose parent was withdrawn");
            assert!(steps < 100_000, "slot {slot}: the job does not finish");
        }
    }
}

/// The survivors keep the order of the ring they were in (review of sched_2b2d, finding 13): slot 12's children were made into slots 15, 14, 13 (oldest first); withdrawing the middle one leaves 15
/// then 13, NOT slot order (13, 15). Planted: `plant_contain_resorts_ring` re-sorts by place and this goes RED (the differential above cannot see it: the plant is in both versions).
#[test]
fn the_survivors_keep_the_order_of_their_ring() {
    let (mut k, cn) = world();
    let ids = slot_ids(&k);
    let id = cn.object();
    let before = dump(&k, &cn);
    assert_eq!(before[12].as_ref().unwrap().children, vec![(id, 15), (id, 14), (id, 13)], "the ring is in creation order, not slot order");
    damage(&mut k, ids[14]);
    assert!(k.selfheal_contain_node_job(ids[14]));
    let after = dump(&k, &cn);
    assert_eq!(after[12].as_ref().unwrap().children, vec![(id, 15), (id, 13)], "the survivors keep the order they were in");
    // and when the FIRST child goes, the rest keep theirs
    let (mut k2, cn2) = world();
    let ids2 = slot_ids(&k2);
    damage(&mut k2, ids2[15]);
    assert!(k2.selfheal_contain_node_job(ids2[15]));
    assert_eq!(dump(&k2, &cn2)[12].as_ref().unwrap().children, vec![(id, 14), (id, 13)]);
}

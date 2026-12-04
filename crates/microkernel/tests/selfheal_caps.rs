// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! SELF-HEAL of the CAPABILITY tables (L5-PREFREEZE-1; HEAP-1 unit 2c: the CNode header and the slots are blocks in the CNode's own frames): planted bit flips in the CNode header block and in
//! the derivation-tree records, every word and every bit position. A flip must be caught (a read fails closed or the scrubber finds it), a repairable one repaired to the exact
//! old tree, an unrepairable one CONTAINED (the capability and its subtree withdrawn), never continued on. Plants (cargo features, never shipped) turn these RED:
//! `plant_cap_read_unchecked`, `plant_cap_scrub_skips_cnodes`, `plant_cap_no_contain`, `plant_cap_restore_wrong`.
use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Kernel, RetypeKind, SlotView};

fn rwg() -> Rights {
    Rights::READ.union(Rights::WRITE).union(Rights::GRANT)
}

/// A kernel with an 8-slot CNode holding a derivation tree:
///   node 1 (slot 0, root) -> node 2 (slot 1 copy) -> node 4 (slot 3 copy of 2)
///                         -> node 3 (slot 2 mint, badge 5)
///   node 5 (slot 4, another root)
fn world() -> (Kernel, SealedCap, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.selfheal.cap.t1synt.microkernel.selfheal.cap.t1");
    let srv = k.spawn();
    let ut = k.create_root_untyped(8).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    k.cnode_copy((&cn, 1), (&cn, 0), Rights::ALL).unwrap();
    k.cnode_mint((&cn, 2), (&cn, 0), Rights::ALL, 5).unwrap();
    k.cnode_copy((&cn, 3), (&cn, 1), Rights::ALL).unwrap();
    k.cnode_install_initial(&auth, &cn, 4, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    k.cspace_invariants().unwrap();
    let id = cn.object();
    (k, cn, id)
}

fn dump(k: &Kernel, cn: &SealedCap) -> Vec<Option<SlotView>> {
    k.cnode_dump(cn).unwrap()
}

/// Run enough budgeted steps to finish a pass over every table (one step with a budget larger than the tables does, twice to be safe).
fn heal_all(k: &mut Kernel) {
    for _ in 0..3 {
        k.selfheal_step(4096);
    }
}

#[test]
fn a_clean_capability_world_scrubs_clean() {
    let (mut k, cn, _) = world();
    let before = dump(&k, &cn);
    heal_all(&mut k);
    assert!(k.selfheal_cap_passes() >= 1);
    assert_eq!(k.selfheal_counters(), (0, 0, 0));
    assert_eq!(k.selfheal_cap_read_faults(), 0);
    assert_eq!(dump(&k, &cn), before);
    let ids = k.selfheal_node_ids();
    assert_eq!(ids.len(), 5);
    assert!(ids.windows(2).all(|w| w[0] < w[1]) && ids[0] != 0, "five distinct non-zero ids in creation order");
    assert_eq!(k.selfheal_cnode_ids().len(), 1);
}

/// THE TABLE, records (HEAP-1 arena 2b+2d: the records live IN THE CNODE'S FRAME and carry their own check words and parity): every record x every one of the 16 words of its 128-byte slot x
/// every bit (5 x 16 x 64 = 5,120 planted flips). Each must be DETECTED by the very next read (the slot reads as absent, never as a different capability) and, being single, REPAIRED by the
/// scrubber to the exact old tree. Planted faults: `plant_cap_read_unchecked` (a read that does not check), `plant_cap_restore_wrong` (a repair that restores the wrong value).
#[test]
fn every_flip_in_every_word_of_every_record_is_caught_and_repaired() {
    let (k0, cn0, _) = world();
    let pristine = dump(&k0, &cn0);
    drop(k0);
    let mut cells = 0u64;
    for id in 1..=5usize {
        for word in 0..16usize {
            for bit in 0..64u32 {
                let (mut k, cn, _) = world();
                assert!(k.selfheal_inject_node_frame(nid(&k, id), word, bit));
                // CHECK ON READ, FAIL CLOSED: every slot reads exactly as before or as ABSENT, never as a different capability; and the flip IS seen
                let seen = dump(&k, &cn);
                for (slot, v) in seen.iter().enumerate() {
                    let auth = |x: &Option<SlotView>| x.as_ref().map(|v| (v.kind, v.object, v.rights, v.badge));
                    assert!(v.is_none() || auth(v) == auth(&pristine[slot]), "node {id} word {word} bit {bit}: slot {slot} read as a DIFFERENT capability");
                }
                assert!(seen != pristine, "node {id} word {word} bit {bit}: a read did not notice the flip");
                heal_all(&mut k);
                assert_eq!(dump(&k, &cn), pristine, "node {id} word {word} bit {bit}: tree differs after repair");
                k.cspace_invariants().unwrap_or_else(|e| panic!("node {id} word {word} bit {bit}: {e}"));
                let (d, r, c) = k.selfheal_counters();
                assert!(d >= 1 && r >= 1 && c == 0, "node {id} word {word} bit {bit}: counters {d} {r} {c}");
                cells += 1;
            }
        }
    }
    assert_eq!(cells, 5 * 16 * 64);
    eprintln!("CAP RECORD COVERAGE: {cells} in-frame flips detected by a read and repaired by the scrubber");
}

/// THE TABLE, CNode header (HEAP-1 unit 2c: the CNode's radix, guard and guard bits and its id are ONE block in the CNode's own frames with its own check words and parity): every one of the 16
/// words of the block x every bit (1,024 planted flips). Each must be DETECTED by the very next read (the CNode reads as nothing: no slot, no pointer through it) and, being single, REPAIRED by the
/// scrubber to the exact old tree. Planted faults: `plant_cap_read_unchecked`, `plant_cap_heal_disabled`, `plant_cap_scrub_skips_cnodes`.
#[test]
fn every_flip_in_a_cnode_header_is_caught_and_repaired() {
    let (k0, cn0, cnid) = world();
    let pristine = dump(&k0, &cn0);
    drop(k0);
    let mut cells = 0u64;
    for word in 0..16usize {
        for bit in 0..64u32 {
            let (mut k, cn, id) = world();
            assert_eq!(id, cnid);
            assert!(k.selfheal_inject_cnode_header(id, word, bit));
            assert!(k.cnode_lookup(&cn, 0).is_err(), "cnode header word {word} bit {bit}: a CNode whose header fails its check words shows no slot");
            assert!(dump(&k, &cn) != pristine, "cnode header word {word} bit {bit}: a read did not notice the flip");
            heal_all(&mut k);
            assert_eq!(dump(&k, &cn), pristine, "cnode header word {word} bit {bit}");
            k.cspace_invariants().unwrap_or_else(|e| panic!("cnode header word {word} bit {bit}: {e}"));
            let (d, r, c) = k.selfheal_counters();
            assert!(r >= 1 && c == 0 && d >= 1, "cnode header word {word} bit {bit}: counters {d} {r} {c}");
            cells += 1;
        }
    }
    assert_eq!(cells, 16 * 64);
    eprintln!("CAP CNODE HEADER COVERAGE: {cells} in-frame flips detected by a read and repaired by the scrubber");
}

/// A flip in a record or a CNode is seen by the very next READ (it reads as absent, never as the corrupt value), before any scrub.
#[test]
fn a_corrupt_record_reads_as_absent_and_a_corrupt_cnode_reads_as_nothing() {
    let (mut k, cn, id) = world();
    let pristine = dump(&k, &cn);
    // a record: node 2 sits in slot 1; flip a bit of its first word in the frame (kind|rights)
    assert!(k.selfheal_inject_node_frame(nid(&k, 2), 0, 9));
    let d = dump(&k, &cn);
    assert!(d[1].is_none(), "a record whose check words fail reads as an empty slot");
    assert_eq!(k.cnode_copy((&cn, 5), (&cn, 1), Rights::ALL), Err(microkernel::CsError::Empty), "and nothing can be derived from it");
    assert!(k.selfheal_cap_read_faults() >= 1 && k.selfheal_cap_suspect());
    heal_all(&mut k);
    assert_eq!(dump(&k, &cn), pristine);
    // a CNode: flip a bit of its header block
    assert!(k.selfheal_inject_cnode_header(id, 0, 3));
    assert!(k.cnode_lookup(&cn, 2).is_err() || k.cnode_lookup(&cn, 2).unwrap().is_none(), "a CNode whose header fails its check words shows no capability");
    heal_all(&mut k);
    assert_eq!(dump(&k, &cn), pristine);
}

/// A flip in a LINK word of a record (node 1's first-child word) is found by the scrubber and repaired from the parity: the children, in the original order, are back.
#[test]
fn a_flipped_link_word_is_repaired_and_the_tree_is_the_same() {
    let (mut k, cn, _) = world();
    let pristine = dump(&k, &cn);
    assert!(k.selfheal_inject_node_frame(nid(&k, 1), 4, 4)); // word 4 is `first_child` of node 1, which has two children
    heal_all(&mut k);
    assert_eq!(dump(&k, &cn), pristine, "children restored, order included");
    k.cspace_invariants().unwrap();
    let (d, r, c) = k.selfheal_counters();
    assert!(d >= 1 && r >= 1 && c == 0);
}

/// Two bad CHECK words with intact data (the parity vouches for the data): the record is repaired in place, not contained.
#[test]
fn a_record_with_two_bad_check_words_is_repaired_from_its_data() {
    let (mut k, cn, _) = world();
    let pristine = dump(&k, &cn);
    assert!(k.selfheal_inject_node_frame(nid(&k, 2), 9, 3)); // the check word of data word 0
    assert!(k.selfheal_inject_node_frame(nid(&k, 2), 10, 5)); // the check word of data word 2
    heal_all(&mut k);
    assert_eq!(dump(&k, &cn), pristine);
    let (d, r, c) = k.selfheal_counters();
    assert!(d >= 1 && r >= 1 && c == 0, "counters {d} {r} {c}");
    // and the record is whole again: a second pass finds nothing
    let before = k.selfheal_counters();
    heal_all(&mut k);
    assert_eq!(k.selfheal_counters(), before);
}

/// CONTAIN: a double flip in a record's data words cannot be repaired. The capability and its whole subtree are withdrawn, its
/// siblings and the other tree are untouched, the structure stays well formed, the counters say Contained.
#[test]
fn an_unrepairable_record_is_withdrawn_with_its_subtree_and_nothing_else() {
    let (mut k, cn, _) = world();
    let pristine = dump(&k, &cn);
    let (gone2, gone4) = (nid(&k, 2), nid(&k, 4));
    // node 2 (slot 1) has one child, node 4 (slot 3): TWO data words of its record are flipped, which no word of the parity can settle
    assert!(k.selfheal_inject_node_frame(nid(&k, 2), 1, 3));
    assert!(k.selfheal_inject_node_frame(nid(&k, 2), 4, 6));
    let seen = dump(&k, &cn);
    assert!(seen[1].is_none(), "a double flip reads as ABSENT, never as a wrong capability");
    heal_all(&mut k);
    let d = dump(&k, &cn);
    assert!(d[1].is_none() && d[3].is_none(), "node 2 and its child node 4 are withdrawn");
    for slot in [0usize, 2, 4] {
        assert!(d[slot].is_some(), "slot {slot} untouched");
    }
    assert_eq!(d[0].as_ref().map(|v| v.children.len()), Some(1), "node 1 lost the withdrawn child and kept the minted one");
    assert_eq!(d[2], pristine[2]);
    assert_eq!(d[4], pristine[4]);
    k.cspace_invariants().expect("the tree is still well formed after containment");
    let (det, _rep, con) = k.selfheal_counters();
    assert!(con >= 1 && det >= 1, "counters {det} {con}");
    assert!(k.selfheal_cap_contained() >= 1);
    assert!(k.selfheal_node_ids().iter().all(|i| *i != gone2 && *i != gone4));
    // acted on once
    let before = k.selfheal_counters();
    heal_all(&mut k);
    assert_eq!(k.selfheal_counters(), before);
}

/// CONTAIN a CNode: two words of its header block flipped, which nothing can settle. Every capability sitting in it is withdrawn and the CNode is gone.
#[test]
fn an_unrepairable_cnode_withdraws_its_capabilities() {
    let (mut k, cn, id) = world();
    assert!(k.selfheal_inject_cnode_header(id, 0, 3)); // the radix word
    assert!(k.selfheal_inject_cnode_header(id, 8, 5)); // the CNode's own id word
    assert!(k.cnode_lookup(&cn, 0).is_err(), "a double flip reads as no CNode, never as a wrong one");
    heal_all(&mut k);
    assert!(k.selfheal_cnode_ids().is_empty(), "the CNode was withdrawn");
    assert!(k.selfheal_node_ids().is_empty(), "every capability that sat in it was withdrawn with its subtree");
    assert!(k.selfheal_counters().2 >= 1);
    assert!(k.cnode_dump(&cn).is_err(), "the CNode capability names nothing now");
}

/// CONTAIN a record whose OWN ID word is lost together with another word: nothing in the record can be trusted, not even who it is. Its neighbours still verify and remember the id (a child's
/// `parent` word, its parent's child ring), so the capability and its subtree are found and withdrawn, the slot is wiped by place, and everything else is untouched.
/// Planted faults: `plant_cap_no_contain`, `plant_cap_heal_disabled`.
#[test]
fn a_record_that_lost_its_own_id_word_is_withdrawn_with_its_subtree_and_nothing_else() {
    let (mut k, cn, id) = world();
    let pristine = dump(&k, &cn);
    let (gone2, gone4) = (nid(&k, 2), nid(&k, 4));
    // node 2 (slot 1) has one child, node 4 (slot 3): its own id word (word 8) and its object word (word 1) are flipped, found BY PLACE
    assert!(k.selfheal_inject_slot_frame(id, 1, 8, 7));
    assert!(k.selfheal_inject_slot_frame(id, 1, 1, 3));
    assert!(dump(&k, &cn)[1].is_none(), "the slot reads as absent");
    heal_all(&mut k);
    let d = dump(&k, &cn);
    assert!(d[1].is_none() && d[3].is_none(), "node 2 and its child node 4 are withdrawn");
    for slot in [0usize, 2, 4] {
        assert!(d[slot].is_some(), "slot {slot} untouched");
    }
    assert_eq!(d[0].as_ref().map(|v| v.children.len()), Some(1), "node 1 lost the withdrawn child and kept the minted one");
    assert_eq!(d[2], pristine[2]);
    assert_eq!(d[4], pristine[4]);
    k.cspace_invariants().expect("the tree is still well formed after containment");
    assert!(k.selfheal_cap_contained() >= 1);
    assert!(k.selfheal_node_ids().iter().all(|i| *i != gone2 && *i != gone4));
    let before = k.selfheal_counters();
    heal_all(&mut k);
    assert_eq!(k.selfheal_counters(), before, "acted on once");
}

/// The scrubber step is bounded: one step never checks more than its budget (records and CNode words together), and passes complete.
#[test]
fn the_capability_scrubber_respects_its_budget_and_finishes_a_pass() {
    let (mut k, _cn, _) = world();
    for budget in [2usize, 3, 7, 16, 64] {
        for _ in 0..40 {
            let st = k.selfheal_step(budget);
            assert!(st.checked <= budget as u64, "budget {budget}: a step checked {}", st.checked);
        }
    }
    assert!(k.selfheal_cap_passes() >= 1);
    // a flip is found by a budgeted walk that never uses a big step
    let (mut k, cn, id) = world();
    let pristine = dump(&k, &cn);
    assert!(k.selfheal_inject_node_frame(nid(&k, 5), 14, 7)); // the parity word of node 5
    assert!(k.selfheal_inject_cnode_header(id, 3, 2)); // an unused data word of the CNode's header block
    let mut fixed = 0;
    for _ in 0..200 {
        fixed += k.selfheal_step(6).repaired;
        if fixed >= 2 {
            break;
        }
    }
    assert!(fixed >= 2, "both flips found by small budgeted steps");
    assert_eq!(dump(&k, &cn), pristine);
}

/// The real id of the `n`-th (1-based) capability record in creation order: ids are `[stamp | cn_idx | slot]` now (F29 U2a), and the stamp rises with creation, so sorted order is creation order.
fn nid(k: &Kernel, n: usize) -> u64 {
    k.selfheal_node_ids()[n - 1]
}

/// **A copy beside an UNREADABLE youngest sibling is refused whole** (review of sched_2b2d, finding 5): the new capability's ring link needs the youngest child of the source, whose record failed
/// its check words and reads as absent until the scrubber reaches it. The copy used to be installed anyway with its ring edit discarded: a live capability, derived from node 1, that node
/// 1's ring did not contain, so a revoke of node 1 never reached it. Now the call is refused (`Invalid`), nothing is created and the slot stays empty; after the scrub it succeeds.
/// Planted fault: the ring edit's result is ignored again (the installer does not check it) -> RED.
#[test]
fn a_copy_beside_an_unreadable_youngest_sibling_is_refused_and_creates_nothing() {
    let (mut k, cn, _) = world();
    let ids_before = k.selfheal_node_ids();
    // node 3 (slot 2, the badged mint) is the youngest child of node 1: flip a bit of its record in the frame
    assert!(k.selfheal_inject_node_frame(nid(&k, 3), 0, 9));
    assert_eq!(k.cnode_copy((&cn, 5), (&cn, 0), Rights::ALL), Err(microkernel::CsError::Invalid), "the ring link cannot be made: the call is refused");
    assert!(k.cnode_lookup(&cn, 5).unwrap().is_none(), "and slot 5 stays empty");
    assert_eq!(k.selfheal_node_ids(), ids_before, "no capability record was created");
    heal_all(&mut k);
    assert_eq!(k.cnode_copy((&cn, 5), (&cn, 0), Rights::ALL), Ok(()), "once the record is repaired the copy works");
    k.cspace_invariants().expect("and the tree is well formed: node 1's ring holds the new child");
    let d = dump(&k, &cn);
    assert_eq!(d[0].as_ref().map(|v| v.children.len()), Some(3), "node 1 has its three children");
}

/// **A delete whose tree edit is refused removes NOTHING** (review of sched_2b2d, finding 4): deleting node 2 re-links its siblings, and its sibling node 3 reads as absent (a flipped bit not yet
/// scrubbed). The edit used to stop part-way, then the record was removed and the slot cleared anyway: a dangling ring link and, later, a revoke that could never finish. Now the call is
/// refused (`Invalid`), node 2 and its child stay exactly as they were, and after the scrub the delete works and the tree is well formed.
/// Planted fault: the delete ignores the edit's result (removes the record anyway) -> RED.
#[test]
fn a_delete_whose_tree_edit_is_refused_removes_nothing() {
    let (mut k, cn, _) = world();
    let pristine = dump(&k, &cn);
    assert!(k.selfheal_inject_node_frame(nid(&k, 3), 0, 9)); // node 3 is node 2's next sibling in node 1's ring
    assert_eq!(k.cnode_delete(&cn, 1), Err(microkernel::CsError::Invalid), "the ring cannot be re-linked: the delete is refused");
    assert!(k.cnode_lookup(&cn, 1).unwrap().is_some(), "node 2 is still in its slot");
    heal_all(&mut k);
    assert_eq!(dump(&k, &cn), pristine, "nothing changed");
    assert_eq!(k.cnode_delete(&cn, 1), Ok(()), "after the repair the delete works");
    k.cspace_invariants().expect("and the tree is well formed (no dangling ring link)");
}

/// **A Move whose tree edit is refused leaves NO orphan record** (review of sched_2b2d, finding 7): moving node 2 re-keys its neighbours, and its sibling node 3 reads as absent (a flipped bit not yet
/// scrubbed). The new record had already been written when the edit failed, so a complete second copy of the capability stayed in the store (and the record count was one too high). Now the call is
/// refused (`Invalid`), the source stays in its slot, the destination slot stays empty, no extra record exists, and after the repair the same Move works.
/// Planted fault `plant_move_keeps_orphan` (the refused Move leaves the new record) -> RED.
#[test]
fn a_move_whose_tree_edit_is_refused_leaves_no_orphan_record() {
    let (mut k, cn, _) = world();
    let ids_before = k.selfheal_node_ids();
    assert!(k.selfheal_inject_node_frame(nid(&k, 3), 0, 9)); // node 3 is node 2's next sibling
    assert_eq!(k.cnode_move((&cn, 6), (&cn, 1)), Err(microkernel::CsError::Invalid), "the neighbour cannot be re-keyed: the Move is refused");
    assert!(k.cnode_lookup(&cn, 1).unwrap().is_some(), "the source stays in its slot");
    assert!(k.cnode_lookup(&cn, 6).unwrap().is_none(), "the destination stays empty");
    assert_eq!(k.selfheal_node_ids(), ids_before, "and no orphan record was left behind");
    heal_all(&mut k);
    assert_eq!(k.cnode_move((&cn, 6), (&cn, 1)), Ok(()), "after the repair the Move works");
    k.cspace_invariants().expect("and the tree is well formed");
}

/// **A revoke whose root record cannot be read does NOT say `Done`** (review of sched_2b2d, finding 6): the root's record failed its check words, so it had no children to walk and the step answered
/// `Done` with every derived capability still in place. Now the call is refused (`Invalid`); after the repair the revoke runs and removes the descendants.
/// Planted fault `plant_revoke_absent_done` (an unreadable root answers Done) -> RED.
#[test]
fn a_revoke_whose_root_cannot_be_read_does_not_say_done() {
    let (mut k, cn, _) = world();
    assert!(k.selfheal_inject_node_frame(nid(&k, 1), 0, 9)); // node 1, the root of the tree with three descendants
    assert_eq!(k.cnode_revoke_step(&cn, 0, 8).err(), Some(microkernel::CsError::Invalid), "an unreadable root is refused, never Done");
    assert!(k.cnode_lookup(&cn, 1).unwrap().is_some(), "node 2 is still there");
    heal_all(&mut k);
    assert!(matches!(k.cnode_revoke_step(&cn, 0, 8), Ok(microkernel::RevokeStep::Done { .. })), "after the repair the revoke finishes");
    let d = dump(&k, &cn);
    assert!(d[1].is_none() && d[2].is_none() && d[3].is_none(), "the three descendants are gone");
}

/// A kernel whose root capability (slot 0) has FOUR children made in the order slots 4, 2, 3, 1 (so creation order and slot order differ).
fn four_children_out_of_slot_order() -> (Kernel, SealedCap) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.selfheal.cap.t2synt.microkernel.selfheal.cap.t2");
    let srv = k.spawn();
    let ut = k.create_root_untyped(8).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    for slot in [4usize, 2, 3, 1] {
        k.cnode_copy((&cn, slot), (&cn, 0), Rights::ALL).unwrap();
    }
    k.cspace_invariants().unwrap();
    (k, cn)
}

/// The ring of the children of the root (ids), walked from the parent's first child by `next`, and the same walked by `prev` from that child: `None` if either walk does not close the ring
/// after visiting every member once.
fn ring_both_ways(k: &Kernel, root: u64, members: usize) -> Option<(Vec<u64>, Vec<u64>)> {
    let (_, first, _, _) = k.selfheal_node_links(root)?;
    let (mut fwd, mut cur) = (Vec::new(), first);
    for _ in 0..members {
        fwd.push(cur);
        cur = k.selfheal_node_links(cur)?.2;
    }
    let (mut back, mut cur) = (Vec::new(), first);
    for _ in 0..members {
        back.push(cur);
        cur = k.selfheal_node_links(cur)?.3;
    }
    if cur != first || cur != *fwd.first()? {
        return None; // the ring did not close
    }
    Some((fwd, back))
}

/// **THE SIBLING RING AFTER A CONTAIN KEEPS THE SURVIVORS' ORDER AND CLOSES** (review of sched_2b2d, finding 13). The root has four children made in slot order 4, 2, 3, 1. Whichever child is broken
/// beyond repair (first, middle, last) and withdrawn by the scrubber, the root's children read in the SAME relative order as before, the ring closes walked by `next`, and walked by `prev` it is the
/// reverse of the `next` walk (no survivor is lost or doubled, and the order is not re-sorted by slot).
#[test]
fn the_sibling_ring_after_a_contain_keeps_the_survivors_order_and_closes() {
    for broken in 0..4usize {
        let (mut k, cn) = four_children_out_of_slot_order();
        let root = nid(&k, 1);
        let before = dump(&k, &cn)[0].as_ref().unwrap().children.clone();
        assert_eq!(before.len(), 4);
        let victim = before[broken];
        let victim_id = nid(&k, 2 + [4usize, 2, 3, 1].iter().position(|s| *s == victim.1).unwrap());
        assert!(k.selfheal_inject_node_frame(victim_id, 1, 3));
        assert!(k.selfheal_inject_node_frame(victim_id, 4, 6));
        heal_all(&mut k);
        let after = dump(&k, &cn)[0].as_ref().unwrap().children.clone();
        let want: Vec<_> = before.iter().copied().filter(|c| *c != victim).collect();
        assert_eq!(after, want, "broken child #{broken} (slot {}): the survivors keep their order", victim.1);
        let (fwd, back) = ring_both_ways(&k, root, 3).unwrap_or_else(|| panic!("broken child #{broken}: the ring does not close"));
        let mut rev = back.clone();
        rev[1..].reverse();
        assert_eq!(fwd, rev, "broken child #{broken}: the prev walk is the next walk backwards");
        k.cspace_invariants().expect("the tree is well formed");
    }
}

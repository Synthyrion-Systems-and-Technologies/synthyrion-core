// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A MOVED CAPABILITY TAKES A NEW ID, AND EVERY REFERENCE FOLLOWS IT** (HEAP-1 arena 2b+2d; F29-NODEID-1: an id is `[stamp | cn_idx | slot]`, so a capability that changes slot changes id).
//! The capability moved here has a parent, a younger sibling, two children and a badge. After the move: its OLD id names nothing; its parent's `first_child`, its sibling's ring words and
//! both children's `parent` words name the NEW id; the badge, rights and object are unchanged; the kernel's audit holds. (What else held a node id: the region bookkeeping, which the
//! move updates too -- exercised by `sel4_equiv`'s retyped-capability moves --, and in-flight transfer lists, which are stale by design: they name the old id, which names nothing.)
//!
//! Planted fault (cargo feature `plant_cap_move_keeps_old_ref`): the oldest child keeps naming the OLD id as its parent -> RED.
#![cfg(feature = "fault_injection")]
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Kernel, RetypeKind};

#[test]
fn a_moved_capability_takes_a_new_id_and_every_reference_follows_it() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.cap.move.ids.01synt.microkernel.cap.move.ids.01");
    let srv = k.spawn();
    let ut = k.create_root_untyped(8).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let rwg = Rights::READ.union(Rights::WRITE).union(Rights::GRANT);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rwg, 0).unwrap(); // A
    k.cnode_mint((&cn, 1), (&cn, 0), Rights::ALL, 5).unwrap(); // B, badge 5, child of A
    k.cnode_copy((&cn, 2), (&cn, 1), Rights::ALL).unwrap(); // C, child of B
    k.cnode_copy((&cn, 3), (&cn, 1), Rights::ALL).unwrap(); // D, child of B
    k.cnode_copy((&cn, 4), (&cn, 0), Rights::ALL).unwrap(); // E, younger sibling of B under A
    k.cspace_invariants().unwrap();
    let ids = k.selfheal_node_ids();
    assert_eq!(ids.len(), 5);
    let (a, b, c, d, e) = (ids[0], ids[1], ids[2], ids[3], ids[4]);
    let before = k.cnode_lookup(&cn, 1).unwrap().unwrap();
    assert_eq!(before.badge, 5);

    // the move: slot 1 -> slot 5 (B keeps its place in the tree: parent A, children C and D, older sibling of E)
    k.cnode_move((&cn, 5), (&cn, 1)).unwrap();
    k.cspace_invariants().unwrap();

    let ids2 = k.selfheal_node_ids();
    assert_eq!(ids2.len(), 5, "the capability was moved, not copied");
    let nb = *ids2.iter().find(|i| ![a, b, c, d, e].contains(i)).expect("a NEW id exists");
    assert!(nb > e, "the new id has a later stamp than every capability made before");
    assert!(!ids2.contains(&b), "the old id is gone");
    assert_eq!(k.selfheal_node_links(b), None, "the OLD id resolves to nothing");

    let (nb_parent, nb_first, nb_next, nb_prev) = k.selfheal_node_links(nb).expect("the new id reads");
    assert_eq!((nb_parent, nb_first), (a, c), "the moved capability keeps its parent and its oldest child");
    assert_eq!((nb_next, nb_prev), (e, e), "and its place in the ring of A's children: the sibling E is both next and previous in a ring of two");
    let (a_parent, a_first, _, _) = k.selfheal_node_links(a).unwrap();
    assert_eq!((a_parent, a_first), (0, nb), "the parent's first child names the NEW id");
    let (_, _, e_next, e_prev) = k.selfheal_node_links(e).unwrap();
    assert_eq!((e_next, e_prev), (nb, nb), "the sibling's ring words name the NEW id");
    for (name, child) in [("C", c), ("D", d)] {
        let (p, _, _, _) = k.selfheal_node_links(child).unwrap();
        assert_eq!(p, nb, "child {name}'s parent word names the NEW id");
    }
    let after = k.cnode_lookup(&cn, 5).unwrap().unwrap();
    assert_eq!((after.kind, after.object, after.rights, after.badge), (before.kind, before.object, before.rights, before.badge), "authority and badge are unchanged");
    assert_eq!(after.parent, Some((cn.object(), 0)));
    assert_eq!(after.children, vec![(cn.object(), 2), (cn.object(), 3)]);
    assert!(k.cnode_lookup(&cn, 1).unwrap().is_none(), "the old slot is empty");
}

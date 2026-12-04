// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The capability record's packed object-header locator through the kernel's accessors (HEAP-C unit 4): set, read, survive a record update, refuse what does not fit.
use super::*;
use synthyrion_caps::{ObjKind, Rights};

#[allow(deprecated)] // the kernel's own test boot spawn
fn world() -> (Kernel, SealedCap, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.locator.tests.1synt.microkernel.locator.tests.1");
    let srv = k.spawn();
    let ut = k.create_root_untyped(8).expect("a region");
    let cn = k.retype(&ut, crate::RetypeKind::CNode { bits: 3 }, 1).expect("a CNode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, Rights::READ.union(Rights::WRITE).union(Rights::GRANT), 0).expect("install");
    let id = k.slot(cn.object(), 0).expect("slot").expect("occupied");
    (k, cn, id)
}

/// **The locator is read and written through `cap_locator` / `cap_set_locator`, survives updates of the record, is refused when it does not fit, and a copy starts with none.**
#[test]
fn the_locator_accessors_set_read_and_survive_a_record_update() {
    let (mut k, cn, id) = world();
    assert_eq!(k.cap_locator(id), Some(0), "a new capability has no locator");
    assert!(k.cap_set_locator(id, 0xABC_DEF1_2345));
    assert_eq!(k.cap_locator(id), Some(0xABC_DEF1_2345));
    assert!(!k.cap_set_locator(id, 1u64 << framenodes::LOC_BITS), "too wide: refused, nothing changed");
    assert_eq!(k.cap_locator(id), Some(0xABC_DEF1_2345));
    // a derived copy is a new capability: no locator; the source keeps its own through a record update (the copy appends a child link to it)
    k.cnode_copy((&cn, 1), (&cn, 0), Rights::ALL).expect("copy");
    assert_eq!(k.cap_locator(id), Some(0xABC_DEF1_2345), "the source keeps its locator when a child is linked");
    let child = k.slot(cn.object(), 1).expect("slot").expect("child");
    assert_eq!(k.cap_locator(child), Some(0), "a copy starts with no locator");
    // a record that does not read answers None, and cannot be set
    assert!(k.selfheal_inject_node_frame(id, 0, 20));
    assert_eq!(k.cap_locator(id), None);
    assert!(!k.cap_set_locator(id, 5));
}

/// **R1: `made_ids_of_kind` selects exactly what the two `.filter(|m| m.kind == ..)` chains of `cs_retype_core` selected** (the same object ids, in the same order, the same count), for every mix of made kinds up to
/// the capacity, for each kind a retype partitions or backs. PLANT `plant_made_ids_drops_one` (the first match is left out): RED.
#[test]
fn made_ids_of_kind_selects_exactly_what_the_filter_did() {
    use crate::objects::{Made, MadeList, MADE_CAP};
    use synthyrion_caps::{ObjKind, Rights};
    let kinds = [ObjKind::Task, ObjKind::Memory, ObjKind::Notification];
    let mut checked = 0usize;
    // every length 0..=MADE_CAP, and for each a handful of repeating patterns of the three kinds
    for len in 0..=MADE_CAP {
        for pattern in 0..6usize {
            let mut list = MadeList::new();
            for i in 0..len {
                let k = match pattern {
                    0 => kinds[0],
                    1 => kinds[1],
                    2 => kinds[i % 3],
                    3 => kinds[(i / 2) % 3],
                    4 => kinds[(i + 1) % 3],
                    _ => kinds[2],
                };
                assert!(list.push(Made { cid: 100 + i as u64, rights: Rights::EMPTY, kind: k, object: 1000 + i as u64 * 7 }));
            }
            for kind in [ObjKind::Task, ObjKind::Memory] {
                let want: alloc::vec::Vec<u64> = list.iter().filter(|m| m.kind == kind).map(|m| m.object).collect();
                let mut out = [0u64; MADE_CAP];
                let n = super::made_ids_of_kind(&list, kind, &mut out);
                assert_eq!(&out[..n], &want[..], "len {len} pattern {pattern} kind {kind:?}: the same ids in the same order");
                checked += 1;
            }
        }
    }
    assert!(checked > 100, "{checked} mixes compared");
}

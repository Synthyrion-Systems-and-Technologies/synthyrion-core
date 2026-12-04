// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 U-B2b: the destruction link names a header by its PLACE; `dq_place_of` / `dq_id_at` are inverses on every filed header (an untyped, a frame, a CNode), and a place whose slot holds no verifying header reads as absent.
use crate::{Kernel, RetypeKind};

const SECRET: [u8; 64] = *b"synt.microkernel.dq.place.tests.1synt.microkernel.dq.place.tests";

#[test]
fn a_header_place_round_trips_to_the_same_id_for_every_filed_object() {
    let mut k = Kernel::with_secret(SECRET);
    let root = k.create_root_untyped(200).expect("region");
    k.retype(&root, RetypeKind::Frame, 5).expect("frames");
    k.retype(&root, RetypeKind::Untyped { frames: 20 }, 2).expect("untypeds");
    k.retype(&root, RetypeKind::CNode { bits: 3 }, 1).expect("a CNode");
    let ids = k.o.objs.ids(&k.spaces);
    assert!(ids.len() >= 9, "the fixture has an untyped root, frames, untypeds and a CNode: {}", ids.len());
    let mut places = alloc::collections::BTreeSet::new();
    for id in ids {
        let p = k.o.objs.dq_place_of(&k.spaces, id).unwrap_or_else(|| panic!("object {id:#x} has a header place"));
        assert_eq!(k.o.objs.dq_id_at(&k.spaces, p), Some(id), "the place of {id:#x} names it back");
        assert!(places.insert(p.raw()), "two objects never share a place");
    }
}

#[test]
fn a_place_with_no_header_reads_as_absent() {
    let k = Kernel::with_secret(SECRET);
    let p = crate::objstore::DqPlace::new(0xFFFF, 7).expect("a place");
    assert_eq!(k.o.objs.dq_id_at(&k.spaces, p), None);
}

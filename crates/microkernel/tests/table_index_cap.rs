// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! F29-MAP (ept_map_frame): the EPT / IO table index (`KernelH.tables`) is a bounded, non-allocating index, `bidx::table_capacity(frames)` = min(frames, 4096) records (every record owns one distinct arena frame).
//! A table past the capacity is REFUSED by name (`ObjError::Exhausted`), nothing is made and every earlier table keeps its frame. The default kernel's arena (65,536 frames) is clamped to 4,096.
//! Plants: `plant_f29_tables_precheck_dropped` removes the full-index pre-check (the index alone must refuse: GREEN by itself) and, together with `plant_bidx_cap_unchecked` (a full index aliases the newcomer onto
//! the last record), the 4,097th table is ACCEPTED and an earlier table's frame is lost: this test goes RED by name.
use synthyrion_caps::Rights;
use microkernel::{Kernel, ObjError, RetypeKind};

#[test]
fn the_table_index_refuses_the_table_past_its_capacity_and_keeps_every_earlier_table() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.table.idx.cap01synt.microkernel.table.idx.cap01");
    let ut = k.create_root_untyped(8000).expect("a region of 8,000 frames (a table also costs its object header)");
    let _ = Rights::READ;
    let mut caps = Vec::new();
    for i in 0..4096usize {
        let c = k.retype(&ut, RetypeKind::EptTable, 1).unwrap_or_else(|e| panic!("table {i} must fit: {e:?}")).remove(0);
        caps.push(c);
    }
    let first = k.ept_table_phys(&caps[0]).expect("the first table has a frame");
    let last = k.ept_table_phys(&caps[4095]).expect("the last table has a frame");
    let over = k.retype(&ut, RetypeKind::EptTable, 1);
    assert_eq!(over.err(), Some(ObjError::Exhausted), "the 4,097th table is refused by name");
    assert_eq!(k.ept_table_phys(&caps[0]), Some(first), "an earlier table keeps its frame after the refusal");
    assert_eq!(k.ept_table_phys(&caps[4095]), Some(last), "the newest table keeps its frame after the refusal");
    // a refusal leaves nothing behind: the untyped still has room for a frame object
    assert!(k.retype(&ut, RetypeKind::Frame, 1).is_ok(), "the refused table charged nothing");
}

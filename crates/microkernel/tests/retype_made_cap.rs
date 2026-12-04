// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 class B U-B1 (CAPACITY-FROM-BOUNDS-1): the list of objects one retype makes is a fixed `MadeList` of MAX_RETYPE entries, not a `Vec<Made>`. Host tests of the model kernel (NOT a hardware run).
//!
//! The capacity is DERIVED from `MAX_RETYPE` (`MADE_CAP == MAX_RETYPE`, pinned by a compile-time assert in objects.rs), and an overflow is refused BY NAME (`ObjError::Invalid`) before any state changes:
//!   1. exactly MAX_RETYPE objects retype and come back as MAX_RETYPE capabilities; one more is `Invalid`;
//!   2. a refused retype leaves nothing behind (the next retype gets the same objects a kernel that never saw the refused one gets);
//!   3. the full-list refusal INSIDE the retype (reached only with the test feature `probe_made_full`, which lets one object past the count check) takes back every object it made.
//! Planted fault: feature `plant_made_full_no_rollback` (implies the probe) makes the full-list refusal keep the objects it made; test 3 turns RED:
//! `cargo test -p microkernel --test retype_made_cap --features plant_made_full_no_rollback`.
#![forbid(unsafe_code)]

use microkernel::{Kernel, ObjError, RetypeKind, MAX_RETYPE};

const SECRET: [u8; 64] = *b"synt.microkernel.retype.made.capsynt.microkernel.retype.made.cap";

fn kernel() -> Kernel {
    Kernel::with_secret(SECRET)
}

#[test]
fn exactly_max_retype_objects_fit_and_one_more_is_refused_by_name() {
    let mut k = kernel();
    let root = k.create_root_untyped(1024).expect("region");
    let made = k.retype(&root, RetypeKind::Frame, MAX_RETYPE).expect("MAX_RETYPE frames");
    assert_eq!(made.len(), MAX_RETYPE, "every object of a maximal retype is returned");
    assert_eq!(k.retype(&root, RetypeKind::Frame, MAX_RETYPE + 1).err(), Some(ObjError::Invalid), "one past the bound is refused by name");
    assert_eq!(k.retype(&root, RetypeKind::Frame, 0).err(), Some(ObjError::Invalid), "zero is refused too");
}

#[test]
fn a_refused_retype_changes_nothing_the_next_retype_can_see() {
    // the over-large retype is refused (at the count check; with `probe_made_full`, inside the retype after it made MAX_RETYPE objects and took them ALL back)
    let with_refusal = frames_free_after(Some(MAX_RETYPE + 1));
    let never_refused = frames_free_after(None);
    // Every OBJECT frame comes back. What a refused retype may leave is only the HEADER SLOTS it reserved (a header slot is not given back until a revoke, as for every mid-way refusal of the all-or-nothing
    // retype): at most MAX_RETYPE slots, i.e. ceil(MAX_RETYPE / HEADERS_PER_FRAME) frames of the small region. The PLANT keeps every object, which costs the whole region (0 frames left).
    let header_slack = MAX_RETYPE.div_ceil(microkernel::HEADERS_PER_FRAME);
    assert!(with_refusal + header_slack >= never_refused, "a refused retype kept more than its header slots: {with_refusal} frames left against {never_refused} for a kernel that never saw it (at most {header_slack} header frame(s) may stay reserved; PLANT plant_made_full_no_rollback keeps its objects: RED here)");
    assert!(with_refusal <= never_refused, "a refusal cannot give back more than the region had");
}

/// How many MORE frames the untyped yields after an optionally refused over-large retype: a refusal that kept objects would have consumed some of the region.
fn frames_free_after(refused: Option<usize>) -> usize {
    let mut k = kernel();
    let root = k.create_root_untyped(40).expect("a small region, so a leak is visible");
    if let Some(r) = refused {
        assert_eq!(k.retype(&root, RetypeKind::Frame, r).err(), Some(ObjError::Invalid));
    }
    let mut n = 0usize;
    while k.retype(&root, RetypeKind::Frame, 1).is_ok() {
        n += 1;
        assert!(n <= 4096, "the region never runs out: the test would not end");
    }
    n
}

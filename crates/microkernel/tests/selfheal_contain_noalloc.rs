// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![allow(deprecated)]
#![forbid(unsafe_code)]
//! SELFHEAL-LISTFREE (F29-HEAL): containing an unrepairable capability record through the scrub step allocates NOTHING, whatever the size of its subtree, and a containment that needs
//! several steps is finished by them. Measured with the shared counting allocator `synthyrion_testalloc` (`measure`: every allocation made inside the closure).
//! The pre-rewrite function (the oracle) is measured here too and MUST allocate, so a counter that cannot count would fail this test (RED on the heap version).
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Kernel, RetypeKind};
/// The shared counting allocator (`synthyrion_testalloc`, installed once per test binary): no `unsafe` in this file.
#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

fn rwg() -> Rights {
    Rights::READ.union(Rights::WRITE).union(Rights::GRANT)
}

/// A root with a wide, deep subtree: slot 0 root; slots 1..=40 its children; slots 41..=60 children of slot 1; a chain 61..=70 below slot 41.
fn world() -> Kernel {
    let mut k = Kernel::with_secret(*b"synt.microkernel.selfheal.lfree2synt.microkernel.selfheal.lfree2");
    let srv = k.spawn();
    let ut = k.create_root_untyped(10).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 7 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    for s in 1..=40usize {
        k.cnode_copy((&cn, s), (&cn, 0), Rights::ALL).unwrap();
    }
    for s in 41..=60usize {
        k.cnode_copy((&cn, s), (&cn, 1), Rights::ALL).unwrap();
    }
    let mut parent = 41usize;
    for s in 61..=70usize {
        k.cnode_copy((&cn, s), (&cn, parent), Rights::ALL).unwrap();
        parent = s;
    }
    k.cspace_invariants().unwrap();
    k
}

fn damage(k: &mut Kernel, id: u64) {
    assert!(k.selfheal_inject_node_frame(id, 1, 3));
    assert!(k.selfheal_inject_node_frame(id, 4, 6));
}

#[test]
fn containing_a_wide_deep_subtree_through_the_scrub_step_allocates_nothing() {
    let mut k = world();
    let ids = k.selfheal_node_ids();
    assert_eq!(ids.len(), 71);
    damage(&mut k, ids[1]); // slot 1: 20 children and a chain of 10 below one of them
    let ((), counts) = synthyrion_testalloc::measure(|| {
        for _ in 0..4000 {
            k.selfheal_step(64);
            if k.selfheal_cap_passes() >= 1 && !k.selfheal_contain_running() {
                break;
            }
        }
    });
    let allocs = counts.allocs;
    assert!(!k.selfheal_contain_running(), "the containment finished across the steps (never dropped)");
    // slot 1 and its 20 + 10 descendants are gone, the other 40 survive
    assert_eq!(k.selfheal_node_ids().len(), 71 - 31, "the subtree of slot 1 is withdrawn and nothing else");
    k.cspace_invariants().unwrap();
    assert_eq!(allocs, 0, "allocations made by the scrub step while it contained a subtree of 31 records");
}

#[test]
fn the_counter_can_count_the_heap_version_allocates() {
    // the control: the pre-rewrite version builds lists, so the same containment through it must be seen allocating
    let mut k = world();
    let ids = k.selfheal_node_ids();
    damage(&mut k, ids[1]);
    let (ok, counts) = synthyrion_testalloc::measure(|| k.selfheal_contain_node_oracle(ids[1]));
    assert!(ok);
    let allocs = counts.allocs;
    assert!(allocs > 0, "the oracle allocates (a counter that never counts proves nothing): {allocs}");
}

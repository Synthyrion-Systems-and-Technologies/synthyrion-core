// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DESTROY-HEAP-1 kind B (U-B3): the four frame lists of a space's disposal have a derived capacity, and a tree that does not fit REFUSES by name.** Each list holds one place per distinct arena frame
//! (`microkernel::framelist`); a disposal whose tree is larger than the lists counts a kernel fault (`object_memory_faults`) and never truncates silently. Planted fault: `plant_framelist_cap_unchecked`
//! (a full list overwrites its last place instead of refusing) turns the refusal test RED.
//!
//! `cargo test -p microkernel --test framelist_cap [--features plant_framelist_cap_unchecked]`
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{Kernel, RetypeKind};

const SECRET: [u8; 64] = *b"synt.microkernel.framelistcap.01synt.microkernel.framelistcap.01";
const BOX: u64 = 0xC000_0000;
/// Frames mapped in the box: three distinct 2 MiB regions, so the tree has several tables and several leaf frames.
const MAPPED: usize = 6;

/// A kernel with a placed box whose tree maps `MAPPED` frames, and the box's root.
fn kernel_with_box() -> (Kernel, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(SECRET);
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let ut = k.create_root_untyped(32).expect("region");
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, BOX), Ok(true));
    let f = k.retype(&ut, RetypeKind::Frame, MAPPED).expect("frames");
    let at = [0x40_0000u64, 0x40_1000, 0x80_0000, 0x80_1000, 0xC0_0000, 0xC0_1000];
    for (i, a) in at.iter().enumerate() {
        assert_eq!(k.map_frame(t, &f[i], *a, true, false, None), Ok(()), "map {i}");
    }
    assert!(k.has_address_space(BOX));
    (k, sb)
}

/// The capacity is DERIVED from the arena (one place per arena frame, never more than `MEM_MAX_FRAMES`), is the same for every list, and a disposal of a tree that fits it counts no fault.
#[test]
fn the_disposal_lists_hold_one_place_per_arena_frame_and_a_fitting_tree_counts_no_fault() {
    let (mut k, sb) = kernel_with_box();
    let cap = k.disposal_list_capacity();
    assert_eq!(cap, microkernel::DEFAULT_MODEL_ARENA_FRAMES.min(microkernel::MEM_MAX_FRAMES as usize), "one place per frame of the default arena");
    assert!(cap > MAPPED, "the tree is far smaller than the arena");
    let faults = k.object_memory_faults();
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true));
    assert_eq!(k.object_memory_faults(), faults, "a tree that fits its lists counts no fault");
    assert!(!k.has_address_space(BOX));
}

/// A tree larger than the lists REFUSES by name: the kernel counts a fault. With the exact leaf count of room the lists still refuse the tables (they need more places than the leaves), and with ample room
/// nothing is refused: the same disposal, three capacities.
#[test]
fn a_tree_larger_than_the_lists_refuses_by_name_and_a_tree_that_fits_does_not() {
    // too small for the six leaf frames
    let (mut k, sb) = kernel_with_box();
    k.set_disposal_list_capacity(MAPPED - 1);
    let faults = k.object_memory_faults();
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true), "the disposal still completes what it can");
    assert!(k.object_memory_faults() > faults, "a list that did not fit counted a fault: a refusal by name, not a silent truncation");

    // one place in the lists: refused
    let (mut k, sb) = kernel_with_box();
    k.set_disposal_list_capacity(1);
    let faults = k.object_memory_faults();
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true));
    assert!(k.object_memory_faults() > faults, "one place is refused too");

    // room for every list: no fault (the control: the refusals above are about the lists, not about the disposal)
    let (mut k, sb) = kernel_with_box();
    k.set_disposal_list_capacity(64);
    let faults = k.object_memory_faults();
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true));
    assert_eq!(k.object_memory_faults(), faults, "a tree that fits counts no fault");
}

/// The lists are REUSED: two boxes disposed in a row, the second with the same lists, both clean (a list left dirty by the first would be read as part of the second).
#[test]
fn the_lists_are_reused_and_start_empty_every_disposal() {
    let (mut k, sb) = kernel_with_box();
    k.set_disposal_list_capacity(64);
    let faults = k.object_memory_faults();
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true));
    // a second box in the same kernel
    let sp = k.sealed_spawn_cap(Rights::WRITE);
    let ut = k.create_root_untyped(16).expect("region");
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    let other = 0xD000_0000u64;
    assert_eq!(k.place_authorized(&sb, t, other), Ok(true));
    let f = k.retype(&ut, RetypeKind::Frame, 2).expect("frames");
    assert_eq!(k.map_frame(t, &f[0], 0x40_0000, true, false, None), Ok(()));
    assert_eq!(k.map_frame(t, &f[1], 0x80_0000, true, false, None), Ok(()));
    assert_eq!(k.dispose_authorized(&sb, other), Ok(true));
    assert_eq!(k.object_memory_faults(), faults, "the second disposal found the lists empty and fitted them");
}

/// **THE LARGEST TREE THE ARENA ALLOWS** (the invariant of `framelist.rs`, I1-I3): a small arena is filled with frames mapped into ONE box until nothing more can be mapped, so the tree uses (nearly) every frame
/// the arena has as a leaf, a table or a sidecar. A device frame is REFUSED as a leaf (I2), so it cannot add a leaf the lists have no place for. The disposal completes with ZERO faults at the capacity the kernel
/// derived (one place per arena frame), and the arena's frames come back.
#[test]
fn the_largest_tree_the_arena_allows_disposes_with_zero_faults() {
    const ARENA: usize = 1024;
    const DEVICE_FRAMES: usize = 16;
    let mut k = Kernel::with_secret_and_arena(SECRET, ARENA);
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let free0 = k.frames_free();
    // take most of the arena as one region, keeping a margin for the tree's own tables and sidecars (two frames per table)
    let ut = k.create_root_untyped(free0.saturating_sub(48)).expect("a region");
    // a device region (a boot-time act; its headers live in the root region's top frames, so the root exists first)
    let dev = k.create_device_untyped(0xFEE0_0000, DEVICE_FRAMES).expect("a device region (boot time)");
    // one place per arena frame, whatever device regions the boot marked
    assert_eq!(k.disposal_list_capacity(), ARENA, "one place per arena frame (a device region adds none: a device frame is never a leaf of a task's tree)");
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, BOX), Ok(true));
    let mut leaves = 0usize;
    let mut va = 0x40_0000u64;
    'fill: loop {
        let Ok(batch) = k.retype(&ut, RetypeKind::Frame, 16) else { break };
        for f in &batch {
            if k.map_frame(t, f, va, true, false, None).is_err() {
                break 'fill;
            }
            leaves += 1;
            va += 0x1000;
        }
    }
    // I2: a device frame is REFUSED as a leaf of a task's tree, so it can add nothing to the leaf list
    let dframes = k.retype(&dev, RetypeKind::Frame, DEVICE_FRAMES).expect("device frames");
    for f in &dframes {
        assert_eq!(k.map_frame(t, f, va, true, false, None), Err(microkernel::MapError::Denied), "a device frame is never mapped into a task's page table");
    }
    assert!(leaves >= ARENA / 2, "the tree is large: {leaves} leaves in an arena of {ARENA} frames");
    assert!(k.has_address_space(BOX));
    let faults = k.object_memory_faults();
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true));
    assert_eq!(k.object_memory_faults(), faults, "the largest tree fits the lists: ZERO faults (the refusal is unreachable)");
    assert!(!k.has_address_space(BOX));
    eprintln!("LARGEST-TREE: {leaves} leaf frames in an arena of {ARENA}; free frames {free0} before, {} after", k.frames_free());
}

/// **EVERY EXIT OF A DISPOSAL PUTS THE LISTS BACK** (`dispose_inner` takes the lists and restores them ONCE, after the one call of `dispose_with`; with `ManuallyDrop` nothing else would): (1a) the early exit of a root
/// with NO tree, (1b) a disposal that finds the lists TAKEN (refused BEFORE any state change: the tree is still there, a fault is counted), (1c) the backstop (lists too small: the disposal completes, a fault is counted) --
/// after each the lists are the same lists (their capacity reads back), and (2) a normal disposal afterwards succeeds with zero faults. Planted fault `plant_dispose_skips_list_restore` (an early exit does not put the
/// lists back) turns this RED.
#[test]
fn every_exit_path_of_a_disposal_puts_the_lists_back_and_the_next_disposal_succeeds() {
    let (mut k, sb) = kernel_with_box();
    k.set_disposal_list_capacity(64); // a capacity this test can recognise
    let cap = k.disposal_list_capacity();
    assert_eq!(cap, 64);
    let sp = k.sealed_spawn_cap(Rights::WRITE);

    // (1a) the early exit: a root that never mapped anything has no tree
    let t_bare = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    let bare = 0xD000_0000u64;
    assert_eq!(k.place_authorized(&sb, t_bare, bare), Ok(true));
    assert!(!k.has_address_space(bare));
    assert_eq!(k.dispose_authorized(&sb, bare), Ok(false), "no tree: the early exit");
    assert_eq!(k.disposal_list_capacity(), cap, "(1a) the early exit put the lists back");

    // (1b) the lists are TAKEN: refused before any state change
    assert!(k.take_disposal_lists());
    assert_eq!(k.disposal_list_capacity(), 0, "the lists are gone");
    let (faults, records) = (k.object_memory_faults(), k.address_space_records());
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(false), "(1b) refused");
    assert!(k.has_address_space(BOX), "(1b) refused BEFORE any state change: the tree is still there");
    assert_eq!(k.address_space_records(), records, "(1b) no record moved");
    assert!(k.object_memory_faults() > faults, "(1b) a counted fault");
    k.set_disposal_list_capacity(2); // give lists back: too small for the tree

    // (1c) the backstop: lists too small for the tree: the disposal completes, a fault is counted, the lists are put back
    let faults = k.object_memory_faults();
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true));
    assert!(k.object_memory_faults() > faults, "(1c) the backstop counted a fault");
    assert_eq!(k.disposal_list_capacity(), 2, "(1c) the same lists were put back");

    // (2) a normal disposal afterwards succeeds with the lists intact
    k.set_disposal_list_capacity(64);
    let ut = k.create_root_untyped(16).expect("region");
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    let other = 0xD100_0000u64;
    assert_eq!(k.place_authorized(&sb, t, other), Ok(true));
    let f = k.retype(&ut, RetypeKind::Frame, 2).expect("frames");
    assert_eq!(k.map_frame(t, &f[0], 0x40_0000, true, false, None), Ok(()));
    assert_eq!(k.map_frame(t, &f[1], 0x80_0000, true, false, None), Ok(()));
    let faults = k.object_memory_faults();
    assert_eq!(k.dispose_authorized(&sb, other), Ok(true), "(2) the next disposal succeeds");
    assert_eq!(k.object_memory_faults(), faults, "(2) with zero faults");
    assert_eq!(k.disposal_list_capacity(), 64, "(2) and the lists are intact");
}

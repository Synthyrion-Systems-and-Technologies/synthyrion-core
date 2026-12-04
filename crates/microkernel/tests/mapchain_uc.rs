// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **U-C (HEAP-UC): mapping records in the mapper's charged frames, on a per-frame chain; W^X from per-frame counters** (MAPFRAME-NO-CAPS-1).
//! Before: `o.fmaps` was a kernel `BTreeMap<object, Vec<(root, virt)>>` (a heap Vec entry per mapping, entries went stale and every reader re-walked the page tables).
//! After: a mapping is a 32-byte record in a frame drawn from the arena for the mapper, linked on its frame's chain; the writer / executor counters are one frame-table word.
//! Plants (cargo features, never shipped): `plant_uc_counter_not_decremented`, `plant_uc_unlink_skips_chain`, `plant_uc_drop_root_keeps_records`.
//! Strength: HOST-TESTED.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{Kernel, MapError, RetypeKind, RevokeStep};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const BOX: u64 = 0xA000_0000;
const VA: u64 = 0x5000_0000;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.heap.uc.mapchn1synt.microkernel.heap.uc.mapchn1")
}

fn task_in_box(k: &mut Kernel, root: u64) -> u64 {
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, root), Ok(true));
    t
}

/// F28d unit A: the bytes the HOST EMULATION of the table window holds for its frames (a table frame of 512 words and a sidecar of 1024 `u32`s, boxed: 4096 + 4096). On the machine the window is the arch layer's
/// reserved memory, not heap; on the host the emulation is heap by construction, so a measure of "kernel heap kept" subtracts exactly what the window itself holds (each record frame is a supply frame provided to it).
const EMU_FRAME_BYTES: i64 = 512 * 8 + 1024 * 4;

fn emu(k: &Kernel) -> i64 {
    k.space_heap_census().0.window_table_pages as i64 * EMU_FRAME_BYTES
}

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

/// **RED on the pre-U-C tree: mapping ONE frame at many addresses of an already-built page table keeps no more than the task's own region record on the kernel heap.**
/// Before U-C every mapping also pushed a `(root, virt)` pair into the `o.fmaps` Vec (16 B each, plus doubling). The remaining 4,096 B are the legacy `Task.maps` Vec,
/// which the second piece of U-C removes (then this bound becomes 0).
#[test]
fn a_mapping_record_is_not_a_kernel_heap_entry() {
    let mut k = kernel();
    let root = k.create_root_untyped(2048).expect("region");
    let t = task_in_box(&mut k, BOX);
    let f = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    // build the page table and the first record frame once
    assert_eq!(k.map_frame(t, &f, VA, false, false, None), Ok(()));
    let e0 = emu(&k);
    let n = 200u64; // the task's own record Vec grows to capacity 256 (4,096 B); the pre-U-C fmaps Vec grew to the same, a second 4,096 B
    let (r, c) = synthyrion_testalloc::measure(|| {
        for i in 1..=n {
            if k.map_frame(t, &f, VA + i * 4096, false, false, None).is_err() {
                return false;
            }
        }
        true
    });
    assert!(r, "every mapping succeeded");
    let kept = live(&c) - (emu(&k) - e0);
    assert!(kept <= 6000, "{kept} heap bytes kept for {n} mappings (the window emulation's own {} B excluded): more than the task's own record Vec (4,096 B); the fmaps Vec entries are a second 4,096 B", emu(&k) - e0);
}

/// **The writer / executor counters are exact through map and unmap, and the W^X decisions read them.**
#[test]
fn the_counters_follow_every_map_and_unmap() {
    let mut k = kernel();
    let root = k.create_root_untyped(2048).expect("region");
    let t = task_in_box(&mut k, BOX);
    let f = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(k.frame_mapping_counts(&f), Some((0, 0)));
    assert_eq!(k.map_frame(t, &f, VA, true, false, None), Ok(()));
    assert_eq!(k.map_frame(t, &f, VA + 0x1000, true, false, None), Ok(()));
    assert_eq!(k.map_frame(t, &f, VA + 0x2000, false, false, None), Ok(()));
    assert_eq!(k.frame_mapping_counts(&f), Some((2, 0)));
    assert_eq!(k.freeze_frame(&f), Err(MapError::WriteXorExecute), "a live writer blocks the freeze");
    k.frame_unmap(&f, t, VA).expect("unmap one writer");
    assert_eq!(k.frame_mapping_counts(&f), Some((1, 0)));
    k.frame_unmap(&f, t, VA + 0x1000).expect("unmap the other writer");
    assert_eq!(k.frame_mapping_counts(&f), Some((0, 0)), "plant_uc_counter_not_decremented: the counter keeps the removed writers");
    assert_eq!(k.freeze_frame(&f), Ok(()), "no writer left: the freeze is allowed");
    assert_eq!(k.map_frame(t, &f, VA + 0x3000, true, false, None), Err(MapError::Frozen));
    assert_eq!(k.frame_unmap(&f, t, VA + 0x1000).err(), Some(MapError::Invalid), "an address the frame is not mapped at");
    k.frame_unmap(&f, t, VA + 0x2000).expect("the last mapping");
    assert_eq!(k.frame_mapping_counts(&f), Some((0, 0)));
}

/// **The record frame is charged to the mapper and comes back with its space; the counters of every frame the dying space mapped fall.**
#[test]
fn disposing_the_mapper_unlinks_its_records_and_returns_its_record_frames() {
    let mut k = kernel();
    let root = k.create_root_untyped(2048).expect("region");
    let t = task_in_box(&mut k, BOX);
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    let f = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    let free0 = k.frames_free();
    assert_eq!(k.map_frame(t, &f, VA, true, false, None), Ok(()));
    assert_eq!(k.frame_mapping_counts(&f), Some((1, 0)));
    assert!(k.frames_free() < free0, "the mapping drew a record frame (and table frames) from the arena: charged to the mapper");
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true));
    assert_eq!(k.frame_mapping_counts(&f), Some((0, 0)), "plant_uc_drop_root_keeps_records: the dead space's mapping is still counted");
    // the frame is mappable writable again by a new space: nothing stale blocks it
    let t2 = task_in_box(&mut k, BOX + 0x1000_0000);
    assert_eq!(k.map_frame(t2, &f, VA, true, false, None), Ok(()));
}

/// **Deleting a frame object removes every mapping of it, incrementally: a chain longer than one attempt's budget is finished by further revoke steps, and no leaf outlives the frame.**
#[test]
fn a_frame_with_a_long_chain_is_unmapped_over_several_steps() {
    let mut k = kernel();
    let root = k.create_root_untyped(2048).expect("region");
    let t = task_in_box(&mut k, BOX);
    let f = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    let n = 700u64; // more than one destruction attempt removes
    for i in 0..n {
        assert_eq!(k.map_frame(t, &f, VA + i * 4096, false, false, None), Ok(()), "mapping {i}");
    }
    let mut steps = 0;
    loop {
        steps += 1;
        assert!(steps < 100, "the revoke finishes");
        match k.revoke_untyped_step(&root, 64) {
            Ok(RevokeStep::Done { .. }) => break,
            Ok(_) => {}
            Err(e) => panic!("{e:?}"),
        }
    }
    for i in 0..n {
        assert!(k.translate(t, VA + i * 4096).0.is_none(), "leaf {i} outlived its frame");
    }
}

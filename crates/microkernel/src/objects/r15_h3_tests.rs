// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **R15-H3: the non-allocating walks that replaced `ObjMap::ids` + adaptors on the gate's paths, each held to the old formula over a populated kernel.**
//!   * `next_id_after_lists_what_ids_lists`            -- `ObjMap::next_id_after` walked from `None` is `ObjMap::ids`, in the same order;
//!   * `retyped_task_filed_is_the_old_ids_any`         -- `Kernel::is_retyped_task` is the old `ids().into_iter().any(..)` for every task id (and an unknown one);
//!   * `frame_id_at_phys_is_the_old_ids_scan`          -- `Kernel::frame_obj_by_phys` is the old ascending `ids()` scan for every frame's address and for addresses that name none;
//!   * `sidecar_room_one_is_sidecar_room_of_a_list_of_one` -- the single-frame form equals the general form for every header id and for an id that names nothing;
//!   * `live_partitions_differ_is_the_old_set_length`  -- the one-pass question equals the old `BTreeSet` built by `live_partitions`.
use super::objtab::RECOVER_MAX;
use super::*;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.r15h3.walks.001synt.microkernel.r15h3.walks.001")
}

/// A kernel with a root, a sub-region of frames, one retyped task and some notifications.
fn populated() -> (Kernel, Vec<u64>) {
    let mut k = kernel();
    let root = k.create_root_untyped(512).expect("a root");
    let sub = k.retype(&root, RetypeKind::Untyped { frames: 64 }, 1).expect("a sub-region")[0];
    let mut frames = Vec::new();
    for _ in 0..40 {
        frames.push(k.retype(&sub, RetypeKind::Frame, 1).expect("a frame")[0].object());
    }
    k.retype(&sub, RetypeKind::Notification, 1).expect("a notification");
    let tut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * 2, 2).expect("a region for a task object");
    let task = k.retype(&tut, RetypeKind::Task, 1).expect("a task")[0];
    let tid = k.retyped_task_id(&task).expect("a task id");
    let mut v = vec![tid];
    v.extend(frames);
    (k, v)
}

#[test]
fn next_id_after_lists_what_ids_lists() {
    let (k, _) = populated();
    let want = k.o.objs.ids(&k.spaces);
    assert!(want.len() > 40);
    let mut got = Vec::new();
    let mut at = None;
    while let Some(id) = k.o.objs.next_id_after(&k.spaces, at) {
        got.push(id);
        at = Some(id);
        assert!(got.len() <= want.len() + 1, "the walk must end");
    }
    assert_eq!(got, want, "the same ids in the same ascending order");
    assert_eq!(k.o.objs.next_id_after(&k.spaces, Some(u64::MAX)), None);
}

#[test]
fn retyped_task_filed_is_the_old_ids_any() {
    let (k, v) = populated();
    let tid = v[0];
    for probe in [tid, tid + 1, 0, u64::MAX, tid.wrapping_add(1000)] {
        let old = k.o.objs.ids(&k.spaces).into_iter().any(|id| k.o.objs.get(&k.spaces, &id).is_some_and(|x| !x.dead && matches!(x.payload, Payload::Task(t) if t == probe)));
        assert_eq!(k.is_retyped_task(probe), old, "task {probe}");
    }
    assert!(k.is_retyped_task(tid), "the retyped task is found");
    assert!(!k.is_retyped_task(u64::MAX));
}

#[test]
fn frame_id_at_phys_is_the_old_ids_scan() {
    let (k, v) = populated();
    let old = |phys: u64| -> Option<u64> {
        for id in k.o.objs.ids(&k.spaces) {
            let Some(o) = k.o.objs.get(&k.spaces, &id) else { continue };
            if o.dead || o.is_untyped || o.cnode || !matches!(o.payload, Payload::None | Payload::BigFrame(_)) {
                continue;
            }
            if FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE)) == phys {
                return Some(id);
            }
        }
        None
    };
    let mut hits = 0;
    for id in v.iter().skip(1) {
        let o = k.o.objs.get(&k.spaces, id).expect("a frame");
        let phys = FRAME_ARENA_BASE + (o.first as u64) * FRAME_SIZE;
        assert_eq!(k.frame_obj_by_phys(phys), old(phys));
        assert_eq!(k.frame_obj_by_phys(phys), Some(*id), "the frame names itself");
        hits += 1;
        assert_eq!(k.frame_obj_by_phys(phys + 8), old(phys + 8));
    }
    assert_eq!(hits, 40);
    assert_eq!(k.frame_obj_by_phys(0), None);
    assert_eq!(k.frame_obj_by_phys(u64::MAX), None);
}

#[test]
fn sidecar_room_one_is_sidecar_room_of_a_list_of_one() {
    let (mut k, _) = populated();
    for id in k.o.objs.ids(&k.spaces).into_iter().chain([0u64, 0xdead_beef, u64::MAX]) {
        assert_eq!(k.sidecar_room_one(id), k.sidecar_room(&[id]), "header {id:#x}");
    }
    // an untyped with no free frame left: fill a small region with frames, then ask again
    let ut = k.create_root_untyped(8).expect("a small region");
    let mut made = Vec::new();
    while let Ok(c) = k.retype(&ut, RetypeKind::Frame, 1) {
        made.push(c[0].object());
    }
    assert!(!made.is_empty());
    for id in k.o.objs.ids(&k.spaces) {
        assert_eq!(k.sidecar_room_one(id), k.sidecar_room(&[id]), "after the fill, header {id:#x}");
    }
    for id in &made {
        assert!(!k.sidecar_room_one(*id), "a full region has no room for a sidecar");
    }
}

#[test]
fn live_partitions_differ_is_the_old_set_length() {
    let (k, _) = populated();
    let old = || -> BTreeSet<u64> {
        k.tasks
            .values()
            .filter(|t| !t.core(&k.spaces.obj_ram).awaiting_placement)
            .map(|t| t.x(&k.spaces.obj_ram).sched_partition.unwrap_or(if t.core(&k.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&k.spaces.obj_ram).aspace_root }))
            .collect()
    };
    let none = old().len() > 1;
    assert_eq!(k.live_partitions_differ(None), none);
    for j in [KERNEL_ASPACE_ROOT, 1, 77, 1 << 40] {
        let mut s = old();
        s.insert(j);
        assert_eq!(k.live_partitions_differ(Some(j)), s.len() > 1, "joining {j}");
    }
}

/// Flip three words of the header slot of `id` (a parity word repairs one word, not three), so the slot no longer verifies.
fn damage_header(k: &mut Kernel, id: u64) {
    use crate::objhdr::{loc_frame, loc_slot, HdrMem};
    let loc = k.o.objs.header_loc(&k.spaces, id).expect("a filed header");
    let base = loc_frame(loc) + loc_slot(loc) * 256;
    for w in 3..6u64 {
        let v = HdrMem::rd(&k.spaces.obj_ram, base + w * 8).expect("a header word");
        assert!(HdrMem::wr(&mut k.spaces.obj_ram, base + w * 8, v ^ 0x5A5A_0F0F_3C3C_A5A5));
    }
    assert!(k.o.objs.get(&k.spaces, &id).is_none(), "the damaged header no longer reads");
}

/// **A DAMAGED SLOT MET BY THE WALKS IS COUNTED IN THE HEADER-FAULT COUNTER** (it feeds self-heal detection), on BOTH rewritten paths, as the `ids()` + `get` path it replaces counted it.
/// PLANT `plant_h3_walk_skips_damaged` (microkernel feature): the walks skip a slot that does not verify, so nothing is counted -> RED.
#[test]
fn a_damaged_slot_is_counted_by_both_walks_as_the_ids_get_path_counted_it() {
    let (mut k, v) = populated();
    damage_header(&mut k, v[5]);
    // the old formulas (an unknown task / an address no frame has: both walk every id)
    let f0 = k.selfheal_obj_read_faults();
    let _ = k.o.objs.ids(&k.spaces).into_iter().any(|id| k.o.objs.get(&k.spaces, &id).is_some_and(|x| !x.dead && matches!(x.payload, Payload::Task(t) if t == u64::MAX)));
    let old_task = k.selfheal_obj_read_faults() - f0;
    assert!(old_task > 0, "the old path counts the damaged slot");
    let f1 = k.selfheal_obj_read_faults();
    assert!(!k.is_retyped_task(u64::MAX));
    let new_task = k.selfheal_obj_read_faults() - f1;
    assert_eq!(new_task, old_task, "is_retyped_task counts the damaged slot as the old path did");
    let f2 = k.selfheal_obj_read_faults();
    for id in k.o.objs.ids(&k.spaces) {
        let _ = k.o.objs.get(&k.spaces, &id);
    }
    let old_frame = k.selfheal_obj_read_faults() - f2;
    let f3 = k.selfheal_obj_read_faults();
    assert_eq!(k.frame_obj_by_phys(u64::MAX), None);
    let new_frame = k.selfheal_obj_read_faults() - f3;
    assert!(old_frame > 0);
    assert_eq!(new_frame, old_frame, "frame_obj_by_phys counts the damaged slot as the old path did");
}

/// Wreck the WHOLE header slot of `id` (every word), so neither the stored id nor the id word names it: only a table walk can.
fn wreck_header(k: &mut Kernel, id: u64) {
    use crate::objhdr::{loc_frame, loc_slot, HdrMem};
    let loc = k.o.objs.header_loc(&k.spaces, id).expect("a filed header");
    let base = loc_frame(loc) + loc_slot(loc) * 256;
    for w in 0..32u64 {
        let v = HdrMem::rd(&k.spaces.obj_ram, base + w * 8).unwrap_or(0);
        let _ = HdrMem::wr(&mut k.spaces.obj_ram, base + w * 8, v ^ 0x5A5A_0F0F_3C3C_A5A5 ^ w);
    }
}

/// **EXACT FOR AT MOST RECOVER_MAX UNNAMEABLE SLOTS, FAIL-CLOSED ABOVE, NEVER WRONG** (RING-ONE-HEAVY-1, coordinator ruling 2026-12-01). With more than RECOVER_MAX slots only a walk can name, `frame_obj_by_phys`
/// answers NONE (no frame object is claimed from a scan that is not certain), every unnameable slot is counted in the header-fault counter, and `is_retyped_task` still finds an intact task and refuses a
/// task that is not there. Planted faults: `plant_r15_recover_partial` (the partial answer is returned) and `plant_r15_recover_uncounted` (the slots past the cap are not counted) -> RED.
#[test]
fn more_than_recover_max_unnameable_slots_fail_closed_and_are_all_counted() {
    let (mut k, v) = populated();
    let intact_phys = {
        // the frame object that stays intact: its address must be found while the scan is exact
        let id = v[v.len() - 1];
        let o = k.o.objs.get(&k.spaces, &id).expect("frame");
        FRAME_ARENA_BASE + (o.first as u64) * FRAME_SIZE
    };
    assert_eq!(k.frame_obj_by_phys(intact_phys), Some(v[v.len() - 1]), "control: an intact kernel finds it");
    // wreck RECOVER_MAX + 2 other frame headers
    let wrecked: Vec<u64> = v[1..1 + RECOVER_MAX + 2].to_vec();
    for id in &wrecked {
        wreck_header(&mut k, *id);
    }
    let f0 = k.selfheal_obj_read_faults();
    assert_eq!(k.frame_obj_by_phys(intact_phys), None, "more than RECOVER_MAX unnameable slots: fail-closed, never a possibly wrong id");
    let delta = k.selfheal_obj_read_faults() - f0;
    // EXACT: 6 wrecked slots, RECOVER_MAX = 4 deferred for the walk, so 6 - 4 = 2 are counted at once (the cap rule) and of the 4 deferred ones exactly 1 is named by a neighbour's links, so
    // its `get` fails and counts 1; the other 3 are named by nothing and, as in the old `ids()` + `get` path, are not counted. 2 + 1 = 3. An over-count or a double count convicts.
    assert_eq!(delta, 3, "the fault count of the fail-closed frame scan");
    let f1 = k.selfheal_obj_read_faults();
    assert!(k.is_retyped_task(v[0]), "an intact task is still found: a positive answer is certain");
    let d1 = k.selfheal_obj_read_faults() - f1;
    let f2 = k.selfheal_obj_read_faults();
    assert!(!k.is_retyped_task(u64::MAX), "an absent task is refused");
    let d2 = k.selfheal_obj_read_faults() - f2;
    assert_eq!((d1, d2), (3, 3), "each task scan counts the same 3 as the frame scan: no double count, no miss");
}

/// With RECOVER_MAX unnameable slots or fewer the scans stay exact: the smallest frame id is still returned.
#[test]
fn recover_max_or_fewer_unnameable_slots_stay_exact() {
    let (mut k, v) = populated();
    let last = v[v.len() - 1];
    let phys = FRAME_ARENA_BASE + (k.o.objs.get(&k.spaces, &last).expect("frame").first as u64) * FRAME_SIZE;
    for id in &v[1..1 + RECOVER_MAX] {
        wreck_header(&mut k, *id);
    }
    assert_eq!(k.frame_obj_by_phys(phys), Some(last), "exact with RECOVER_MAX unnameable slots");
    assert!(k.is_retyped_task(v[0]));
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **ROOT-RECLAIM-1: an address space belongs to its capability, never to its threads** (seL4's model), and the root table gets its slot back when the PML4 object dies. Each test names the cargo feature (a
//! PLANT, never shipped) that turns it RED: `cargo test -p microkernel --test root_reclaim --features <plant>`.
//!
//! * A CHARGED tree is accounted to the cap holder's untyped: its last task dying does NOT release it (by design: the holder may place nothing new into it, but the tree is the holder's resource); deleting the
//!   PML4 object frees the root's slot, and a new birth succeeds. Repeated 2x the capacity: births never refuse.
//! * No root record exists without its own frame: after every path that creates a root, the root table holds no orphan record.
#![forbid(unsafe_code)]

use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use synthyrion_caps::Rights;
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, UserMem, KERNEL_ASPACE_ROOT, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, SLOT_SCHEDULE, SLOT_SPAWN};

const BUF: u64 = 0x1000;
struct Mem(Vec<u8>);
impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(o) = addr.checked_sub(BUF).map(|v| v as usize) else { return false };
        match self.0.get(o..o + out.len()) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}

const D: u64 = 6;
const TASK_SLOT: u64 = 20;
const PML4: u64 = 30;
const SECRET: [u8; 64] = *b"synt.microkernel.rootreclaim.001synt.microkernel.rootreclaim.001";
/// 16 usable frames for at most 16 objects, plus the header frames the cost function names (the F24 tests' region size)
const UNTYPED_FRAMES: usize = microkernel::region_frames_for(16, 16 + 1);

struct World {
    k: Kernel,
    root: u64,
    mem: Mem,
    /// the booted root's untyped capabilities (sealed), to read the free frames of the two regions
    ut: Vec<synthyrion_capauth::SealedCap>,
}

/// The free frames of the two regions and of the whole arena: what a reclaim must give back exactly.
fn free(w: &World) -> (usize, usize, usize) {
    (w.k.untyped_free_frames(&w.ut[0]).expect("region 0"), w.k.untyped_free_frames(&w.ut[1]).expect("region 1"), w.k.frames_free())
}

fn call(w: &mut World, selector: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(w.root, GateCall { selector, cptr, depth: D, args }, &mut w.mem);
    (r.status, r.value)
}

/// A booted root over an arena of `frames` model frames, with the partition schedule installed for the child's root (the first placement is the one that names it).
fn world(frames: usize) -> (World, u64) {
    let mut k = Kernel::with_secret_and_arena(SECRET, frames);
    let rt = k.boot_root_task(&[UNTYPED_FRAMES, UNTYPED_FRAMES], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let mut w = World { k, root: rt.info.root_task, mem: Mem(Vec::new()), ut: rt.untyped.clone() };
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(&mut w, 48, un, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]).0, st::OK);
    assert_eq!(call(&mut w, 48, un + 1, [0, 1, SLOT_ROOT_CNODE as u64, PML4]).0, st::OK);
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK);
    let (s, hint) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED, "armed with no schedule");
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(&mut w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    let (s, root) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!((s, root), (st::OK, hint), "the first space is placed");
    (w, hint)
}

/// Revoke the whole region `which` (0 = the child task's, 1 = the PML4's): every object made from it dies.
fn revoke_region(w: &mut World, which: u64) {
    let un = (SLOT_FIRST_UNTYPED as u64 + which, D as u8);
    for _ in 0..64 {
        match w.k.cs_revoke_step(w.root, un, 64) {
            Ok(microkernel::RevokeStep::Done { .. }) => return,
            Ok(_) => {}
            Err(e) => panic!("revoke refused: {e:?}"),
        }
    }
    panic!("the revoke did not finish");
}

/// One more space: a task and a PML4 object retyped again, spawned, placed (row 142). The PML4 lands at a frame the allocator chooses, so its root may differ from the last cycle's; the partition schedule
/// (armed once a placement is refused for want of one) is told the new root. Returns the new space's root.
fn place_again(w: &mut World) -> u64 {
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(w, 48, un, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]).0, st::OK);
    assert_eq!(call(w, 48, un + 1, [0, 1, SLOT_ROOT_CNODE as u64, PML4]).0, st::OK);
    assert_eq!(call(w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK);
    let (s, hint) = call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    if s == st::OK {
        return hint;
    }
    assert_eq!(s, st::DENIED, "a placement is refused only for want of a partition schedule naming its root");
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    let (s, root) = call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!((s, root), (st::OK, hint), "the birth after the reclaim is accepted");
    root
}

/// **ROOT-RECLAIM-1: a charged space outlives its last task and dies with its PML4 object, and its root-table slot comes back.** One cycle: a space is placed; its last task is killed (the tree STAYS, by
/// design: the tree is the cap holder's resource, accounted to its untyped); the PML4 object is deleted (the region it was retyped from is revoked): the root's slot is freed and the same birth succeeds
/// again. The cycle runs 2 x the root table's capacity (a kernel of 1,024 frames holds 1,025 roots): a space that kept its record would refuse the very next placement (a root that already has a tree
/// is refused) and the record count would grow. PLANT `plant_dispose_keeps_rootrec`: the disposal keeps the record: RED.
#[test]
fn a_charged_space_outlives_its_last_task_and_its_slot_comes_back_when_the_pml4_dies() {
    let (mut w, mut root) = world(1024);
    let cap = w.k.address_space_capacity();
    assert_eq!(cap, 1025, "min(MAX_TASKS, 1024 frames) + 1");
    let c = w.k.cs_lookup(w.root, TASK_SLOT, D as u8).unwrap().unwrap().object;
    assert_eq!(w.k.own_space_root(c), Some(root));
    let base = w.k.address_space_records();
    assert!(w.k.has_address_space(root));
    // the free frames with the child's space in place: every cycle must come back to exactly this (the reclaim leaks nothing); and with both regions emptied
    let placed = free(&w);
    let (mut lo, mut hi) = (root, root);
    let mut emptied: Option<(usize, usize, usize)> = None;
    for cycle in 0..2 * cap {
        // the last task of the space dies: its region is revoked; the tree STAYS
        revoke_region(&mut w, 0);
        assert!(w.k.has_address_space(root), "cycle {cycle}: the tree outlives its last task (an address space belongs to its capability)");
        assert_eq!(w.k.address_space_records(), base, "cycle {cycle}: the task's death did not change the root table");
        // the PML4 object dies: the space is released, its slot is free
        revoke_region(&mut w, 1);
        assert!(!w.k.has_address_space(root), "cycle {cycle}: deleting the PML4 object releases the tree");
        assert_eq!(w.k.address_space_records(), base - 1, "cycle {cycle}: the root's slot is free");
        assert_eq!(w.k.address_space_orphans(), 0, "cycle {cycle}: no orphan record is left");
        assert_eq!(w.k.untyped_header_and_mark(&w.ut[1]), Some((1, 0)), "cycle {cycle}: the region's watermark is back to zero (only its own header frame is held): nothing pins it");
        let now = free(&w);
        match emptied {
            None => emptied = Some(now),
            Some(e) => assert_eq!(now, e, "cycle {cycle}: the free frames after the reclaim drifted (a reclaim leak): {e:?} -> {now:?}"),
        }
        // a new birth succeeds: it is never refused for want of a slot
        root = place_again(&mut w);
        lo = lo.min(root);
        hi = hi.max(root);
        assert!(w.k.has_address_space(root), "cycle {cycle}: the new space is born");
        assert_eq!(w.k.address_space_records(), base, "cycle {cycle}: one record again");
        assert_eq!(free(&w), placed, "cycle {cycle}: the free frames with the space in place drifted (a reclaim leak)");
    }
    eprintln!("RECLAIM: {} cycles, root address min {lo:#x} max {hi:#x}, free frames (region0, region1, arena) placed {placed:?} emptied {emptied:?}", 2 * cap);
}

/// **No root record exists without its own frame.** The root table holds a record for a root from its declaration to its disposal; every path that creates a root makes the frame first or in the same step, and
/// a refusal leaves no record. The paths (each cited where it lives): (1) `vspace_place_task` (objects.rs, gate row 142): room checked, then `charge_root` + `ensure_tree` over a frame the caller retyped;
/// (2) `boot_give_space` (objects.rs): the same; (3) `legacy_window_prepare` (space.rs, a map into a box root nobody charged): the root pair is drawn from the arena and provided to the window BEFORE the
/// record is staged and born; (4) the kernel's own root, born through the same legacy path; (5) `stage_root` refuses a root before any change when the table has no room. After each: `address_space_orphans()`
/// is 0 (every record is a born tree whose root table frame is owned by that root in the frame table), and a REFUSED creation changed no record.
#[test]
fn no_root_record_exists_without_its_own_frame() {
    // (1) the charged gate path
    let (w, _root) = world(1024);
    assert_eq!(w.k.address_space_orphans(), 0, "(1) vspace_place_task: the space owns its PML4 frame");
    assert_eq!(w.k.address_space_records(), w.k.address_space_count(), "(1) every record is a born tree");

    // (1b) a REFUSED placement changes no record: the PML4 frame already serves a space
    let (mut w, root) = world(1024);
    let before = w.k.address_space_records();
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(&mut w, 48, un + 1, [0, 1, SLOT_ROOT_CNODE as u64, PML4 + 1]).0, st::OK, "a second PML4 frame is ready");
    let r = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4 + 1, 0, 0]);
    assert_ne!(r.0, st::OK, "(1b) the child is already placed: a second placement is refused ({r:?}, first root {root:#x})");
    assert_eq!(w.k.address_space_records(), before, "(1b) the refusal left no record");
    assert_eq!(w.k.address_space_orphans(), 0, "(1b) no orphan after the refusal");

    // (3) the legacy box path, (4) the kernel's own root (unconfined task, kernel tree)
    let mut k = Kernel::with_secret(SECRET);
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let ut = k.create_root_untyped(16).expect("region");
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    let box_root = 0xC000_0000u64;
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    let f = k.retype(&ut, RetypeKind::Frame, 2).expect("frames");
    assert_eq!(k.map_frame(t, &f[0], 0x40_0000, true, false, None), Ok(()));
    assert!(k.has_address_space(box_root));
    assert_eq!(k.address_space_orphans(), 0, "(3) legacy_window_prepare: the box root's pair came from the arena first");
    let u = k.spawn_authorized(&sp, false, 1).expect("an unconfined task");
    assert_eq!(k.map_frame(u, &f[1], 0x50_0000, true, false, None), Ok(()));
    assert!(k.has_address_space(KERNEL_ASPACE_ROOT), "(4) the kernel's own root is born through the same path");
    assert_eq!(k.address_space_orphans(), 0, "(4) the kernel's own root owns its frame");
    // the disposal frees the slot and leaves nothing behind
    let before = k.address_space_records();
    assert_eq!(k.dispose_authorized(&sb, box_root), Ok(true));
    assert_eq!(k.address_space_records(), before - 1, "(3) a disposed root's record is gone");
    assert_eq!(k.address_space_orphans(), 0);
}

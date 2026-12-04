// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F24 root path (root-task address-space unit): a ring-3 root task, through the kernel gate only, admits the task it retyped CONFINED (140), gives it a space of its own (142, after installing the partition
//! schedule the armed kernel needs) and hands it frames retyped from its untyped memory (143). Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test gate_vspace --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, UserMem, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, SLOT_ROOT_TASK, SLOT_SCHEDULE, SLOT_SPAWN};

/// A caller's memory for the one row that reads some (32, the schedule): a small flat buffer at address `BUF`.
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
/// The root-table frame and the three table pages the child's space is given (retyped from the untyped like every other object).
const PML4: u64 = 30;
const TABLES: [u64; 4] = [31, 32, 33, 34]; // U-C: the fourth donated page is the mapper's mapping-record frame (records come only from what the mapper donated)
const TASK_SLOT: u64 = 20;
const FRAME_SLOT: u64 = 21;
const FRAME2_SLOT: u64 = 22;
const RO_FRAME_SLOT: u64 = 23;
const VA: u64 = 0x40_0000;

struct World {
    k: Kernel,
    root: u64,
    mem: Mem,
}

fn call(w: &mut World, selector: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(w.root, GateCall { selector, cptr, depth: D, args }, &mut w.mem);
    (r.status, r.value)
}

/// A booted root task (domain isolation ARMED by the boot) with a Task object and two Frames retyped from its untyped region through the gate.
fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.vspace.test.001synt.microkernel.vspace.test.001");
    let rt = k.boot_root_task(&[32], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let mut w = World { k, root: rt.info.root_task, mem: Mem(Vec::new()) };
    assert_eq!(call(&mut w, 48, SLOT_FIRST_UNTYPED as u64, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]).0, st::OK, "retype a Task");
    assert_eq!(call(&mut w, 48, SLOT_FIRST_UNTYPED as u64, [0, 5, SLOT_ROOT_CNODE as u64, PML4]).0, st::OK, "retype the root table and three table frames");
    assert_eq!(call(&mut w, 48, SLOT_FIRST_UNTYPED as u64, [0, 2, SLOT_ROOT_CNODE as u64, FRAME_SLOT]).0, st::OK, "retype two Frames");
    // a Memory capability on the second frame with MAP but NOT WRITE
    let f2 = w.k.cs_lookup(w.root, FRAME2_SLOT, D as u8).expect("lookup").expect("frame 2").object;
    w.k.cnode_install_initial(&rt.schedule, &rt.cnode, RO_FRAME_SLOT as usize, ObjKind::Memory, f2, Rights::READ.union(Rights::MAP), 0).expect("install the read-only frame capability");
    w
}

fn child(w: &World) -> u64 {
    let v = w.k.cs_lookup(w.root, TASK_SLOT, D as u8).expect("lookup").expect("the retyped task capability");
    assert_eq!(v.kind, ObjKind::Task);
    v.object
}

/// Admit the child confined, install the partition schedule the armed kernel needs, place the child; returns its root.
fn place(w: &mut World) -> u64 {
    assert_eq!(call(w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK, "admit confined");
    let (s, hint) = call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED, "armed with no schedule: a second partition is refused");
    // the refusal names the root the schedule must carry
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK, "install the schedule");
    let (s, root) = call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::OK, "place");
    for t in TABLES {
        assert_eq!(call(w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK, "donate a table page");
    }
    assert_eq!(root, hint);
    root
}

/// PLANT `plant_vspace_shares_root` turns this RED (the child is put into the kernel's own tree: a frame mapped for it appears in the ROOT's tree, and `own_space_root` is None).
/// PLANT `plant_vspace_no_split_check` turns it RED (the first call is OK without a schedule).
#[test]
fn the_root_places_its_child_in_a_space_of_its_own_and_hands_it_a_frame() {
    let mut w = world();
    let c = child(&w);
    let root = place(&mut w);
    let _ = c;
    assert!(root % 4096 == 0 && root != microkernel::KERNEL_ASPACE_ROOT, "the root is the model address of the frame the caller retyped as the root table");
    assert_eq!(w.k.own_space_root(c), Some(root));
    assert_ne!(Some(root), w.k.aspace_root(w.root).filter(|r| *r != 0), "not the root task's tree");
    assert_eq!(call(&mut w, 143, FRAME_SLOT, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    let leaves = w.k.real_leaves(root).0;
    assert_eq!(leaves.len(), 1, "exactly the one handed frame is mapped in the child's tree");
    assert_eq!((leaves[0].0, leaves[0].2, leaves[0].3), (VA, true, false), "at VA, writable, not executable");
    // the root's own tree does not hold it: the two trees are disjoint
    assert!(w.k.real_leaves(microkernel::KERNEL_ASPACE_ROOT).0.iter().all(|l| l.0 != VA), "the frame is not mapped for the root task");
    // a second frame at the same address is refused; at another address it is mapped, and the two leaves are two distinct physical frames
    assert_eq!(call(&mut w, 143, FRAME2_SLOT, [TASK_SLOT, VA, 1, 0]).0, st::ALREADY_MAPPED);
    assert_eq!(call(&mut w, 143, FRAME2_SLOT, [TASK_SLOT, VA + 0x1000, 0, 0]), (st::OK, 0));
    let l = w.k.real_leaves(root).0;
    assert_eq!(l.len(), 2);
    assert_ne!(l[0].1, l[1].1, "two frames, two physical addresses");
    assert!(l[0].1 % 4096 == 0 && l[1].1 % 4096 == 0);
    assert!(!l[1].2, "the second was mapped read-only");
}

/// PLANT `plant_vspace_map_kernel_space` turns this RED (a frame is mapped into the kernel's tree through the row).
#[test]
fn map_refusals_change_nothing() {
    let mut w = world();
    let root = place(&mut w);
    // flags other than 0 or 1 (an executable mapping included)
    for f in [2u64, 3, 4, u64::MAX] {
        assert_eq!(call(&mut w, 143, FRAME_SLOT, [TASK_SLOT, VA, f, 0]).0, st::INVALID, "flags {f}");
    }
    // the root task itself lives in the kernel's tree: never a destination
    assert_eq!(call(&mut w, 143, FRAME_SLOT, [SLOT_ROOT_TASK as u64, VA, 1, 0]).0, st::INVALID);
    // a writable mapping of a frame capability without WRITE
    assert_eq!(call(&mut w, 143, RO_FRAME_SLOT, [TASK_SLOT, VA, 1, 0]).0, st::DENIED);
    // an unaligned address
    assert_ne!(call(&mut w, 143, FRAME_SLOT, [TASK_SLOT, VA + 8, 1, 0]).0, st::OK);
    // the authority is not a frame (a Task capability), the destination not a task, an empty slot
    assert_eq!(call(&mut w, 143, SLOT_SPAWN as u64, [TASK_SLOT, VA, 1, 0]).0, st::DENIED);
    assert_eq!(call(&mut w, 143, FRAME_SLOT, [FRAME2_SLOT, VA, 1, 0]).0, st::DENIED);
    assert_eq!(call(&mut w, 143, 40, [TASK_SLOT, VA, 1, 0]).0, st::LOOKUP);
    assert_eq!(call(&mut w, 143, FRAME_SLOT, [40, VA, 1, 0]).0, st::LOOKUP);
    for d in [0u64, 65] {
        let r = w.k.kernel_gate(w.root, GateCall { selector: 143, cptr: FRAME_SLOT, depth: d, args: [TASK_SLOT, VA, 1, 0] }, &mut w.mem);
        assert_eq!(r.status, st::INVALID, "depth {d}");
    }
    assert!(w.k.real_leaves(root).0.is_empty(), "no refused call mapped anything");
    assert!(w.k.real_leaves(microkernel::KERNEL_ASPACE_ROOT).0.iter().all(|l| l.0 != VA));
    assert_eq!(call(&mut w, 143, FRAME_SLOT, [TASK_SLOT, VA, 1, 0]), (st::OK, 0), "the real call still works");
}

#[test]
fn a_task_not_yet_placed_is_not_a_destination() {
    let mut w = world();
    // fresh (not admitted)
    assert_eq!(call(&mut w, 143, FRAME_SLOT, [TASK_SLOT, VA, 1, 0]).0, st::INVALID);
    assert_eq!(call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]).0, st::INVALID, "a fresh task cannot be placed");
    // admitted confined but not placed
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK);
    assert_eq!(call(&mut w, 143, FRAME_SLOT, [TASK_SLOT, VA, 1, 0]).0, st::INVALID);
}

#[test]
fn set_vspace_refusals_change_nothing() {
    let mut w = world();
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK);
    // the spawn authority is not the schedule authority; a frame is not an authority
    assert_eq!(call(&mut w, 142, SLOT_SPAWN as u64, [TASK_SLOT, PML4, 0, 0]).0, st::DENIED);
    assert_eq!(call(&mut w, 142, FRAME_SLOT, [TASK_SLOT, PML4, 0, 0]).0, st::DENIED);
    // the task argument is not a task
    assert_eq!(call(&mut w, 142, SLOT_SCHEDULE as u64, [FRAME_SLOT, 0, 0, 0]).0, st::DENIED);
    assert_eq!(call(&mut w, 142, SLOT_SCHEDULE as u64, [40, 0, 0, 0]).0, st::LOOKUP);
    let c = child(&w);
    assert_eq!(w.k.own_space_root(c), None, "nothing placed the child");
    // placing twice
    let _ = place_after_admit(&mut w);
    assert_eq!(call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]).0, st::INVALID, "a second placement");
}

fn place_after_admit(w: &mut World) -> u64 {
    let (s, hint) = call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED);
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    let (s, root) = call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::OK);
    for t in TABLES {
        assert_eq!(call(w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK, "donate a table page");
    }
    root
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F24 exec map: a ring-3 root task makes its child's CODE a retyped frame, W^X by capability: it maps the frame writable into the child's space (143), unmaps it (92), freezes it (146) and maps it
//! read + execute (147) under the map-exec authority. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test gate_vspace_exec --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, UserMem, EXEC_MAP_OBJECT, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, SLOT_SCHEDULE, SLOT_SPAWN};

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
const CODE: u64 = 21; // a frame (WRITE | MAP ...)
const OTHER: u64 = 22; // a second frame
const EXEC: u64 = 24; // the map-exec authority: MAP | EXECUTE
const EXEC_WEAK: u64 = 25; // MAP only
const VA: u64 = 0x40_0000;
const VA2: u64 = 0x50_0000;

struct World {
    k: Kernel,
    root: u64,
    mem: Mem,
}

fn call(w: &mut World, selector: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(w.root, GateCall { selector, cptr, depth: D, args }, &mut w.mem);
    (r.status, r.value)
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.vspexec.test.01synt.microkernel.vspexec.test.01");
    let rt = k.boot_root_task(&[32], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, EXEC as usize, ObjKind::Task, EXEC_MAP_OBJECT, Rights::MAP.union(Rights::EXECUTE), 0).expect("exec authority");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, EXEC_WEAK as usize, ObjKind::Task, EXEC_MAP_OBJECT, Rights::MAP, 0).expect("weak authority");
    let mut w = World { k, root: rt.info.root_task, mem: Mem(Vec::new()) };
    assert_eq!(call(&mut w, 48, SLOT_FIRST_UNTYPED as u64, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]).0, st::OK);
    assert_eq!(call(&mut w, 48, SLOT_FIRST_UNTYPED as u64, [0, 5, SLOT_ROOT_CNODE as u64, PML4]).0, st::OK, "retype the root table and three table frames");
    assert_eq!(call(&mut w, 48, SLOT_FIRST_UNTYPED as u64, [0, 2, SLOT_ROOT_CNODE as u64, CODE]).0, st::OK);
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK);
    let (s, hint) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED);
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(&mut w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    assert_eq!(call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]).0, st::OK);
    for t in TABLES {
        assert_eq!(call(&mut w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK, "donate a table page");
    }
    w
}

fn root_of(w: &World) -> u64 {
    let c = w.k.cs_lookup(w.root, TASK_SLOT, D as u8).unwrap().unwrap().object;
    w.k.own_space_root(c).expect("placed")
}

/// PLANT `plant_vspace_freeze_noop` (freeze reports OK, freezes nothing: the writable map after the freeze goes through), `plant_vspace_exec_noauth` (the weak authority maps).
#[test]
fn the_code_frame_is_written_unmapped_frozen_then_mapped_executable() {
    let mut w = world();
    let root = root_of(&w);
    // the loader-side write happens while the frame is mapped writable
    assert_eq!(call(&mut w, 143, CODE, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    // a writable frame is not executable
    assert_eq!(call(&mut w, 147, CODE, [TASK_SLOT, VA2, EXEC, 0]).0, 9, "NOT_FROZEN");
    // the write right cannot be dropped out from under a live writer
    assert_eq!(call(&mut w, 146, CODE, [0; 4]).0, 7, "WRITE_XOR_EXECUTE while a writable mapping is live");
    assert_eq!(call(&mut w, 92, CODE, [TASK_SLOT, VA, 0, 0]).0, st::OK, "unmap");
    assert_eq!(call(&mut w, 146, CODE, [0; 4]).0, st::OK, "freeze");
    // after the freeze: no writable mapping, ever
    assert_eq!(call(&mut w, 143, CODE, [TASK_SLOT, VA, 1, 0]).0, 10, "FROZEN");
    // without the authority (a weak one, an authority of the wrong kind, none): refused
    assert_eq!(call(&mut w, 147, CODE, [TASK_SLOT, VA2, EXEC_WEAK, 0]).0, st::DENIED);
    assert_eq!(call(&mut w, 147, CODE, [TASK_SLOT, VA2, SLOT_SPAWN as u64, 0]).0, st::DENIED);
    assert_eq!(call(&mut w, 147, CODE, [TASK_SLOT, VA2, 40, 0]).0, st::LOOKUP);
    assert_eq!(call(&mut w, 147, CODE, [TASK_SLOT, VA2, 0, 0]).0, st::DENIED, "nothing presented (the null slot)");
    assert!(w.k.real_leaves(root).0.is_empty(), "no refused call mapped anything");
    assert_eq!(call(&mut w, 147, CODE, [TASK_SLOT, VA2, EXEC, 0]), (st::OK, 0));
    let l = w.k.real_leaves(root).0;
    assert_eq!(l.len(), 1);
    assert_eq!((l[0].0, l[0].2, l[0].3), (VA2, false, true), "read + execute, never writable");
    // and a read-only data mapping of the frozen frame is still fine
    assert_eq!(call(&mut w, 143, CODE, [TASK_SLOT, VA, 0, 0]).0, st::OK);
}

/// PLANT `plant_vspace_wx`: the frozen check and the live-writer check are skipped, so an executable mapping is made over a frame that is mapped writable.
#[test]
fn a_frame_is_never_writable_and_executable_at_once() {
    let mut w = world();
    let root = root_of(&w);
    assert_eq!(call(&mut w, 143, CODE, [TASK_SLOT, VA, 1, 0]).0, st::OK);
    let r = call(&mut w, 147, CODE, [TASK_SLOT, VA2, EXEC, 0]).0;
    assert_ne!(r, st::OK, "an executable mapping of a frame with a live writable mapping");
    assert!(w.k.real_leaves(root).0.iter().all(|l| !l.3), "nothing executable was mapped");
    // the flags word of the writable row cannot ask for execute
    assert_eq!(call(&mut w, 143, OTHER, [TASK_SLOT, VA2, 3, 0]).0, st::INVALID);
}

#[test]
fn exec_and_freeze_refusals_change_nothing() {
    let mut w = world();
    // freeze: not a frame (the spawn authority), an empty slot, an untyped region
    assert_eq!(call(&mut w, 146, SLOT_SPAWN as u64, [0; 4]).0, st::DENIED);
    assert_eq!(call(&mut w, 146, 40, [0; 4]).0, st::LOOKUP);
    assert_ne!(call(&mut w, 146, SLOT_FIRST_UNTYPED as u64, [0; 4]).0, st::OK);
    // exec map: a task that is not placed, a depth out of range, an unaligned address
    assert_eq!(call(&mut w, 146, CODE, [0; 4]).0, st::OK);
    assert_eq!(call(&mut w, 147, CODE, [SLOT_FIRST_UNTYPED as u64, VA2, EXEC, 0]).0, st::DENIED);
    for d in [0u64, 65] {
        let r = w.k.kernel_gate(w.root, GateCall { selector: 147, cptr: CODE, depth: d, args: [TASK_SLOT, VA2, EXEC, 0] }, &mut w.mem);
        assert_eq!(r.status, st::INVALID, "depth {d}");
    }
    assert_ne!(call(&mut w, 147, CODE, [TASK_SLOT, VA2 + 8, EXEC, 0]).0, st::OK);
    // the frame is frozen but the kernel's own tree is never a destination
    assert_eq!(call(&mut w, 147, CODE, [microkernel::SLOT_ROOT_TASK as u64, VA2, EXEC, 0]).0, st::INVALID);
    assert_eq!(call(&mut w, 147, CODE, [TASK_SLOT, VA2, EXEC, 0]).0, st::OK, "the real call still works");
}

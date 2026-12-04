// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F24 part (b) (ROWS lane): a ring-3 root task admits the task it retyped (`task_admit` 140) and gives it a CSpace (`task_set_cspace` 141) through the kernel gate. Each test names the cargo feature
//! (a PLANT, never shipped) that turns it RED: `cargo test -p microkernel --test gate_taskcfg --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_abi::def::{RETYPE_KIND_CNODE_FLAG, RETYPE_KIND_TASK_FLAG};
use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, UserMem, SLOT_ROOT_CNODE, SLOT_FIRST_UNTYPED, SLOT_SCHEDULE, SLOT_SPAWN, SLOT_ROOT_TASK};

struct NoMem;
impl UserMem for NoMem {
    fn read(&self, _: u64, _: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}

const D: u64 = 6;
const TASK_SLOT: u64 = 20;
const CNODE_SLOT: u64 = 21;
const READONLY_SPAWN: u64 = 22;

struct World {
    k: Kernel,
    root: u64,
}

fn call(w: &mut World, selector: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(w.root, GateCall { selector, cptr, depth: D, args }, &mut NoMem);
    (r.status, r.value)
}

/// A booted root task whose CSpace is installed, with a Task object and a CNode retyped into slots 20 and 21 through the gate.
fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.taskcfg.test.01synt.microkernel.taskcfg.test.01");
    let rt = k.boot_root_task(&[16], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    // a SPAWN authority with READ only, for the rights refusal
    k.cnode_install_initial(&rt.schedule, &rt.cnode, READONLY_SPAWN as usize, ObjKind::Task, Kernel::SPAWN_OBJECT, Rights::READ, 0).expect("install");
    let mut w = World { k, root: rt.info.root_task };
    assert_eq!(call(&mut w, 48, SLOT_FIRST_UNTYPED as u64, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]).0, st::OK, "retype a Task");
    assert_eq!(call(&mut w, 48, SLOT_FIRST_UNTYPED as u64, [RETYPE_KIND_CNODE_FLAG | 3, 1, SLOT_ROOT_CNODE as u64, CNODE_SLOT]).0, st::OK, "retype a CNode");
    w
}

fn child(w: &World) -> u64 {
    let v = w.k.cs_lookup(w.root, TASK_SLOT, D as u8).expect("lookup").expect("the retyped task capability");
    assert_eq!(v.kind, ObjKind::Task);
    v.object
}

/// PLANT `plant_gate_taskcfg_noobject` (admit_refusals_change_nothing, set_cspace_refusals_change_nothing): the authority object is not checked, so the other authority works.
/// Success: the root admits the child with the spawn authority and gives it the CNode as its CSpace; the kernel shows the CSpace root installed, and a second admission is refused.
/// PLANTS: `plant_gate_taskcfg_norights` turns `admit_needs_write_on_the_authority` RED.
#[test]
fn the_root_task_admits_its_retyped_child_and_gives_it_a_cspace() {
    let mut w = world();
    let c = child(&w);
    assert!(w.k.cs_lookup(c, 0, 3).is_err(), "before: the child has no CSpace");
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]), (st::OK, 0));
    assert_eq!(call(&mut w, 141, SLOT_SCHEDULE as u64, [TASK_SLOT, CNODE_SLOT, 0, 0]), (st::OK, 0));
    assert_eq!(w.k.cs_lookup(c, 0, 3).expect("the child resolves in its own CSpace"), None, "after: an empty slot of the child's own CNode");
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::INVALID, "a second admission");
}

#[test]
fn admit_refusals_change_nothing() {
    let mut w = world();
    // a confinement flag that is neither 0 nor 1
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 2, 0, 0]).0, st::INVALID);
    // the schedule authority is not the spawn authority
    assert_eq!(call(&mut w, 140, SLOT_SCHEDULE as u64, [TASK_SLOT, 1, 0, 0]).0, st::DENIED);
    // an empty slot
    assert_eq!(call(&mut w, 140, 40, [TASK_SLOT, 1, 0, 0]).0, st::LOOKUP);
    // a task that is already running (the root itself) is not fresh
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [SLOT_ROOT_TASK as u64, 1, 0, 0]).0, st::INVALID);
    // depth 0 and 65
    for d in [0u64, 65] {
        let r = w.k.kernel_gate(w.root, GateCall { selector: 140, cptr: SLOT_SPAWN as u64, depth: d, args: [TASK_SLOT, 1, 0, 0] }, &mut NoMem);
        assert_eq!(r.status, st::INVALID, "depth {d}");
    }
    // none of that admitted the child: the real call still works
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK);
}

/// PLANT `plant_gate_taskcfg_norights`: the authority's WRITE right is not checked, so a READ-only spawn authority admits.
#[test]
fn admit_needs_write_on_the_authority() {
    let mut w = world();
    assert_eq!(call(&mut w, 140, READONLY_SPAWN, [TASK_SLOT, 1, 0, 0]).0, st::DENIED);
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK, "the child was not admitted by the refused call");
}

#[test]
fn set_cspace_refusals_change_nothing() {
    let mut w = world();
    let c = child(&w);
    // the spawn authority is not the schedule authority
    assert_eq!(call(&mut w, 141, SLOT_SPAWN as u64, [TASK_SLOT, CNODE_SLOT, 0, 0]).0, st::DENIED);
    // the CNode argument names a Task capability, not a CNode
    assert_eq!(call(&mut w, 141, SLOT_SCHEDULE as u64, [TASK_SLOT, TASK_SLOT, 0, 0]).0, st::DENIED);
    // an empty slot for the CNode
    assert_eq!(call(&mut w, 141, SLOT_SCHEDULE as u64, [TASK_SLOT, 40, 0, 0]).0, st::LOOKUP);
    // the untyped region is a Memory capability but not a CNode
    assert_ne!(call(&mut w, 141, SLOT_SCHEDULE as u64, [TASK_SLOT, SLOT_FIRST_UNTYPED as u64, 0, 0]).0, st::OK);
    assert!(w.k.cs_lookup(c, 0, 3).is_err(), "no refused call gave the child a CSpace");
    assert_eq!(call(&mut w, 141, SLOT_SCHEDULE as u64, [TASK_SLOT, CNODE_SLOT, 0, 0]).0, st::OK);
}

/// The status a selector answers in a fresh world, called with the SPAWN capability and zero arguments (the refusal paths of a served row; NOT_WIRED for a selector nothing serves).
fn status_of(sel: u32) -> u64 {
    let mut w = world();
    call(&mut w, u64::from(sel), SLOT_SPAWN as u64, [0; 4]).0
}

/// **The unserved neighbours are DERIVED, never listed by hand** (2026-11-04: the old test hard-coded 139, 149 and 150 as NOT_WIRED and went red when F28a wired 150 `driver_report`, and would have
/// gone red again when the RISC-V VCPU row took 149). "Unserved" is what the dispatcher's own table, `microkernel::WIRED`, does not contain: the first free numbers above the highest wired selector and every
/// unwired number in the 128..=153 neighbourhood of rows 140 and 141. Each must answer NOT_WIRED, and each WIRED neighbour must NOT answer NOT_WIRED (a row in the table that the dispatcher does not
/// serve would be the opposite staleness). Planted fault `plant_taskcfg_stale_unserved`: the old hand-written list (150, a wired row) is put back among the "unserved" -> RED naming selector 150.
#[test]
fn neighbouring_selectors_stay_unserved() {
    let wired = microkernel::WIRED;
    assert!(wired.contains(&140) && wired.contains(&141), "rows 140 and 141 are the subject of this file");
    let top = *wired.iter().max().expect("a dispatcher with no wired selector");
    let mut unserved: Vec<u32> = (top + 1..=top + 3).collect();
    unserved.extend((128u32..=153).filter(|s| !wired.contains(s)));
    #[cfg(feature = "plant_taskcfg_stale_unserved")]
    unserved.push(150); // the old hard-coded list: a selector the table DOES wire, claimed unserved
    for sel in &unserved {
        assert!(!wired.contains(sel), "selector {sel} is claimed unserved but the dispatcher's table wires it (a stale expectation)");
        assert_eq!(status_of(*sel), st::NOT_WIRED, "selector {sel} is not in WIRED and must answer NOT_WIRED");
    }
    for sel in (128u32..=top + 3).filter(|s| wired.contains(s)) {
        assert_ne!(status_of(sel), st::NOT_WIRED, "selector {sel} is in WIRED and must not answer NOT_WIRED");
    }
    assert!(unserved.contains(&(top + 1)), "the first free number above the highest wired selector is among the checked ones");
}

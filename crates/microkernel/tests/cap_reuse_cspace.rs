// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! CAP-REUSE-1, the CSPACE (capability-record) path: a capability that lives in a CNode slot is a RECORD, not a bearer token, but a record can outlive the object it names (an alias installed by the
//! initial-capability path is not a derived child of the region). After the object is destroyed and a NEW object is made, the surviving record must reach nothing: the new object takes a fresh id (the
//! creation sequence is part of every id) and the gate refuses the stale record.
#![forbid(unsafe_code)]

use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use synthyrion_caps::Rights;
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, UserMem, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};

struct NoMem;
impl UserMem for NoMem {
    fn read(&self, _: u64, _: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}

const D: u64 = 6; // the root CNode: 64 slots, no guard
const TASK_SLOT: u64 = 20; // a Task capability retyped out of the boot untyped
const ALIAS: u64 = 21; // a record naming the same Task, installed by the initial-capability path
const NEW_SLOT: u64 = 22; // the NEW task's capability

fn call(k: &mut Kernel, root: u64, selector: u64, cptr: u64, args: [u64; 4]) -> u64 {
    k.kernel_gate(root, GateCall { selector, cptr, depth: D, args }, &mut NoMem).status
}

/// Destroy the object a stale record names, make a new object, and use the stale record against the gate. It must be refused, the new object's id must be fresh, and the new object must be untouched.
#[test]
fn a_surviving_capability_record_of_a_destroyed_object_reaches_nothing() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.cap.reuse.cs.01synt.microkernel.cap.reuse.cs.01");
    let rt = k.boot_root_task(&[64, 8], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let root = rt.info.root_task;
    assert_eq!(call(&mut k, root, 48, SLOT_FIRST_UNTYPED as u64, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]), st::OK, "retype a Task");
    let old = k.cs_lookup(root, TASK_SLOT, D as u8).expect("lookup").expect("the task capability");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, ALIAS as usize, old.kind, old.object, Rights::ALL, 0).expect("an alias record of the same task");
    assert_eq!(call(&mut k, root, 56, ALIAS, [4, 0, 0, 0]), st::OK, "the alias works while the task lives");
    // destroy the region's children: the task object dies
    assert_eq!(call(&mut k, root, 66, SLOT_FIRST_UNTYPED as u64, [4096, 0, 0, 0]), st::OK, "revoke the region: its children are destroyed");
    // a NEW task is made from the same region
    assert_eq!(call(&mut k, root, 48, SLOT_FIRST_UNTYPED as u64, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, NEW_SLOT]), st::OK, "retype a new Task");
    let new = k.cs_lookup(root, NEW_SLOT, D as u8).expect("lookup").expect("the new task capability");
    assert_ne!(new.object, old.object, "the new task has a FRESH id (the creation sequence is part of the id)");
    let before = k.task_priority(new.object);
    // the stale record: refused, and the new task is untouched
    assert_ne!(call(&mut k, root, 56, ALIAS, [4, 0, 0, 0]), st::OK, "the stale record of the destroyed task reaches nothing");
    assert_eq!(k.task_priority(new.object), before, "the new task's priority was not changed through the stale record");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A TASK'S CSPACE ROOT LIVES IN ITS OWN CORE RECORD, NOT IN A KERNEL TABLE** (F6F7 task-row family, unit 2). The binding from a task to the CNode that is the root of its CSpace was
//! `KernelC::roots`, a heap map (`RootMap`: a `BTreeMap<u64, Dual>`, two guarded copies per binding). It is now the tenth data word of the sealed core record in the task object's frames
//! (`taskrow.rs`, `cspace/taskroot.rs`), so binding a root allocates NOTHING.
//!
//! What this measures (the workspace's counting allocator): ten retyped tasks; binding every one of them to a CNode leaves the live kernel heap EXACTLY where it was, and every task's CSpace
//! then names the CNode's slots (a task with no binding still has no root). RED before the move: the first `set_task_cspace` of each task inserted into the map (a heap node and a vector each).
//! Planted fault (feature `plant_task_root_heap`): `set_task_root` keeps a heap copy again -> RED.
#![allow(deprecated)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::{CsError, Kernel, LookupFault, ModelRam, RetypeKind};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const ARENA: usize = 4096;
const N: usize = 10;

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

#[test]
fn a_tasks_cspace_root_binding_keeps_no_kernel_heap() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.task.root.00001synt.microkernel.task.root.00001", ARENA);
    assert!(k.attach_object_memory(Box::new(ModelRam::try_new(ARENA).expect("the arena's window"))).is_ok());
    let rt = k.boot_root_task(&[2600], &[], 8).expect("boot");
    let ut = rt.untyped[0];
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("a CNode").remove(0);
    let ids: Vec<u64> = (0..N)
        .map(|_| {
            let cap = k.retype(&ut, RetypeKind::Task, 1).expect("a task").remove(0);
            k.retyped_task_id(&cap).expect("its id")
        })
        .collect();
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    let _ = ObjKind::Memory;
    for id in &ids {
        assert_eq!(k.cs_lookup(*id, 0, 3), Err(CsError::Lookup(LookupFault::NoRoot)), "a task with no binding has no root");
    }
    // NO warm-up call: a map that was filled and emptied once keeps nothing, but its first node is exactly the allocation this test exists to catch

    let (_, bound) = synthyrion_testalloc::measure(|| {
        for id in &ids {
            assert_eq!(k.set_task_cspace(&sched, *id, &cn), Ok(()));
        }
    });
    assert_eq!(live(&bound), 0, "binding {N} retyped tasks to a CNode allocated {} B of kernel heap (a heap map keyed by task id again?)", live(&bound));
    for id in &ids {
        assert!(matches!(k.cs_lookup(*id, 0, 3), Ok(None)), "task {id}: its CSpace names the CNode's (empty) slot 0");
    }
    // a binding is per task: a task that was never bound still has no root, and a refused bind (no such task) changes nothing
    let other = k.retype(&ut, RetypeKind::Task, 1).expect("a task").remove(0);
    let other = k.retyped_task_id(&other).expect("its id");
    assert_eq!(k.cs_lookup(other, 0, 3), Err(CsError::Lookup(LookupFault::NoRoot)));
    assert_eq!(k.set_task_cspace(&sched, u64::MAX, &cn), Err(CsError::Invalid));
}

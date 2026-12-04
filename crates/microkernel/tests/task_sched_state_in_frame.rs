// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A RETYPED TASK'S SCHEDULING MARKS LIVE IN ITS OWN CORE RECORD, NOT IN KERNEL TABLES** (F6F7 task-row family, unit 1). The marks "passive" (`set_task_passive`), "fresh" (made by `retype`, not yet
//! admitted: `admit_task_object`) and the priority tier's round-robin stamp were three heap collections keyed by task id (`KernelO::passive`, `fresh_tasks`, `stamps`). They are now bits and a
//! full 64-bit word of the sealed core record in the task object's frames (`taskrow.rs`), so changing them allocates NOTHING.
//!
//! What this measures (the workspace's counting allocator): ten retyped tasks; marking all of them passive and then admitting all of them leaves the live kernel heap EXACTLY where it was, and
//! reads back through the public observers. RED before the move: the first `set_task_passive` of each task inserted into a `BTreeSet` (a heap node each). Planted fault (feature
//! `plant_task_passive_heap`): `set_task_passive` keeps a heap copy again -> RED.
#![allow(deprecated)]

use synthyrion_caps::Rights;
use microkernel::{Kernel, ModelRam, RetypeKind};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const ARENA: usize = 4096;
const N: usize = 10;

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

#[test]
fn a_retyped_tasks_passive_and_fresh_marks_keep_no_kernel_heap() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.task.marks.0001synt.microkernel.task.marks.0001", ARENA);
    assert!(k.attach_object_memory(Box::new(ModelRam::try_new(ARENA).expect("the arena's window"))).is_ok());
    let rt = k.boot_root_task(&[2400], &[], 8).expect("boot");
    let ut = rt.untyped[0];
    let ids: Vec<u64> = (0..N)
        .map(|_| {
            let cap = k.retype(&ut, RetypeKind::Task, 1).expect("a task").remove(0);
            k.retyped_task_id(&cap).expect("its id")
        })
        .collect();
    let (sched, spawn) = (k.sealed_schedule_cap(Rights::WRITE), k.sealed_spawn_cap(Rights::WRITE));
    // NO warm-up call: a set that was filled and emptied once keeps its (empty) root node, so a warm-up would hide exactly the allocation this test exists to catch

    let (_, passive) = synthyrion_testalloc::measure(|| {
        for id in &ids {
            let _ = k.set_task_passive(&sched, *id, true);
        }
    });
    assert!(ids.iter().all(|id| k.task_passive(*id)), "every task reads back passive");
    assert_eq!(live(&passive), 0, "marking {N} retyped tasks passive allocated {} B of kernel heap (a heap set keyed by task id again?)", live(&passive));

    let (_, admitted) = synthyrion_testalloc::measure(|| {
        for id in &ids {
            let _ = k.admit_task_object(&spawn, *id, false);
        }
    });
    assert!(ids.iter().all(|id| k.admit_task_object(&spawn, *id, false).is_err()), "an admitted task is no longer fresh: a second admission is refused");
    assert!(live(&admitted) <= 0, "admitting {N} fresh tasks left {} B live (a freed mark may only lower the heap)", live(&admitted));

    // and the marks are per task: clearing one touches no other
    assert_eq!(k.set_task_passive(&sched, ids[3], false), synthyrion_abi::SysResult::Ok(1), "it WAS passive");
    assert!(!k.task_passive(ids[3]) && k.task_passive(ids[4]), "only that task changed");
}

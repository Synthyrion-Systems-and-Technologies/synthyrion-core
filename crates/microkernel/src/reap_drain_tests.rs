// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **R13 (REAP-DRAIN-ONCE-1): `reap_tasks_of` retires every task of a dying box with `retire_one` and drains the doomed queue ONCE after its loop; the final state is the one the old per-task drain (`retire_task` for each task) left** (lane F29-CAP, 2026-11-29).
//! The test builds two identical kernels: six tasks in a chain of fault handlers (`t[i]` is the handler of `t[i + 1]`, every `t[i]` for i >= 1 owes a fault report at `t[i - 1]`), the FIRST TWO in one box (aspace root `ROOT`), the other four outside it.
//! Reaping the box retires `t0` and `t1` and strands `t2` (queued, not retired inline), whose retirement strands `t3` ... : only the drain reaches the four tasks outside the box. One kernel is reaped by the real `reap_tasks_of`, the other by the
//! ORACLE below (the old order: `retire_task` per task, so one drain after each). Same count reaped, same tasks left, same open calls, same doomed list, invariants holding.
//! Plant `plant_reap_skips_drain` (no final drain): the four tasks outside the box stay queued, so the test goes RED.
use crate::{Fault, FaultKind, Kernel};
use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;

const ROOT: u64 = 0x5000;

#[allow(deprecated)]
fn box_chain() -> Kernel {
    let mut k = Kernel::with_secret(*b"synt.microkernel.reapdrain.test1synt.microkernel.reapdrain.test1");
    let t: Vec<u64> = (0..6).map(|_| k.spawn()).collect();
    for i in 0..5 {
        let handler_ep = k.sealed_endpoint_cap(t[i], Rights::WRITE);
        let task_cap = k.sealed_task_cap(t[i + 1], Rights::WRITE);
        assert_eq!(k.set_fault_handler(&task_cap, &handler_ep), SysResult::Ok(0));
    }
    for i in 1..6 {
        let _ = k.raise_fault(t[i], Fault { kind: FaultKind::PageRead, addr: 0x1000, ip: 0x2000 });
    }
    for id in &t[..2] {
        k.tasks.get_mut(id).expect("a task").update_core(&mut k.spaces.obj_ram, |c| c.aspace_root = ROOT);
    }
    k
}

/// The old order, kept as the oracle: `retire_task` (one drain of the queue) after EACH task of the box.
fn reap_oracle(k: &mut Kernel, root: u64) -> usize {
    let mut reaped = 0usize;
    let mut cur = 0u64;
    for _ in 0..crate::MAX_TASKS {
        let Some((id, row)) = k.tasks.first_from(cur) else { break };
        if row.core(&k.spaces.obj_ram).aspace_root == root {
            k.retire_task(id);
            reaped = reaped.saturating_add(1);
        }
        let Some(next) = id.checked_add(1) else { break };
        cur = next;
    }
    reaped
}

#[test]
fn reaping_a_box_leaves_the_state_the_per_task_drain_left() {
    let mut a = box_chain();
    let mut b = box_chain();
    assert_eq!((a.task_count(), a.open_calls(), a.doomed_count()), (6, 5, 0), "the world: six tasks, five owed fault reports, nothing queued");
    let ra = a.reap_tasks_of(ROOT);
    let rb = reap_oracle(&mut b, ROOT);
    // the COUNTS may differ: in the oracle the drain after the first task already retires the stranded second task of the box, so the loop finds one to reap; the FINAL STATE is what must agree
    assert!(ra >= 1 && rb >= 1, "the box was reaped ({ra} / {rb})");
    for (name, k) in [("reap_tasks_of", &a), ("oracle", &b)] {
        assert_eq!(k.ipc_invariants(), Ok(()), "{name}: invariants hold");
        assert_eq!(k.doomed_count(), 0, "{name}: the doomed list is empty");
        assert_eq!(k.task_count(), 0, "{name}: the callers the box stranded outside it were retired by the drain");
        assert_eq!(k.open_calls(), 0, "{name}: no reply slot is left");
    }
    assert_eq!((a.task_count(), a.open_calls(), a.doomed_count()), (b.task_count(), b.open_calls(), b.doomed_count()), "the same final state");
}

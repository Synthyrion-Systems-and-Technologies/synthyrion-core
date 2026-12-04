// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F8 by pointer (SEL4-EQUIV B5 remainder, F2): the TCB calls act on a Task capability found in the CALLER's own CSpace, and a task retyped by a task is born in the
//! retyper's scheduling partition. The sealed-capability calls (`tests/tcb.rs`) stay; these are the same decisions reached through `(cptr, depth)`.
//! Each test names the planted fault that turns it RED (`90_support/parity/sel4test/plants_equiv.py`).
#![forbid(unsafe_code)]
#![allow(clippy::unusual_byte_groupings)]
#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task; admission is not under test

use synthyrion_abi::SysResult;
use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Dispatch, Kernel, RetypeKind, Window, KERNEL_ASPACE_ROOT};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.tcbptr.tests.01synt.microkernel.tcbptr.tests.01")
}

/// A task `t` with a CSpace of 16 slots (pointer depth 4): slot 0 the root untyped (all rights), slot 1 a destination CNode `D` of 8 slots, slot 5 an endpoint capability
/// (WRITE) for `handler`, slot 6 a Memory capability. D's slots are reached with 7 bits: `(1 << 3) | i`.
fn world() -> (Kernel, SealedCap, u64, u64) {
    let mut k = kernel();
    let (t, handler) = (k.spawn(), k.spawn());
    let ut = k.create_root_untyped(32).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    k.cnode_install_initial(&auth, &r, 5, ObjKind::Endpoint, handler, Rights::WRITE, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 6, ObjKind::Memory, ut.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    (k, ut, t, handler)
}

const fn in_d(i: u64) -> (u64, u8) {
    ((1 << 3) | i, 7)
}

/// Retype one Task into D's slot `i`; return the new task's id.
fn new_task(k: &mut Kernel, t: u64, i: usize) -> u64 {
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Task, 1, (1, 4), i), Ok(()));
    k.cs_lookup(t, in_d(i as u64).0, 7).unwrap().expect("a capability was installed").object
}

/// **Suspend and resume by pointer** need WRITE on a Task capability the pointer resolves to in the caller's CSpace: a read-only copy, a capability of another kind, an empty slot and
/// a pointer that resolves to nothing are `Denied` and change nothing; the call acts on the task the CAPABILITY names.
/// Planted faults: the right is not checked / the kind is not checked / suspend does nothing -> this goes RED.
#[test]
fn suspend_and_resume_by_pointer_need_a_writable_task_capability_in_the_callers_cspace() {
    let (mut k, _ut, t, _h) = world();
    let victim = new_task(&mut k, t, 0);
    assert!(!k.tcb_is_suspended(victim));
    assert_eq!(k.cs_copy(t, in_d(1), in_d(0), Rights::READ), Ok(()), "a READ-only copy");
    assert_eq!(k.cs_tcb_suspend(t, in_d(1)), SysResult::Denied, "no WRITE");
    assert!(!k.tcb_is_suspended(victim), "a refusal changes nothing");
    assert_eq!(k.cs_tcb_suspend(t, (5, 4)), SysResult::Denied, "an Endpoint capability is not a Task capability");
    assert_eq!(k.cs_tcb_suspend(t, (6, 4)), SysResult::Denied, "a Memory capability is not a Task capability");
    assert_eq!(k.cs_tcb_suspend(t, in_d(7)), SysResult::Denied, "an empty slot");
    assert_eq!(k.cs_tcb_suspend(t, (0b1111_1111, 8)), SysResult::Denied, "a pointer that does not resolve");
    assert_eq!(k.cs_tcb_suspend(9999, in_d(0)), SysResult::Denied, "a caller with no CSpace names nothing");
    assert_eq!(k.cs_tcb_suspend(t, in_d(0)), SysResult::Ok(0));
    assert!(k.tcb_is_suspended(victim));
    assert_eq!(k.cs_tcb_resume(t, in_d(1)), SysResult::Denied, "a READ-only copy cannot resume either");
    assert!(k.tcb_is_suspended(victim));
    assert_eq!(k.cs_tcb_resume(t, in_d(0)), SysResult::Ok(0));
    assert!(!k.tcb_is_suspended(victim));
    assert_eq!(k.cs_tcb_resume(t, in_d(0)), SysResult::Invalid, "not suspended any more");
}

/// **Registers by pointer**: written only while the task is suspended (WRITE), read only while suspended (READ is enough, so the read-only copy can look); a context that would hand
/// the task privilege is refused. The values read back are the values written.
/// Planted faults: a running task's registers are accessible / READ is not enough to read -> this goes RED.
#[test]
fn registers_by_pointer_are_read_and_written_only_while_suspended_and_by_the_right() {
    let (mut k, _ut, t, _h) = world();
    let victim = new_task(&mut k, t, 0);
    assert_eq!(k.cs_copy(t, in_d(1), in_d(0), Rights::READ), Ok(()));
    let mut regs = [0u64; microkernel::TCB_REGS];
    regs[microkernel::TCB_RIP] = 0x40_1000;
    regs[microkernel::TCB_RFLAGS] = 0x202;
    assert_eq!(k.cs_tcb_write_registers(t, in_d(0), &regs), SysResult::Invalid, "a running task's registers are not the kernel's to edit");
    assert_eq!(k.cs_tcb_read_registers(t, in_d(0)), Err(SysResult::Invalid));
    assert_eq!(k.cs_tcb_suspend(t, in_d(0)), SysResult::Ok(0));
    assert_eq!(k.cs_tcb_write_registers(t, in_d(1), &regs), SysResult::Denied, "the read-only copy cannot write");
    let mut bad = regs;
    bad[microkernel::TCB_RFLAGS] = 0x202 | (3 << 12);
    assert_eq!(k.cs_tcb_write_registers(t, in_d(0), &bad), SysResult::Invalid, "IOPL is refused");
    assert_eq!(k.cs_tcb_write_registers(t, in_d(0), &regs), SysResult::Ok(0));
    assert_eq!(k.cs_tcb_read_registers(t, in_d(1)), Ok(regs), "READ is enough to read, and the values are the ones written");
    assert_eq!(k.cs_tcb_read_registers(t, (6, 4)), Err(SysResult::Denied), "a Memory capability names no task");
    assert_eq!(k.cs_tcb_resume(t, in_d(0)), SysResult::Ok(0));
    let _ = victim;
}

/// **Configure, set-priority and set-MCP by pointer**: the TARGET is the Task capability the pointer names, the AUTHORITY is the caller (its own maximum controlled priority
/// bounds both); the fault handler is an Endpoint capability named by a pointer. ALL-OR-NOTHING: a request whose handler is refused changes the priority too not at all.
/// Planted faults: the caller's MCP is not enforced / a refused handler still applies the priority / the handler capability's kind is not checked -> this goes RED.
#[test]
fn configure_by_pointer_is_bounded_by_the_callers_mcp_takes_a_handler_by_pointer_and_is_all_or_nothing() {
    let (mut k, _ut, t, handler) = world();
    let victim = new_task(&mut k, t, 0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_task_mcp_sealed(&auth, t, 10), SysResult::Ok(0), "the caller may control priorities up to 10");
    let (p0, m0) = (k.task_priority(victim), k.task_mcp(victim));
    assert_eq!(k.cs_tcb_set_priority(t, in_d(0), 11), SysResult::Denied, "above the caller's MCP");
    assert_eq!(k.cs_tcb_set_mcp(t, in_d(0), 11), SysResult::Denied);
    assert_eq!((k.task_priority(victim), k.task_mcp(victim)), (p0, m0), "a refusal changes nothing");
    assert_eq!(k.cs_tcb_set_priority(t, in_d(0), 7), SysResult::Ok(0));
    assert_eq!(k.task_priority(victim), Some(7));
    assert_eq!(k.cs_tcb_set_mcp(t, in_d(0), 9), SysResult::Ok(0));
    assert_eq!(k.task_mcp(victim), Some(9));
    assert_ne!(p0, Some(7));

    // a handler by pointer; a Memory capability as handler is refused and NOTHING else in the request is applied
    assert_eq!(k.cs_tcb_configure(t, in_d(0), Some(3), None, Some((6, 4)), None), SysResult::Denied, "a Memory capability is not a fault endpoint");
    assert_eq!(k.task_priority(victim), Some(7), "the priority in the refused request was not applied");
    assert_eq!(k.fault_handler_of(victim), None);
    assert_eq!(k.cs_tcb_configure(t, in_d(0), Some(3), None, Some((5, 4)), Some(5)), SysResult::Ok(0));
    assert_eq!((k.task_priority(victim), k.fault_handler_of(victim)), (Some(3), Some(handler)));
    assert_eq!(k.cs_copy(t, in_d(1), in_d(0), Rights::READ), Ok(()));
    assert_eq!(k.cs_tcb_set_priority(t, in_d(1), 2), SysResult::Denied, "a read-only Task capability configures nothing");
    assert_eq!(k.task_priority(victim), Some(3));
}

const P1: u64 = 0xA000_0000;
const P2: u64 = 0xB000_0000;

/// **A task retyped BY a task is born in the retyper's scheduling partition** (seL4: a new thread takes the current domain), and it is dispatched only in that partition's windows once
/// admitted; the plain `retype` (no calling task) does NOT inherit: the task stays parked and keeps its home partition until an authority places or admits it.
/// Planted faults: the new task is born in the kernel partition / in another partition / the plain retype also inherits -> this goes RED.
#[test]
fn a_task_retyped_by_a_task_is_born_in_the_retypers_partition_and_runs_only_in_its_windows() {
    let (mut k, ut, t, _h) = world();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_partition_schedule_sealed(&auth, vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }]), SysResult::Ok(2));
    assert_eq!(k.move_task_partition_sealed(&auth, t, P1), SysResult::Ok(KERNEL_ASPACE_ROOT));

    let child = new_task(&mut k, t, 0);
    assert_eq!(k.sched_partition_of(child), Some(P1), "born in the retyper's partition");
    assert_ne!(k.sched_partition_of(child), Some(KERNEL_ASPACE_ROOT), "not partition 0 (the kernel's)");
    assert_ne!(k.sched_partition_of(child), Some(P2), "and not another partition");
    assert!(k.awaiting_placement(child), "still parked: inheriting a domain is not an admission");

    // the plain retype has no calling task: parked, home partition, nothing inherited
    let ids = |k: &Kernel| -> Vec<u64> { k.stride_snapshot().2.iter().map(|r| r.0).collect() };
    let before = ids(&k);
    k.retype(&ut, RetypeKind::Task, 1).unwrap();
    let plain = *ids(&k).iter().find(|i| !before.contains(i)).expect("the plain retype made a task");
    assert_eq!(k.sched_partition_of(plain), Some(KERNEL_ASPACE_ROOT), "no inheritance without a calling task");
    assert!(k.awaiting_placement(plain));

    // admitted, the child runs only in P1's windows (never in P2's)
    assert_eq!(k.admit_task_object(&k.sealed_spawn_cap(Rights::WRITE), child, false), Ok(()));
    let mut in_p1 = 0;
    for i in 0..8 {
        match k.schedule_partitioned() {
            Dispatch::BestEffort(id) if id == child => {
                assert_eq!(i % 2, 0, "the child ran in a P2 window");
                in_p1 += 1;
            }
            _ => {}
        }
    }
    assert!(in_p1 > 0, "the child ran in P1's windows");
}

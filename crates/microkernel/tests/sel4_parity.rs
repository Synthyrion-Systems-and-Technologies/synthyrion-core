// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SEL4-PARITY (lane VALPARITY-N, 2026-10-19): the SYNTHYRION counterparts of the sel4test properties that
//! `90_support/parity/sel4test/catalogue.tsv` marks MISSING-BUILD or PARTIAL-with-a-buildable-gap. Each test names the sel4test
//! test id whose PROPERTY it checks (the id and its one-line title are facts; no sel4test code is used) and goes through the
//! authenticated dispatcher, `Kernel::syscall_sealed`, the only one that grants authority.
//!
//! Every test is FAIL-FIRST: the planted fault that turns it RED is stated in its doc and was run (see the commit message).
#![forbid(unsafe_code)]
#![allow(deprecated)] // spawn is the retained first-party boot spawn the sibling kernel tests use; admission is not under test

use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use microkernel::{Dispatch, Kernel, Window, KERNEL_ASPACE_ROOT};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001")
}

fn send(k: &mut Kernel, from: u64, to: u64, rights: Rights, msg: u64) -> SysResult {
    let cap = k.sealed_endpoint_cap(to, rights);
    k.syscall_sealed(from, SealedRequest { call: Syscall::Send, cap, args: [msg, 0, 0, 0] })
}

fn recv(k: &mut Kernel, who: u64, rights: Rights) -> SysResult {
    let cap = k.sealed_endpoint_cap(who, rights);
    k.syscall_sealed(who, SealedRequest { call: Syscall::Recv, cap, args: [0; 4] })
}

/// **IPCRIGHTS0002 -- receiving needs the READ right.** A task holding a capability on its OWN endpoint that lacks READ is refused,
/// and the queued message stays queued (the refusal must not consume it). With READ the same message arrives.
/// Planted fault: `Recv` stops checking rights (the authority gate answers Ok for any request) -> the write-only receive succeeds.
#[test]
fn ipcrights0002_receive_needs_read_and_a_refused_receive_consumes_nothing() {
    let mut k = kernel();
    let a = k.spawn();
    let b = k.spawn();
    assert_eq!(send(&mut k, a, b, Rights::WRITE, 77), SysResult::Ok(0));
    assert_eq!(recv(&mut k, b, Rights::WRITE), SysResult::Denied, "a write-only capability must not receive");
    assert_eq!(recv(&mut k, b, Rights::EMPTY), SysResult::Denied, "an empty capability must not receive");
    assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(1), "the refused receives must leave the message queued");
    assert_eq!(recv(&mut k, b, Rights::READ), SysResult::Ok(77), "with READ the very same message arrives");
}

/// **NBWAIT0001 -- a non-blocking receive on an empty queue returns at once and says so.** The kernel never blocks inside a receive:
/// an empty inbox answers `WouldBlock`, repeatedly, and the first message sent afterwards is delivered exactly once.
/// Planted fault: an empty inbox answers `Ok(0)` (a phantom message) -> the first assertion goes RED.
#[test]
fn nbwait0001_receive_on_an_empty_inbox_returns_would_block_every_time() {
    let mut k = kernel();
    let a = k.spawn();
    let b = k.spawn();
    for _ in 0..3 {
        assert_eq!(recv(&mut k, b, Rights::READ), SysResult::WouldBlock);
    }
    assert_eq!(send(&mut k, a, b, Rights::WRITE, 5), SysResult::Ok(0));
    assert_eq!(recv(&mut k, b, Rights::READ), SysResult::Ok(5));
    assert_eq!(recv(&mut k, b, Rights::READ), SysResult::WouldBlock, "the message is delivered exactly once");
}

/// **IPC0004 / IPC1004 -- a non-blocking send never blocks the sender, and a send to a task that does not exist is refused, not queued.**
/// The sender keeps running; the message to a live peer is queued in order behind earlier ones.
/// Planted fault: a send to an unknown task is answered Ok(0) (silently dropped) -> the Invalid assertion goes RED.
#[test]
fn ipc0004_send_never_blocks_is_ordered_and_refuses_an_unknown_peer() {
    let mut k = kernel();
    let a = k.spawn();
    let b = k.spawn();
    for m in [1, 2, 3] {
        assert_eq!(send(&mut k, a, b, Rights::WRITE, m), SysResult::Ok(0));
    }
    assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(3));
    assert_eq!(recv(&mut k, b, Rights::READ), SysResult::Ok(1));
    assert_eq!(recv(&mut k, b, Rights::READ), SysResult::Ok(2));
    assert_eq!(recv(&mut k, b, Rights::READ), SysResult::Ok(3));
    assert_eq!(send(&mut k, a, 9_999, Rights::WRITE, 1), SysResult::Invalid, "a send to a task that does not exist must be refused");
}

/// **CNODEOP0002 / CNODEOP0007 -- withdrawing the capabilities over ONE endpoint refuses later use of them and disturbs no other endpoint.**
/// Both copies of a capability minted before the revoke stop working (revocation works against copies); a capability over another
/// endpoint, and a fresh one minted over the revoked endpoint AFTER the revoke, still work.
/// Planted fault: `revoke_object_caps` is made a no-op -> the post-revoke send is Ok and the first assertion goes RED.
#[test]
fn cnodeop0007_revoking_one_endpoints_capabilities_refuses_every_copy_and_spares_the_others() {
    let mut k = kernel();
    let a = k.spawn();
    let b = k.spawn();
    let c = k.spawn();
    let to_b = k.sealed_endpoint_cap(b, Rights::WRITE);
    let to_b_copy = to_b;
    let to_c = k.sealed_endpoint_cap(c, Rights::WRITE);
    let req = |cap, m| SealedRequest { call: Syscall::Send, cap, args: [m, 0, 0, 0] };
    assert_eq!(k.syscall_sealed(a, req(to_b, 1)), SysResult::Ok(0), "control: the capability works before the revoke");
    k.revoke_object_caps(b);
    assert_eq!(k.syscall_sealed(a, req(to_b, 2)), SysResult::Denied, "the revoked capability must be refused");
    assert_eq!(k.syscall_sealed(a, req(to_b_copy, 3)), SysResult::Denied, "so must its copy");
    assert_eq!(k.syscall_sealed(a, req(to_c, 4)), SysResult::Ok(0), "a capability over ANOTHER endpoint is untouched");
    assert_eq!(send(&mut k, a, b, Rights::WRITE, 5), SysResult::Ok(0), "a capability minted after the revoke works");
    assert_eq!(k.inbox_snapshot(b).map(|v| v.len()), Some(2), "only the pre-revoke message and the post-revoke one were delivered");
}

/// **DOMAINS0002 (the property, in SYNTHYRION's terms) -- a time window that names a partition no task runs in dispatches nothing and lends its
/// ticks to nobody.** A kernel-space task exists; a schedule whose only window names an unrelated partition leaves it unrun for as many
/// ticks as are asked; the control schedule that names the task's partition runs it every tick.
/// Planted fault: an empty window falls back to the 2-tier scheduler (lends the tick) -> the task runs and the first loop goes RED.
#[test]
fn domains0002_a_window_for_a_partition_with_no_task_runs_nothing() {
    let mut k = kernel();
    let t = k.spawn();
    assert!(k.set_partition_schedule(vec![Window { partition: 0xDEAD_0000, ticks: 2 }]));
    for _ in 0..8 {
        assert_eq!(k.schedule_partitioned(), Dispatch::Idle, "a window nobody owns must not lend its tick");
    }
    assert_eq!(k.ran(t), 0);
    assert!(k.set_partition_schedule(vec![Window { partition: KERNEL_ASPACE_ROOT, ticks: 2 }]));
    for _ in 0..4 {
        assert_eq!(k.schedule_partitioned(), Dispatch::BestEffort(t), "control: the owning partition's window runs the task");
    }
    assert_eq!(k.ran(t), 4);
}

/// **DOMAINS0000 (refusals) -- a schedule that cannot be honoured is refused whole and changes nothing.** An empty schedule, a window of zero
/// ticks, and a window naming the parked "nowhere" partition 0 are each refused, and a previously installed schedule keeps running.
/// Planted fault: the zero-tick window is accepted -> the refusal assertion goes RED.
#[test]
fn domains0000_a_refused_schedule_leaves_the_installed_one_running() {
    let mut k = kernel();
    let t = k.spawn();
    assert!(k.set_partition_schedule(vec![Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }]));
    assert!(!k.set_partition_schedule(vec![]));
    assert!(!k.set_partition_schedule(vec![Window { partition: 0xBEEF_0000, ticks: 0 }]), "a zero-tick window (in a real partition) is refused");
    assert!(!k.set_partition_schedule(vec![Window { partition: 0, ticks: 3 }]));
    assert_eq!(k.schedule_partitioned(), Dispatch::BestEffort(t), "the earlier schedule is still the one in force");
}

/// **SCHED0002 / SCHED0003 -- suspend and resume are idempotent and a suspended task is never dispatched.** A blocked task is skipped by
/// the scheduler however many ticks pass; resuming an already-runnable task changes nothing; blocking twice then resuming once makes it
/// run again (a block is a state, not a counter).
/// Planted fault: `set_blocked` leaves the task in the run queue -> the blocked task is dispatched and the first loop goes RED.
#[test]
fn sched0003_a_blocked_task_is_never_dispatched_and_block_is_a_state_not_a_counter() {
    let mut k = kernel();
    let a = k.spawn();
    let b = k.spawn();
    k.set_blocked(a);
    k.set_blocked(a);
    for _ in 0..10 {
        assert_eq!(k.schedule(), Some(b), "only the runnable task may run");
    }
    assert_eq!(k.ran(a), 0);
    k.set_runnable(b);
    k.set_runnable(a);
    let mut seen = [false, false];
    for _ in 0..6 {
        match k.schedule() {
            Some(x) if x == a => seen[0] = true,
            Some(x) if x == b => seen[1] = true,
            other => panic!("unexpected dispatch {other:?}"),
        }
    }
    assert!(seen[0] && seen[1], "after one resume each, both tasks run again");
}

// ── placement and teardown (THREADS0004/5 and VSPACE0001, in SYNTHYRION's terms) ────────────────────────────────────────────────────────

use synthyrion_abi::Request;
use synthyrion_appreg::Admitted;
use synthyrion_caps::{Cap, ObjKind};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::Sandboxer;

fn confined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1)
}

fn unconfined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::first_party()), 1)
}

fn mem_call(k: &mut Kernel, id: u64, call: Syscall, args: [u64; 4]) -> SysResult {
    #[allow(deprecated)] // the unsealed shape, as the sibling placement proofs use; authority is not what is under test
    k.syscall(id, Request { call, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args })
}

fn live_box(sb: &mut Sandboxer) -> synthyrion_sandbox::SessionBox {
    sb.open_session(&[Permission::Storage, Permission::Cookies], &[Permission::Storage], ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 })
}

/// **THREADS0004 / THREADS0005 (the property, in SYNTHYRION's terms) -- a task acquires an address space exactly once, from a box, and no
/// malformed placement gives it one.** Placing an UNKNOWN task is refused and creates nothing; placing an UNCONFINED task (it is not
/// awaiting a space) is refused and leaves it in the kernel's space; placing a task a SECOND time is refused and its root does not move.
/// Planted fault: `place` stops requiring `awaiting_placement` -> the unconfined and the second placement succeed and this goes RED.
#[test]
fn threads0004_a_task_gets_an_address_space_once_and_malformed_placements_are_refused() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let b1 = live_box(&mut sb);
    let b2 = live_box(&mut sb);
    let (p1, p2) = (b1.placement().expect("live"), b2.placement().expect("live"));

    assert!(!k.place(9_999, &p1), "an unknown task cannot be placed");
    assert_eq!(k.task_count(), 0, "and the attempt created no task");

    let free = unconfined(&mut k);
    let before = k.aspace_root(free);
    assert!(!k.place(free, &p1), "an unconfined task is not awaiting a space: placing it is refused");
    assert_eq!(k.aspace_root(free), before, "and its root did not move");

    let t = confined(&mut k);
    assert!(k.awaiting_placement(t));
    assert!(k.place(t, &p1), "control: the parked task is placed once");
    let root = k.aspace_root(t);
    assert!(!k.place(t, &p2), "a second placement is refused");
    assert_eq!(k.aspace_root(t), root, "and the task stays in the first box");
}

/// **VSPACE0001 -- unmapping a page after its space was deleted is refused and changes nothing.** The control proves the unmap works while the
/// box lives; after the box is disposed the same request is answered Invalid (the task went with its box), the tree stays gone and no frame
/// is released a second time.
/// Planted fault: `dispose` stops reaping the dead box's tasks -> the unmap reaches a dead root and this goes RED.
#[test]
fn vspace0001_unmapping_after_the_space_is_deleted_is_refused_and_releases_nothing() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    let t = confined(&mut k);
    assert!(k.place(t, &b.placement().expect("live")));
    assert_eq!(mem_call(&mut k, t, Syscall::MapMemory, [0x4000, 4096, 0, 0]), SysResult::Ok(0x4000));
    assert_eq!(mem_call(&mut k, t, Syscall::Unmap, [0x4000, 0, 0, 0]), SysResult::Ok(4096), "control: unmapping works while the box lives");
    assert_eq!(mem_call(&mut k, t, Syscall::MapMemory, [0x8000, 4096, 0, 0]), SysResult::Ok(0x8000));

    assert!(sb.close(&mut b));
    assert!(k.dispose(&b.disposal().expect("scrubbed")));
    assert_eq!(k.address_space_count(), 0);
    assert_eq!(mem_call(&mut k, t, Syscall::Unmap, [0x8000, 0, 0, 0]), SysResult::Invalid, "the space is gone: nothing to unmap");
    assert_eq!(k.address_space_count(), 0, "the refused unmap did not re-create a tree");
}

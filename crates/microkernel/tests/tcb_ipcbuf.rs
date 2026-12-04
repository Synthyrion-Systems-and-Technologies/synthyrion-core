// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F8 remainder (SEL4-EQUIV): the IPC-buffer binding of a TCB (seL4 `TCB_SetIPCBuffer`). The kernel records and validates it: the address is `IPC_BUFFER_BYTES`-aligned, the whole buffer lies inside
//! a range the task has mapped, an unmap that takes the page away takes the binding with it, and the call needs WRITE on the Task capability. Each test names the plant that turns it RED:
//! `cargo test -p microkernel --test tcb_ipcbuf --features <plant>`. HOST strength.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained boot spawn the sibling kernel tests use; admission is not under test

use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_caps::{Cap, ObjKind, Rights};
use microkernel::{Kernel, IPC_BUFFER_BYTES};

const PAGE: u64 = 4096;
const BASE: u64 = 0x40_0000;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.f8.ipcbuf.testssynt.microkernel.f8.ipcbuf.tests")
}

fn map(k: &mut Kernel, id: u64, virt: u64, len: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args: [virt, len, 0, 0] })
}

fn unmap(k: &mut Kernel, id: u64, virt: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::Unmap, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args: [virt, 0, 0, 0] })
}

fn task_with_page() -> (Kernel, u64) {
    let mut k = kernel();
    let t = k.spawn();
    assert_eq!(map(&mut k, t, BASE, PAGE), SysResult::Ok(BASE), "fixture: the page is mapped");
    (k, t)
}

/// **A buffer must be aligned.** Aligned inside the page binds; one byte off is `Invalid` and changes nothing. Plant `plant_tcb_ipcbuf_unaligned` -> RED.
#[test]
fn an_unaligned_buffer_is_refused_and_an_aligned_one_binds() {
    let (mut k, t) = task_with_page();
    let c = k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(k.tcb_set_ipc_buffer(&c, BASE + 1), SysResult::Invalid);
    assert_eq!(k.ipc_buffer_of(t), None, "a refusal changes nothing");
    assert_eq!(k.tcb_set_ipc_buffer(&c, BASE + IPC_BUFFER_BYTES), SysResult::Ok(0));
    assert_eq!(k.ipc_buffer_of(t), Some(BASE + IPC_BUFFER_BYTES));
}

/// **The whole buffer must be backed by one mapped range.** Outside any mapping, straddling the end of the page, and an overflowing address are `Invalid`; the last aligned slot of the page binds. Plant
/// `plant_tcb_ipcbuf_unbacked` -> RED.
#[test]
fn a_buffer_must_lie_wholly_inside_a_mapped_range() {
    let (mut k, t) = task_with_page();
    let c = k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(k.tcb_set_ipc_buffer(&c, BASE + PAGE), SysResult::Invalid, "the page after the mapping");
    assert_eq!(k.tcb_set_ipc_buffer(&c, 0x1000_0000), SysResult::Invalid, "nowhere near a mapping");
    assert_eq!(k.tcb_set_ipc_buffer(&c, u64::MAX - (IPC_BUFFER_BYTES - 1)), SysResult::Invalid, "a buffer whose end overflows");
    assert_eq!(k.tcb_set_ipc_buffer(&c, BASE + PAGE - IPC_BUFFER_BYTES / 2), SysResult::Invalid, "half of it past the end (and unaligned)");
    assert_eq!(k.ipc_buffer_of(t), None);
    assert_eq!(k.tcb_set_ipc_buffer(&c, BASE + PAGE - IPC_BUFFER_BYTES), SysResult::Ok(0), "the last aligned slot of the page");
}

/// **An unmap takes the binding with it.** After the backing page is unmapped the task has no IPC buffer (it is not left pointing at memory it no longer has), and it cannot be re-bound to an unmapped page. The stored address is
/// re-validated against the live mappings on every read. Plant `plant_tcb_ipcbuf_stale` -> RED.
#[test]
fn unmapping_the_backing_page_removes_the_binding() {
    let (mut k, t) = task_with_page();
    let c = k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(k.tcb_set_ipc_buffer(&c, BASE), SysResult::Ok(0));
    assert_eq!(k.ipc_buffer_of(t), Some(BASE));
    assert_eq!(unmap(&mut k, t, BASE), SysResult::Ok(PAGE));
    assert_eq!(k.ipc_buffer_of(t), None, "the page is gone, so is the buffer");
    assert_eq!(k.tcb_set_ipc_buffer(&c, BASE), SysResult::Invalid, "and it cannot be bound to an unmapped page");
}

/// **Zero unbinds; the call needs WRITE on a Task capability; an unknown task is `Invalid`.** Plant `plant_tcb_nogate` -> RED.
#[test]
fn unbinding_and_the_authority_it_needs() {
    let (mut k, t) = task_with_page();
    let w = k.sealed_task_cap(t, Rights::WRITE);
    let r = k.sealed_task_cap(t, Rights::READ);
    assert_eq!(k.tcb_set_ipc_buffer(&r, BASE), SysResult::Denied, "READ only");
    assert_eq!(k.ipc_buffer_of(t), None);
    assert_eq!(k.tcb_set_ipc_buffer(&w, BASE), SysResult::Ok(0));
    assert_eq!(k.tcb_set_ipc_buffer(&w, 0), SysResult::Ok(0), "zero unbinds");
    assert_eq!(k.ipc_buffer_of(t), None);
    let ghost = k.sealed_task_cap(9999, Rights::WRITE);
    assert_eq!(k.tcb_set_ipc_buffer(&ghost, BASE), SysResult::Invalid, "no such task");
}

/// **Each task has its own buffer.** Binding one task's buffer leaves another's alone.
#[test]
fn a_binding_is_per_task() {
    let mut k = kernel();
    let (a, b) = (k.spawn(), k.spawn());
    assert_eq!(map(&mut k, a, BASE, PAGE), SysResult::Ok(BASE));
    assert_eq!(map(&mut k, b, BASE + 0x10_0000, PAGE), SysResult::Ok(BASE + 0x10_0000)); // both are unconfined tasks in the one kernel space: distinct addresses
    let ca = k.sealed_task_cap(a, Rights::WRITE);
    assert_eq!(k.tcb_set_ipc_buffer(&ca, BASE + IPC_BUFFER_BYTES), SysResult::Ok(0));
    assert_eq!(k.ipc_buffer_of(a), Some(BASE + IPC_BUFFER_BYTES));
    assert_eq!(k.ipc_buffer_of(b), None);
}

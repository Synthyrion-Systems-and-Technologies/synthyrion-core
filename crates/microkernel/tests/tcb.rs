// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B5 (lane X86-KERNEL): TCB operations as capability-gated calls -- configure, suspend / resume, read / write registers. Each test names the cargo
//! feature (a PLANT, never shipped) that turns it RED: `cargo test -p microkernel --test tcb --features <plant>`.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{Kernel, Received, TcbConfig, RFLAGS_FORBIDDEN, TCB_REGS, TCB_RFLAGS, TCB_RIP};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.b5.tcb.test.001synt.microkernel.b5.tcb.test.001")
}

fn dispatches(k: &mut Kernel, n: usize) -> Vec<u64> {
    (0..n).filter_map(|_| k.schedule_weighted()).collect()
}

fn good_regs() -> [u64; TCB_REGS] {
    let mut r = [0u64; TCB_REGS];
    r[0] = 0xAA;
    r[7] = 0x7000_0000; // rsp
    r[TCB_RIP] = 0x40_0000;
    r[TCB_RFLAGS] = 0x202; // IF | reserved bit 1
    r
}

/// **A suspended task is not dispatched, and runs again after resume.** Planted fault `plant_tcb_keeprunning`: suspend leaves the task runnable -> RED.
#[test]
fn a_suspended_task_is_never_dispatched_and_resume_runs_it_again() {
    let mut k = kernel();
    let (a, b) = (k.spawn(), k.spawn());
    let ac = k.sealed_task_cap(a, Rights::WRITE);
    assert!(dispatches(&mut k, 8).contains(&a), "before the suspend both run");
    assert_eq!(k.tcb_suspend(&ac), SysResult::Ok(0));
    assert!(k.tcb_is_suspended(a));
    let ran = dispatches(&mut k, 40);
    assert!(!ran.contains(&a), "a suspended task is never dispatched");
    assert!(ran.contains(&b), "the other task still runs");
    assert_eq!(k.tcb_suspend(&ac), SysResult::Ok(0), "suspend is idempotent");
    assert_eq!(k.tcb_resume(&ac), SysResult::Ok(0));
    assert!(!k.tcb_is_suspended(a));
    assert!(dispatches(&mut k, 8).contains(&a), "after resume it runs again");
    assert_eq!(k.tcb_resume(&ac), SysResult::Invalid, "resuming a task that is not suspended is Invalid");
}

/// **Every call verifies the capability under THIS kernel.** A READ-only capability cannot suspend, resume, write or configure; a capability another kernel
/// minted cannot do anything; a capability of the wrong kind cannot either. Planted fault `plant_tcb_nogate`: the gate trusts the capability's fields -> RED.
#[test]
fn every_tcb_call_is_gated_by_a_verified_capability() {
    let mut k = kernel();
    let (a, boss) = (k.spawn(), k.spawn());
    let ro = k.sealed_task_cap(a, Rights::READ);
    let foreign = Kernel::with_secret(*b"another.kernel.secret.xxxxxxxxxxanother.kernel.secret.xxxxxxxxxx").sealed_task_cap(a, Rights::READ.union(Rights::WRITE));
    let ep = k.sealed_endpoint_cap(a, Rights::READ.union(Rights::WRITE));
    for c in [&ro, &foreign, &ep] {
        assert_eq!(k.tcb_suspend(c), SysResult::Denied);
        assert!(!k.tcb_is_suspended(a), "a refused suspend changed nothing");
        assert_eq!(k.tcb_resume(c), SysResult::Denied);
        assert_eq!(k.tcb_write_registers(c, &good_regs()), SysResult::Denied);
        assert_eq!(k.tcb_configure(boss, &k.sealed_task_cap(boss, Rights::WRITE), c, &TcbConfig::default()), SysResult::Denied);
    }
    assert_eq!(k.tcb_read_registers(&foreign), Err(SysResult::Denied));
    assert_eq!(k.tcb_read_registers(&ep), Err(SysResult::Denied));
}

/// **Registers are read and written only while the task is suspended**, a READ capability reads and cannot write, and what was written is what is read.
/// Planted fault `plant_tcb_runningregs`: the suspension check is dropped -> RED.
#[test]
fn registers_are_readable_and_writable_only_while_suspended() {
    let mut k = kernel();
    let a = k.spawn();
    let (w, r) = (k.sealed_task_cap(a, Rights::WRITE), k.sealed_task_cap(a, Rights::READ));
    assert_eq!(k.tcb_write_registers(&w, &good_regs()), SysResult::Invalid, "a running task's registers are not the kernel's to edit");
    assert_eq!(k.tcb_read_registers(&r), Err(SysResult::Invalid));
    assert_eq!(k.tcb_suspend(&w), SysResult::Ok(0));
    assert_eq!(k.tcb_read_registers(&r), Ok([0; TCB_REGS]), "all zero until a context is written");
    assert_eq!(k.tcb_write_registers(&r, &good_regs()), SysResult::Denied, "a READ capability cannot write");
    assert_eq!(k.tcb_write_registers(&w, &good_regs()), SysResult::Ok(0));
    assert_eq!(k.tcb_read_registers(&r), Ok(good_regs()), "the context read back is the one written");
    assert_eq!(k.tcb_resume(&w), SysResult::Ok(0));
    assert_eq!(k.tcb_read_registers(&r), Err(SysResult::Invalid), "resumed: not readable again");
}

/// **A context may not hand a user task privilege.** Each forbidden flags bit is refused and the saved context is unchanged; the reserved bit 1 must be
/// set. Planted fault `plant_tcb_anyflags`: any flags accepted -> RED.
#[test]
fn a_context_with_privileged_flags_is_refused_and_changes_nothing() {
    let mut k = kernel();
    let a = k.spawn();
    let (w, r) = (k.sealed_task_cap(a, Rights::WRITE), k.sealed_task_cap(a, Rights::READ));
    assert_eq!(k.tcb_suspend(&w), SysResult::Ok(0));
    assert_eq!(k.tcb_write_registers(&w, &good_regs()), SysResult::Ok(0));
    for bit in [12u32, 13, 14, 17, 19, 20] {
        let mut bad = good_regs();
        bad[TCB_RFLAGS] |= 1 << bit;
        assert!(bad[TCB_RFLAGS] & RFLAGS_FORBIDDEN != 0);
        assert_eq!(k.tcb_write_registers(&w, &bad), SysResult::Invalid, "flags bit {bit} must be refused");
        assert_eq!(k.tcb_read_registers(&r), Ok(good_regs()), "a refused write left the context as it was");
    }
    let mut no_reserved = good_regs();
    no_reserved[TCB_RFLAGS] = 0;
    assert_eq!(k.tcb_write_registers(&w, &no_reserved), SysResult::Invalid, "bit 1 is architecturally always set");
}

/// **Configure is all-or-nothing and obeys the maximum controlled priority.** With MCP 5: priority 3 and a fault handler that is refused changes
/// NOTHING (the priority is not applied); priority 6 is Denied; a valid configure applies every field. Planted fault `plant_tcb_partial`: the priority is
/// applied before the handler is checked -> RED.
#[test]
fn configure_is_all_or_nothing_and_bounded_by_the_maximum_controlled_priority() {
    let mut k = kernel();
    let (boss, t, h) = (k.spawn(), k.spawn(), k.spawn());
    let boss_root = k.sealed_task_cap(boss, Rights::WRITE);
    assert_eq!(k.set_task_mcp_sealed(&k.sealed_schedule_cap(Rights::WRITE), boss, 5), SysResult::Ok(0));
    let tc = k.sealed_task_cap(t, Rights::WRITE);
    let read_only_ep = k.sealed_endpoint_cap(h, Rights::READ);
    let bad = TcbConfig { priority: Some(3), fault_handler: Some(&read_only_ep), ..Default::default() };
    assert_eq!(k.tcb_configure(boss, &boss_root, &tc, &bad), SysResult::Denied);
    assert_eq!(k.task_priority(t), None, "a refused configure applied nothing");
    let too_high = TcbConfig { priority: Some(6), ..Default::default() };
    assert_eq!(k.tcb_configure(boss, &boss_root, &tc, &too_high), SysResult::Denied, "above the authority's MCP");
    let mcp_too_high = TcbConfig { mcp: Some(6), ..Default::default() };
    assert_eq!(k.tcb_configure(boss, &boss_root, &tc, &mcp_too_high), SysResult::Denied);
    let ep = k.sealed_endpoint_cap(h, Rights::WRITE);
    let good = TcbConfig { priority: Some(3), mcp: Some(2), fault_handler: Some(&ep), weight: Some(7) };
    assert_eq!(k.tcb_configure(boss, &boss_root, &tc, &good), SysResult::Ok(0));
    assert_eq!(k.task_priority(t), Some(3));
    assert_eq!(k.weight(t), 7);
    // the handler really is installed: a fault is delivered to it
    let disp = k.raise_fault(t, microkernel::Fault { kind: microkernel::FaultKind::PageRead, addr: 0, ip: 0 });
    assert!(matches!(disp, microkernel::FaultDisposition::Delivered { .. }));
    // the authority must hold ITS OWN capability
    let other = k.sealed_task_cap(h, Rights::WRITE);
    assert_eq!(k.tcb_configure(boss, &other, &tc, &good), SysResult::Denied, "the authority capability must name the authority task");
}

/// **A suspension ends only the suspension.** A task blocked on a call stays blocked when it is suspended and resumed before the answer, and a reply that
/// arrives WHILE suspended is kept: the task runs after the resume, not before. Planted fault `plant_tcb_wakesuspended`: a wake reaches a suspended task -> RED.
#[test]
fn a_reply_that_arrives_while_suspended_is_kept_and_the_task_runs_only_after_resume() {
    let mut k = kernel();
    let (client, server) = (k.spawn(), k.spawn());
    let ep_w = k.sealed_endpoint_cap(server, Rights::WRITE);
    let ep_r = k.sealed_endpoint_cap(server, Rights::READ);
    assert_eq!(k.call(client, &ep_w, 7, &[]), SysResult::Ok(0));
    let reply = match k.receive(server, &ep_r) {
        Ok(Received::Call { reply, .. }) => reply,
        other => panic!("expected the call, got {other:?}"),
    };
    let cc = k.sealed_task_cap(client, Rights::WRITE);
    assert_eq!(k.tcb_suspend(&cc), SysResult::Ok(0));
    assert_eq!(k.reply(server, &reply, 99, &[]), SysResult::Ok(0));
    assert!(!dispatches(&mut k, 30).contains(&client), "the answered but suspended client does not run");
    assert_eq!(k.tcb_resume(&cc), SysResult::Ok(0));
    assert!(dispatches(&mut k, 10).contains(&client), "after the resume the answered client runs");
}

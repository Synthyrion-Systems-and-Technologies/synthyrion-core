// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B14 (HYPERVISOR-PLACE-1, 2026-10-19): the VCPU kernel object, the EPT objects and VM-exit delivery as a fault message to a user-level VMM -- the irreducible privileged
//! part of virtualisation, as capability-checked kernel objects (`microkernel/src/vcpu.rs`). Each test names the property it checks and the planted fault that turns it RED:
//!   cargo test -p microkernel --test vcpu --features plant_hv_noframecheck     (the frame capability's rights are not compared with what the guest is given)
//!   cargo test -p microkernel --test vcpu --features plant_hv_noperm           (the EPT answers "allowed" for any access to a mapped page)
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use hypervisor::{Access, AccessFault, Perms};
use microkernel::{ExitDisposition, ExitInfo, Fault, FaultKind, HvError, Kernel, Received, RetypeKind, VcpuPoll, VcpuRegs, VcpuState, VMEXIT_EPT_VIOLATION};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001")
}

struct Vm {
    k: Kernel,
    hv: synthyrion_capauth::SealedCap,
    ept: synthyrion_capauth::SealedCap,
    frames: Vec<synthyrion_capauth::SealedCap>,
    ut: synthyrion_capauth::SealedCap,
}

fn vm() -> Vm {
    let mut k = kernel();
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("an EPT");
    let ut = k.create_root_untyped(8).expect("an untyped region");
    let frames = k.retype(&ut, RetypeKind::Frame, 6).expect("frames");
    Vm { k, hv, ept, frames, ut }
}

fn exit_ept(gpa: u64, write: bool) -> ExitInfo {
    ExitInfo { reason: VMEXIT_EPT_VIOLATION, qualification: if write { hypervisor::EPTQ_ACCESS_WRITE } else { hypervisor::EPTQ_ACCESS_READ }, gpa, rip: 0x1000, instr_len: 3 }
}

// ───────────────────────────────────────────────── EPT objects: who may map what, with which rights ─────────────────────────────────────────────

/// **A guest page is mapped only by presenting the host frame's capability, and the guest never gets more than the mapper held.** A read-only frame capability
/// (attenuated from the retyped READ|WRITE|MAP one) maps read-only; asking for write is `Denied` and nothing is mapped. A write mapping needs WRITE on the frame.
/// Planted fault (`plant_hv_noframecheck`): the frame is judged for MAP only -> the read-only frame maps writable and this goes RED.
#[test]
fn a_mapping_never_exceeds_the_rights_of_the_frame_capability_that_made_it() {
    let mut v = vm();
    let ro_frame = v.frames[0].attenuate(Rights::READ.union(Rights::MAP));
    assert_eq!(v.k.ept_map(&v.ept, 0x1000, &ro_frame, Perms::rw()), Err(HvError::Denied), "write asked, WRITE not held");
    assert_eq!(v.k.ept_mapped_pages(&v.ept), Some(0), "a refused map changes nothing");
    assert_eq!(v.k.ept_map(&v.ept, 0x1000, &ro_frame, Perms::ro()), Ok(()));
    assert!(v.k.ept_access(&v.ept, 0x1000, Access::Read).is_ok());
    assert_eq!(v.k.ept_access(&v.ept, 0x1000, Access::Write), Err(AccessFault::Protection), "the guest cannot write what its mapper could not");
    // a frame capability with no MAP is no authority to map at all
    let no_map = v.frames[1].attenuate(Rights::READ.union(Rights::WRITE));
    assert_eq!(v.k.ept_map(&v.ept, 0x2000, &no_map, Perms::ro()), Err(HvError::Denied));
    // the full capability maps read-write
    assert_eq!(v.k.ept_map(&v.ept, 0x2000, &v.frames[1], Perms::rw()), Ok(()));
    assert!(v.k.ept_access(&v.ept, 0x2000, Access::Write).is_ok());
}

/// **Capabilities are the only authority.** A capability of the wrong kind, one for a different object, a revoked one and a forged one (minted by another kernel) are each
/// refused for every EPT/VCPU call; the hypervisor authority is needed to create anything; an EPT capability without MAP cannot map.
#[test]
fn the_wrong_capability_is_refused_everywhere() {
    let mut v = vm();
    let other = kernel();
    let forged_hv = other.sealed_hv_cap(Rights::WRITE); // same secret in tests! use a kernel with another secret
    let mut foreign = Kernel::with_secret(*b"another.kernel.secret.xxxxxxxxxxanother.kernel.secret.xxxxxxxxxx");
    let foreign_hv = foreign.sealed_hv_cap(Rights::WRITE);
    let _ = forged_hv;
    assert_eq!(v.k.ept_create(&foreign_hv).err(), Some(HvError::Denied), "another kernel's authority is nothing here");
    assert_eq!(v.k.ept_create(&v.k.sealed_hv_cap(Rights::READ)).err(), Some(HvError::Denied), "the authority without WRITE creates nothing");
    // an untyped or frame capability is not an EPT
    assert_eq!(v.k.ept_map(&v.ut, 0x1000, &v.frames[0], Perms::ro()), Err(HvError::Denied));
    assert_eq!(v.k.ept_map(&v.frames[0], 0x1000, &v.frames[1], Perms::ro()), Err(HvError::Denied));
    // an EPT without MAP maps nothing
    let weak = v.ept.attenuate(Rights::READ);
    assert_eq!(v.k.ept_map(&weak, 0x1000, &v.frames[0], Perms::ro()), Err(HvError::Denied));
    // a foreign EPT capability
    let fept = foreign.ept_create(&foreign_hv).unwrap();
    assert_eq!(v.k.ept_map(&fept, 0x1000, &v.frames[0], Perms::ro()), Err(HvError::Denied));
    // a revoked EPT capability stops working
    assert_eq!(v.k.ept_map(&v.ept, 0x3000, &v.frames[2], Perms::ro()), Ok(()));
    let id = v.ept.object();
    v.k.revoke_object_caps(id);
    assert_eq!(v.k.ept_map(&v.ept, 0x4000, &v.frames[3], Perms::ro()), Err(HvError::Denied), "revoked");
}

/// **The EPT answers like the hardware walk would.** Unmapped is `Unmapped`, a permission miss is `Protection`: a read-write page cannot be fetched from, a code page cannot
/// be written, a data read of an execute-only... (not asked: that needs the CPU bit). W^X is refused at map time; a second mapping of a guest page is refused; unaligned and
/// empty requests are `Invalid`.
/// Planted fault (`plant_hv_noperm`): any mapped page allows any access -> the write to the code page succeeds and this goes RED.
#[test]
fn the_ept_enforces_permissions_wx_and_overlap_below_the_guest() {
    let mut v = vm();
    assert_eq!(v.k.ept_map(&v.ept, 0x1000, &v.frames[0], Perms::rx()), Ok(()));
    assert_eq!(v.k.ept_map(&v.ept, 0x2000, &v.frames[1], Perms::rw()), Ok(()));
    assert!(v.k.ept_access(&v.ept, 0x1000, Access::Execute).is_ok());
    assert!(v.k.ept_access(&v.ept, 0x1000, Access::Read).is_ok());
    assert_eq!(v.k.ept_access(&v.ept, 0x1000, Access::Write), Err(AccessFault::Protection), "a code page is not writable");
    assert_eq!(v.k.ept_access(&v.ept, 0x2000, Access::Execute), Err(AccessFault::Protection), "a data page is not executable");
    assert_eq!(v.k.ept_access(&v.ept, 0x9000, Access::Read), Err(AccessFault::Unmapped));
    let wx = Perms { read: true, write: true, execute: true };
    assert_eq!(v.k.ept_map(&v.ept, 0x3000, &v.frames[2], wx), Err(HvError::WriteExecute));
    assert_eq!(v.k.ept_map(&v.ept, 0x1000, &v.frames[2], Perms::ro()), Err(HvError::AlreadyMapped));
    assert_eq!(v.k.ept_map(&v.ept, 0x3001, &v.frames[2], Perms::ro()), Err(HvError::Invalid), "unaligned");
    assert_eq!(v.k.ept_map(&v.ept, 0x3000, &v.frames[2], Perms { read: false, write: false, execute: false }), Err(HvError::Invalid), "no access at all");
    // the host address the guest page lands on is the frame's, byte for byte
    let phys = v.k.retyped_frame_phys(&v.frames[0]).unwrap();
    assert_eq!(v.k.ept_access(&v.ept, 0x1234, Access::Read), Ok(phys + 0x234));
}

/// **A protected host range is unreachable, and a deleted frame takes its guest mappings with it.** The kernel declares a range (its own pages); a frame inside it cannot be
/// mapped. Revoking the untyped deletes the frames, and the guest then faults (Unmapped) on pages that were mapped: no dangling translation to freed memory.
#[test]
fn protected_ranges_are_unreachable_and_a_deleted_frame_unmaps_itself() {
    let mut v = vm();
    let p0 = v.k.retyped_frame_phys(&v.frames[0]).unwrap();
    assert_eq!(v.k.hv_protect(&v.k.sealed_hv_cap(Rights::READ), p0, 4096), Err(HvError::Denied));
    assert_eq!(v.k.hv_protect(&v.hv, p0, 4096), Ok(()));
    assert_eq!(v.k.ept_map(&v.ept, 0x1000, &v.frames[0], Perms::ro()), Err(HvError::HitsProtected), "the frame is in a protected range");
    assert_eq!(v.k.ept_map(&v.ept, 0x1000, &v.frames[1], Perms::rw()), Ok(()));
    assert!(v.k.ept_access(&v.ept, 0x1000, Access::Write).is_ok());
    // revoke everything made from the untyped
    loop {
        match v.k.revoke_untyped_step(&v.ut, 4).unwrap() {
            microkernel::RevokeStep::Done { .. } => break,
            microkernel::RevokeStep::More { .. } => {}
        }
    }
    assert_eq!(v.k.ept_access(&v.ept, 0x1000, Access::Read), Err(AccessFault::Unmapped), "the freed frame is not reachable through the EPT");
    assert_eq!(v.k.ept_mapped_pages(&v.ept), Some(0));
}

// ───────────────────────────────────────────────── VCPU objects: VM-exit as a fault message ─────────────────────────────────────────────────

struct Guest {
    vm: Vm,
    vmm: u64,
    task: u64,
    vcpu: synthyrion_capauth::SealedCap,
    vid: u64,
}

fn guest() -> Guest {
    let mut vm = vm();
    let vmm = vm.k.spawn();
    let task = vm.k.spawn();
    assert_eq!(vm.k.set_fault_handler(&vm.k.sealed_task_cap(task, Rights::WRITE), &vm.k.sealed_endpoint_cap(vmm, Rights::WRITE)), SysResult::Ok(0));
    let vcpu = vm.k.vcpu_create(&vm.hv, &vm.ept, &vm.k.sealed_task_cap(task, Rights::WRITE)).expect("a vcpu");
    let vid = vcpu.object();
    vm.k.vcpu_set_regs(&vcpu, VcpuRegs { rip: 0x1000, rsp: 0x8000, rflags: 2, gp: [0; 15] }).unwrap();
    Guest { vm, vmm, task, vcpu, vid }
}

fn vmm_rx(g: &mut Guest) -> Result<Received, SysResult> {
    let cap = g.vm.k.sealed_endpoint_cap(g.vmm, Rights::READ);
    g.vm.k.receive(g.vmm, &cap)
}

/// **A VM-exit reaches the VMM as a fault message, and the guest waits for the answer.** Enter the VCPU, report a CPUID exit: the bound task is suspended, the VMM's
/// `receive` returns `Received::Fault { task, kind VmExit, addr = the exit reason, ip = the guest RIP }`, the VCPU is Waiting and cannot be entered; the VMM reads the exit and
/// the registers through the VCPU capability, edits a register, answers with reply word 0, and the next poll says Runnable with the edited register.
#[test]
fn a_vm_exit_is_a_fault_message_to_the_vmm_and_its_reply_resumes_the_guest() {
    let mut g = guest();
    assert_eq!(g.vm.k.vcpu_enter(g.vid), None, "a stopped VCPU is not enterable");
    g.vm.k.vcpu_start(&g.vcpu).unwrap();
    let entry = g.vm.k.vcpu_enter(g.vid).expect("enterable now");
    assert_eq!(entry.regs.rip, 0x1000);
    assert_eq!(g.vm.k.vcpu_state(&g.vcpu), Some(VcpuState::Running));
    let mut regs = entry.regs;
    regs.rip = 0x1002;
    regs.gp[0] = 0x1111; // rax
    let exit = ExitInfo { reason: 10, qualification: 0, gpa: 0, rip: 0x1002, instr_len: 2 }; // 10 = CPUID
    assert_eq!(g.vm.k.vcpu_exited(g.vid, exit, regs), ExitDisposition::Delivered { handler: g.vmm });
    assert_eq!(g.vm.k.vcpu_enter(g.vid), None, "waiting for the VMM: not enterable");
    assert_eq!(g.vm.k.vcpu_poll(g.vid), VcpuPoll::Waiting);
    let Ok(Received::Fault { task, fault, reply }) = vmm_rx(&mut g) else { panic!("the VMM got no fault message") };
    assert_eq!(task, g.task);
    assert_eq!(fault, Fault { kind: FaultKind::VmExit, addr: 10, ip: 0x1002 });
    assert_eq!(FaultKind::VmExit.code(), 7, "the stable message word");
    // the VMM reads what happened and changes the guest
    assert_eq!(g.vm.k.vcpu_exit_info(&g.vcpu), Some(exit));
    let mut r = g.vm.k.vcpu_regs(&g.vcpu).unwrap();
    assert_eq!(r.gp[0], 0x1111);
    r.gp[0] = 0x2222;
    r.rip += 0; // already past the CPUID
    g.vm.k.vcpu_set_regs(&g.vcpu, r).unwrap();
    assert_eq!(g.vm.k.reply(g.vmm, &reply, 0, &[]), SysResult::Ok(0));
    assert_eq!(g.vm.k.vcpu_poll(g.vid), VcpuPoll::Runnable);
    let again = g.vm.k.vcpu_enter(g.vid).expect("resumed");
    assert_eq!(again.regs.gp[0], 0x2222, "the guest resumes with the register the VMM wrote");
    assert_eq!(g.vm.k.vcpu_exit_count(&g.vcpu), Some(1));
}

/// **The VMM can stop the guest, and a restart does not resume it.** Reply word 1 stops the VCPU (it stays stopped until `vcpu_start`); a `restart_task` of the bound
/// task is a stop too, never an implicit resume.
#[test]
fn a_nonzero_reply_or_a_restart_stops_the_guest() {
    let mut g = guest();
    g.vm.k.vcpu_start(&g.vcpu).unwrap();
    let e = g.vm.k.vcpu_enter(g.vid).unwrap();
    assert!(matches!(g.vm.k.vcpu_exited(g.vid, ExitInfo { reason: 12, ..ExitInfo::default() }, e.regs), ExitDisposition::Delivered { .. })); // 12 = HLT
    let Ok(Received::Fault { reply, .. }) = vmm_rx(&mut g) else { panic!() };
    assert_eq!(g.vm.k.reply(g.vmm, &reply, 1, &[]), SysResult::Ok(0));
    assert_eq!(g.vm.k.vcpu_poll(g.vid), VcpuPoll::Stopped);
    assert_eq!(g.vm.k.vcpu_enter(g.vid), None);
    g.vm.k.vcpu_start(&g.vcpu).unwrap();
    let e = g.vm.k.vcpu_enter(g.vid).unwrap();
    g.vm.k.vcpu_exited(g.vid, ExitInfo { reason: 30, ..ExitInfo::default() }, e.regs);
    let _ = vmm_rx(&mut g);
    assert_eq!(g.vm.k.restart_task(&g.vm.k.sealed_task_cap(g.task, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(g.vm.k.vcpu_poll(g.vid), VcpuPoll::Stopped, "a restart is not a resume");
}

/// **An EPT violation is a message until the page is mapped, then the guest runs.** The guest touches an unmapped page: the exit reaches the VMM with the guest-physical
/// address; the VMM maps a frame there (with a capability it holds) and replies 0; the guest resumes. A violation the model already allows (another VCPU mapped it
/// meanwhile) resumes at once with NO message.
#[test]
fn an_ept_violation_reaches_the_vmm_which_maps_the_page_and_resumes_the_guest() {
    let mut g = guest();
    g.vm.k.vcpu_start(&g.vcpu).unwrap();
    let e = g.vm.k.vcpu_enter(g.vid).unwrap();
    let ex = exit_ept(0x5000, true);
    assert!(matches!(g.vm.k.vcpu_exited(g.vid, ex, e.regs), ExitDisposition::Delivered { .. }));
    let Ok(Received::Fault { fault, reply, .. }) = vmm_rx(&mut g) else { panic!() };
    assert_eq!(fault.kind, FaultKind::VmExit);
    assert_eq!(fault.addr, u64::from(VMEXIT_EPT_VIOLATION));
    let info = g.vm.k.vcpu_exit_info(&g.vcpu).unwrap();
    assert_eq!(info.gpa, 0x5000);
    let frame = g.vm.frames[4].clone();
    assert_eq!(g.vm.k.ept_map(&g.vm.ept, info.gpa & !0xFFF, &frame, Perms::rw()), Ok(()));
    assert_eq!(g.vm.k.reply(g.vmm, &reply, 0, &[]), SysResult::Ok(0));
    assert_eq!(g.vm.k.vcpu_poll(g.vid), VcpuPoll::Runnable);
    // the guest runs again and touches the same page: the hardware (modelled) allows it, so a STALE exit for it resumes with no message
    let e = g.vm.k.vcpu_enter(g.vid).unwrap();
    assert_eq!(g.vm.k.vcpu_exited(g.vid, exit_ept(0x5000, true), e.regs), ExitDisposition::Resume);
    assert!(matches!(vmm_rx(&mut g), Ok(Received::Empty)), "a stale violation sends no message");
    // a write to a page mapped READ-ONLY is a real violation and does reach the VMM
    assert_eq!(g.vm.k.ept_map(&g.vm.ept, 0x6000, &g.vm.frames[5], Perms::ro()), Ok(()));
    let e = g.vm.k.vcpu_enter(g.vid).unwrap();
    assert!(matches!(g.vm.k.vcpu_exited(g.vid, exit_ept(0x6000, true), e.regs), ExitDisposition::Delivered { .. }));
}

/// **No VMM, no guest.** A VCPU whose task has no fault handler is Dead after its first exit; a VCPU cannot be bound twice to one task; creating one needs the hypervisor
/// authority, a Task capability with WRITE, and an existing task.
#[test]
fn a_vcpu_without_a_handler_dies_and_creation_is_gated() {
    let mut vm = vm();
    let t = vm.k.spawn();
    let tcap = vm.k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(vm.k.vcpu_create(&vm.k.sealed_hv_cap(Rights::READ), &vm.ept, &tcap).err(), Some(HvError::Denied), "authority without WRITE");
    assert_eq!(vm.k.vcpu_create(&vm.hv, &vm.ept, &vm.k.sealed_task_cap(t, Rights::READ)).err(), Some(HvError::Denied), "no WRITE over the task");
    assert_eq!(vm.k.vcpu_create(&vm.hv, &vm.ept, &vm.k.sealed_task_cap(9999, Rights::WRITE)).err(), Some(HvError::Invalid), "no such task");
    assert_eq!(vm.k.vcpu_create(&vm.hv, &vm.frames[0], &tcap).err(), Some(HvError::Denied), "a frame capability is not an EPT");
    let vcpu = vm.k.vcpu_create(&vm.hv, &vm.ept, &tcap).unwrap();
    assert_eq!(vm.k.vcpu_create(&vm.hv, &vm.ept, &tcap).err(), Some(HvError::Invalid), "one VCPU per task");
    vm.k.vcpu_start(&vcpu).unwrap();
    let e = vm.k.vcpu_enter(vcpu.object()).unwrap();
    assert_eq!(vm.k.vcpu_exited(vcpu.object(), ExitInfo { reason: 18, ..ExitInfo::default() }, e.regs), ExitDisposition::Dead);
    assert_eq!(vm.k.vcpu_state(&vcpu), Some(VcpuState::Dead));
    assert_eq!(vm.k.vcpu_poll(vcpu.object()), VcpuPoll::Dead);
    // a VCPU capability that was never made, or a task capability, is not a VCPU capability
    assert_eq!(vm.k.vcpu_start(&tcap).err(), Some(HvError::Denied));
    assert_eq!(vm.k.vcpu_destroy(&vcpu), Ok(()));
    assert_eq!(vm.k.vcpu_state(&vcpu), None, "destroyed: the capability no longer verifies");
}

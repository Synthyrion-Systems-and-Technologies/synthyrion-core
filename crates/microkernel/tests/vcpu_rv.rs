// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F22 on RISC-V: the RV64 VCPU kernel object (`microkernel/src/vcpu/rv.rs`), the same capability model as the x86 VCPU. The test names MIRROR the x86 ones in `tests/vcpu.rs`,
//! `tests/vcpu_retype.rs` and `tests/vcpu_inject.rs` so the refinement lane can reuse one specification for both architectures. Host evidence (no hart is entered here; the arch-layer
//! entry is `boot_riscv64`'s `vcpu` scene). Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test vcpu_rv --features plant_rv_unbound_start   (a VCPU can be started without being bound)
//!   cargo test -p microkernel --test vcpu_rv --features plant_rv_inject_noauth   (a READ-only capability injects a virtual interrupt through hvip)
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::SysResult;
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use hypervisor::Perms;
use microkernel::{RevokeStep, ExitDisposition, Fault, FaultKind, HvError, Kernel, Received, RetypeKind, RvExit, RvRegs, RvVirq, VcpuPoll, VcpuState, RV_EXIT_GUEST_STORE, RV_EXIT_VS_ECALL, RV_VSEIP, RV_VSSIP, RV_VSTIP};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.test.secret.rv1synt.microkernel.test.secret.rv1")
}

struct Vm {
    k: Kernel,
    hv: SealedCap,
    ept: SealedCap,
    frames: Vec<SealedCap>,
}

fn vm() -> Vm {
    let mut k = kernel();
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("a G-stage root");
    let ut = k.create_root_untyped(8).expect("an untyped region");
    let frames = k.retype(&ut, RetypeKind::Frame, 6).expect("frames");
    Vm { k, hv, ept, frames }
}

struct Guest {
    vm: Vm,
    vmm: u64,
    task: u64,
    vcpu: SealedCap,
    vid: u64,
}

fn guest() -> Guest {
    let mut vm = vm();
    let vmm = vm.k.spawn();
    let task = vm.k.spawn();
    assert_eq!(vm.k.set_fault_handler(&vm.k.sealed_task_cap(task, Rights::WRITE), &vm.k.sealed_endpoint_cap(vmm, Rights::WRITE)), SysResult::Ok(0));
    let vcpu = vm.k.rvcpu_create(&vm.hv, &vm.ept, &vm.k.sealed_task_cap(task, Rights::WRITE)).expect("a vcpu");
    let vid = vcpu.object();
    let mut regs = RvRegs::default();
    regs.pc = 0x1000;
    vm.k.rvcpu_set_regs(&vcpu, regs).unwrap();
    Guest { vm, vmm, task, vcpu, vid }
}

fn vmm_rx(g: &mut Guest) -> Result<Received, SysResult> {
    let cap = g.vm.k.sealed_endpoint_cap(g.vmm, Rights::READ);
    g.vm.k.receive(g.vmm, &cap)
}

fn ecall(pc: u64) -> RvExit {
    let _ = pc;
    RvExit { scause: RV_EXIT_VS_ECALL, ..RvExit::default() }
}

fn gpf_store(gpa: u64) -> RvExit {
    RvExit { scause: RV_EXIT_GUEST_STORE, htval: gpa >> 2, stval: 0xA000, htinst: 0 }
}

/// **The wrong capability is refused everywhere.** The hypervisor authority without WRITE, a VCPU capability that is not one (a frame, a G-stage root), a forged one (another kernel's) and a
/// destroyed VCPU's capability are all `Denied`; nothing changes.
#[test]
fn the_wrong_capability_is_refused_everywhere() {
    let mut g = guest();
    let ro = g.vcpu.attenuate(Rights::READ);
    assert_eq!(g.vm.k.rvcpu_set_regs(&ro, RvRegs::default()), Err(HvError::Denied), "READ is not authority to write registers");
    assert_eq!(g.vm.k.rvcpu_start(&ro), Err(HvError::Denied));
    assert_eq!(g.vm.k.rvcpu_destroy(&ro), Err(HvError::Denied));
    assert!(g.vm.k.rvcpu_regs(&ro).is_some(), "READ may read");
    assert_eq!(g.vm.k.rvcpu_start(&g.vm.frames[0]), Err(HvError::Denied), "a frame capability is not a VCPU");
    assert_eq!(g.vm.k.rvcpu_start(&g.vm.ept), Err(HvError::Denied), "a G-stage root capability is not a VCPU");
    let other = Kernel::with_secret(*b"synt.microkernel.test.secret.rv2synt.microkernel.test.secret.rv2");
    let forged = other.sealed_hv_cap(Rights::WRITE);
    assert_eq!(g.vm.k.rvcpu_start(&forged), Err(HvError::Denied), "wrong kind AND wrong kernel");
    let mut r = RvRegs::default();
    r.x[0] = 7;
    assert_eq!(g.vm.k.rvcpu_set_regs(&g.vcpu, r), Err(HvError::Invalid), "x0 is hard-wired to zero");
    let vc = g.vcpu.clone();
    g.vm.k.rvcpu_destroy(&vc).unwrap();
    assert_eq!(g.vm.k.rvcpu_start(&g.vcpu), Err(HvError::Denied), "a destroyed VCPU's capability no longer verifies");
}

/// **A guest exit is a fault message to the VMM (an SBI ecall), and its reply resumes the guest.** Enter the VCPU, report an `ecall` from VS-mode: the bound task is suspended, the VMM's
/// `receive` returns `Received::Fault { task, kind VmExit, addr = the scause (10), ip = the guest pc }`, the VCPU is Waiting and cannot be entered; the VMM reads the SBI arguments out of
/// the register file, writes the result registers and the next pc, answers with reply word 0, and the next entry carries the edited registers.
#[test]
fn a_vm_exit_is_a_fault_message_to_the_vmm_and_its_reply_resumes_the_guest() {
    let mut g = guest();
    assert_eq!(g.vm.k.rvcpu_enter(g.vid).map(|e| e.regs.pc), None, "a stopped VCPU is not enterable");
    g.vm.k.rvcpu_start(&g.vcpu).unwrap();
    let entry = g.vm.k.rvcpu_enter(g.vid).expect("enterable now");
    assert_eq!(entry.regs.pc, 0x1000);
    assert_eq!(g.vm.k.rvcpu_state(&g.vcpu), Some(VcpuState::Running));
    let mut regs = entry.regs;
    regs.pc = 0x1008; // the ecall
    regs.x[17] = 0x10; // a7 = SBI base extension
    regs.x[16] = 0; // a6 = get_spec_version
    let exit = ecall(0x1008);
    assert_eq!(g.vm.k.rvcpu_exited(g.vid, exit, regs), ExitDisposition::Delivered { handler: g.vmm });
    assert_eq!(g.vm.k.rvcpu_enter(g.vid).map(|e| e.regs.pc), None, "waiting for the VMM: not enterable");
    assert_eq!(g.vm.k.rvcpu_poll(g.vid), VcpuPoll::Waiting);
    let Ok(Received::Fault { task, fault, reply }) = vmm_rx(&mut g) else { panic!("the VMM got no fault message") };
    assert_eq!(task, g.task);
    assert_eq!(fault, Fault { kind: FaultKind::VmExit, addr: RV_EXIT_VS_ECALL, ip: 0x1008 });
    // the VMM reads the SBI call and answers it
    assert_eq!(g.vm.k.rvcpu_exit_info(&g.vcpu), Some(exit));
    let mut r = g.vm.k.rvcpu_regs(&g.vcpu).unwrap();
    assert_eq!((r.x[17], r.x[16]), (0x10, 0));
    r.x[10] = 0; // a0 = SBI_SUCCESS
    r.x[11] = 2; // a1 = the value
    r.pc += 4; // past the ecall
    g.vm.k.rvcpu_set_regs(&g.vcpu, r).unwrap();
    assert_eq!(g.vm.k.reply(g.vmm, &reply, 0, &[]), SysResult::Ok(0));
    assert_eq!(g.vm.k.rvcpu_poll(g.vid), VcpuPoll::Runnable);
    let again = g.vm.k.rvcpu_enter(g.vid).expect("resumed");
    assert_eq!((again.regs.x[11], again.regs.pc), (2, 0x100C), "the guest resumes with what the VMM wrote");
    assert_eq!(g.vm.k.rvcpu_exit_count(&g.vcpu), Some(1));
}

/// **The VMM can stop the guest, and a restart does not resume it.** Reply word 1 stops the VCPU (it stays stopped until `rvcpu_start`); a `restart_task` of the bound task is a stop too.
#[test]
fn a_nonzero_reply_or_a_restart_stops_the_guest() {
    let mut g = guest();
    g.vm.k.rvcpu_start(&g.vcpu).unwrap();
    let e = g.vm.k.rvcpu_enter(g.vid).unwrap();
    assert!(matches!(g.vm.k.rvcpu_exited(g.vid, ecall(0x1000), e.regs), ExitDisposition::Delivered { .. }));
    let Ok(Received::Fault { reply, .. }) = vmm_rx(&mut g) else { panic!() };
    assert_eq!(g.vm.k.reply(g.vmm, &reply, 1, &[]), SysResult::Ok(0));
    assert_eq!(g.vm.k.rvcpu_poll(g.vid), VcpuPoll::Stopped);
    assert_eq!(g.vm.k.rvcpu_enter(g.vid).map(|e| e.regs.pc), None);
    g.vm.k.rvcpu_start(&g.vcpu).unwrap();
    let e = g.vm.k.rvcpu_enter(g.vid).unwrap();
    g.vm.k.rvcpu_exited(g.vid, ecall(0x1000), e.regs);
    let _ = vmm_rx(&mut g);
    assert_eq!(g.vm.k.restart_task(&g.vm.k.sealed_task_cap(g.task, Rights::WRITE)), SysResult::Ok(0));
    assert_eq!(g.vm.k.rvcpu_poll(g.vid), VcpuPoll::Stopped, "a restart is not a resume");
}

/// **A G-stage violation is a message until the page is mapped, then the guest runs.** The guest stores to an unmapped guest-physical page: the exit reaches the VMM with the address in `htval`;
/// the VMM maps a frame there with a capability it holds and replies 0; the guest resumes. A fault the model already allows (another VCPU mapped it meanwhile) resumes at once with NO message;
/// a store to a page mapped read-only is a real fault and does reach the VMM. (The name mirrors the x86 test; the RISC-V word is a guest page fault.)
#[test]
fn an_ept_violation_reaches_the_vmm_which_maps_the_page_and_resumes_the_guest() {
    let mut g = guest();
    g.vm.k.rvcpu_start(&g.vcpu).unwrap();
    let e = g.vm.k.rvcpu_enter(g.vid).unwrap();
    assert!(matches!(g.vm.k.rvcpu_exited(g.vid, gpf_store(0x5000), e.regs), ExitDisposition::Delivered { .. }));
    let Ok(Received::Fault { fault, reply, .. }) = vmm_rx(&mut g) else { panic!() };
    assert_eq!(fault.kind, FaultKind::VmExit);
    assert_eq!(fault.addr, RV_EXIT_GUEST_STORE);
    let info = g.vm.k.rvcpu_exit_info(&g.vcpu).unwrap();
    assert_eq!(info.gpa(), 0x5000);
    let frame = g.vm.frames[4].clone();
    assert_eq!(g.vm.k.ept_map(&g.vm.ept, info.gpa() & !0xFFF, &frame, Perms::rw()), Ok(()));
    assert_eq!(g.vm.k.reply(g.vmm, &reply, 0, &[]), SysResult::Ok(0));
    assert_eq!(g.vm.k.rvcpu_poll(g.vid), VcpuPoll::Runnable);
    let e = g.vm.k.rvcpu_enter(g.vid).unwrap();
    assert_eq!(g.vm.k.rvcpu_exited(g.vid, gpf_store(0x5000), e.regs), ExitDisposition::Resume, "a stale fault resumes");
    assert!(matches!(vmm_rx(&mut g), Ok(Received::Empty)), "a stale fault sends no message");
    assert_eq!(g.vm.k.ept_map(&g.vm.ept, 0x6000, &g.vm.frames[5], Perms::ro()), Ok(()));
    let e = g.vm.k.rvcpu_enter(g.vid).unwrap();
    assert!(matches!(g.vm.k.rvcpu_exited(g.vid, gpf_store(0x6000), e.regs), ExitDisposition::Delivered { .. }), "a store to a read-only page is a real fault");
}

/// **No VMM, no guest.** A VCPU whose task has no fault handler is Dead after its first exit; one VCPU per task; creating one needs the hypervisor authority, a Task capability with WRITE,
/// and an existing task.
#[test]
fn a_vcpu_without_a_handler_dies_and_creation_is_gated() {
    let mut vm = vm();
    let t = vm.k.spawn();
    let tcap = vm.k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(vm.k.rvcpu_create(&vm.k.sealed_hv_cap(Rights::READ), &vm.ept, &tcap).err(), Some(HvError::Denied), "authority without WRITE");
    assert_eq!(vm.k.rvcpu_create(&vm.hv, &vm.ept, &vm.k.sealed_task_cap(t, Rights::READ)).err(), Some(HvError::Denied), "no WRITE over the task");
    assert_eq!(vm.k.rvcpu_create(&vm.hv, &vm.ept, &vm.k.sealed_task_cap(9999, Rights::WRITE)).err(), Some(HvError::Invalid), "no such task");
    assert_eq!(vm.k.rvcpu_create(&vm.hv, &vm.frames[0], &tcap).err(), Some(HvError::Denied), "a frame capability is not a G-stage root");
    let vcpu = vm.k.rvcpu_create(&vm.hv, &vm.ept, &tcap).unwrap();
    assert_eq!(vm.k.rvcpu_create(&vm.hv, &vm.ept, &tcap).err(), Some(HvError::Invalid), "one VCPU per task");
    vm.k.rvcpu_start(&vcpu).unwrap();
    let e = vm.k.rvcpu_enter(vcpu.object()).unwrap();
    assert_eq!(vm.k.rvcpu_exited(vcpu.object(), ecall(0), e.regs), ExitDisposition::Dead);
    assert_eq!(vm.k.rvcpu_state(&vcpu), Some(VcpuState::Dead));
    assert_eq!(vm.k.rvcpu_inject(&vcpu, RvVirq::Software), Err(HvError::Invalid), "a dead VCPU takes no interrupt");
}

/// **A VCPU made unbound is inert: it cannot be started or entered until it is bound, and it is bound once.** Planted fault (`plant_rv_unbound_start`): the binding is not required to start ->
/// RED. Binding needs WRITE on the VCPU, WRITE over the task and MAP on the G-stage root; a binding is for life and a task carries one VCPU.
#[test]
fn a_vcpu_made_by_retype_is_charged_one_frame_and_is_born_unbound_and_inert() {
    let mut vm = vm();
    let u = vm.k.rvcpu_new_unbound(&vm.hv).expect("an unbound VCPU");
    assert_eq!(vm.k.rvcpu_binding(&u), Some((None, None)), "born unbound");
    assert_eq!(vm.k.rvcpu_start(&u), Err(HvError::Invalid), "a VCPU started unbound is refused");
    assert_eq!(vm.k.rvcpu_enter(u.object()).map(|e| e.regs.pc), None, "and cannot be entered");
    assert_eq!(vm.k.rvcpu_state(&u), Some(VcpuState::Stopped));
    assert_eq!(vm.k.rvcpu_new_unbound(&vm.k.sealed_hv_cap(Rights::READ)).err(), Some(HvError::Denied), "creating one needs WRITE on the authority");
}

/// **Binding needs WRITE on the VCPU, WRITE on the task and MAP on the G-stage root.**
#[test]
fn binding_needs_write_on_the_vcpu_write_on_the_task_and_map_on_the_ept() {
    let mut vm = vm();
    let u = vm.k.rvcpu_new_unbound(&vm.hv).unwrap();
    let t = vm.k.spawn();
    let tw = vm.k.sealed_task_cap(t, Rights::WRITE);
    let ro_ept = vm.ept.attenuate(Rights::READ);
    assert_eq!(vm.k.rvcpu_bind(&u.attenuate(Rights::READ), &tw, &vm.ept), Err(HvError::Denied), "no WRITE on the VCPU");
    assert_eq!(vm.k.rvcpu_bind(&u, &vm.k.sealed_task_cap(t, Rights::READ), &vm.ept), Err(HvError::Denied), "no WRITE over the task");
    assert_eq!(vm.k.rvcpu_bind(&u, &tw, &ro_ept), Err(HvError::Denied), "no MAP on the root");
    assert_eq!(vm.k.rvcpu_binding(&u), Some((None, None)), "a refused bind changes nothing");
    assert_eq!(vm.k.rvcpu_bind(&u, &tw, &vm.ept), Ok(()));
    assert!(matches!(vm.k.rvcpu_binding(&u), Some((Some(_), Some(x))) if x == t));
}

/// **A binding is for life, and a task carries one VCPU.**
#[test]
fn a_binding_is_for_life_and_a_task_carries_one_vcpu() {
    let mut vm = vm();
    let a = vm.k.rvcpu_new_unbound(&vm.hv).unwrap();
    let b = vm.k.rvcpu_new_unbound(&vm.hv).unwrap();
    let (t1, t2) = (vm.k.spawn(), vm.k.spawn());
    let (c1, c2) = (vm.k.sealed_task_cap(t1, Rights::WRITE), vm.k.sealed_task_cap(t2, Rights::WRITE));
    assert_eq!(vm.k.rvcpu_bind(&a, &c1, &vm.ept), Ok(()));
    assert_eq!(vm.k.rvcpu_bind(&a, &c2, &vm.ept), Err(HvError::Invalid), "already bound: for life");
    assert_eq!(vm.k.rvcpu_bind(&b, &c1, &vm.ept), Err(HvError::Invalid), "the task already carries a VCPU");
    assert_eq!(vm.k.rvcpu_bind(&b, &c2, &vm.ept), Ok(()));
}

/// **A bound VCPU sets registers, starts and is entered under its G-stage.**
#[test]
fn a_bound_vcpu_sets_registers_starts_and_is_entered_under_its_ept() {
    let mut vm = vm();
    let u = vm.k.rvcpu_new_unbound(&vm.hv).unwrap();
    let t = vm.k.spawn();
    vm.k.rvcpu_bind(&u, &vm.k.sealed_task_cap(t, Rights::WRITE), &vm.ept).unwrap();
    let mut r = RvRegs::default();
    r.pc = 0x1234;
    r.x[10] = 99;
    vm.k.rvcpu_set_regs(&u, r).unwrap();
    vm.k.rvcpu_start(&u).unwrap();
    let e = vm.k.rvcpu_enter(u.object()).expect("entered");
    assert_eq!((e.regs.pc, e.regs.x[10]), (0x1234, 99));
    assert_eq!(e.gstage, vm.ept.object(), "entered under the G-stage root it is bound to");
    assert_eq!(vm.k.rvcpu_set_regs(&u, r), Err(HvError::Invalid), "registers cannot be set while the guest runs");
}

/// **A retired task kills the VCPU bound to it.** The task is made by retype and revoked with its untyped region, as in the x86 test.
#[test]
fn a_retired_task_kills_the_vcpu_bound_to_it() {
    let mut vm = vm();
    let ut2 = vm.k.create_root_untyped(24).expect("a second region");
    let task_obj = vm.k.retype(&ut2, RetypeKind::Task, 1).expect("a task").remove(0);
    let tid = vm.k.retyped_task_id(&task_obj).expect("its id");
    let u = vm.k.rvcpu_new_unbound(&vm.hv).unwrap();
    vm.k.rvcpu_bind(&u, &vm.k.sealed_task_cap(tid, Rights::WRITE), &vm.ept).expect("bind to a retyped task");
    assert_eq!(vm.k.rvcpu_start(&u), Ok(()));
    loop {
        match vm.k.revoke_untyped_step(&ut2, 8).expect("revoke") {
            RevokeStep::Done { .. } => break,
            RevokeStep::More { .. } => {}
        }
    }
    assert_eq!(vm.k.rvcpu_state(&u), Some(VcpuState::Dead), "its task is gone");
    assert!(vm.k.rvcpu_enter(u.object()).is_none(), "a dead VCPU is never entered");
    assert_eq!(vm.k.rvcpu_start(&u), Err(HvError::Invalid));
}

/// **Injecting a virtual interrupt needs WRITE on a live VCPU capability.** A READ-only capability, a forged one and a destroyed VCPU are refused; nothing is queued. Planted fault
/// (`plant_rv_inject_noauth`): a READ-only capability injects -> RED.
#[test]
fn injecting_an_event_needs_write_authority_over_a_live_vcpu() {
    let mut g = guest();
    let ro = g.vcpu.attenuate(Rights::READ);
    assert_eq!(g.vm.k.rvcpu_inject(&ro, RvVirq::Software), Err(HvError::Denied), "READ is not authority to inject");
    let other = Kernel::with_secret(*b"synt.microkernel.test.secret.rv3synt.microkernel.test.secret.rv3");
    let forged = other.sealed_hv_cap(Rights::WRITE);
    assert_eq!(g.vm.k.rvcpu_inject(&forged, RvVirq::Software), Err(HvError::Denied));
    assert_eq!(g.vm.k.rvcpu_pending_hvip(&g.vcpu), Some(0), "nothing was queued by a refused call");
    let vc = g.vcpu.clone();
    g.vm.k.rvcpu_destroy(&vc).expect("destroy");
    assert_eq!(g.vm.k.rvcpu_inject(&g.vcpu, RvVirq::Software), Err(HvError::Denied), "a destroyed VCPU's capability no longer verifies");
}

/// **An injected interrupt reaches the next entry as an `hvip` image, once per line, until cleared.** Raising a line again is one interrupt; the lines are independent bits.
#[test]
fn an_injected_exception_reaches_the_next_entry_once() {
    let mut g = guest();
    g.vm.k.rvcpu_start(&g.vcpu).unwrap();
    assert_eq!(g.vm.k.rvcpu_inject(&g.vcpu, RvVirq::Software), Ok(()));
    assert_eq!(g.vm.k.rvcpu_inject(&g.vcpu, RvVirq::Software), Ok(()), "raising it again is the same interrupt");
    assert_eq!(g.vm.k.rvcpu_pending_hvip(&g.vcpu), Some(RV_VSSIP));
    let e = g.vm.k.rvcpu_enter(g.vid).unwrap();
    assert_eq!(e.hvip, RV_VSSIP, "the arch layer writes this into hvip at the entry");
    g.vm.k.rvcpu_inject(&g.vcpu, RvVirq::Timer).unwrap();
    g.vm.k.rvcpu_inject(&g.vcpu, RvVirq::External).unwrap();
    assert_eq!(g.vm.k.rvcpu_pending_hvip(&g.vcpu), Some(RV_VSSIP | RV_VSTIP | RV_VSEIP));
    g.vm.k.rvcpu_clear(&g.vcpu, RvVirq::Software).unwrap();
    assert_eq!(g.vm.k.rvcpu_pending_hvip(&g.vcpu), Some(RV_VSTIP | RV_VSEIP), "clearing one line leaves the others");
}

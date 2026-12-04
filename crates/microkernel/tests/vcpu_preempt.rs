// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a R5a / R5b evidence (HOST tests): the VCPU as a kernel-side thread. (R5a) An exit is reported only for a VCPU the arch layer ENTERED; one reported for a stopped, waiting or unknown VCPU
//! is `NotRunning` and reaches nobody. (R5b) A VMX-preemption-timer exit (basic reason 52) is the kernel's own forced exit of a guest that did not exit by itself: the VCPU stays Runnable,
//! the VMM is NOT asked (no fault message), the count moves, and a real exit in between is still a message. Planted faults:
//!   cargo test -p microkernel --test vcpu_preempt --features plant_hv_exit_unbound      (an exit is accepted for a VCPU that is not in guest mode)
//!   cargo test -p microkernel --test vcpu_preempt --features plant_hv_preempt_delivers   (a preemption exit is raised as a fault like any other)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{ExitDisposition, ExitInfo, Kernel, Received, RetypeKind, VcpuPoll, VcpuRegs, VcpuState, VMEXIT_PREEMPTION_TIMER};

struct G {
    k: Kernel,
    vmm: u64,
    vcpu: synthyrion_capauth::SealedCap,
    vid: u64,
}

fn guest() -> G {
    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("an EPT");
    let (vmm, task) = (k.spawn(), k.spawn());
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(task, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)), SysResult::Ok(0));
    let vcpu = k.vcpu_create(&hv, &ept, &k.sealed_task_cap(task, Rights::WRITE)).expect("a vcpu");
    let vid = vcpu.object();
    k.vcpu_set_regs(&vcpu, VcpuRegs { rip: 0x1000, rsp: 0x8000, rflags: 2, gp: [0; 15] }).expect("regs");
    let _ = RetypeKind::Frame;
    G { k, vmm, vcpu, vid }
}

fn rx(g: &mut G) -> Result<Received, SysResult> {
    let cap = g.k.sealed_endpoint_cap(g.vmm, Rights::READ);
    g.k.receive(g.vmm, &cap)
}

fn tick(rip: u64) -> ExitInfo {
    ExitInfo { reason: VMEXIT_PREEMPTION_TIMER, rip, ..ExitInfo::default() }
}

fn cpuid(rip: u64) -> ExitInfo {
    ExitInfo { reason: 10, rip, instr_len: 2, ..ExitInfo::default() }
}

fn start(g: &mut G) {
    g.k.vcpu_start(&g.vcpu).expect("start");
}

/// **R5b: a spinning guest is taken off the CPU on schedule and the VMM is never asked.** 50 timer exits: every one is `Resume`, the VCPU is Runnable again each time and can be entered
/// at once, the exit count and the preemption count both read 50, and the VMM's endpoint is EMPTY. Then a real exit (CPUID) is still a fault message, and after the VMM's answer the
/// spinning continues. Planted `plant_hv_preempt_delivers`: the first timer exit becomes a fault message -> RED.
#[test]
fn a_preemption_exit_is_the_kernels_own_and_never_a_message_to_the_vmm() {
    let mut g = guest();
    start(&mut g);
    for i in 0..50u64 {
        let e = g.k.vcpu_enter(g.vid).expect("a Runnable VCPU can be entered");
        assert_eq!(g.k.vcpu_exited(g.vid, tick(e.regs.rip + i), e.regs), ExitDisposition::Resume, "tick {i}");
        assert_eq!(g.k.vcpu_state(&g.vcpu), Some(VcpuState::Runnable));
    }
    assert!(matches!(rx(&mut g), Ok(Received::Empty)), "no fault message reached the VMM during the spin");
    assert_eq!((g.k.vcpu_exit_count(&g.vcpu), g.k.vcpu_preemptions(&g.vcpu)), (Some(50), Some(50)));
    // a real exit is still a message, and the guest resumes after the answer
    let e = g.k.vcpu_enter(g.vid).expect("enter");
    assert!(matches!(g.k.vcpu_exited(g.vid, cpuid(e.regs.rip), e.regs), ExitDisposition::Delivered { .. }));
    let Ok(Received::Fault { reply, .. }) = rx(&mut g) else { panic!("the CPUID exit must reach the VMM") };
    assert_eq!(g.k.reply(g.vmm, &reply, 0, &[]), SysResult::Ok(0));
    assert_eq!(g.k.vcpu_poll(g.vid), VcpuPoll::Runnable);
    assert_eq!(g.k.vcpu_preemptions(&g.vcpu), Some(50), "a real exit is not a preemption");
}

/// **R5a: an exit reported for a VCPU that is not in guest mode reaches nobody.** A VCPU that was never started, one waiting for its VMM's answer, one stopped by the VMM and one that does not
/// exist all answer `NotRunning`, no fault message is queued, and none of them moves the exit count. Planted `plant_hv_exit_unbound`: the state is not consulted -> the first case is delivered -> RED.
#[test]
fn an_exit_for_a_vcpu_that_is_not_in_guest_mode_is_refused_and_reaches_nobody() {
    let mut g = guest();
    // never started (Stopped)
    assert_eq!(g.k.vcpu_exited(g.vid, cpuid(0x1000), VcpuRegs::default()), ExitDisposition::NotRunning, "never started");
    assert!(matches!(rx(&mut g), Ok(Received::Empty)), "nothing queued for the VMM");
    assert_eq!(g.k.vcpu_exit_count(&g.vcpu), Some(0));
    // a VCPU that does not exist
    assert_eq!(g.k.vcpu_exited(0xDEAD_BEEF, cpuid(0x1000), VcpuRegs::default()), ExitDisposition::NotRunning, "unknown id");
    // running -> exit delivered -> WAITING for the answer: a second exit report is refused
    start(&mut g);
    let e = g.k.vcpu_enter(g.vid).expect("enter");
    assert!(matches!(g.k.vcpu_exited(g.vid, cpuid(e.regs.rip), e.regs), ExitDisposition::Delivered { .. }));
    assert_eq!(g.k.vcpu_exited(g.vid, cpuid(e.regs.rip), e.regs), ExitDisposition::NotRunning, "waiting for the VMM's answer: no guest is on the CPU");
    let Ok(Received::Fault { reply, .. }) = rx(&mut g) else { panic!("the first exit is a message") };
    assert!(matches!(rx(&mut g), Ok(Received::Empty)), "exactly ONE message, the refused report queued nothing");
    // the VMM stops the guest (reply word 1): Stopped, an exit report is refused
    assert_eq!(g.k.reply(g.vmm, &reply, 1, &[]), SysResult::Ok(0));
    assert_eq!(g.k.vcpu_poll(g.vid), VcpuPoll::Stopped);
    assert_eq!(g.k.vcpu_exited(g.vid, cpuid(0x1000), VcpuRegs::default()), ExitDisposition::NotRunning, "stopped");
    assert!(matches!(rx(&mut g), Ok(Received::Empty)));
}

/// **The arch layer reads the same preemption count the capability reader does.** After two timer exits `vcpu_preemption_count(id)` equals `vcpu_preemptions(&cap)` (2), and an unknown id reads 0. The hardware
/// scene compares this count with the one it kept itself.
#[test]
fn the_arch_layer_reads_the_preemption_count_by_id() {
    let mut g = guest();
    assert_eq!(g.k.vcpu_start(&g.vcpu), Ok(()));
    for rip in [0x1000u64, 0x1004] {
        let e = g.k.vcpu_enter(g.vid);
        assert!(e.is_some());
        let regs = VcpuRegs { rip, rsp: 0x8000, rflags: 2, gp: [0; 15] };
        assert_eq!(g.k.vcpu_exited(g.vid, tick(rip), regs), ExitDisposition::Resume);
    }
    assert_eq!(g.k.vcpu_preemption_count(g.vid), 2);
    assert_eq!(Some(g.k.vcpu_preemption_count(g.vid)), g.k.vcpu_preemptions(&g.vcpu));
    assert_eq!(g.k.vcpu_preemption_count(g.vid ^ 0xFFFF), 0, "an unknown VCPU reads 0");
}

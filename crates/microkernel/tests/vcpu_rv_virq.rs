// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F25d / F22 ON RISC-V -- THE VIRTUAL TIMER AND EXTERNAL INTERRUPT LINES ARE PER VCPU** (lane F26, 2026-11-04; HOST evidence; the guest run is `boot_riscv64`'s `run_virq` scene under QEMU, where the guest's OWN
//! handler prints the marker). The three `hvip` lines (VSSIP software, VSTIP timer, VSEIP external) are raised through a WRITE capability on ONE VCPU, ride in that VCPU's entry only, and stay until the VMM
//! clears them. The scene proved the software line; this is the timer and external lines, and that one VCPU's line never reaches another.
//! Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test vcpu_rv_virq --features plant_rv_virq_no_vstip     (a timer line is accepted and never raised)
//!   cargo test -p microkernel --test vcpu_rv_virq --features plant_rv_virq_wrong_vcpu    (an entry carries the PREVIOUS entry's lines)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use synthyrion_abi::SysResult;
use microkernel::{ExitDisposition, HvError, Kernel, Received, RvExit, RvRegs, RvVirq, VcpuPoll, RV_VSEIP, RV_VSSIP, RV_VSTIP};

struct W {
    k: Kernel,
    vmm: u64,
    a: SealedCap,
    b: SealedCap,
}

fn world() -> W {
    let mut k = Kernel::with_secret(*b"synt.microkernel.vcpu.rv.virq.01synt.microkernel.vcpu.rv.virq.01");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("a G-stage space");
    let (vmm, ta, tb) = (k.spawn(), k.spawn(), k.spawn());
    let mut vc = Vec::new();
    for t in [ta, tb] {
        assert_eq!(k.set_fault_handler(&k.sealed_task_cap(t, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)), SysResult::Ok(0));
        let c = k.rvcpu_create(&hv, &ept, &k.sealed_task_cap(t, Rights::WRITE)).expect("vcpu");
        k.rvcpu_set_regs(&c, RvRegs { pc: 0x1000, ..Default::default() }).expect("regs");
        k.rvcpu_start(&c).expect("start");
        vc.push(c);
    }
    let b = vc.pop().unwrap();
    let a = vc.pop().unwrap();
    W { k, vmm, a, b }
}

/// One entry, one exit answered: returns the `hvip` the ENTRY carried.
fn round(w: &mut W, which: bool) -> u64 {
    let c = if which { w.a.clone() } else { w.b.clone() };
    let e = w.k.rvcpu_enter(c.object()).expect("entered");
    let d = w.k.rvcpu_exited(c.object(), RvExit { scause: 10, ..Default::default() }, e.regs);
    assert!(matches!(d, ExitDisposition::Delivered { .. }));
    let Ok(Received::Fault { reply, .. }) = w.k.receive(w.vmm, &w.k.sealed_endpoint_cap(w.vmm, Rights::READ)) else { panic!("no fault message") };
    assert_eq!(w.k.reply(w.vmm, &reply, 0, &[]), SysResult::Ok(0));
    assert_eq!(w.k.rvcpu_poll(c.object()), VcpuPoll::Runnable);
    e.hvip
}

/// **A timer line and an external line each reach the VCPU they were raised on, and only that one.** A is raised VSTIP, B is raised VSEIP: A's entry carries exactly VSTIP, B's exactly VSEIP, in either
/// order of entry; clearing A's line does not touch B's. Planted faults: `plant_rv_virq_no_vstip` (A's entry carries nothing) and `plant_rv_virq_wrong_vcpu` (B's entry carries A's line) -> RED.
#[test]
fn a_timer_and_an_external_line_reach_only_the_vcpu_they_were_raised_on() {
    let mut w = world();
    assert_eq!(w.k.rvcpu_inject(&w.a, RvVirq::Timer), Ok(()));
    assert_eq!(w.k.rvcpu_inject(&w.b, RvVirq::External), Ok(()));
    assert_eq!(w.k.rvcpu_pending_hvip(&w.a), Some(RV_VSTIP), "A holds the timer line");
    assert_eq!(w.k.rvcpu_pending_hvip(&w.b), Some(RV_VSEIP), "B holds the external line");
    assert_eq!(round(&mut w, false), RV_VSEIP, "B's entry carries B's external line and nothing else");
    assert_eq!(round(&mut w, true), RV_VSTIP, "A's entry carries A's timer line and nothing else");
    assert_eq!(w.k.rvcpu_clear(&w.a, RvVirq::Timer), Ok(()));
    assert_eq!(w.k.rvcpu_pending_hvip(&w.b), Some(RV_VSEIP), "clearing A's line leaves B's");
    assert_eq!(round(&mut w, true), 0, "A's line is gone");
    assert_eq!(round(&mut w, false), RV_VSEIP, "a line stays until its own VCPU's VMM clears it");
}

/// **The three lines are independent bits, a line raised twice is one line, and raising needs WRITE.** A READ-only capability raises nothing (Denied); VSSIP | VSTIP | VSEIP can all be pending together.
#[test]
fn the_three_lines_are_independent_bits_raised_only_with_write() {
    let mut w = world();
    let ro = w.a.attenuate(Rights::READ);
    assert_eq!(w.k.rvcpu_inject(&ro, RvVirq::Timer), Err(HvError::Denied), "READ alone raises no line");
    assert_eq!(w.k.rvcpu_pending_hvip(&w.a), Some(0));
    for l in [RvVirq::Software, RvVirq::Timer, RvVirq::External, RvVirq::Timer] {
        assert_eq!(w.k.rvcpu_inject(&w.a, l), Ok(()));
    }
    assert_eq!(w.k.rvcpu_pending_hvip(&w.a), Some(RV_VSSIP | RV_VSTIP | RV_VSEIP), "all three, the timer line once");
    assert_eq!(w.k.rvcpu_clear(&w.a, RvVirq::Software), Ok(()));
    assert_eq!(w.k.rvcpu_pending_hvip(&w.a), Some(RV_VSTIP | RV_VSEIP));
}

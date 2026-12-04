// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22c -- THE NMI WINDOW** (lane F26/F22c, 2026-11-03; HOST test, the AMD guest run is the `inj_scene` NMI phase in QEMU TCG, VM strength). Before this, "NMI-window exiting not used (a held NMI
//! is re-decided at each entry)": an NMI requested while the guest was inside an NMI handler was either injected INTO the handler (AMD does not report NMI blocking, so nothing held it) or
//! re-decided only when something else made the VCPU exit. Now the kernel tracks NMI blocking itself on AMD (an injected NMI blocks until an `iret` has completed) and a held NMI asks for the exit
//! that fires when the blocking ENDS:
//!   * Intel: NMI-window exiting (primary control bit 22, exit reason 8) -- one control covering blocking by NMI, by STI and by MOV SS;
//!   * AMD: the IRET intercept (74h), then ONE single-stepped instruction (TF in the entry registers, #DB intercepted, 41h) so the `iret` has completed before the NMI goes in.
//! Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test vcpu_nmiwin --features plant_hv_nmi_nowindow         (a held NMI never asks for its window)
//!   cargo test -p microkernel --test vcpu_nmiwin --features plant_hv_nmi_noblocktrack     (an injected NMI does not block the next one: it is injected into the handler)
//!   cargo test -p microkernel --test vcpu_nmiwin --features plant_hv_nmi_unblock_at_iret  (the NMI is released AT the iret, before it has run)
//!   cargo test -p microkernel --test vcpu_nmiwin --features plant_hv_nmi_nostep           (no single-step: the entry after the IRET exit is not a step)
//! The arch-layer side (which VMCS / VMCB bits each decision sets) is `hypervisor::apply`'s own tests, with plants `plant_apply_nmi_window_dropped` / `plant_apply_iret_intercept_dropped`.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use hypervisor::inject::{Event, Inject, RFLAGS_TF};
use hypervisor::svm::{EXIT_EXCP_DB, EXIT_IRET};
use microkernel::{Backend, ExitDisposition, ExitInfo, Kernel, RetypeKind, VcpuRegs, VMEXIT_NMI_WINDOW};

struct W {
    k: Kernel,
    cap: SealedCap,
    id: u64,
}

fn world(backend: Backend) -> W {
    let mut k = Kernel::with_secret(*b"synt.microkernel.vcpu.nmiwin.001synt.microkernel.vcpu.nmiwin.001");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("an EPT");
    let ut = k.create_root_untyped(8).expect("an untyped region");
    let obj = k.retype(&ut, RetypeKind::Vcpu { backend }, 1).expect("a VCPU").remove(0);
    let cap = k.vcpu_cap(&obj).expect("its capability");
    let t = k.spawn();
    k.vcpu_bind(&cap, &k.sealed_task_cap(t, Rights::WRITE), &ept).expect("bind");
    // IF = 1 and no shadow: an NMI is deliverable right away
    k.vcpu_set_regs(&cap, VcpuRegs { rip: 0x1000, rsp: 0x8000, rflags: 2 | (1 << 9), gp: [0; 15] }).expect("regs");
    k.vcpu_start(&cap).expect("start");
    let id = cap.object();
    W { k, cap, id }
}

/// The handler of an NMI runs with IF clear (an interrupt gate clears it): the exit that follows the injection reports those registers.
fn handler_regs() -> VcpuRegs {
    VcpuRegs { rip: 0x2000, rsp: 0x7F00, rflags: 2, gp: [0; 15] }
}

/// Enter, then leave through an exit the kernel handles itself (a plain interrupt-window exit), reporting `regs`; returns what the entry carried.
fn enter_and_leave(w: &mut W, regs: VcpuRegs) -> Inject {
    let e = w.k.vcpu_enter(w.id).expect("entered");
    let d = w.k.vcpu_exited(w.id, ExitInfo { reason: microkernel::VMEXIT_INTERRUPT_WINDOW, ..Default::default() }, regs);
    assert_eq!(d, ExitDisposition::Resume);
    e.inject
}

/// Inject NMI #1 and run the guest into its handler (IF clear), leaving the VCPU Runnable and NMI-blocked.
fn into_handler(w: &mut W) {
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()));
    assert_eq!(enter_and_leave(w, handler_regs()), Inject::Event(Event::nmi()), "the first NMI goes in at once");
}

/// **AMD: an NMI requested while the first one's handler runs is HELD, and asks for the IRET watch** -- not the interrupt window (IF is clear in the handler, so that would never fire),
/// and not an immediate injection (that would nest). Planted faults: `plant_hv_nmi_noblocktrack` (the second NMI is injected at once -> RED), `plant_hv_nmi_nowindow` (it asks for the
/// interrupt window instead -> RED).
#[test]
fn an_amd_nmi_requested_inside_an_nmi_handler_is_held_and_asks_for_the_iret_watch() {
    let mut w = world(Backend::Svm);
    into_handler(&mut w);
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()), "a second request is accepted: it is the slot the first one left");
    assert_eq!(enter_and_leave(&mut w, handler_regs()), Inject::NmiWindow, "held: the kernel asks to be told when the handler's iret is about to run");
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(Some(Event::nmi())), "and it is still pending, not dropped");
    assert_eq!(enter_and_leave(&mut w, handler_regs()), Inject::NmiWindow, "re-decided at the next entry: still held while the handler runs");
}

/// **AMD: the IRET exit is followed by exactly ONE single-stepped instruction, and only the trap after it releases the NMI.** The sequence the arch layer sees: `NmiWindow` entry ->
/// IRET intercept (exit 74h) -> `NmiStep` entry with TF set in the registers (the VCPU's own registers keep the guest's flags) -> #DB (exit 41h) -> `Event(NMI)` entry. Planted faults:
/// `plant_hv_nmi_unblock_at_iret` (the NMI goes in at the IRET exit, before the `iret` has run -> RED), `plant_hv_nmi_nostep` (no step entry -> RED).
#[test]
fn an_amd_iret_exit_is_stepped_one_instruction_and_then_the_held_nmi_goes_in() {
    let mut w = world(Backend::Svm);
    into_handler(&mut w);
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()));
    assert_eq!(enter_and_leave(&mut w, handler_regs()), Inject::NmiWindow);

    // the handler reaches its `iret`: AMD exit code 74h, translated by the one place that translates AMD exits
    let e = w.k.vcpu_enter(w.id).expect("entered");
    assert_eq!(e.inject, Inject::NmiWindow);
    let at_iret = VcpuRegs { rip: 0x2040, ..handler_regs() };
    assert_eq!(w.k.vcpu_exited_svm(w.id, EXIT_IRET, 0, 0, at_iret.rip, 1, at_iret), ExitDisposition::Resume, "the IRET exit is the kernel's own: it never reaches the VMM");

    let step = w.k.vcpu_enter(w.id).expect("the step entry");
    assert_eq!(step.inject, Inject::NmiStep, "the next entry runs exactly the iret");
    assert_ne!(step.regs.rflags & RFLAGS_TF, 0, "TF is set in the registers the arch layer loads");
    assert_eq!(step.regs.rip, at_iret.rip, "at the iret itself");
    assert_eq!(w.k.vcpu_regs(&w.cap).map(|r| r.rflags & RFLAGS_TF), Some(0), "the VCPU's own registers do not carry the kernel's TF");
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(Some(Event::nmi())), "the held NMI waits until the iret has completed");

    // the iret ran (it popped IF = 1 back): the single-step trap, exit code 41h
    let after = VcpuRegs { rip: 0x1010, rsp: 0x8000, rflags: 2 | (1 << 9), gp: [0; 15] };
    assert_eq!(w.k.vcpu_exited_svm(w.id, EXIT_EXCP_DB, 0, 0, after.rip, 0, after), ExitDisposition::Resume, "the step trap is the kernel's own too");
    assert_eq!(w.k.vcpu_enter(w.id).expect("entered").inject, Inject::Event(Event::nmi()), "NOW the held NMI is injected");
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(None));
}

/// **Intel: a held NMI asks for NMI-window exiting whatever holds it, and the exit-8 releases it.** Intel REPORTS NMI blocking (interruptibility-state bit 3), so the kernel reads that and
/// needs no step. Covers blocking by NMI and by an STI shadow with the one control. Planted fault `plant_hv_nmi_nowindow` -> RED.
#[test]
fn an_intel_held_nmi_asks_for_the_nmi_window_and_the_window_exit_releases_it() {
    let mut w = world(Backend::Vmx);
    into_handler(&mut w);
    w.k.vcpu_report_intr_state(w.id, false, false, true); // after the exit: the hardware says "blocking by NMI"
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()));
    assert_eq!(enter_and_leave(&mut w, handler_regs()), Inject::NmiWindow, "NMI-window exiting");
    // the handler irets: the CPU leaves NMI blocking and exits with reason 8 at the next instruction boundary; the arch layer reports the interruptibility it reads AT that exit
    let _ = w.k.vcpu_enter(w.id).expect("entered");
    w.k.vcpu_report_intr_state(w.id, false, false, false);
    let after = VcpuRegs { rip: 0x1010, rsp: 0x8000, rflags: 2 | (1 << 9), gp: [0; 15] };
    assert_eq!(w.k.vcpu_exited(w.id, ExitInfo { reason: VMEXIT_NMI_WINDOW, ..Default::default() }, after), ExitDisposition::Resume, "exit reason 8 is the kernel's own");
    assert_eq!(w.k.vcpu_enter(w.id).expect("entered").inject, Inject::Event(Event::nmi()), "released");

    // blocking by an STI shadow is the same control (SDM Table 26-6: no NMI blocking AND no STI / MOV-SS blocking)
    let mut w = world(Backend::Vmx);
    w.k.vcpu_report_intr_state(w.id, true, false, false);
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()));
    assert_eq!(w.k.vcpu_enter(w.id).expect("entered").inject, Inject::NmiWindow, "held by an STI shadow: NMI-window exiting, not the interrupt window");
}

/// **AMD: a hold that is only an STI shadow keeps the interrupt window** (the shadow ends by itself after one instruction; the IRET watch would wait for an `iret` that may never come).
#[test]
fn an_amd_nmi_held_only_by_an_sti_shadow_keeps_the_interrupt_window() {
    let mut w = world(Backend::Svm);
    w.k.vcpu_report_intr_state(w.id, true, false, false);
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()));
    assert_eq!(w.k.vcpu_enter(w.id).expect("entered").inject, Inject::Window);
}

/// **A pending vector does not hide the held NMI.** In an NMI handler IF is clear, so a pending external vector would ask for the interrupt window; the NMI window is the one that
/// matters (the vector goes in after, when the handler has returned and IF is set again). Planted fault `plant_hv_nmi_nowindow` -> RED.
#[test]
fn a_pending_vector_does_not_hide_a_held_nmi() {
    let mut w = world(Backend::Svm);
    into_handler(&mut w);
    assert_eq!(w.k.vcpu_inject(&w.cap, 0x41), Ok(()));
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()));
    assert_eq!(enter_and_leave(&mut w, handler_regs()), Inject::NmiWindow);
    assert_eq!(w.k.vcpu_pending_irqs(&w.cap), Some(1), "and the vector is still pending");
}

/// **STATED LIMIT: a guest that already has TF set at its `iret` cannot be single-stepped by the kernel** (its own trap would be indistinguishable from ours), so for it the held NMI is
/// released AT the `iret` instead. This test pins that limit -- it is the only way an NMI can nest, and it is named in 12.13 of the interface doc.
#[test]
fn a_guest_that_single_steps_itself_releases_the_nmi_at_the_iret_a_stated_limit() {
    let mut w = world(Backend::Svm);
    into_handler(&mut w);
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()));
    assert_eq!(enter_and_leave(&mut w, handler_regs()), Inject::NmiWindow);
    let _ = w.k.vcpu_enter(w.id).expect("entered");
    let at_iret = VcpuRegs { rip: 0x2040, rflags: 2 | RFLAGS_TF, ..handler_regs() };
    assert_eq!(w.k.vcpu_exited_svm(w.id, EXIT_IRET, 0, 0, at_iret.rip, 1, at_iret), ExitDisposition::Resume);
    assert_eq!(w.k.vcpu_enter(w.id).expect("entered").inject, Inject::Event(Event::nmi()), "released at the iret: no step entry");
}

/// **A stale IRET watch is dropped, not left to fire forever**: an IRET exit with nothing held (the handler had already finished before anything was requested) still takes the step
/// entry, and that entry is what clears the standing intercept.
#[test]
fn an_iret_exit_with_nothing_held_still_steps_so_the_standing_watch_is_dropped() {
    let mut w = world(Backend::Svm);
    into_handler(&mut w);
    let _ = w.k.vcpu_enter(w.id).expect("entered");
    let at_iret = VcpuRegs { rip: 0x2040, ..handler_regs() };
    assert_eq!(w.k.vcpu_exited_svm(w.id, EXIT_IRET, 0, 0, at_iret.rip, 1, at_iret), ExitDisposition::Resume);
    assert_eq!(w.k.vcpu_enter(w.id).expect("entered").inject, Inject::NmiStep);
    let after = VcpuRegs { rip: 0x1010, rsp: 0x8000, rflags: 2 | (1 << 9), gp: [0; 15] };
    assert_eq!(w.k.vcpu_exited_svm(w.id, EXIT_EXCP_DB, 0, 0, after.rip, 0, after), ExitDisposition::Resume);
    assert_eq!(w.k.vcpu_enter(w.id).expect("entered").inject, Inject::None, "nothing held, nothing injected, the watch is gone");
}

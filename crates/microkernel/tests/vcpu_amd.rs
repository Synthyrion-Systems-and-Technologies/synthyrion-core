// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F22b / F22c -- the second hardware backend (AMD-V) behind the SAME VCPU object, and guest interrupt injection. The host model of both: `hypervisor::svm`/`inject` decide the
//! encodings, `microkernel/src/vcpu.rs` decides who may do what. Each test names the property it checks and the planted fault that turns it RED:
//!   cargo test -p microkernel --test vcpu_amd --features plant_hv_svm_native     (an AMD exit reaches the VMM in SVM-native form, untranslated)
//!   cargo test -p microkernel --test vcpu_amd --features plant_hv_noinjectgate   (an interrupt is injected into a guest that has IF clear / an interrupt shadow)
//! Nothing here has run on an AMD CPU: that is a recorded follow-up (docs/kernel/SYNTHYRION_KERNEL_INTERFACE_VCPU.md).
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use hypervisor::Perms;
use microkernel::{Backend, ExitDisposition, Fault, FaultKind, HvError, Inject, Kernel, Received, RetypeKind, VcpuRegs, VcpuState, VMEXIT_EPT_VIOLATION};

struct Guest {
    k: Kernel,
    hv: synthyrion_capauth::SealedCap,
    ept: synthyrion_capauth::SealedCap,
    frames: Vec<synthyrion_capauth::SealedCap>,
    vmm: u64,
    task: u64,
    vcpu: synthyrion_capauth::SealedCap,
    vid: u64,
}

fn guest(backend: Backend) -> Guest {
    let mut k = Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("an EPT");
    let ut = k.create_root_untyped(8).expect("an untyped region");
    let frames = k.retype(&ut, RetypeKind::Frame, 4).expect("frames");
    let vmm = k.spawn();
    let task = k.spawn();
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(task, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)), SysResult::Ok(0));
    let vcpu = k.vcpu_create_on(&hv, &ept, &k.sealed_task_cap(task, Rights::WRITE), backend).expect("a vcpu");
    let vid = vcpu.object();
    k.vcpu_set_regs(&vcpu, VcpuRegs { rip: 0x1000, rsp: 0x8000, rflags: 2, gp: [0; 15] }).unwrap();
    k.vcpu_start(&vcpu).unwrap();
    Guest { k, hv, ept, frames, vmm, task, vcpu, vid }
}

fn vmm_rx(g: &mut Guest) -> Result<Received, SysResult> {
    let cap = g.k.sealed_endpoint_cap(g.vmm, Rights::READ);
    g.k.receive(g.vmm, &cap)
}

const NPF_P: u64 = 1;
const NPF_RW: u64 = 1 << 1;
const NPF_US: u64 = 1 << 2;
const NPF_FINAL: u64 = 1 << 32;

// ───────────────────────────────────────────────── the backend is a property of the VCPU, the VMM's view is the same ─────────────────────────────────────────────────

/// **A VCPU knows its backend, an entry says which instruction family to use, and the exit entry points do not cross over.** `vcpu_create` is Intel (unchanged for the existing
/// VMM); `vcpu_create_on(.., Svm)` is AMD. An SVM-form exit reported for an Intel VCPU is refused (its reason numbers would be misread as Intel's).
#[test]
fn the_backend_is_part_of_the_vcpu_and_the_entry_says_which_to_run() {
    let mut g = guest(Backend::Svm);
    assert_eq!(g.k.vcpu_backend(&g.vcpu), Some(Backend::Svm));
    let e = g.k.vcpu_enter(g.vid).expect("enterable");
    assert_eq!((e.backend, e.inject), (Backend::Svm, Inject::None));
    // the default constructor is the Intel one
    let task2 = g.k.spawn();
    let intel = g.k.vcpu_create(&g.hv, &g.ept, &g.k.sealed_task_cap(task2, Rights::WRITE)).unwrap();
    assert_eq!(g.k.vcpu_backend(&intel), Some(Backend::Vmx));
    g.k.vcpu_start(&intel).unwrap();
    let ie = g.k.vcpu_enter(intel.object()).unwrap();
    assert_eq!(ie.backend, Backend::Vmx);
    // an SVM-native exit cannot be fed to an Intel VCPU (its reason numbers would be misread as Intel's)
    assert_eq!(g.k.vcpu_exited_svm(intel.object(), 0x400, 0, 0, 0, 0, ie.regs), ExitDisposition::NotRunning);
    assert_eq!(g.k.vcpu_state(&intel), Some(VcpuState::Running), "refused: nothing changed");
}

/// **An AMD exit reaches the VMM in the form the VMM already knows.** A nested page fault (code 0x400, EXITINFO1 = error code, EXITINFO2 = guest-physical address) on an
/// unmapped page arrives as a fault message with the Intel reason 48, the EPT-violation qualification bits (write, final translation) and the faulting address -- and a CPUID
/// intercept (0x72) as reason 10. Planted fault (`plant_hv_svm_native`): the raw EXITCODE (0x400) and EXITINFO1 reach the VMM -> RED.
#[test]
fn an_amd_exit_reaches_the_vmm_in_the_neutral_form() {
    let mut g = guest(Backend::Svm);
    let e = g.k.vcpu_enter(g.vid).unwrap();
    // a write to the unmapped guest page 0x9000: P clear, RW set, user, final translation
    let d = g.k.vcpu_exited_svm(g.vid, 0x400, NPF_RW | NPF_US | NPF_FINAL, 0x9008, 0x1000, 3, e.regs);
    assert_eq!(d, ExitDisposition::Delivered { handler: g.vmm });
    let Ok(Received::Fault { task, fault, .. }) = vmm_rx(&mut g) else { panic!("the VMM got no fault message") };
    assert_eq!(task, g.task);
    assert_eq!(fault, Fault { kind: FaultKind::VmExit, addr: u64::from(VMEXIT_EPT_VIOLATION), ip: 0x1000 }, "reason 48, not 0x400");
    let info = g.k.vcpu_exit_info(&g.vcpu).unwrap();
    assert_eq!(info.reason, VMEXIT_EPT_VIOLATION);
    assert_eq!(info.qualification, hypervisor::EPTQ_ACCESS_WRITE | hypervisor::EPTQ_FINAL_TRANSLATION);
    assert_eq!((info.gpa, info.rip, info.instr_len), (0x9008, 0x1000, 3));
    // the VMM maps the page and resumes; the next exit is a CPUID intercept
    assert_eq!(g.k.ept_map(&g.ept, 0x9000, &g.frames[0], Perms::rw()), Ok(()));
    let mut g2 = guest(Backend::Svm);
    let e2 = g2.k.vcpu_enter(g2.vid).unwrap();
    assert_eq!(g2.k.vcpu_exited_svm(g2.vid, 0x72, 0, 0, 0x1004, 2, e2.regs), ExitDisposition::Delivered { handler: g2.vmm });
    assert_eq!(g2.k.vcpu_exit_info(&g2.vcpu).unwrap().reason, 10, "CPUID is Intel reason 10 on both backends");
}

/// **A stale nested page fault resumes without bothering the VMM** -- the same rule as an EPT violation: the model already allows the access (another VCPU mapped the page
/// meanwhile), so the exit is not a message. A fault the model still refuses (a write to a read-only page) IS a message.
#[test]
fn a_stale_nested_page_fault_resumes_and_a_real_one_is_delivered() {
    let mut g = guest(Backend::Svm);
    assert_eq!(g.k.ept_map(&g.ept, 0x5000, &g.frames[0], Perms::rw()), Ok(()));
    assert_eq!(g.k.ept_map(&g.ept, 0x6000, &g.frames[1].attenuate(Rights::READ.union(Rights::MAP)), Perms::ro()), Ok(()));
    let e = g.k.vcpu_enter(g.vid).unwrap();
    // a write to the already-mapped read-write page: stale
    assert_eq!(g.k.vcpu_exited_svm(g.vid, 0x400, NPF_RW | NPF_US | NPF_FINAL, 0x5010, 0x1000, 3, e.regs), ExitDisposition::Resume);
    assert_eq!(g.k.vcpu_state(&g.vcpu), Some(VcpuState::Runnable));
    // a write to the read-only page: present (P=1), RW=1 -> a real protection fault
    let e = g.k.vcpu_enter(g.vid).unwrap();
    assert_eq!(g.k.vcpu_exited_svm(g.vid, 0x400, NPF_P | NPF_RW | NPF_US | NPF_FINAL, 0x6010, 0x1000, 3, e.regs), ExitDisposition::Delivered { handler: g.vmm });
}

// ───────────────────────────────────────────────── interrupt injection ─────────────────────────────────────────────────

/// **A pending interrupt goes into the guest only when the guest can take it.** With RFLAGS.IF clear the entry says `Window` (the arch layer asks for an interrupt-window / VINTR
/// exit) and the vector stays pending; once the guest has IF set the entry carries the vector and it is gone from the pending set; with an interrupt shadow reported it waits again.
/// Highest vector first. Planted fault (`plant_hv_noinjectgate`): the delivery rule is skipped -> an IF-clear guest is handed the vector -> RED.
#[test]
fn an_interrupt_is_injected_only_when_the_guest_can_take_it() {
    for backend in [Backend::Vmx, Backend::Svm] {
        let mut g = guest(backend);
        g.k.vcpu_inject(&g.vcpu, 0x30).unwrap();
        g.k.vcpu_inject(&g.vcpu, 0x41).unwrap();
        g.k.vcpu_inject(&g.vcpu, 0x41).unwrap();
        assert_eq!(g.k.vcpu_pending_irqs(&g.vcpu), Some(2), "a repeated vector is one interrupt");
        // IF clear (rflags = 2): wait for a window; nothing is lost
        let e = g.k.vcpu_enter(g.vid).unwrap();
        assert_eq!(e.inject, Inject::Window, "{backend:?}: IF = 0");
        assert_eq!(g.k.vcpu_pending_irqs(&g.vcpu), Some(2));
        // the window opened: the guest now has IF set -> the HIGHEST vector goes in
        let mut regs = e.regs;
        regs.rflags = 0x202;
        assert_eq!(g.k.vcpu_exited(g.vid, microkernel::ExitInfo { reason: 10, ..Default::default() }, regs), ExitDisposition::Delivered { handler: g.vmm });
        let Ok(Received::Fault { reply, .. }) = vmm_rx(&mut g) else { panic!("no fault message") };
        assert_eq!(g.k.reply(g.vmm, &reply, 0, &[]), SysResult::Ok(0));
        assert_eq!(g.k.vcpu_poll(g.vid), microkernel::VcpuPoll::Runnable);
        let e = g.k.vcpu_enter(g.vid).unwrap();
        assert_eq!(e.inject, Inject::Vector(0x41), "{backend:?}: highest first");
        assert_eq!(g.k.vcpu_pending_irqs(&g.vcpu), Some(1), "handed over: no longer pending");
        // an STI shadow at the next exit: the next vector waits again
        g.k.vcpu_report_intr_state(g.vid, true, false, false);
        assert_eq!(g.k.vcpu_exited(g.vid, microkernel::ExitInfo { reason: 10, ..Default::default() }, e.regs), ExitDisposition::Delivered { handler: g.vmm });
        let Ok(Received::Fault { reply, .. }) = vmm_rx(&mut g) else { panic!("no fault message") };
        assert_eq!(g.k.reply(g.vmm, &reply, 0, &[]), SysResult::Ok(0));
        assert_eq!(g.k.vcpu_poll(g.vid), microkernel::VcpuPoll::Runnable);
        assert_eq!(g.k.vcpu_enter(g.vid).unwrap().inject, Inject::Window, "{backend:?}: STI shadow");
    }
}

/// **Injection is a capability act.** It needs WRITE on the VCPU capability; a read-only capability, a capability for another kind of object and a destroyed VCPU all refuse it.
#[test]
fn injecting_an_interrupt_needs_write_authority_over_a_live_vcpu() {
    let mut g = guest(Backend::Vmx);
    let ro = g.vcpu.attenuate(Rights::READ);
    assert_eq!(g.k.vcpu_inject(&ro, 0x20), Err(HvError::Denied));
    assert_eq!(g.k.vcpu_pending_irqs(&g.vcpu), Some(0), "a refused injection raised nothing");
    assert_eq!(g.k.vcpu_inject(&g.ept, 0x20), Err(HvError::Denied), "an EPT capability is not a VCPU");
    assert_eq!(g.k.vcpu_inject(&g.vcpu, 0x20), Ok(()));
    g.k.vcpu_destroy(&g.vcpu).unwrap();
    assert_eq!(g.k.vcpu_inject(&g.vcpu, 0x21), Err(HvError::Denied), "a destroyed VCPU's capability no longer verifies");
}

/// **A window exit is the kernel's own business, never a message to the VMM.** The guest has IF clear and a vector pending: the entry says `Window`; the arch layer reports the
/// interrupt-window exit (Intel basic reason 7; AMD VINTR 0x64, translated to 7) once the guest has become interruptible; the kernel re-enters it WITHOUT a fault message
/// (`Resume`, nothing at the VMM's endpoint) and the next entry carries the vector. Both backends.
#[test]
fn a_window_exit_resumes_without_a_message_and_the_next_entry_injects() {
    for backend in [Backend::Vmx, Backend::Svm] {
        let mut g = guest(backend);
        g.k.vcpu_inject(&g.vcpu, 0x41).unwrap();
        let e = g.k.vcpu_enter(g.vid).unwrap();
        assert_eq!(e.inject, Inject::Window, "{backend:?}");
        let mut regs = e.regs;
        regs.rflags = 0x202; // the guest opened its interrupt window
        let d = match backend {
            Backend::Vmx => g.k.vcpu_exited(g.vid, microkernel::ExitInfo { reason: 7, rip: regs.rip, ..Default::default() }, regs),
            Backend::Svm => g.k.vcpu_exited_svm(g.vid, 0x64, 0, 0, regs.rip, 0, regs),
            Backend::Arm => unreachable!("the loop above names the two x86 backends"),
        };
        assert_eq!(d, ExitDisposition::Resume, "{backend:?}: not delivered to the VMM");
        assert!(!matches!(vmm_rx(&mut g), Ok(Received::Fault { .. })), "{backend:?}: no fault message was queued at the VMM's endpoint");
        assert_eq!(g.k.vcpu_state(&g.vcpu), Some(VcpuState::Runnable));
        assert_eq!(g.k.vcpu_enter(g.vid).unwrap().inject, Inject::Vector(0x41), "{backend:?}");
    }
}

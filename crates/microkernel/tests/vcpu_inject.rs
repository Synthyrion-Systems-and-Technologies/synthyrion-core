// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22c -- GUEST EVENT INJECTION AS A CAPABILITY-CHECKED KERNEL OPERATION** (KERNEL-VIRT lane, 2026-10-24). `vcpu_inject` (an external vector) existed; this adds `vcpu_inject_event` for the
//! events a VMM needs to put into a guest -- an NMI, a hardware exception (a #GP or #PF after emulating a faulting access), a software interrupt -- validated at the call against what BOTH
//! backends refuse at entry, one pending slot, delivered by the delivery rule at `vcpu_enter` as `Inject::Event`. Host evidence: the decisions the arch layer applies (`hypervisor::apply`,
//! with its own tests); no guest is entered here (Intel path: structural only, no VMX on this PC; AMD scene: `svm_scene` in QEMU, separate run).
//! Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test vcpu_inject --features plant_hv_inject_noauth     (a read-only VCPU capability injects)
//!   cargo test -p microkernel --test vcpu_inject --features plant_hv_inject_novalidate (an illegal event is queued and would fail the entry)
//!   cargo test -p microkernel --test vcpu_inject --features plant_hv_nmi_noblock       (an NMI is injected into a guest that blocks NMIs / sits in an STI shadow)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use hypervisor::inject::{Event, Inject};
use microkernel::{Backend, HvError, Kernel, RetypeKind, VcpuRegs};

struct W {
    k: Kernel,
    cap: SealedCap,
    id: u64,
}

fn world(backend: Backend) -> W {
    let mut k = Kernel::with_secret(*b"synt.microkernel.vcpu.inject.001synt.microkernel.vcpu.inject.001");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("an EPT");
    let ut = k.create_root_untyped(8).expect("an untyped region");
    let obj = k.retype(&ut, RetypeKind::Vcpu { backend }, 1).expect("a VCPU").remove(0);
    let cap = k.vcpu_cap(&obj).expect("its capability");
    let t = k.spawn();
    k.vcpu_bind(&cap, &k.sealed_task_cap(t, Rights::WRITE), &ept).expect("bind");
    // IF = 1: an external interrupt is deliverable unless a shadow says otherwise
    k.vcpu_set_regs(&cap, VcpuRegs { rip: 0x1000, rsp: 0x8000, rflags: 2 | (1 << 9), gp: [0; 15] }).expect("regs");
    k.vcpu_start(&cap).expect("start");
    let id = cap.object();
    W { k, cap, id }
}

/// Take the VCPU through one entry and back to Runnable (an exit the kernel handles itself), returning what the entry carried.
fn enter(w: &mut W) -> Inject {
    let e = w.k.vcpu_enter(w.id).expect("entered");
    // the arch layer reports an interrupt-window exit: the kernel re-arms the VCPU without a message
    let regs = e.regs;
    let _ = w.k.vcpu_exited(w.id, microkernel::ExitInfo { reason: microkernel::VMEXIT_INTERRUPT_WINDOW, ..Default::default() }, regs);
    e.inject
}

/// **An event the VMM injects reaches the next entry as `Inject::Event`, once.** A #PF with its error code, then nothing: the slot is cleared by the entry that took it.
#[test]
fn an_injected_exception_reaches_the_next_entry_once() {
    let mut w = world(Backend::Vmx);
    let pf = Event::exception(14, Some(0x6));
    assert_eq!(w.k.vcpu_inject_event(&w.cap, pf), Ok(()));
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(Some(pf)));
    assert_eq!(enter(&mut w), Inject::Event(pf), "injected at the first entry");
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(None), "the slot is clear");
    assert_eq!(enter(&mut w), Inject::None, "and it is not injected twice");
}

/// **Every event BOTH backends would refuse at entry is refused at the call, and nothing is queued.** NMI with a vector other than 2; an exception above 31; an error code on an NMI; a software
/// interrupt with length 0 or 16; an instruction length on an exception; an error code wider than 16 bits (Intel); on AMD, an exception with vector 2. Planted fault
/// (`plant_hv_inject_novalidate`): the event is queued unchecked -> RED.
#[test]
fn an_event_the_hardware_would_refuse_at_entry_is_refused_at_the_call() {
    let bad: [(&str, Backend, Event); 8] = [
        ("NMI vector 3", Backend::Vmx, Event { vector: 3, ..Event::nmi() }),
        ("exception vector 40", Backend::Vmx, Event::exception(40, None)),
        ("error code on an NMI", Backend::Vmx, Event { error_code: Some(1), ..Event::nmi() }),
        ("software interrupt length 0", Backend::Vmx, Event::software(0x80, 0)),
        ("software interrupt length 16", Backend::Svm, Event::software(0x80, 16)),
        ("instruction length on an exception", Backend::Svm, Event { insn_len: 3, ..Event::exception(6, None) }),
        ("error code wider than 16 bits (Intel)", Backend::Vmx, Event::exception(13, Some(0x1_0000))),
        ("AMD exception with vector 2 (VMEXIT_INVALID)", Backend::Svm, Event::exception(2, None)),
    ];
    for (what, backend, ev) in bad {
        let mut w = world(backend);
        assert_eq!(w.k.vcpu_inject_event(&w.cap, ev), Err(HvError::Invalid), "{what}");
        assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(None), "{what}: nothing was queued");
        assert_eq!(enter(&mut w), Inject::None, "{what}: the entry carries nothing");
    }
    // the same events, made legal, are accepted on both backends
    for backend in [Backend::Vmx, Backend::Svm] {
        let mut w = world(backend);
        assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::software(0x80, 2)), Ok(()), "{backend:?}");
    }
}

/// **Injecting needs WRITE on a live VCPU capability.** A READ-only capability, a forged one (another kernel's) and a destroyed VCPU are refused. Planted fault (`plant_hv_inject_noauth`): a
/// read-only capability injects -> RED.
#[test]
fn injecting_an_event_needs_write_authority_over_a_live_vcpu() {
    let mut w = world(Backend::Vmx);
    let ro = w.cap.attenuate(Rights::READ);
    assert_eq!(w.k.vcpu_inject_event(&ro, Event::nmi()), Err(HvError::Denied), "READ is not authority to inject");
    let other = Kernel::with_secret(*b"synt.microkernel.vcpu.inject.002synt.microkernel.vcpu.inject.002");
    let forged = other.sealed_hv_cap(Rights::WRITE); // wrong kind AND wrong kernel
    assert_eq!(w.k.vcpu_inject_event(&forged, Event::nmi()), Err(HvError::Denied));
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(None), "nothing was queued by a refused call");
    w.k.vcpu_destroy(&w.cap.clone()).expect("destroy");
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Err(HvError::Denied), "a destroyed VCPU's capability no longer verifies");
}

/// **One event per entry: a second request while one is pending is refused and the first is kept.** An external interrupt is a pending VECTOR (it queues without the slot, as `vcpu_inject`).
#[test]
fn one_event_is_pending_at_a_time_and_an_external_vector_does_not_use_the_slot() {
    let mut w = world(Backend::Svm);
    let first = Event::exception(6, None);
    assert_eq!(w.k.vcpu_inject_event(&w.cap, first), Ok(()));
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::exception(13, Some(0))), Err(HvError::Invalid), "the slot is taken");
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(Some(first)), "the first event is still the one waiting");
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::external(0x41)), Ok(()), "a vector uses the pending-vector set, not the slot");
    assert_eq!(w.k.vcpu_pending_irqs(&w.cap), Some(1));
}

/// **An exception goes before an external interrupt (x86 priority), and the vector waits its turn rather than being lost.**
#[test]
fn an_event_is_taken_before_a_pending_external_vector_and_the_vector_follows() {
    let mut w = world(Backend::Vmx);
    assert_eq!(w.k.vcpu_inject(&w.cap, 0x41), Ok(()));
    let gp = Event::exception(13, Some(0));
    assert_eq!(w.k.vcpu_inject_event(&w.cap, gp), Ok(()));
    assert_eq!(enter(&mut w), Inject::Event(gp), "the exception first");
    assert_eq!(enter(&mut w), Inject::Vector(0x41), "then the external vector, not lost");
    assert_eq!(enter(&mut w), Inject::None);
}

/// **An NMI is held while the guest blocks NMIs or sits in an STI / MOV-SS shadow, and is injected when that ends; it is never injected into a guest that cannot take it.** While held the kernel asks for
/// a window. Planted fault (`plant_hv_nmi_noblock`): the delivery rule is skipped for a pending event -> RED.
#[test]
fn an_nmi_waits_for_nmi_blocking_and_the_shadow_to_end() {
    let mut w = world(Backend::Vmx);
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()));
    // blocked by NMI (the guest is inside an NMI handler)
    w.k.vcpu_report_intr_state(w.id, false, false, true);
    assert_eq!(enter(&mut w), Inject::NmiWindow, "NMI blocked: ask for the NMI-window exit (F22c, unit 44400), inject nothing");
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(Some(Event::nmi())), "still pending");
    // blocked by an STI shadow
    w.k.vcpu_report_intr_state(w.id, true, false, false);
    assert_eq!(enter(&mut w), Inject::NmiWindow, "STI shadow holds the NMI: on Intel one NMI-window control covers all three holds (F22c)");
    // blocked by a MOV-SS shadow
    w.k.vcpu_report_intr_state(w.id, false, true, false);
    assert_eq!(enter(&mut w), Inject::NmiWindow, "MOV-SS shadow holds the NMI: the same NMI-window exit");
    // nothing blocks any more
    w.k.vcpu_report_intr_state(w.id, false, false, false);
    assert_eq!(enter(&mut w), Inject::Event(Event::nmi()), "injected as soon as the guest can take it");
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(None));
}

/// **A held NMI does not hold back an external interrupt the guest CAN take, and an exception is never held by IF or the shadows.** NMI blocked + IF=1: the vector goes in and the NMI stays. A
/// #UD injected while the guest has IF=0 and a shadow still goes in.
#[test]
fn a_held_nmi_does_not_block_a_deliverable_vector_and_an_exception_is_never_held() {
    let mut w = world(Backend::Vmx);
    assert_eq!(w.k.vcpu_inject(&w.cap, 0x50), Ok(()));
    assert_eq!(w.k.vcpu_inject_event(&w.cap, Event::nmi()), Ok(()));
    w.k.vcpu_report_intr_state(w.id, false, false, true);
    assert_eq!(enter(&mut w), Inject::Vector(0x50), "NMI blocked, vector deliverable: the vector goes");
    assert_eq!(w.k.vcpu_pending_event(&w.cap), Some(Some(Event::nmi())), "the NMI is still waiting");
    // an exception with IF = 0 and an STI shadow
    let mut w = world(Backend::Svm);
    w.k.vcpu_set_regs(&w.cap, VcpuRegs { rip: 0x1000, rsp: 0x8000, rflags: 2, gp: [0; 15] }).ok(); // refused while Running? it is Runnable: accepted
    w.k.vcpu_report_intr_state(w.id, true, false, false);
    let ud = Event::exception(6, None);
    assert_eq!(w.k.vcpu_inject_event(&w.cap, ud), Ok(()));
    assert_eq!(enter(&mut w), Inject::Event(ud), "an exception is not held by IF or a shadow");
}

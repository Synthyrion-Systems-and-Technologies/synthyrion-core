// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F25d / F22 ON RISC-V -- THE RISC-V VCPU AS A CAPABILITY OBJECT MADE BY `retype`** (lane F26, 2026-11-04; HOST evidence, the guest run is `boot_riscv64`'s `rvm` scene under QEMU). Before
//! this, the RV64 VCPU could only be made by `rvcpu_create` / `rvcpu_new_unbound` -- calls that take the hypervisor authority as a capability value and exist only in-kernel. The x86 VCPU is made
//! by `retype` from an untyped region the holder owns (F22a): charged ONE frame, born UNBOUND, revoked with the region. This is the same for RISC-V (`RetypeKind::RvVcpu`; through the gate it is
//! `RETYPE_KIND_VCPU_FLAG` with family word 3), so a ring-3 VMM makes its RISC-V VCPUs the way it makes every other object.
//! Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test vcpu_rv_retype --features plant_rv_retype_nodestroy  (revoking the untyped leaves the RISC-V VCPU alive)
//!   cargo test -p microkernel --test vcpu_rv_retype --features plant_hv_bind_noauth       (binding does not require WRITE on the task -- shared with the x86 test; the RV bind is checked too)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::{Backend, HvError, Kernel, ObjError, RetypeKind, RevokeStep, RvRegs, VcpuState, MAX_VCPUS};

struct W {
    k: Kernel,
    ut: SealedCap,
    ept: SealedCap,
}

fn world() -> W {
    let mut k = Kernel::with_secret(*b"synt.microkernel.vcpu.rvretype.1synt.microkernel.vcpu.rvretype.1");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("a G-stage space");
    let ut = k.create_root_untyped(64).expect("an untyped region");
    W { k, ut, ept }
}

fn new_rvcpu(w: &mut W) -> (SealedCap, SealedCap) {
    let obj = w.k.retype(&w.ut, RetypeKind::RvVcpu, 1).expect("retype a RISC-V VCPU").remove(0);
    let cap = w.k.vcpu_cap(&obj).expect("the VCPU capability");
    (obj, cap)
}

/// **A RISC-V VCPU made by retype costs ONE frame, is born unbound and inert, and only a VCPU object gives the capability.**
#[test]
fn an_rv_vcpu_made_by_retype_is_charged_one_frame_and_is_born_unbound_and_inert() {
    let mut w = world();
    let free0 = w.k.untyped_free_frames(&w.ut).expect("free frames");
    let (obj, cap) = new_rvcpu(&mut w);
    assert_eq!(w.k.untyped_free_frames(&w.ut), Some(free0 - 1), "charged exactly one frame of the region");
    assert_eq!(w.k.rvcpu_binding(&cap), Some((None, None)), "born unbound");
    assert_eq!(w.k.rvcpu_state(&cap), Some(VcpuState::Stopped));
    assert_eq!(w.k.rvcpu_start(&cap), Err(HvError::Invalid), "an unbound VCPU cannot be started");
    assert!(w.k.rvcpu_enter(cap.object()).is_none(), "an unbound VCPU cannot be entered");
    // it is a RISC-V VCPU, not an x86 one: the x86 calls name nothing for it
    assert_eq!(w.k.vcpu_state(&cap), None, "the x86 VCPU calls do not see a RISC-V VCPU");
    let frame = w.k.retype(&w.ut, RetypeKind::Frame, 1).expect("a frame").remove(0);
    assert!(w.k.vcpu_cap(&frame).is_none(), "a frame is not a VCPU");
    assert!(w.k.vcpu_cap(&obj.attenuate(Rights::READ)).is_none(), "READ alone does not give the VCPU");
}

/// **Binding needs authority over BOTH ends, and a binding is for life.** WRITE on the VCPU, WRITE over the task, MAP on the G-stage; a task carries one VCPU; a bound VCPU cannot be rebound.
#[test]
fn binding_an_rv_vcpu_needs_write_on_the_task_and_is_for_life() {
    let mut w = world();
    let (_obj, cap) = new_rvcpu(&mut w);
    let t = w.k.spawn();
    let t2 = w.k.spawn();
    // a read-only task capability does not bind
    assert_eq!(w.k.rvcpu_bind(&cap, &w.k.sealed_task_cap(t, Rights::READ), &w.ept), Err(HvError::Denied));
    assert_eq!(w.k.rvcpu_binding(&cap), Some((None, None)), "nothing changed");
    assert_eq!(w.k.rvcpu_bind(&cap, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept), Ok(()));
    assert!(w.k.rvcpu_binding(&cap).is_some_and(|(e, tk)| e.is_some() && tk == Some(t)));
    assert_eq!(w.k.rvcpu_bind(&cap, &w.k.sealed_task_cap(t2, Rights::WRITE), &w.ept), Err(HvError::Invalid), "for life: a second binding is refused");
    // a second VCPU cannot take the same task
    let (_o2, cap2) = new_rvcpu(&mut w);
    assert_eq!(w.k.rvcpu_bind(&cap2, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept), Err(HvError::Invalid), "a task carries one VCPU");
}

/// **A bound VCPU sets its registers, starts and is entered under its G-stage.**
#[test]
fn a_bound_rv_vcpu_sets_registers_starts_and_is_entered() {
    let mut w = world();
    let (_obj, cap) = new_rvcpu(&mut w);
    let t = w.k.spawn();
    w.k.rvcpu_bind(&cap, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept).expect("bind");
    let mut regs = RvRegs::default();
    regs.pc = 0x8000_0000;
    assert_eq!(w.k.rvcpu_set_regs(&cap, regs), Ok(()));
    assert_eq!(w.k.rvcpu_start(&cap), Ok(()));
    let e = w.k.rvcpu_enter(cap.object()).expect("entered");
    assert_eq!(e.regs.pc, 0x8000_0000);
    assert_eq!(w.k.rvcpu_state(&cap), Some(VcpuState::Running));
}

/// **Revoking the untyped destroys the VCPU and every capability to it.** Planted fault (`plant_rv_retype_nodestroy`): the RISC-V VCPU outlives its region -> RED.
#[test]
fn revoking_the_untyped_destroys_the_rv_vcpu_and_every_capability_to_it() {
    let mut w = world();
    let (_obj, cap) = new_rvcpu(&mut w);
    let t = w.k.spawn();
    w.k.rvcpu_bind(&cap, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept).expect("bind");
    assert!(w.k.rvcpu_state(&cap).is_some());
    loop {
        match w.k.revoke_untyped_step(&w.ut, 8).expect("revoke") {
            RevokeStep::Done { .. } => break,
            RevokeStep::More { .. } => {}
        }
    }
    assert_eq!(w.k.rvcpu_state(&cap), None, "the VCPU is gone");
    assert_eq!(w.k.rvcpu_binding(&cap), None);
    assert!(w.k.rvcpu_enter(cap.object()).is_none());
}

/// **The VCPU table is shared and bounded, and a refused retype changes nothing.** x86 and RISC-V VCPUs draw on the same `MAX_VCPUS`; past it the retype is `Exhausted` and no frame is charged.
#[test]
fn the_vcpu_table_is_shared_with_the_x86_vcpus_and_bounded() {
    let mut w = world();
    for i in 0..MAX_VCPUS {
        let kind = if i % 2 == 0 { RetypeKind::RvVcpu } else { RetypeKind::Vcpu { backend: Backend::Svm } };
        w.k.retype(&w.ut, kind, 1).unwrap_or_else(|e| panic!("VCPU {i} refused: {e:?}"));
    }
    let free = w.k.untyped_free_frames(&w.ut).expect("free");
    assert_eq!(w.k.retype(&w.ut, RetypeKind::RvVcpu, 1).err(), Some(ObjError::Exhausted), "the shared table is full");
    assert_eq!(w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Vmx }, 1).err(), Some(ObjError::Exhausted));
    assert_eq!(w.k.untyped_free_frames(&w.ut), Some(free), "a refused retype charges nothing");
}

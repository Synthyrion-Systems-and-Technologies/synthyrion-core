// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22a -- THE VCPU AS A CAPABILITY OBJECT** (KERNEL-VIRT lane, 2026-10-24; HYPERVISOR-PLACE-1). A VCPU is made by `retype` from an untyped region the holder owns (charged ONE frame,
//! revoked with the region), is born UNBOUND, and is bound once to a TCB and an EPT by `vcpu_bind`. Host evidence (no hardware is entered here; the arch-layer entry is `vcpu_scene` / `svm_scene`).
//! Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test vcpu_retype --features plant_hv_bind_noauth       (vcpu_bind does not require WRITE on the task capability)
//!   cargo test -p microkernel --test vcpu_retype --features plant_hv_rebind            (a bound VCPU can be bound again)
//!   cargo test -p microkernel --test vcpu_retype --features plant_hv_retype_nodestroy  (revoking the untyped leaves the VCPU alive)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::{Backend, HvError, Kernel, ObjError, RetypeKind, RevokeStep, VcpuRegs, VcpuState, MAX_VCPUS};

struct W {
    k: Kernel,
    ut: SealedCap,
    ept: SealedCap,
}

fn world() -> W {
    let mut k = Kernel::with_secret(*b"synt.microkernel.vcpu.retype.001synt.microkernel.vcpu.retype.001");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("an EPT");
    let ut = k.create_root_untyped(64).expect("an untyped region");
    W { k, ut, ept }
}

fn new_vcpu(w: &mut W, backend: Backend) -> (SealedCap, SealedCap) {
    let obj = w.k.retype(&w.ut, RetypeKind::Vcpu { backend }, 1).expect("retype a VCPU").remove(0);
    let cap = w.k.vcpu_cap(&obj).expect("the VCPU capability");
    (obj, cap)
}

fn revoke_all(k: &mut Kernel, ut: &SealedCap) {
    loop {
        match k.revoke_untyped_step(ut, 8).expect("revoke") {
            RevokeStep::Done { .. } => break,
            RevokeStep::More { .. } => {}
        }
    }
}

/// **Retype makes the VCPU, charges ONE frame, and it is born unbound and inert.** The object capability is a Memory capability; `vcpu_cap` yields the Task-kind VCPU capability (and
/// only for a genuine VCPU object: a frame is refused). Unbound: no EPT, no task; `vcpu_start` is `Invalid`; the arch layer's `vcpu_enter` finds nothing to enter.
#[test]
fn a_vcpu_made_by_retype_is_charged_one_frame_and_is_born_unbound_and_inert() {
    let mut w = world();
    let free0 = w.k.untyped_free_frames(&w.ut).expect("free frames");
    let (obj, cap) = new_vcpu(&mut w, Backend::Vmx);
    assert_eq!(w.k.untyped_free_frames(&w.ut), Some(free0 - 1), "a VCPU is charged exactly one frame of the region");
    assert_eq!(w.k.vcpu_binding(&cap), Some((None, None)), "born unbound");
    assert_eq!(w.k.vcpu_state(&cap), Some(VcpuState::Stopped));
    assert_eq!(w.k.vcpu_backend(&cap), Some(Backend::Vmx));
    assert_eq!(w.k.vcpu_start(&cap), Err(HvError::Invalid), "an unbound VCPU cannot be started");
    assert!(w.k.vcpu_enter(cap.object()).is_none(), "an unbound VCPU cannot be entered");
    // only a VCPU object gives a VCPU capability
    let frame = w.k.retype(&w.ut, RetypeKind::Frame, 1).expect("a frame").remove(0);
    assert!(w.k.vcpu_cap(&frame).is_none(), "a frame is not a VCPU");
    // an object capability without WRITE does not yield the VCPU capability
    assert!(w.k.vcpu_cap(&obj.attenuate(Rights::READ)).is_none(), "READ alone does not give the VCPU");
}

/// **Binding needs authority over BOTH ends, and nothing changes when it is refused.** WRITE on the VCPU, WRITE on the TCB, MAP on the EPT; a forged capability (another kernel's) and a task
/// that does not exist are refused. Planted fault (`plant_hv_bind_noauth`): a read-only task capability binds -> RED.
#[test]
fn binding_needs_write_on_the_vcpu_write_on_the_task_and_map_on_the_ept() {
    let mut w = world();
    let (_obj, cap) = new_vcpu(&mut w, Backend::Vmx);
    let task = w.k.spawn();
    let task_w = w.k.sealed_task_cap(task, Rights::WRITE);
    let task_r = w.k.sealed_task_cap(task, Rights::READ);
    assert_eq!(w.k.vcpu_bind(&cap.attenuate(Rights::READ), &task_w, &w.ept), Err(HvError::Denied), "READ on the VCPU is not enough");
    assert_eq!(w.k.vcpu_bind(&cap, &task_r, &w.ept), Err(HvError::Denied), "READ on the task is not enough");
    assert_eq!(w.k.vcpu_bind(&cap, &task_w, &w.ept.attenuate(Rights::READ.union(Rights::WRITE))), Err(HvError::Denied), "an EPT capability without MAP is not enough");
    let other = Kernel::with_secret(*b"synt.microkernel.vcpu.retype.002synt.microkernel.vcpu.retype.002");
    let forged_task = other.sealed_task_cap(task, Rights::WRITE);
    assert_eq!(w.k.vcpu_bind(&cap, &forged_task, &w.ept), Err(HvError::Denied), "a capability minted by another kernel");
    assert_eq!(w.k.vcpu_bind(&cap, &w.k.sealed_task_cap(9_999, Rights::WRITE), &w.ept), Err(HvError::Invalid), "a task that does not exist");
    assert_eq!(w.k.vcpu_binding(&cap), Some((None, None)), "every refusal changed nothing");
    assert_eq!(w.k.vcpu_bind(&cap, &task_w, &w.ept), Ok(()));
    let (e, t) = w.k.vcpu_binding(&cap).expect("binding");
    assert_eq!((e.is_some(), t), (true, Some(task)));
}

/// **A binding is for life, and a task carries at most one live VCPU.** A second bind of the same VCPU (to the same or another task) is refused; a second VCPU on a task that already has one is
/// refused. Planted fault (`plant_hv_rebind`): the already-bound refusal is dropped -> RED.
#[test]
fn a_binding_is_for_life_and_a_task_carries_one_vcpu() {
    let mut w = world();
    let (_o1, v1) = new_vcpu(&mut w, Backend::Vmx);
    let (_o2, v2) = new_vcpu(&mut w, Backend::Svm);
    let (t1, t2) = (w.k.spawn(), w.k.spawn());
    let c1 = w.k.sealed_task_cap(t1, Rights::WRITE);
    let c2 = w.k.sealed_task_cap(t2, Rights::WRITE);
    assert_eq!(w.k.vcpu_bind(&v1, &c1, &w.ept), Ok(()));
    assert_eq!(w.k.vcpu_bind(&v1, &c2, &w.ept), Err(HvError::Invalid), "rebinding to another task");
    assert_eq!(w.k.vcpu_binding(&v1).map(|b| b.1), Some(Some(t1)), "the binding did not move");
    assert_eq!(w.k.vcpu_bind(&v2, &c1, &w.ept), Err(HvError::Invalid), "a task that already carries a VCPU");
    assert_eq!(w.k.vcpu_binding(&v2), Some((None, None)));
    assert_eq!(w.k.vcpu_bind(&v2, &c2, &w.ept), Ok(()));
}

/// **A bound VCPU runs the way a created one does: registers by capability, start, enter, and the EPT it was bound to is the one the arch layer gets.**
#[test]
fn a_bound_vcpu_sets_registers_starts_and_is_entered_under_its_ept() {
    let mut w = world();
    let (_o, cap) = new_vcpu(&mut w, Backend::Svm);
    let t = w.k.spawn();
    w.k.vcpu_bind(&cap, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept).expect("bind");
    let regs = VcpuRegs { rip: 0x1000, rsp: 0x8000, rflags: 2, gp: [7; 15] };
    assert_eq!(w.k.vcpu_set_regs(&cap, regs), Ok(()));
    assert_eq!(w.k.vcpu_regs(&cap), Some(regs));
    assert_eq!(w.k.vcpu_start(&cap), Ok(()));
    let e = w.k.vcpu_enter(cap.object()).expect("entered");
    assert_eq!((e.backend, e.regs), (Backend::Svm, regs));
    assert!(w.k.ept_exists(e.ept), "the entry names the EPT it was bound to");
    assert_eq!(w.k.vcpu_state(&cap), Some(VcpuState::Running));
}

/// **Revoking the untyped destroys the VCPU and every capability to it, and frees the slot.** Copies (attenuated clones) die with it, the object capability is dead, and the region's frame and
/// the VCPU table both come back. Planted fault (`plant_hv_retype_nodestroy`): the VCPU outlives its region -> RED.
#[test]
fn revoking_the_untyped_destroys_the_vcpu_and_every_capability_to_it() {
    let mut w = world();
    let (obj, cap) = new_vcpu(&mut w, Backend::Vmx);
    let clone = cap.attenuate(Rights::READ);
    let t = w.k.spawn();
    w.k.vcpu_bind(&cap, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept).expect("bind");
    assert_eq!(w.k.vcpu_start(&cap), Ok(()));
    revoke_all(&mut w.k, &w.ut);
    assert_eq!(w.k.vcpu_state(&cap), None, "the VCPU is gone");
    assert_eq!(w.k.vcpu_state(&clone), None, "and so is a copy of its capability");
    assert_eq!(w.k.vcpu_set_regs(&cap, VcpuRegs::default()), Err(HvError::Denied));
    assert_eq!(w.k.vcpu_inject(&cap, 0x30), Err(HvError::Denied));
    assert!(w.k.vcpu_enter(cap.object()).is_none(), "the arch layer finds nothing to enter");
    assert!(w.k.vcpu_cap(&obj).is_none(), "the object capability is dead too");
    // the region and the table are reusable, and the task is free to carry a new VCPU
    let (_o2, v2) = new_vcpu(&mut w, Backend::Vmx);
    assert_eq!(w.k.vcpu_bind(&v2, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept), Ok(()), "the dead VCPU no longer holds the task");
}

/// **The table is bounded: MAX_VCPUS and not one more, and a refused retype changes nothing.**
#[test]
fn the_vcpu_table_is_bounded_and_a_refused_retype_changes_nothing() {
    let mut w = world();
    for _ in 0..MAX_VCPUS {
        let _ = new_vcpu(&mut w, Backend::Vmx);
    }
    let free = w.k.untyped_free_frames(&w.ut);
    assert_eq!(w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Vmx }, 1).err(), Some(ObjError::Exhausted));
    assert_eq!(w.k.untyped_free_frames(&w.ut), free, "a refused retype charged nothing");
    // retyping more than the room that is left, in one call, is refused as a whole (and charges nothing)
    revoke_all(&mut w.k, &w.ut);
    let half = MAX_VCPUS / 2;
    assert_eq!(w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Vmx }, half).map(|v| v.len()), Ok(half));
    let free = w.k.untyped_free_frames(&w.ut);
    assert_eq!(w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Vmx }, half + 1).err(), Some(ObjError::Exhausted), "more than the room left");
    assert_eq!(w.k.untyped_free_frames(&w.ut), free, "the refused batch charged nothing");
    assert_eq!(w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Vmx }, half).map(|v| v.len()), Ok(half), "exactly the room left is fine");
}

/// **A VCPU whose task is retired is Dead, and cannot be entered again.** The task is a retyped task object; revoking ITS region retires the task.
#[test]
fn a_retired_task_kills_the_vcpu_bound_to_it() {
    let mut w = world();
    let ut2 = w.k.create_root_untyped(24).expect("a second region");
    let task_obj = w.k.retype(&ut2, RetypeKind::Task, 1).expect("a task").remove(0);
    let tid = w.k.retyped_task_id(&task_obj).expect("its id");
    let (_o, cap) = new_vcpu(&mut w, Backend::Vmx);
    w.k.vcpu_bind(&cap, &w.k.sealed_task_cap(tid, Rights::WRITE), &w.ept).expect("bind to a retyped task");
    assert_eq!(w.k.vcpu_start(&cap), Ok(()));
    revoke_all(&mut w.k, &ut2);
    assert_eq!(w.k.vcpu_state(&cap), Some(VcpuState::Dead), "its task is gone");
    assert!(w.k.vcpu_enter(cap.object()).is_none(), "a dead VCPU is never entered");
    assert_eq!(w.k.vcpu_start(&cap), Err(HvError::Invalid));
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22b / B25 -- EPT (Intel) AND NPT (AMD) AS CAPABILITY OBJECTS** (KERNEL-VIRT lane, 2026-10-24; reconciled with F6/F7-f's `retype_ept`, 2026-10-25; HYPERVISOR-PLACE-1). A guest-physical space is made by
//! `retype_ept` / `retype_ept_on` from an untyped region the holder owns (charged ONE frame; the hypervisor authority is also required), mapped only with frames the holder has capabilities for, bound to VCPUs of ITS
//! hardware family (`retype_ept_on`), and destroyed with its untyped -- taking its mappings and leaving the VCPUs bound to it Dead. The same retype / revoke discipline as the VSpace. Host evidence (the arch-layer
//! tables are built from this model by `vcpu_scene` / `svm_scene`; the AMD nested-table build itself is proven in QEMU there, the Intel one structurally only).
//! Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test ept_retype --features plant_hv_npt_anyperm      (an NPT space accepts an execute-only page)
//!   cargo test -p microkernel --test ept_retype --features plant_hv_bind_nobackend   (an Intel VCPU binds to an NPT space and the reverse)
//!   cargo test -p microkernel --test ept_retype --features plant_hv_ept_vcpu_alive   (a VCPU stays runnable after the space under it is destroyed)
//! (the space surviving its region is F6/F7-f's `plant_f7_ept_nodestroy`, tested in `f7_retype_only.rs`.)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use hypervisor::{Access, AccessFault, Perms};
use microkernel::{Backend, HvError, Kernel, ObjError, RetypeKind, RevokeStep, VcpuState, MAX_EPTS};

struct W {
    k: Kernel,
    ut: SealedCap,
    hv: SealedCap,
}

fn world() -> W {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ept.retype.0001synt.microkernel.ept.retype.0001");
    let ut = k.create_root_untyped(64).expect("an untyped region");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    W { k, ut, hv }
}

fn new_ept(w: &mut W, backend: Backend) -> SealedCap {
    w.k.retype_ept_on(&w.ut, &w.hv, backend).expect("retype an EPT for a backend")
}

fn frame(w: &mut W) -> SealedCap {
    w.k.retype(&w.ut, RetypeKind::Frame, 1).expect("a frame").remove(0)
}

fn revoke_all(k: &mut Kernel, ut: &SealedCap) {
    loop {
        match k.revoke_untyped_step(ut, 8).expect("revoke") {
            RevokeStep::Done { .. } => break,
            RevokeStep::More { .. } => {}
        }
    }
}

/// **Retype makes the space, charges ONE frame, and it is empty; the backend it was made for is readable.** `retype_ept` (no family) and `ept_create` (hypervisor authority, boot) make spaces either backend may use.
#[test]
fn an_ept_made_by_retype_is_charged_one_frame_and_is_empty() {
    let mut w = world();
    let free0 = w.k.untyped_free_frames(&w.ut).expect("free");
    let e = new_ept(&mut w, Backend::Svm);
    assert_eq!(w.k.untyped_free_frames(&w.ut), Some(free0 - 1), "exactly one frame");
    assert_eq!(w.k.ept_mapped_pages(&e), Some(0), "empty");
    assert_eq!(w.k.ept_backend(&e), Some(Some(Backend::Svm)));
    let plain = w.k.retype_ept(&w.ut, &w.hv).expect("retype_ept");
    assert_eq!(w.k.ept_backend(&plain), Some(None), "retype_ept makes a space for either family");
    let legacy = w.k.ept_create(&w.hv).expect("legacy EPT");
    assert_eq!(w.k.ept_backend(&legacy), Some(None), "ept_create too");
    let weak_hv = w.k.sealed_hv_cap(Rights::READ);
    assert_eq!(w.k.retype_ept_on(&w.ut, &weak_hv, Backend::Vmx).err(), Some(ObjError::Denied), "the hypervisor authority needs WRITE");
}

/// **Mapping needs the space AND the frame, and a mapping never exceeds either capability's rights.** MAP on the EPT; MAP + READ / WRITE on the frame; a forged capability and a read-only EPT capability are
/// refused, and a refusal changes nothing. The frames are the holder's own (retyped from its untyped).
#[test]
fn mapping_needs_authority_over_the_space_and_the_frame() {
    let mut w = world();
    let e = new_ept(&mut w, Backend::Vmx);
    let f = frame(&mut w);
    // HEAP-1 E1: a retyped space has only its root; the table that holds the entry is retyped out of the holder's region and installed
    w.k.ept_provision(&e, &w.ut, 0x1000, false).expect("a page table for 0x1000");
    assert_eq!(w.k.ept_map(&e.attenuate(Rights::READ), 0x1000, &f, Perms::ro()), Err(HvError::Denied), "no MAP on the space");
    let ro = f.attenuate(Rights::READ.union(Rights::MAP));
    assert_eq!(w.k.ept_map(&e, 0x1000, &ro, Perms::rw()), Err(HvError::Denied), "write asked, the frame capability is read-only");
    let other = Kernel::with_secret(*b"synt.microkernel.ept.retype.0002synt.microkernel.ept.retype.0002");
    let forged = other.sealed_hv_cap(Rights::WRITE);
    assert_eq!(w.k.ept_map(&forged, 0x1000, &f, Perms::ro()), Err(HvError::Denied), "a capability of another kernel");
    assert_eq!(w.k.ept_mapped_pages(&e), Some(0), "every refusal changed nothing");
    assert_eq!(w.k.ept_map(&e, 0x1000, &ro, Perms::ro()), Ok(()));
    assert!(w.k.ept_access(&e, 0x1000, Access::Read).is_ok());
    assert_eq!(w.k.ept_access(&e, 0x1000, Access::Write), Err(AccessFault::Protection));
    assert_eq!(w.k.ept_unmap(&e.attenuate(Rights::READ), 0x1000), Err(HvError::Denied), "unmap needs MAP too");
    assert_eq!(w.k.ept_unmap(&e, 0x1000), Ok(()));
    assert_eq!(w.k.ept_access(&e, 0x1000, Access::Read), Err(AccessFault::Unmapped));
}

/// **An AMD nested entry is present = readable: an NPT space refuses execute-only (and write-only), an EPT space accepts them.** The refusal is at the capability call, names `Invalid`, and maps nothing.
/// Planted fault (`plant_hv_npt_anyperm`): the backend rule is dropped -> the NPT space accepts the execute-only page -> RED.
#[test]
fn an_npt_space_refuses_the_permissions_amd_cannot_express_and_an_ept_space_does_not() {
    let mut w = world();
    let npt = new_ept(&mut w, Backend::Svm);
    let ept = new_ept(&mut w, Backend::Vmx);
    let x_only = Perms { read: false, write: false, execute: true };
    let w_only = Perms { read: false, write: true, execute: false };
    let (f1, f2, f3) = (frame(&mut w), frame(&mut w), frame(&mut w));
    w.k.ept_provision(&npt, &w.ut, 0x1000, false).expect("tables");
    w.k.ept_provision(&ept, &w.ut, 0x3000, false).expect("tables");
    assert_eq!(w.k.ept_map(&npt, 0x1000, &f1, x_only), Err(HvError::Invalid), "NPT: no execute-only entry");
    assert_eq!(w.k.ept_map(&npt, 0x2000, &f2, w_only), Err(HvError::Invalid), "NPT: no write-only entry");
    assert_eq!(w.k.ept_mapped_pages(&npt), Some(0), "nothing was mapped");
    assert_eq!(w.k.ept_map(&npt, 0x1000, &f1, Perms::rx()), Ok(()), "readable + executable is expressible");
    assert_eq!(w.k.ept_map(&ept, 0x3000, &f3, x_only), Ok(()), "Intel EPT can express execute-only");
    assert_eq!(w.k.ept_mapped_pages(&ept), Some(1));
}

/// **A VCPU binds only to a space made for its hardware family; a space made without one is for either.** Refusal changes nothing (the VCPU stays unbound). Planted fault (`plant_hv_bind_nobackend`):
/// the match is not checked -> RED.
#[test]
fn a_vcpu_binds_only_to_a_space_of_its_own_backend() {
    let mut w = world();
    let npt = new_ept(&mut w, Backend::Svm);
    let ept = new_ept(&mut w, Backend::Vmx);
    let vo = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Vmx }, 1).expect("vcpu").remove(0);
    let v = w.k.vcpu_cap(&vo).expect("cap");
    let t = w.k.spawn();
    let tc = w.k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(w.k.vcpu_bind(&v, &tc, &npt), Err(HvError::Invalid), "an Intel VCPU does not run under nested page tables");
    assert_eq!(w.k.vcpu_binding(&v), Some((None, None)), "still unbound");
    assert_eq!(w.k.vcpu_bind(&v, &tc, &ept), Ok(()));
    let so = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Svm }, 1).expect("vcpu").remove(0);
    let s = w.k.vcpu_cap(&so).expect("cap");
    let t2 = w.k.spawn();
    let tc2 = w.k.sealed_task_cap(t2, Rights::WRITE);
    assert_eq!(w.k.vcpu_bind(&s, &tc2, &ept), Err(HvError::Invalid), "and an AMD VCPU does not run under an EPT");
    assert_eq!(w.k.vcpu_bind(&s, &tc2, &npt), Ok(()));
    // a space either family may use (retype_ept, ept_create) binds an AMD VCPU (the scenes' shape)
    let plain = w.k.retype_ept(&w.ut, &w.hv).expect("plain");
    let so2 = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Svm }, 1).expect("vcpu").remove(0);
    let s2 = w.k.vcpu_cap(&so2).expect("cap");
    let t3 = w.k.spawn();
    assert_eq!(w.k.vcpu_bind(&s2, &w.k.sealed_task_cap(t3, Rights::WRITE), &plain), Ok(()));
}

/// **Revoking the untyped destroys the space, its mappings and its capabilities and leaves the VCPUs bound to it Dead -- and only those.** A frame mapped into it from ANOTHER region is untouched, a second
/// space is untouched, and the table slot comes back. (The space surviving its region is `plant_f7_ept_nodestroy`'s, in `f7_retype_only.rs`.)
#[test]
fn revoking_the_untyped_destroys_the_space_and_its_mappings_and_nothing_else() {
    let mut w = world();
    let ut2 = w.k.create_root_untyped(8).expect("a second region");
    let doomed = new_ept(&mut w, Backend::Svm);
    let survivor = w.k.retype_ept_on(&ut2, &w.hv, Backend::Svm).expect("b");
    let fa = frame(&mut w);
    let fb = w.k.retype(&ut2, RetypeKind::Frame, 1).expect("fb").remove(0);
    w.k.ept_provision(&doomed, &w.ut, 0x1000, false).expect("tables");
    w.k.ept_provision(&survivor, &ut2, 0x1000, false).expect("tables");
    assert_eq!(w.k.ept_map(&doomed, 0x1000, &fb, Perms::rw()), Ok(()), "the doomed space maps a frame of another region");
    assert_eq!(w.k.ept_map(&doomed, 0x2000, &fa, Perms::rw()), Ok(()));
    assert_eq!(w.k.ept_map(&survivor, 0x1000, &fb, Perms::ro()), Ok(()));
    let clone = doomed.attenuate(Rights::READ);
    revoke_all(&mut w.k, &w.ut);
    assert_eq!(w.k.ept_mapped_pages(&doomed), None, "the space is gone");
    assert_eq!(w.k.ept_mapped_pages(&clone), None, "and so is a copy of its capability");
    assert_eq!(w.k.ept_map(&doomed, 0x3000, &fb, Perms::ro()), Err(HvError::Denied));
    assert_eq!(w.k.ept_destroy(&doomed), Err(HvError::Denied), "its capability no longer verifies");
    assert_eq!(w.k.ept_access(&survivor, 0x1000, Access::Read).is_ok(), true, "the other space still maps its frame");
    assert_eq!(w.k.ept_mapped_pages(&survivor), Some(1));
    assert!(w.k.retyped_frame_phys(&fb).is_some(), "the frame of the other region is untouched");
}

/// **A VCPU bound to a space that is destroyed (by capability) is Dead, never entered again.** (The VCPU's own region is NOT revoked here, so this is the space's death alone.) Planted fault
/// (`plant_hv_ept_vcpu_alive`): the VCPU stays runnable against a table that is gone -> RED.
#[test]
fn a_vcpu_under_a_destroyed_space_is_dead() {
    let mut w = world();
    let ut2 = w.k.create_root_untyped(8).expect("a second region for the VCPU");
    let e = new_ept(&mut w, Backend::Vmx);
    let vo = w.k.retype(&ut2, RetypeKind::Vcpu { backend: Backend::Vmx }, 1).expect("vcpu").remove(0);
    let v = w.k.vcpu_cap(&vo).expect("cap");
    let t = w.k.spawn();
    w.k.vcpu_bind(&v, &w.k.sealed_task_cap(t, Rights::WRITE), &e).expect("bind");
    w.k.vcpu_start(&v).expect("start");
    assert_eq!(w.k.ept_destroy(&e.attenuate(Rights::READ)), Err(HvError::Denied), "destroying needs WRITE");
    assert_eq!(w.k.ept_destroy(&e), Ok(()));
    assert_eq!(w.k.vcpu_state(&v), Some(VcpuState::Dead), "no guest-physical memory left");
    assert!(w.k.vcpu_enter(v.object()).is_none(), "a dead VCPU is never entered");
    assert_eq!(w.k.ept_destroy(&e), Err(HvError::Denied), "the capability no longer verifies");
}

/// **A frame's death removes its guest mappings from a retyped space (the host-memory reuse rule).** Revoking the frame's region leaves the space mapping nothing it no longer owns.
#[test]
fn a_dead_frame_leaves_every_space_it_was_mapped_into() {
    let mut w = world();
    let ut2 = w.k.create_root_untyped(8).expect("a frame region");
    let e = new_ept(&mut w, Backend::Vmx);
    let f = w.k.retype(&ut2, RetypeKind::Frame, 1).expect("frame").remove(0);
    w.k.ept_provision(&e, &w.ut, 0x5000, false).expect("tables");
    assert_eq!(w.k.ept_map(&e, 0x5000, &f, Perms::rw()), Ok(()));
    assert!(w.k.ept_access(&e, 0x5000, Access::Write).is_ok());
    revoke_all(&mut w.k, &ut2);
    assert_eq!(w.k.ept_access(&e, 0x5000, Access::Read), Err(AccessFault::Unmapped), "the freed frame is not reachable through the space");
    assert_eq!(w.k.ept_mapped_pages(&e), Some(0));
}

/// **The table is bounded: MAX_EPTS and not one more; a refused retype charges nothing; the slots come back with the region.**
#[test]
fn the_ept_table_is_bounded_and_a_refused_retype_changes_nothing() {
    let mut w = world();
    for _ in 0..MAX_EPTS {
        let _ = new_ept(&mut w, Backend::Svm);
    }
    let free = w.k.untyped_free_frames(&w.ut);
    assert_eq!(w.k.retype_ept_on(&w.ut, &w.hv, Backend::Vmx).err(), Some(ObjError::Exhausted), "full");
    assert_eq!(w.k.untyped_free_frames(&w.ut), free, "a refused retype charged nothing");
    revoke_all(&mut w.k, &w.ut);
    for _ in 0..MAX_EPTS {
        let _ = new_ept(&mut w, Backend::Vmx);
    }
    assert_eq!(w.k.retype_ept_on(&w.ut, &w.hv, Backend::Vmx).err(), Some(ObjError::Exhausted), "and full again: the revoke gave every slot back, no more");
}

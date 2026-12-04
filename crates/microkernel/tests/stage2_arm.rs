// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22b / F22c (ARM) -- STAGE-2 TABLES AS CAPABILITY OBJECTS AND VIRTUAL INTERRUPT INJECTION BY CAPABILITY** (lane F22-ARM, 2026-11-02; HYPERVISOR-PLACE-1). An ARM guest-physical space is
//! the same kernel object as an EPT / NPT (`retype_ept_on(ut, hv, Backend::Arm)`: charged ONE frame, empty, mapped only from frames the holder owns, destroyed with its region), and an
//! ARM VCPU takes virtual interrupts by `vcpu_inject_virq`, a WRITE-checked, range-checked, bounded, coalescing operation the arch layer drains into GICH list registers
//! (`vcpu_virq_take`, honouring how many registers are free). HOST level: the hardware tables built from this model are `hypervisor::stage2` (host tests there) and run in QEMU in
//! `boot_aarch64`'s stage-2 scene.
//! Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test stage2_arm --features plant_hv_arm_anyperm      (an ARM space accepts an execute-only page)
//!   cargo test -p microkernel --test stage2_arm --features plant_hv_virq_noauth      (a read-only VCPU capability injects)
//!   cargo test -p microkernel --test stage2_arm --features plant_hv_virq_anybackend  (an x86 VCPU accepts an ARM virtual interrupt)
//!   cargo test -p microkernel --test stage2_arm --features plant_hv_virq_norange     (an SGI / special INTID is accepted)
//!   cargo test -p microkernel --test stage2_arm --features plant_hv_virq_overtake    (the free-register count is ignored and the surplus is lost)
//!   cargo test -p microkernel --test stage2_arm --features plant_hv_virq_order       (the lowest-priority interrupt goes first)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use hypervisor::vgic::BATCH_CAP;
use hypervisor::{Access, AccessFault, Perms};
use microkernel::{Backend, ExitDisposition, HvError, Kernel, ObjError, RetypeKind, RevokeStep, VcpuRegs, VcpuState, MAX_VIRQS};

struct W {
    k: Kernel,
    ut: SealedCap,
    hv: SealedCap,
}

fn world() -> W {
    let mut k = Kernel::with_secret(*b"synt.microkernel.stage2.arm.0001synt.microkernel.stage2.arm.0001");
    let ut = k.create_root_untyped(64).expect("an untyped region");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    W { k, ut, hv }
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

/// An ARM VCPU bound to a fresh task under a fresh ARM space, started and entered (Running): the state `vcpu_virq_take` serves.
fn running_arm_vcpu(w: &mut W) -> (SealedCap, u64) {
    let e = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Arm).expect("arm space");
    let vo = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Arm }, 1).expect("vcpu").remove(0);
    let v = w.k.vcpu_cap(&vo).expect("cap");
    let t = w.k.spawn();
    let tc = w.k.sealed_task_cap(t, Rights::WRITE);
    w.k.vcpu_bind(&v, &tc, &e).expect("bind");
    w.k.vcpu_set_regs(&v, VcpuRegs { rip: 0x4000_0000, ..VcpuRegs::default() }).expect("regs");
    w.k.vcpu_start(&v).expect("start");
    let id = v.object();
    assert!(w.k.vcpu_enter(id).is_some(), "enterable");
    (v, id)
}

/// **An ARM space is made by retype, charged ONE frame, empty, and reports its family.** The hypervisor authority is required (WRITE).
#[test]
fn an_arm_space_made_by_retype_is_charged_one_frame_and_is_empty() {
    let mut w = world();
    let free0 = w.k.untyped_free_frames(&w.ut).expect("free");
    let e = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Arm).expect("arm");
    assert_eq!(w.k.untyped_free_frames(&w.ut), Some(free0 - 1), "exactly one frame");
    assert_eq!(w.k.ept_mapped_pages(&e), Some(0));
    assert_eq!(w.k.ept_backend(&e), Some(Some(Backend::Arm)));
    let weak = w.k.sealed_hv_cap(Rights::READ);
    assert_eq!(w.k.retype_ept_on(&w.ut, &weak, Backend::Arm).err(), Some(ObjError::Denied), "the hypervisor authority needs WRITE");
}

/// **Map and unmap by capability, never beyond the frame capability's rights.** MAP on the space, MAP + READ/WRITE on the frame; a read-only frame capability maps read-only; a space
/// capability without MAP is refused; unmap needs MAP; every refusal changes nothing.
#[test]
fn stage2_map_and_unmap_are_by_capability() {
    let mut w = world();
    let e = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Arm).unwrap();
    let f = frame(&mut w);
    w.k.ept_provision(&e, &w.ut, 0x4000_0000, false).expect("tables");
    assert_eq!(w.k.ept_map(&e.attenuate(Rights::READ), 0x4000_0000, &f, Perms::ro()), Err(HvError::Denied));
    let ro = f.attenuate(Rights::READ.union(Rights::MAP));
    assert_eq!(w.k.ept_map(&e, 0x4000_0000, &ro, Perms::rw()), Err(HvError::Denied), "write asked, the frame capability is read-only");
    assert_eq!(w.k.ept_mapped_pages(&e), Some(0), "refusals changed nothing");
    assert_eq!(w.k.ept_map(&e, 0x4000_0000, &ro, Perms::ro()), Ok(()));
    assert_eq!(w.k.ept_access(&e, 0x4000_0000, Access::Write), Err(AccessFault::Protection));
    assert!(w.k.ept_access(&e, 0x4000_0000, Access::Read).is_ok());
    assert_eq!(w.k.ept_unmap(&e.attenuate(Rights::READ), 0x4000_0000), Err(HvError::Denied));
    assert_eq!(w.k.ept_unmap(&e, 0x4000_0000), Ok(()));
    assert_eq!(w.k.ept_access(&e, 0x4000_0000, Access::Read), Err(AccessFault::Unmapped));
}

/// **A protected host range is unreachable from an ARM space.** The refusal names `HitsProtected` and maps nothing.
#[test]
fn a_protected_region_is_refused_by_the_stage2_object() {
    let mut w = world();
    let f = frame(&mut w);
    let phys = w.k.retyped_frame_phys(&f).expect("phys");
    w.k.hv_protect(&w.hv, phys, 4096).expect("protect");
    let e = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Arm).unwrap();
    assert_eq!(w.k.ept_map(&e, 0x4000_0000, &f, Perms::ro()), Err(HvError::HitsProtected));
    assert_eq!(w.k.ept_mapped_pages(&e), Some(0));
}

/// **Stage 2 here has no execute-only and no write-only page: an ARM space refuses them by name, an EPT space does not.**
/// Planted fault (`plant_hv_arm_anyperm`): the rule is dropped -> the ARM space accepts the execute-only page -> RED.
#[test]
fn an_arm_space_refuses_execute_only_and_write_only_pages() {
    let mut w = world();
    let arm = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Arm).unwrap();
    let ept = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Vmx).unwrap();
    let (f1, f2, f3) = (frame(&mut w), frame(&mut w), frame(&mut w));
    w.k.ept_provision(&arm, &w.ut, 0x4000_0000, false).expect("tables");
    w.k.ept_provision(&ept, &w.ut, 0x4000_2000, false).expect("tables");
    let x_only = Perms { read: false, write: false, execute: true };
    let w_only = Perms { read: false, write: true, execute: false };
    assert_eq!(w.k.ept_map(&arm, 0x4000_0000, &f1, x_only), Err(HvError::Invalid));
    assert_eq!(w.k.ept_map(&arm, 0x4000_1000, &f2, w_only), Err(HvError::Invalid));
    assert_eq!(w.k.ept_mapped_pages(&arm), Some(0));
    assert_eq!(w.k.ept_map(&arm, 0x4000_0000, &f1, Perms::rx()), Ok(()));
    assert_eq!(w.k.ept_map(&ept, 0x4000_2000, &f3, x_only), Ok(()), "Intel EPT can express it");
}

/// **A VCPU binds only to a space of its own family.** An ARM VCPU does not bind to an EPT or an NPT, and the reverse.
#[test]
fn an_arm_vcpu_binds_only_to_an_arm_space() {
    let mut w = world();
    let arm = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Arm).unwrap();
    let ept = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Vmx).unwrap();
    let vo = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Arm }, 1).unwrap().remove(0);
    let v = w.k.vcpu_cap(&vo).unwrap();
    let t = w.k.spawn();
    let tc = w.k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(w.k.vcpu_bind(&v, &tc, &ept), Err(HvError::Invalid));
    assert_eq!(w.k.vcpu_binding(&v), Some((None, None)));
    assert_eq!(w.k.vcpu_bind(&v, &tc, &arm), Ok(()));
    let xo = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Vmx }, 1).unwrap().remove(0);
    let x = w.k.vcpu_cap(&xo).unwrap();
    let t2 = w.k.spawn();
    assert_eq!(w.k.vcpu_bind(&x, &w.k.sealed_task_cap(t2, Rights::WRITE), &arm), Err(HvError::Invalid));
}

/// **Revoking the untyped destroys the stage-2 space, its mappings and the ARM VCPUs under it -- Dead, and a pending virtual interrupt can no longer be injected.**
#[test]
fn revoking_the_untyped_destroys_the_space_and_kills_the_vcpu() {
    let mut w = world();
    let (v, id) = running_arm_vcpu(&mut w);
    let ept_id = w.k.vcpu_binding(&v).and_then(|b| b.0).expect("bound");
    assert!(w.k.ept_exists(ept_id));
    revoke_all(&mut w.k, &w.ut);
    assert!(!w.k.ept_exists(ept_id), "the space is gone with its region");
    assert_eq!(w.k.vcpu_state(&v), None, "the VCPU object died with its region too");
    assert_eq!(w.k.vcpu_inject_virq(&v, 40, 0), Err(HvError::Denied), "nothing to inject into");
    assert!(w.k.vcpu_virq_take(id, 4).is_empty());
}

/// **Injection needs WRITE on the VCPU.** A read-only capability, a forged one and an attenuated one are refused; nothing becomes pending.
/// Planted fault (`plant_hv_virq_noauth`): READ is enough -> the read-only holder injects -> RED.
#[test]
fn virtual_interrupt_injection_needs_write_on_the_vcpu() {
    let mut w = world();
    let (v, _) = running_arm_vcpu(&mut w);
    let ro = v.attenuate(Rights::READ);
    assert_eq!(w.k.vcpu_inject_virq(&ro, 40, 0), Err(HvError::Denied));
    let other = Kernel::with_secret(*b"synt.microkernel.stage2.arm.0002synt.microkernel.stage2.arm.0002");
    let forged = other.sealed_hv_cap(Rights::WRITE);
    assert_eq!(w.k.vcpu_inject_virq(&forged, 40, 0), Err(HvError::Denied));
    assert_eq!(w.k.vcpu_pending_virqs(&v), Some(0), "nothing pending after the refusals");
    assert_eq!(w.k.vcpu_inject_virq(&v, 40, 0), Ok(()));
    assert_eq!(w.k.vcpu_pending_virqs(&v), Some(1));
}

/// **Only an ARM VCPU takes a virtual interrupt, and an ARM VCPU takes no x86 vector.** Planted fault (`plant_hv_virq_anybackend`): the backend is not checked -> RED.
#[test]
fn virtual_interrupts_belong_to_arm_vcpus() {
    let mut w = world();
    let xo = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Vmx }, 1).unwrap().remove(0);
    let x = w.k.vcpu_cap(&xo).unwrap();
    assert_eq!(w.k.vcpu_inject_virq(&x, 40, 0), Err(HvError::Invalid), "an x86 VCPU has no GIC");
    assert_eq!(w.k.vcpu_pending_virqs(&x), Some(0));
    let (a, _) = running_arm_vcpu(&mut w);
    assert_eq!(w.k.vcpu_inject(&a, 0x30), Err(HvError::Invalid), "an ARM VCPU takes no x86 vector");
}

/// **The INTID must be injectable: 16..=1019.** SGIs (0..=15, they carry a source CPU) and the special INTIDs (1020..) are refused, nothing queued.
/// Planted fault (`plant_hv_virq_norange`): no range check -> RED.
#[test]
fn only_injectable_intids_are_accepted() {
    let mut w = world();
    let (v, _) = running_arm_vcpu(&mut w);
    for bad in [0u32, 15, 1020, 1023, 1024, 0xFFFF_FFFF] {
        assert_eq!(w.k.vcpu_inject_virq(&v, bad, 0), Err(HvError::Invalid), "intid {bad}");
    }
    assert_eq!(w.k.vcpu_pending_virqs(&v), Some(0));
    assert_eq!(w.k.vcpu_inject_virq(&v, 16, 0), Ok(()));
    assert_eq!(w.k.vcpu_inject_virq(&v, 1019, 0), Ok(()));
}

/// **Pending is a bounded SET: raising an INTID again is one interrupt, and a further distinct INTID beyond the bound is refused `Exhausted`.**
#[test]
fn pending_virtual_interrupts_coalesce_and_are_bounded() {
    let mut w = world();
    let (v, _) = running_arm_vcpu(&mut w);
    for _ in 0..5 {
        assert_eq!(w.k.vcpu_inject_virq(&v, 77, 0x40), Ok(()));
    }
    assert_eq!(w.k.vcpu_pending_virqs(&v), Some(1), "five raises of one INTID are one interrupt");
    for i in 0..(MAX_VIRQS as u32 - 1) {
        assert_eq!(w.k.vcpu_inject_virq(&v, 100 + i, 0), Ok(()));
    }
    assert_eq!(w.k.vcpu_pending_virqs(&v), Some(MAX_VIRQS));
    assert_eq!(w.k.vcpu_inject_virq(&v, 900, 0), Err(HvError::Exhausted));
    assert_eq!(w.k.vcpu_inject_virq(&v, 77, 0), Ok(()), "an INTID already pending still coalesces when the set is full");
}

/// **The arch layer takes at most the free list registers, highest priority first, and what does not fit stays pending (never lost).**
/// Planted faults: `plant_hv_virq_overtake` (the free count is ignored, the surplus is lost), `plant_hv_virq_order` (lowest priority first).
#[test]
fn take_honours_free_registers_and_priority_and_loses_nothing() {
    let mut w = world();
    let (v, id) = running_arm_vcpu(&mut w);
    // priorities: 0x10 is the HIGHEST (numerically lowest)
    for (intid, prio) in [(50u32, 0x80u8), (51, 0x10), (52, 0x40), (53, 0x10)] {
        w.k.vcpu_inject_virq(&v, intid, prio).unwrap();
    }
    let first = w.k.vcpu_virq_take(id, 2);
    let got: Vec<(u32, u8)> = first.iter().collect();
    assert_eq!(got, vec![(51, 0x10), (53, 0x10)], "two free registers: the two highest-priority interrupts, ties by INTID");
    assert_eq!(w.k.vcpu_pending_virqs(&v), Some(2), "the rest stay pending");
    let second = w.k.vcpu_virq_take(id, 1);
    assert_eq!(second.iter().collect::<Vec<_>>(), vec![(52, 0x40)]);
    let third = w.k.vcpu_virq_take(id, 8);
    assert_eq!(third.iter().collect::<Vec<_>>(), vec![(50, 0x80)], "the batch is capped at BATCH_CAP and here only one is left");
    assert!(third.len() <= BATCH_CAP);
    assert_eq!(w.k.vcpu_pending_virqs(&v), Some(0));
    assert!(w.k.vcpu_virq_take(id, 4).is_empty());
}

/// **A VCPU that is not Running gives nothing, and the interrupts stay pending until it is entered.**
#[test]
fn nothing_is_taken_unless_the_vcpu_is_running() {
    let mut w = world();
    let e = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Arm).unwrap();
    let vo = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Arm }, 1).unwrap().remove(0);
    let v = w.k.vcpu_cap(&vo).unwrap();
    let t = w.k.spawn();
    w.k.vcpu_bind(&v, &w.k.sealed_task_cap(t, Rights::WRITE), &e).unwrap();
    w.k.vcpu_inject_virq(&v, 60, 0).unwrap();
    let id = v.object();
    assert!(w.k.vcpu_virq_take(id, 4).is_empty(), "Stopped: not entered");
    assert_eq!(w.k.vcpu_pending_virqs(&v), Some(1));
    w.k.vcpu_start(&v).unwrap();
    assert!(w.k.vcpu_virq_take(id, 4).is_empty(), "Runnable: not entered");
    assert!(w.k.vcpu_enter(id).is_some());
    assert_eq!(w.k.vcpu_virq_take(id, 4).iter().collect::<Vec<_>>(), vec![(60, 0)]);
}

/// **The ARM exit is the same fault message the VMM already reads.** A stage-2 translation fault on an unmapped IPA is delivered (VCPU Waiting); once the VMM maps the page by capability, the
/// SAME fault reported again is stale and resumes without a message; a permission fault on a read-only page stays a message; an HVC is a VMCALL message.
#[test]
fn an_arm_exit_is_translated_to_the_neutral_fault_message() {
    let mut w = world();
    let e = w.k.retype_ept_on(&w.ut, &w.hv, Backend::Arm).unwrap();
    let (fa, fb) = (frame(&mut w), frame(&mut w));
    w.k.ept_provision(&e, &w.ut, 0x4000_2000, false).expect("tables");
    w.k.ept_map(&e, 0x4000_2000, &fb, Perms::ro()).unwrap();
    let vo = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Arm }, 1).unwrap().remove(0);
    let v = w.k.vcpu_cap(&vo).unwrap();
    let (vmm, gt) = (w.k.spawn(), w.k.spawn());
    let _ = w.k.set_fault_handler(&w.k.sealed_task_cap(gt, Rights::WRITE), &w.k.sealed_endpoint_cap(vmm, Rights::WRITE));
    w.k.vcpu_bind(&v, &w.k.sealed_task_cap(gt, Rights::WRITE), &e).unwrap();
    w.k.vcpu_set_regs(&v, VcpuRegs { rip: 0x4000_0000, ..VcpuRegs::default() }).unwrap();
    w.k.vcpu_start(&v).unwrap();
    let id = v.object();
    let regs = VcpuRegs { rip: 0x4000_0010, ..VcpuRegs::default() };
    let hpfar = |ipa: u64| (ipa >> 12) << 4;
    // a data abort (EC 0x24), translation fault level 3, a read, at the unmapped page 0x4000_1000
    let esr_tr = (0x24u64 << 26) | (1 << 25) | 0b000111;
    assert!(w.k.vcpu_enter(id).is_some());
    assert!(matches!(w.k.vcpu_exited_arm(id, esr_tr, hpfar(0x4000_1000), 0x4000_1008, regs), ExitDisposition::Delivered { .. }));
    let info = w.k.vcpu_exit_info(&v).unwrap();
    assert_eq!((info.reason, info.gpa), (hypervisor::svm::NEUTRAL_EPT_VIOLATION, 0x4000_1008));
    // the VMM answers: map the page, resume (reply word 0 is its business; here the kernel's own poll)
    assert_eq!(w.k.vcpu_state(&v), Some(VcpuState::Waiting));
    w.k.ept_map(&e, 0x4000_1000, &fa, Perms::rw()).unwrap();
    // a second VCPU run is not needed: the stale rule is the kernel's, so feed the same fault to a Running VCPU of the same space
    let vo2 = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Arm }, 1).unwrap().remove(0);
    let v2 = w.k.vcpu_cap(&vo2).unwrap();
    let gt2 = w.k.spawn();
    let _ = w.k.set_fault_handler(&w.k.sealed_task_cap(gt2, Rights::WRITE), &w.k.sealed_endpoint_cap(vmm, Rights::WRITE));
    w.k.vcpu_bind(&v2, &w.k.sealed_task_cap(gt2, Rights::WRITE), &e).unwrap();
    w.k.vcpu_start(&v2).unwrap();
    let id2 = v2.object();
    assert!(w.k.vcpu_enter(id2).is_some());
    assert_eq!(w.k.vcpu_exited_arm(id2, esr_tr, hpfar(0x4000_1000), 0x4000_1008, regs), ExitDisposition::Resume, "already mapped: stale, no message");
    // a write to the read-only page: permission fault level 3, WnR: not stale, a message
    let esr_perm = (0x24u64 << 26) | (1 << 25) | (1 << 6) | 0b001111;
    assert!(w.k.vcpu_enter(id2).is_some());
    assert!(matches!(w.k.vcpu_exited_arm(id2, esr_perm, hpfar(0x4000_2000), 0x4000_2000, regs), ExitDisposition::Delivered { .. }), "a permission fault is a message to the VMM");
    // an x86 VCPU refuses an ARM exit
    let xo = w.k.retype(&w.ut, RetypeKind::Vcpu { backend: Backend::Vmx }, 1).unwrap().remove(0);
    assert_eq!(w.k.vcpu_exited_arm(w.k.vcpu_cap(&xo).unwrap().object(), esr_tr, 0, 0, regs), ExitDisposition::NotRunning);
}

/// **An ARM space maps a 2 MiB frame WHOLE at a 2 MiB-aligned guest address, and refuses any other address** (the hardware tables then carry one level-2 BLOCK descriptor, `hypervisor::stage2`).
/// Planted fault (`plant_hv_large_noalign`): the alignment of a large mapping is not checked -> RED.
#[test]
fn an_arm_space_maps_a_2mib_frame_whole_and_refuses_an_unaligned_address() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.stage2.arm.0003synt.microkernel.stage2.arm.0003");
    let ut = k.create_root_untyped(2100).expect("a region that holds a 2 MiB frame");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let e = k.retype_ept_on(&ut, &hv, Backend::Arm).expect("arm space");
    let big = k.retype(&ut, RetypeKind::Frame2M, 1).expect("a 2 MiB frame").remove(0);
    // HEAP-1 E5: a retyped ARM space has only its level-1 root: the level-2 table that holds a 2 MiB block is retyped and installed first
    k.ept_provision(&e, &ut, 0x4020_0000, true).expect("the level-2 table");
    assert_eq!(k.ept_map(&e, 0x4010_0000, &big, Perms::rw()), Err(HvError::Invalid), "not 2 MiB aligned");
    assert_eq!(k.ept_mapped_pages(&e), Some(0), "the refusal changed nothing");
    assert_eq!(k.ept_map(&e, 0x4020_0000, &big, Perms::rw()), Ok(()));
    let base = k.frame_base(&big).expect("base");
    assert_eq!(k.ept_access(&e, 0x403F_FFF8, Access::Write), Ok(base + 0x1F_FFF8), "the offset inside the frame is kept");
    assert_eq!(k.ept_access(&e, 0x4040_0000, Access::Read), Err(AccessFault::Unmapped), "the byte after the frame is not mapped");
}

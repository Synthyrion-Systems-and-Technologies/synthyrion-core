// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F25d / F22 ON RISC-V -- THE VS-LEVEL CSRs ARE PER VCPU** (lane F26, 2026-11-04; HOST evidence, the guest run is `boot_riscv64`'s `rvvs` scene under QEMU). The VS CSRs (`vsstatus`, `vsie`,
//! `vstvec`, `vsscratch`, `vsepc`, `vscause`, `vstval`, `vsatp`) live in the HART, not in the VCPU object: the scene used to reset them between guests ("one VCPU at a time"), so a guest's own
//! `vsscratch` or `vstvec` did not survive another guest running in between, and a pending virtual interrupt could be taken into the previous guest's handler. Now every VCPU carries an image: the
//! arch layer writes it into the hart at each entry (`RvEntry::vs`) and reads it back at each exit (`rvcpu_save_vs`).
//! Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test vcpu_rv_vs --features plant_rv_vs_shared    (the image is the hart's: whatever ANY VCPU saved last)
//!   cargo test -p microkernel --test vcpu_rv_vs --features plant_rv_vs_not_saved  (the save at an exit is dropped: the next entry restores a stale image)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use synthyrion_abi::SysResult;
use microkernel::{ExitDisposition, HvError, Kernel, Received, RvExit, RvRegs, RvVsCsrs, VcpuPoll};

struct W {
    k: Kernel,
    vmm: u64,
    a: SealedCap,
    b: SealedCap,
}

fn world() -> W {
    let mut k = Kernel::with_secret(*b"synt.microkernel.vcpu.rv.vs.0001synt.microkernel.vcpu.rv.vs.0001");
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

fn image(tag: u64) -> RvVsCsrs {
    RvVsCsrs { vsstatus: tag, vsie: tag + 1, vstvec: tag + 2, vsscratch: tag + 3, vsepc: tag + 4, vscause: tag + 5, vstval: tag + 6, vsatp: tag + 7, vstimecmp: tag + 8 }
}

/// One entry, the arch layer saving `saved` at the exit (as the real one reads the hart), the VMM receiving the fault message and replying so the VCPU is Runnable again; returns the image the
/// ENTRY carried.
fn round(w: &mut W, which: bool, saved: RvVsCsrs) -> RvVsCsrs {
    let c = if which { w.a.clone() } else { w.b.clone() };
    let e = w.k.rvcpu_enter(c.object()).expect("entered");
    assert!(w.k.rvcpu_save_vs(c.object(), saved), "a save while Running is accepted");
    let d = w.k.rvcpu_exited(c.object(), RvExit { scause: 10, ..Default::default() }, e.regs);
    assert!(matches!(d, ExitDisposition::Delivered { .. }));
    let Ok(Received::Fault { reply, .. }) = w.k.receive(w.vmm, &w.k.sealed_endpoint_cap(w.vmm, Rights::READ)) else { panic!("the VMM got no fault message") };
    assert_eq!(w.k.reply(w.vmm, &reply, 0, &[]), SysResult::Ok(0));
    assert_eq!(w.k.rvcpu_poll(c.object()), VcpuPoll::Runnable, "the reply makes the VCPU Runnable again");
    e.vs
}

/// **A VCPU's image survives another VCPU running in between.** A enters (reset image), saves its `vsscratch`; B runs and saves ITS image; A's next entry carries A's image, not B's. Planted
/// fault `plant_rv_vs_shared` (the image is the hart's) -> RED.
#[test]
fn a_vcpus_vs_image_survives_another_vcpu_running_in_between() {
    let mut w = world();
    assert_eq!(round(&mut w, true, image(0xA0)), RvVsCsrs::default(), "a new VCPU enters with the reset image");
    assert_eq!(round(&mut w, false, image(0xB0)), RvVsCsrs::default(), "B is new too: it does NOT inherit A's image");
    assert_eq!(round(&mut w, true, image(0xA0)), image(0xA0), "A's second entry carries A's own image");
    assert_eq!(round(&mut w, false, image(0xB0)), image(0xB0), "and B's carries B's");
}

/// **The exit's save is what the next entry restores.** Planted fault `plant_rv_vs_not_saved` -> RED.
#[test]
fn what_the_arch_layer_saves_at_an_exit_is_what_the_next_entry_restores() {
    let mut w = world();
    let _ = round(&mut w, true, image(0x50));
    assert_eq!(round(&mut w, true, image(0x50)), image(0x50));
}

/// **A save is accepted only from a Running VCPU, and the VMM sets an image only while it does not run.** A save for a VCPU not in guest mode would overwrite its image with another's;
/// setting needs WRITE (a READ-only capability is Denied) and is Invalid while Running.
#[test]
fn a_save_needs_a_running_vcpu_and_setting_an_image_needs_write_and_a_stopped_guest() {
    let mut w = world();
    let (ida, ro) = (w.a.object(), w.a.attenuate(Rights::READ));
    assert!(!w.k.rvcpu_save_vs(ida, image(1)), "A is Runnable, not Running: a save is refused");
    assert_eq!(w.k.rvcpu_vs(&w.a), Some(RvVsCsrs::default()), "and changed nothing");
    assert_eq!(w.k.rvcpu_set_vs(&ro, image(2)), Err(HvError::Denied), "READ alone does not set the image");
    assert_eq!(w.k.rvcpu_set_vs(&w.a, image(3)), Ok(()));
    assert_eq!(w.k.rvcpu_vs(&ro), Some(image(3)), "READ reads it");
    let e = w.k.rvcpu_enter(ida).expect("entered");
    assert_eq!(e.vs, image(3), "the image the VMM set is the one the guest is entered with");
    assert_eq!(w.k.rvcpu_set_vs(&w.a, image(4)), Err(HvError::Invalid), "while the guest runs the image is not the VMM's to change");
    let _ = w.b;
}

/// **A fresh VCPU's timer compare is the maximum, not zero.** `vstimecmp` is the Sstc `stimecmp`: the virtual timer interrupt is pending while `time >= vstimecmp`, so a RESET value of zero would be a
/// timer that already expired -- a fresh guest would take a timer interrupt the moment it enabled STIE. The kernel image resets it to all ones, and it is part of the per-VCPU image the arch layer saves.
#[test]
fn a_fresh_vcpus_vstimecmp_never_fires_and_is_part_of_the_saved_image() {
    let mut w = world();
    assert_eq!(w.k.rvcpu_vs(&w.a).map(|v| v.vstimecmp), Some(u64::MAX), "a new VCPU's timer compare is the maximum");
    assert_eq!(RvVsCsrs::default().vstimecmp, u64::MAX);
    let first = round(&mut w, true, RvVsCsrs { vstimecmp: 1234, ..RvVsCsrs::default() });
    assert_eq!(first.vstimecmp, u64::MAX, "the first entry carries the reset value");
    assert_eq!(round(&mut w, true, image(0x70)).vstimecmp, 1234, "the next entry carries what the exit saved");
}

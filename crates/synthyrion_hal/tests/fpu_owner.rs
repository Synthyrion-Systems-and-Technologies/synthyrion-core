// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a SMP + SECURITY (HOST): the state the VMCS does NOT switch (x87/SSE, CR2, CR8, DR0-3/DR6) is one physical register file. `run_isolated` brackets every guest entry: save the caller's state,
//! load the guest's image, run, save the guest's image, restore the caller's. Here it runs over a MODEL of that register file (a secret in `xmm0`, a CR2, a CR8, a DR0) and proves:
//!   (1) the two virtual CPUs of ONE VM keep their own registers (the busybox `init` segfaults of 2026-11-05: a pointer built from `xmm0`, a CR2 read after the other CPU's #PF);
//!   (2) two DIFFERENT VMs do not see each other's registers (A's secret in `xmm0` is not visible to B);
//!   (3) a VM and the ROOT task that entered it do not: the root's registers are intact after the guest ran, the guest starts clean, and a guest's CR8 = 15 does not stay (it would hold the host's interrupts off);
//!   (4) a guest cannot reach AVX (`ymm`), which the FXSAVE image does not carry (the CR4 ownership constant; the CPUID side is in synthyrion_vmhost's tests/smp.rs).
//! The PLANT is `enabled = false` (the `plant_smp_no_fpu_switch` feature of the real loops): each of these checks goes RED with it.
use synthyrion_hal::{run_isolated, StateFile, CR4_OSXSAVE, GUEST_CR4_ALWAYS_HOST_OWNED};
use std::cell::RefCell;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
struct Regs {
    xmm0: u64,
    cr2: u64,
    cr8: u64,
    dr0: u64,
}

const PRISTINE: Regs = Regs { xmm0: 0, cr2: 0, cr8: 0, dr0: 0 };

/// The model of the physical registers; the guest "executes" by writing into the same cell.
struct Hw<'a>(&'a RefCell<Regs>);

impl StateFile for Hw<'_> {
    type Image = Regs;
    fn save(&mut self) -> Regs {
        *self.0.borrow()
    }
    fn load(&mut self, i: &Regs) {
        *self.0.borrow_mut() = *i;
    }
}

/// One guest entry over the physical registers `phys`: `guest_image` is the guest's saved state, `body` is what the guest does while it runs (it sees and changes the physical registers).
fn enter(phys: &RefCell<Regs>, guest_image: &mut Regs, enabled: bool, body: impl FnOnce(&RefCell<Regs>)) {
    run_isolated(&mut Hw(phys), guest_image, enabled, || body(phys));
}

#[test]
fn the_root_task_gets_its_registers_back_and_the_guest_starts_clean() {
    // VM to ROOT TASK: the root task holds a key in xmm0 and calls the guest entry.
    let root = Regs { xmm0: 0x5EC12E7, cr2: 0x1111, cr8: 3, dr0: 0 };
    let written = Regs { xmm0: 0xBAD, cr2: 0x7000, cr8: 15, dr0: 0xDEAD };
    let (phys, mut guest) = (RefCell::new(root), PRISTINE);
    let started_with = RefCell::new(PRISTINE);
    enter(&phys, &mut guest, true, |p| {
        *started_with.borrow_mut() = *p.borrow(); // what the guest finds when it starts
        *p.borrow_mut() = written; // and what it leaves
    });
    assert_eq!(*started_with.borrow(), PRISTINE, "the guest never sees the root task's xmm0 key, CR2, CR8");
    assert_eq!(*phys.borrow(), root, "the root task's registers are exactly what they were; the guest's CR8 = 15 did not stay");
    assert_eq!(guest, written, "the guest's own values were kept in its image");
    // PLANT
    let (phys, mut guest) = (RefCell::new(root), PRISTINE);
    let started_with = RefCell::new(PRISTINE);
    enter(&phys, &mut guest, false, |p| {
        *started_with.borrow_mut() = *p.borrow();
        *p.borrow_mut() = written;
    });
    assert_eq!(started_with.borrow().xmm0, 0x5EC12E7, "PLANT: the guest reads the root task's key out of xmm0");
    assert_eq!(phys.borrow().cr8, 15, "PLANT: the guest's CR8 = 15 stays in the host");
}

#[test]
fn two_different_vms_do_not_see_each_others_registers() {
    for enabled in [true, false] {
        let phys = RefCell::new(PRISTINE);
        let (mut vm_a, mut vm_b) = (PRISTINE, PRISTINE);
        // VM A writes a secret into xmm0 and a debug address into DR0, then exits.
        enter(&phys, &mut vm_a, enabled, |p| *p.borrow_mut() = Regs { xmm0: 0x5EC12E7, cr2: 0xAAAA, cr8: 0, dr0: 0xD0D0 });
        // VM B enters on the same physical CPU: what does it find?
        let seen_by_b = RefCell::new(PRISTINE);
        enter(&phys, &mut vm_b, enabled, |p| *seen_by_b.borrow_mut() = *p.borrow());
        if enabled {
            assert_eq!(*seen_by_b.borrow(), PRISTINE, "VM B starts on a clean register file: A's xmm0 secret, CR2 and DR0 are not visible");
        } else {
            assert_eq!(seen_by_b.borrow().xmm0, 0x5EC12E7, "PLANT: without the switch B reads A's secret out of xmm0");
        }
    }
}

#[test]
fn the_two_virtual_cpus_of_one_vm_each_read_back_their_own_registers() {
    for (enabled, want_cr2, want_xmm) in [(true, 0x7000_0000u64, 10u64), (false, 0x5000_0000, 11)] {
        let phys = RefCell::new(PRISTINE);
        let (mut c0, mut c1) = (PRISTINE, PRISTINE);
        // CPU 0 takes a #PF (CR2) and has a value in xmm0; it is switched out before its handler reads CR2; CPU 1 takes its own #PF and has its own xmm0; CPU 0 resumes and reads.
        enter(&phys, &mut c0, enabled, |p| *p.borrow_mut() = Regs { xmm0: 10, cr2: 0x7000_0000, ..PRISTINE });
        enter(&phys, &mut c1, enabled, |p| *p.borrow_mut() = Regs { xmm0: 11, cr2: 0x5000_0000, ..PRISTINE });
        let read = RefCell::new(PRISTINE);
        enter(&phys, &mut c0, enabled, |p| *read.borrow_mut() = *p.borrow());
        assert_eq!((read.borrow().cr2, read.borrow().xmm0), (want_cr2, want_xmm), "enabled={enabled}: CPU 0 reads its own CR2 and xmm0 (the plant reads CPU 1's)");
    }
}

#[test]
fn a_guest_cannot_reach_avx() {
    // `ymm`/`zmm` upper halves and the mask registers are outside the FXSAVE image. They are unreachable: the guest cannot set CR4.OSXSAVE (the bit is host-owned: the CR4 guest/host mask has it, the read shadow and the
    // guest's CR4 start with it clear, so a guest write that sets it is a VM exit the VMM refuses), and XSETBV in a guest always exits. CPUID hides XSAVE/AVX (synthyrion_vmhost tests/smp.rs).
    assert_eq!(CR4_OSXSAVE, 1 << 18);
    assert_eq!(GUEST_CR4_ALWAYS_HOST_OWNED & CR4_OSXSAVE, CR4_OSXSAVE, "OSXSAVE is in the always-host-owned CR4 bits");
}

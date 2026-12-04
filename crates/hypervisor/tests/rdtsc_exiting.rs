// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! G-TSC (ARC-KERN-031, F27A-NEXT unit D, step 2a) HOST tests: `enable_rdtsc_exiting` puts RDTSC exiting (primary control bit 12) into the guest's VMCS control list, keeps every other control bit, and REFUSES (an error,
//! the list untouched) on a CPU that forbids the bit or when the list has no primary-controls entry. Plant (cargo feature, never shipped): `plant_rdtsc_not_intercepted` (the function returns Ok and leaves the bit clear:
//! the guest then reads the hardware TSC at full resolution while the scene believes it is trapped). Run: `cargo test -p hypervisor --test rdtsc_exiting` and with `--features plant_rdtsc_not_intercepted`.
use hypervisor::runloop::{enable_rdtsc_exiting, enable_runloop_controls, PROC_HLT_EXITING, PROC_RDPMC_EXITING, PROC_RDTSC_EXITING};
use hypervisor::vmcs_field;

/// A capability MSR value for the primary controls: low 32 bits = bits that must be 1, high 32 bits = bits that may be 1.
fn caps(may_be_one: u32, must_be_one: u32) -> u64 {
    (u64::from(may_be_one) << 32) | u64::from(must_be_one)
}

fn list(primary: u32) -> Vec<(u64, u64)> {
    vec![(vmcs_field::PIN_BASED_VM_EXEC_CONTROL, 0x16), (vmcs_field::CPU_BASED_VM_EXEC_CONTROL, u64::from(primary)), (vmcs_field::EXCEPTION_BITMAP, 0)]
}

fn primary(w: &[(u64, u64)]) -> u32 {
    w.iter().find(|x| x.0 == vmcs_field::CPU_BASED_VM_EXEC_CONTROL).map(|x| x.1 as u32).expect("primary controls entry")
}

#[test]
fn sets_bit_12_and_keeps_every_other_bit() {
    let c = caps(0xFFFF_FFFF, 0x0401_E172);
    let mut w = list(0x0401_E172);
    enable_runloop_controls(&mut w, c).expect("the run-loop controls");
    let before = primary(&w);
    assert_eq!(before & PROC_RDTSC_EXITING, 0, "the run-loop controls do not trap RDTSC");
    assert_ne!(before & PROC_HLT_EXITING, 0);
    assert_ne!(before & PROC_RDPMC_EXITING, 0);
    enable_rdtsc_exiting(&mut w, c).expect("a CPU that allows the bit");
    let after = primary(&w);
    assert_ne!(after & PROC_RDTSC_EXITING, 0, "RDTSC exiting (bit 12) must be set");
    assert_eq!(after & !PROC_RDTSC_EXITING, before, "every other bit stays as it was");
    // the other entries are untouched
    assert_eq!(w[0], (vmcs_field::PIN_BASED_VM_EXEC_CONTROL, 0x16));
    assert_eq!(w[2], (vmcs_field::EXCEPTION_BITMAP, 0));
}

#[test]
fn a_cpu_that_forbids_the_bit_is_refused_and_the_list_is_untouched() {
    let c = caps(0xFFFF_FFFF & !PROC_RDTSC_EXITING, 0x0401_E172); // bit 12 may NOT be 1
    let mut w = list(0x0401_E172);
    let before = w.clone();
    assert!(enable_rdtsc_exiting(&mut w, c).is_err(), "a CPU that withholds RDTSC exiting must be an error, never a silent drop");
    assert_eq!(w, before, "a refused request leaves the list as it was");
}

#[test]
fn a_list_without_the_primary_controls_is_refused() {
    let mut w = vec![(vmcs_field::PIN_BASED_VM_EXEC_CONTROL, 0x16u64)];
    assert!(enable_rdtsc_exiting(&mut w, caps(0xFFFF_FFFF, 0)).is_err());
}

#[test]
fn doing_it_twice_changes_nothing_more() {
    let c = caps(0xFFFF_FFFF, 0x0401_E172);
    let mut w = list(0x0401_E172);
    enable_rdtsc_exiting(&mut w, c).unwrap();
    let once = w.clone();
    assert_ne!(primary(&once) & PROC_RDTSC_EXITING, 0, "the first call must have set the bit (else 'unchanged' proves nothing)");
    enable_rdtsc_exiting(&mut w, c).unwrap();
    assert_eq!(w, once);
}

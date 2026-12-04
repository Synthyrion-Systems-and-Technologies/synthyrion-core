// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SPECTRE-SYSCALL-GAP-1 (option C) HOST tests: Spectre v2 on the path from ring 3 into the kernel (system-call and gate entries).
//!
//! The decision is `VmEntryPlan::syscall_spec` (what is written to `IA32_SPEC_CTRL` at boot, at every entry from ring 3 and before every return to it); the judge is
//! `syscall_spec_lawful`, which reads the CPU's facts alone. The model below is the register as the entry and exit sequences of the HAL's stubs drive it; the boot image's
//! readback does the same comparison on the real register.
//!
//! Plant (cargo feature, never shipped), convicted by name below: `plant_spec2_force_eibrs` (eIBRS taken as enumerated without IA32_ARCH_CAPABILITIES.IBRS_ALL).
//! Run: `cargo test -p synthyrion_smp --test syscall_spec2`, and again with `--features plant_spec2_force_eibrs` (the tests named in the plant's comment must FAIL).
use synthyrion_smp::timeprot::{plan_from_cpuid, ArchCap};
use synthyrion_smp::vmentry::*;

const SPEC: u32 = 1 << 26; // CPUID.(7,0):EDX[26]
const ARCH: u32 = 1 << 29; // CPUID.(7,0):EDX[29]
const IBRS_ALL: u64 = 1 << 1;

fn facts(spec_ctrl: bool, ssbd: bool, arch_msr: Option<u64>) -> CpuFacts {
    let edx = if spec_ctrl { SPEC } else { 0 } | if arch_msr.is_some() { ARCH } else { 0 };
    CpuFacts { flush: plan_from_cpuid(7, edx, 0, 0), arch: ArchCap::from_msr(arch_msr), spec_ctrl, ssbd, bhi_ctrl: false }
}

/// The register as the kernel drives it: one boot, then `n` round trips ring 3 -> kernel -> ring 3. Returns the value seen inside the kernel at each entry, the value ring 3 ran with after each
/// return, and the number of writes.
fn drive(s: &SyscallSpec, n: usize) -> (Vec<u64>, Vec<u64>, usize) {
    let mut reg = 0u64;
    let mut writes = 0;
    if let Some(v) = s.boot_value {
        reg = v;
        writes += 1;
    }
    let (mut in_kernel, mut in_user) = (Vec::new(), Vec::new());
    for _ in 0..n {
        if let Some(v) = s.entry_value {
            reg = v;
            writes += 1;
        }
        in_kernel.push(reg);
        if let Some(v) = s.exit_value {
            reg = v;
            writes += 1;
        }
        in_user.push(reg);
    }
    (in_kernel, in_user, writes)
}

#[test]
fn a_legacy_ibrs_cpu_writes_ibrs_at_every_entry_and_clears_it_at_every_exit() {
    // RED under plant_spec2_force_eibrs: the plan skips the per-entry write
    let f = facts(true, false, None);
    let s = vmentry_plan(&f).syscall_spec();
    assert_eq!(s, SyscallSpec { boot_value: None, entry_value: Some(SPEC_CTRL_IBRS), exit_value: Some(0) });
    let (k, u, writes) = drive(&s, 5);
    assert_eq!(k, vec![SPEC_CTRL_IBRS; 5], "IBRS must read 1 inside the kernel after every entry");
    assert_eq!(u, vec![0; 5], "ring 3 runs with the register cleared");
    assert_eq!(writes, 10, "one write per entry and one per exit");
    assert_eq!(s.expected_in_kernel(), Some(SPEC_CTRL_IBRS));
    assert!(syscall_spec_lawful(&f, &s));
}

#[test]
fn a_legacy_ibrs_cpu_with_arch_capabilities_but_without_ibrs_all_still_writes_at_every_entry() {
    // RED under plant_spec2_force_eibrs. ARCH_CAPABILITIES present with IBRS_ALL clear is NOT eIBRS.
    let f = facts(true, false, Some(0));
    let s = vmentry_plan(&f).syscall_spec();
    assert_eq!(s.entry_value, Some(SPEC_CTRL_IBRS));
    assert_eq!(s.exit_value, Some(0));
    assert!(syscall_spec_lawful(&f, &s));
}

#[test]
fn ssbd_rides_in_the_entry_write_where_it_is_enumerated() {
    // RED under plant_spec2_force_eibrs
    let f = facts(true, true, None);
    let s = vmentry_plan(&f).syscall_spec();
    assert_eq!(s.entry_value, Some(SPEC_CTRL_IBRS | SPEC_CTRL_SSBD));
    assert_eq!(s.exit_value, Some(0));
    assert!(syscall_spec_lawful(&f, &s));
}

#[test]
fn an_eibrs_cpu_writes_once_at_boot_and_never_at_an_entry_or_an_exit() {
    let f = facts(true, false, Some(IBRS_ALL));
    let s = vmentry_plan(&f).syscall_spec();
    assert_eq!(s, SyscallSpec { boot_value: Some(SPEC_CTRL_IBRS), entry_value: None, exit_value: None });
    let (k, u, writes) = drive(&s, 5);
    assert_eq!(k, vec![SPEC_CTRL_IBRS; 5]);
    assert_eq!(u, vec![SPEC_CTRL_IBRS; 5], "always on: ring 3 runs with it too");
    assert_eq!(writes, 1, "one write, at boot");
    assert!(syscall_spec_lawful(&f, &s));
}

#[test]
fn a_cpu_without_spec_ctrl_writes_nothing_and_the_exposure_is_named() {
    let f = facts(false, false, None);
    let p = vmentry_plan(&f);
    let s = p.syscall_spec();
    assert_eq!(s, SyscallSpec { boot_value: None, entry_value: None, exit_value: None });
    assert_eq!(drive(&s, 3).2, 0);
    assert_eq!(s.expected_in_kernel(), None);
    assert!(syscall_spec_lawful(&f, &s));
    assert!(p.uncovered.iter().flatten().any(|u| u.contains("Spectre v2")), "the exposure must be named, not silent");
}

#[test]
fn the_judge_refuses_every_spec_the_facts_do_not_permit() {
    // the judge itself, on hand-written specs (independent of the plan and so GREEN under the plant): a judge that accepted these could not convict the plant
    let legacy = facts(true, false, None);
    let eibrs = facts(true, false, Some(IBRS_ALL));
    let absent = facts(false, false, None);
    let eibrs_shape = SyscallSpec { boot_value: Some(SPEC_CTRL_IBRS), entry_value: None, exit_value: None };
    let legacy_shape = SyscallSpec { boot_value: None, entry_value: Some(SPEC_CTRL_IBRS), exit_value: Some(0) };
    let nothing = SyscallSpec { boot_value: None, entry_value: None, exit_value: None };
    assert!(!syscall_spec_lawful(&legacy, &eibrs_shape), "no IBRS_ALL: a boot write alone does not cover predictions trained in ring 3 afterwards");
    assert!(!syscall_spec_lawful(&legacy, &nothing), "the MSR exists: doing nothing is not lawful");
    assert!(!syscall_spec_lawful(&legacy, &SyscallSpec { exit_value: None, ..legacy_shape }), "legacy IBRS must be cleared before ring 3 runs");
    assert!(!syscall_spec_lawful(&legacy, &SyscallSpec { entry_value: Some(SPEC_CTRL_SSBD), ..legacy_shape }), "an entry write without the IBRS bit");
    assert!(!syscall_spec_lawful(&eibrs, &nothing), "IBRS_ALL: the boot write is required");
    assert!(!syscall_spec_lawful(&eibrs, &SyscallSpec { exit_value: Some(0), ..eibrs_shape }), "eIBRS is always on: it is never cleared");
    assert!(!syscall_spec_lawful(&absent, &legacy_shape), "no MSR: any write would fault");
    assert!(!syscall_spec_lawful(&absent, &eibrs_shape));
    assert!(syscall_spec_lawful(&legacy, &legacy_shape) && syscall_spec_lawful(&eibrs, &eibrs_shape) && syscall_spec_lawful(&absent, &nothing));
}

#[test]
fn the_plan_is_lawful_for_every_combination_of_the_facts() {
    // RED under plant_spec2_force_eibrs (every combination with the MSR and without IBRS_ALL)
    for spec_ctrl in [false, true] {
        for ssbd in [false, true] {
            for arch in [None, Some(0), Some(IBRS_ALL)] {
                let f = facts(spec_ctrl, ssbd, arch);
                let s = vmentry_plan(&f).syscall_spec();
                assert!(syscall_spec_lawful(&f, &s), "unlawful plan for spec_ctrl={spec_ctrl} ssbd={ssbd} arch={arch:?}: {s:?}");
            }
        }
    }
}

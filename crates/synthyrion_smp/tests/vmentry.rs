// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! ARC-KERN-031 (F27a) HOST tests: the VM-entry / VM-exit mitigation decision (which mitigations for which CPUID / ARCH_CAPABILITIES bits) and its execution against a recorder.
//! Plants (cargo features, never shipped; each turns the named tests RED): `plant_vmentry_skip_l1d_flush`, `plant_vmentry_skip_verw`, `plant_vmentry_no_exit_barrier`,
//! `plant_vmentry_assume_not_vulnerable`, `plant_vmentry_ignore_cpuid`. Run: `cargo test -p synthyrion_smp --test vmentry` (normal) and with each feature.
use synthyrion_smp::timeprot::{plan_from_cpuid, ArchCap, MSR_IA32_FLUSH_CMD, MSR_IA32_PRED_CMD};
use synthyrion_smp::vmentry::*;

#[derive(Default)]
struct Rec {
    order: Vec<&'static str>,
    msrs: Vec<(u32, u64)>,
}
impl SpecMachine for Rec {
    fn wrmsr(&mut self, msr: u32, value: u64) {
        self.msrs.push((msr, value));
        self.order.push(if msr == MSR_IA32_FLUSH_CMD {
            "l1d"
        } else if msr == MSR_IA32_SPEC_CTRL {
            "spec"
        } else {
            "ibpb"
        });
    }
    fn rsb_fill(&mut self) {
        self.order.push("rsb");
    }
}
impl VmMachine for Rec {
    fn verw_md_clear(&mut self) {
        self.order.push("verw");
    }
    fn l1d_sweep(&mut self) {
        self.order.push("sweep");
    }
    fn lfence(&mut self) {
        self.order.push("lfence");
    }
}

// CPUID.7.0:EDX: MD_CLEAR(10), IBRS/IBPB(26), L1D_FLUSH(28), ARCH_CAPABILITIES(29).
const MD: u32 = 1 << 10;
const IBPB: u32 = 1 << 26;
const L1D: u32 = 1 << 28;
const ARCH: u32 = 1 << 29;
// IA32_ARCH_CAPABILITIES bits: RDCL_NO 0, MDS_NO 5, TAA_NO 8, SBDR_SSDP_NO 13, FBSDP_NO 14, PSDP_NO 15, RFDS_NO 27.
const RDCL_NO: u64 = 1;
const BUFFERS_NO: u64 = 1 << 5 | 1 << 8 | 1 << 13 | 1 << 14 | 1 << 15 | 1 << 27;

fn facts(edx: u32, arch_msr: Option<u64>) -> CpuFacts {
    CpuFacts { flush: plan_from_cpuid(7, edx, 0, 0), arch: ArchCap::from_msr(arch_msr), spec_ctrl: false, ssbd: false, bhi_ctrl: false } // spec_ctrl false: these tests are about L1TF/MDS/IBPB; N-SPEC2 is vmentry_spec2.rs
}

fn entry(f: &CpuFacts) -> (Vec<&'static str>, EntryDone) {
    let plan = vmentry_plan(f);
    let mut m = Rec::default();
    let d = vm_entry_mitigate(&plan, &mut m);
    (m.order, d)
}

fn exit(f: &CpuFacts) -> (Vec<&'static str>, ExitDone) {
    let plan = vmentry_plan(f);
    let mut m = Rec::default();
    let d = vm_exit_barrier(&plan, &mut m);
    (m.order, d)
}

#[test]
fn a_cpu_exposed_to_l1tf_and_mds_gets_the_l1d_flush_then_verw_on_entry() {
    // Skylake-SP with the microcode: has MD_CLEAR, IBPB, L1D_FLUSH, ARCH_CAPABILITIES, and claims nothing (RDCL_NO = 0, no *_NO bits).
    let f = facts(MD | IBPB | L1D | ARCH, Some(0));
    let plan = vmentry_plan(&f);
    assert!(plan.l1tf_exposed && plan.buffers_exposed && plan.uncovered[0].is_none() && plan.uncovered[1].is_none(), "L1TF and the buffers are covered (the Spectre v2 gap, slot 2, is vmentry_spec2.rs: this helper has no SPEC_CTRL)");
    let (order, done) = entry(&f);
    assert_eq!(order, vec!["l1d", "verw"], "the flush first, VERW last (right before the guest runs)");
    assert_eq!(done, EntryDone { l1d_flush: true, l1d_sweep: false, verw: true, ..EntryDone::default() });
}

#[test]
fn the_flush_writes_flush_cmd_bit_0_and_the_exit_writes_pred_cmd_bit_0() {
    let f = facts(MD | IBPB | L1D | ARCH, Some(0));
    let plan = vmentry_plan(&f);
    let mut m = Rec::default();
    vm_entry_mitigate(&plan, &mut m);
    assert_eq!(m.msrs, vec![(0x10B, 1)]);
    let mut m = Rec::default();
    vm_exit_barrier(&plan, &mut m);
    assert_eq!(m.msrs, vec![(0x49, 1)]);
    assert_eq!((MSR_IA32_FLUSH_CMD, MSR_IA32_PRED_CMD), (0x10B, 0x49));
}

#[test]
fn a_cpu_that_does_not_report_arch_capabilities_is_treated_as_exposed() {
    // CPUID.7.0:EDX[29] clear: the MSR must not be read and the CPU does not SAY it is unaffected.
    let f = facts(MD | IBPB | L1D, None);
    assert!(!f.arch.present);
    let plan = vmentry_plan(&f);
    assert!(plan.l1tf_exposed && plan.buffers_exposed);
    assert_eq!(entry(&f).0, vec!["l1d", "verw"]);
}

#[test]
fn a_cpu_that_claims_it_is_unaffected_gets_nothing_on_entry_but_still_the_exit_barrier() {
    let f = facts(MD | IBPB | L1D | ARCH, Some(RDCL_NO | BUFFERS_NO));
    let plan = vmentry_plan(&f);
    assert!(!plan.l1tf_exposed && !plan.buffers_exposed);
    assert_eq!(entry(&f), (vec![], EntryDone::default()), "no flush, no VERW: the CPU says it needs neither");
    assert_eq!(exit(&f).0, vec!["ibpb", "lfence"]);
}

#[test]
fn l1tf_only_flushes_and_mds_only_clears_buffers() {
    let l1tf_only = facts(MD | IBPB | L1D | ARCH, Some(BUFFERS_NO)); // RDCL_NO clear, every buffer bit set
    assert_eq!(entry(&l1tf_only).0, vec!["l1d"]);
    let mds_only = facts(MD | IBPB | L1D | ARCH, Some(RDCL_NO)); // RDCL_NO set, buffer bits clear
    assert_eq!(entry(&mds_only).0, vec!["verw"]);
}

#[test]
fn an_exposed_cpu_without_the_flush_msr_gets_the_software_sweep_and_no_msr_write() {
    let f = facts(MD | IBPB | ARCH, Some(0)); // no L1D_FLUSH
    let (order, done) = entry(&f);
    assert_eq!(order, vec!["sweep", "verw"]);
    assert_eq!(done, EntryDone { l1d_flush: false, l1d_sweep: true, verw: true, ..EntryDone::default() });
}

#[test]
fn an_exposed_cpu_without_md_clear_is_named_not_silently_skipped() {
    let f = facts(IBPB | L1D | ARCH, Some(0)); // exposed to the buffers, no MD_CLEAR
    let plan = vmentry_plan(&f);
    assert!(plan.has_uncovered());
    assert!(plan.uncovered[1].is_some_and(|s| s.contains("MD_CLEAR")), "{:?}", plan.uncovered);
    assert_eq!(entry(&f).0, vec!["l1d"], "no VERW: it would not clear anything on this CPU and CPUID does not enumerate it");
}

#[test]
fn no_msr_is_written_that_cpuid_did_not_enumerate() {
    // no IBPB, no L1D_FLUSH: an exposed CPU must not wrmsr 0x49 or 0x10B (either would #GP)
    let f = facts(MD | ARCH, Some(0));
    let plan = vmentry_plan(&f);
    let mut m = Rec::default();
    vm_entry_mitigate(&plan, &mut m);
    vm_exit_barrier(&plan, &mut m);
    assert!(m.msrs.is_empty(), "{:?}", m.msrs);
    assert_eq!(m.order, vec!["sweep", "verw", "lfence"], "the LFENCE needs no enumeration and is always issued");
}

#[test]
fn every_capability_combination_issues_only_what_exists_and_names_what_it_cannot_cover() {
    // exhaust CPUID bits {MD, IBPB, L1D, ARCH} x ARCH_CAPABILITIES in {absent, 0, RDCL_NO, BUFFERS_NO, both}
    for bits in 0u32..16 {
        let edx = (if bits & 1 != 0 { MD } else { 0 }) | (if bits & 2 != 0 { IBPB } else { 0 }) | (if bits & 4 != 0 { L1D } else { 0 }) | (if bits & 8 != 0 { ARCH } else { 0 });
        for arch in [None, Some(0), Some(RDCL_NO), Some(BUFFERS_NO), Some(RDCL_NO | BUFFERS_NO)] {
            // the MSR can only exist when CPUID says so
            let arch = if edx & ARCH == 0 { None } else { arch };
            let f = facts(edx, arch);
            let plan = vmentry_plan(&f);
            let mut m = Rec::default();
            let e = vm_entry_mitigate(&plan, &mut m);
            let x = vm_exit_barrier(&plan, &mut m);
            // nothing issued that CPUID did not enumerate
            if edx & L1D == 0 {
                assert!(!m.msrs.iter().any(|(r, _)| *r == 0x10B), "bits {bits:#x} {arch:?}");
            }
            if edx & IBPB == 0 {
                assert!(!m.msrs.iter().any(|(r, _)| *r == 0x49), "bits {bits:#x} {arch:?}");
            }
            if edx & MD == 0 {
                assert!(!e.verw, "bits {bits:#x} {arch:?}");
            }
            assert!(x.lfence, "the barrier's LFENCE is unconditional");
            // an exposed CPU is covered or named
            if plan.l1tf_exposed {
                assert!(e.l1d_flush || e.l1d_sweep || plan.uncovered[0].is_some(), "L1TF exposed and silently unmitigated: bits {bits:#x} {arch:?}");
            }
            if plan.buffers_exposed {
                assert!(e.verw || plan.uncovered[1].is_some(), "buffers exposed and silently unmitigated: bits {bits:#x} {arch:?}");
            }
        }
    }
}

#[test]
fn the_barrier_is_issued_on_every_exit_and_the_mitigation_on_every_entry() {
    let f = facts(MD | IBPB | L1D | ARCH, Some(0));
    let plan = vmentry_plan(&f);
    let mut m = Rec::default();
    for _ in 0..1000 {
        vm_exit_barrier(&plan, &mut m);
        vm_entry_mitigate(&plan, &mut m);
    }
    assert_eq!(m.order.iter().filter(|s| **s == "l1d").count(), 1000);
    assert_eq!(m.order.iter().filter(|s| **s == "verw").count(), 1000);
    assert_eq!(m.order.iter().filter(|s| **s == "ibpb").count(), 1000);
    assert_eq!(m.order.iter().filter(|s| **s == "lfence").count(), 1000);
}

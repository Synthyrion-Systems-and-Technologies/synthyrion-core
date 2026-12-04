// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! N-SPEC2 (ARC-KERN-031-FINDINGS-1) HOST tests: Spectre v2 / branch target injection at the VM transition. A guest trains the indirect-branch predictor; after the exit the host runs indirect
//! calls, so on a legacy-IBRS CPU `IA32_SPEC_CTRL.IBRS` must be 1 BEFORE the first host indirect branch (the hook the HAL calls through a function pointer), the guest's value must be back at the entry,
//! an eIBRS CPU keeps IBRS=1, a CPU with no SPEC_CTRL is NAMED, and the return stack is filled on every exit.
//!
//! The machine below is a MODEL of the SPEC_CTRL register (a value, written by `wrmsr`, read back by the test): the readback is what the boot image's T2 does on the real CPU.
//! Plants (cargo features, never shipped), each convicted by name below: `plant_spec2_skip_ibrs` (exit never sets IBRS), `plant_spec2_skip_restore` (entry never restores the guest value),
//! `plant_spec2_skip_rsb` (no return-stack fill). Run: `cargo test -p synthyrion_smp --test vmentry_spec2` and with each feature.
use synthyrion_smp::timeprot::{plan_from_cpuid, ArchCap};
use synthyrion_smp::vmentry::*;

#[derive(Default)]
struct Cpu {
    spec_ctrl: u64,
    order: Vec<&'static str>,
    spec_writes: Vec<u64>,
    rsb_fills: u32,
    other_msrs: Vec<u32>,
    /// IA32_SPEC_CTRL as it was at each `mark()` (the point where the host's first indirect branch runs, or where the guest is entered).
    marks: Vec<(&'static str, u64)>,
}
impl Cpu {
    fn mark(&mut self, what: &'static str) {
        self.marks.push((what, self.spec_ctrl));
    }
}
impl SpecMachine for Cpu {
    fn wrmsr(&mut self, msr: u32, value: u64) {
        if msr == MSR_IA32_SPEC_CTRL {
            self.spec_ctrl = value;
            self.spec_writes.push(value);
            self.order.push("spec");
        } else {
            self.other_msrs.push(msr);
            self.order.push("other");
        }
    }
    fn rsb_fill(&mut self) {
        self.rsb_fills += 1;
        self.order.push("rsb");
    }
}
impl VmMachine for Cpu {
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

const IBPB: u32 = 1 << 26; // CPUID.(7,0):EDX[26]: IBRS/IBPB (both enumerated by one bit on Intel)
const ARCH: u32 = 1 << 29;
const IBRS_ALL: u64 = 1 << 1;
const BHI_NO: u64 = 1 << 20;

fn facts(spec_ctrl: bool, arch_msr: Option<u64>) -> CpuFacts {
    facts2(spec_ctrl, false, false, arch_msr)
}

/// Item 4: the same, with SSBD (CPUID.(7,0):EDX[31]) and BHI_CTRL (CPUID.(7,2):EDX[4]) enumeration as inputs.
fn facts2(spec_ctrl: bool, ssbd: bool, bhi_ctrl: bool, arch_msr: Option<u64>) -> CpuFacts {
    let edx = if spec_ctrl { IBPB } else { 0 } | if arch_msr.is_some() { ARCH } else { 0 };
    CpuFacts { flush: plan_from_cpuid(7, edx, 0, 0), arch: ArchCap::from_msr(arch_msr), spec_ctrl, ssbd, bhi_ctrl }
}

/// One full exit as the HAL runs it: the first step directly, then the mark (the host's first indirect branch: the hook call), then the hook's barrier.
fn do_exit(plan: &VmEntryPlan, c: &mut Cpu) {
    let (ibrs, rsb, ssbd) = plan.exit_first_args();
    vm_exit_first(ibrs, ssbd, rsb, c);
    c.mark("first host indirect branch");
    vm_exit_barrier(plan, c);
}

fn do_entry(plan: &VmEntryPlan, c: &mut Cpu) {
    vm_entry_mitigate(plan, c);
    c.mark("guest entered");
}

#[test]
fn a_legacy_ibrs_cpu_sets_ibrs_first_at_every_exit_and_restores_the_guest_value_at_every_entry() {
    // Haswell-like: SPEC_CTRL enumerated, ARCH_CAPABILITIES without IBRS_ALL.
    let f = facts(true, Some(0));
    let plan = vmentry_plan(&f);
    assert_eq!(plan.spec_mode, SpecMode::IbrsInExit);
    let mut c = Cpu::default();
    for _ in 0..3 {
        do_entry(&plan, &mut c);
        do_exit(&plan, &mut c);
    }
    let core: Vec<&str> = c.order.iter().copied().filter(|o| !matches!(*o, "sweep" | "verw" | "l1d")).collect();
    let ix = core.iter().position(|o| *o == "lfence").unwrap_or(0);
    assert_eq!(&core[..=ix], &["spec", "spec", "rsb", "other", "lfence"], "entry restore, then at the exit IBRS FIRST, then the RSB fill, then the barrier: {:?}", c.order);
    for (what, v) in &c.marks {
        match *what {
            "first host indirect branch" => assert_eq!(*v, SPEC_CTRL_IBRS, "IBRS must be 1 when the host's first indirect branch runs"),
            _ => assert_eq!(*v, 0, "the guest runs with its own value (0)"),
        }
    }
    assert_eq!(c.spec_writes, vec![0, 1, 0, 1, 0, 1], "restored at each entry, set at each exit, nothing else");
}

#[test]
fn an_eibrs_cpu_keeps_ibrs_set_and_writes_nothing_at_exit() {
    let f = facts(true, Some(IBRS_ALL | BHI_NO));
    let plan = vmentry_plan(&f);
    assert_eq!(plan.spec_mode, SpecMode::Eibrs);
    assert_eq!(plan.exit_first_args(), (false, true, false), "no IBRS write at exit on eIBRS, the RSB fill stays, no SSBD enumerated here");
    let mut c = Cpu::default();
    for _ in 0..3 {
        do_entry(&plan, &mut c);
        do_exit(&plan, &mut c);
    }
    assert_eq!(c.spec_writes, vec![1, 1, 1], "one idempotent IBRS=1 per entry (SPEC_CTRL is per thread), none at exit");
    assert!(c.marks.iter().all(|(_, v)| *v == SPEC_CTRL_IBRS), "IBRS reads 1 at every mark: {:?}", c.marks);
    assert!(plan.uncovered[2].is_none() && plan.uncovered[3].is_none(), "eIBRS with BHI_NO: no Spectre v2 / BHI gap to name: {:?}", plan.uncovered);
}

#[test]
fn an_eibrs_cpu_without_bhi_no_names_bhi_and_a_cpu_without_spec_ctrl_names_spectre_v2() {
    let eibrs_bhi = vmentry_plan(&facts(true, Some(IBRS_ALL)));
    assert!(eibrs_bhi.uncovered[3].is_some_and(|s| s.contains("BHI")), "{:?}", eibrs_bhi.uncovered);
    let none = vmentry_plan(&facts(false, Some(0)));
    assert_eq!(none.spec_mode, SpecMode::Absent);
    assert!(none.uncovered[2].is_some_and(|s| s.contains("Spectre v2")), "{:?}", none.uncovered);
    let mut c = Cpu::default();
    do_exit(&none, &mut c);
    do_entry(&none, &mut c);
    assert!(c.spec_writes.is_empty(), "SPEC_CTRL not enumerated: it must never be written (#GP): {:?}", c.spec_writes);
}

#[test]
fn spec_ctrl_is_written_only_where_cpuid_enumerates_it_and_every_gap_is_named() {
    for spec in [false, true] {
        for arch in [None, Some(0), Some(IBRS_ALL), Some(IBRS_ALL | BHI_NO), Some(BHI_NO)] {
            let f = facts(spec, arch);
            let plan = vmentry_plan(&f);
            let mut c = Cpu::default();
            do_exit(&plan, &mut c);
            do_entry(&plan, &mut c);
            if !spec {
                assert!(c.spec_writes.is_empty(), "spec={spec} {arch:?}");
                assert!(plan.uncovered[2].is_some(), "an unenumerated SPEC_CTRL must be named: {arch:?}");
            } else {
                assert!(plan.uncovered[2].is_none());
            }
            assert!(c.other_msrs.iter().all(|m| *m == 0x49 || *m == 0x10B), "{:?}", c.other_msrs);
            assert_eq!(c.rsb_fills, 1, "the RSB is filled on every exit whatever the CPU says");
            // the readback the boot image's T2 does: what must read back after the exit and before the guest
            let (after_exit, before_guest) = plan.spec_ctrl_expected();
            if spec {
                assert_eq!(after_exit, Some(SPEC_CTRL_IBRS));
                assert!(before_guest.is_some());
            } else {
                assert_eq!((after_exit, before_guest), (None, None));
            }
        }
    }
}

#[test]
fn the_model_readback_matches_the_expectation_after_every_exit_and_entry() {
    // T2 on the model: the SPEC_CTRL value read at the first host indirect branch and just before the guest, for 1000 transitions, equals `spec_ctrl_expected`.
    for arch in [Some(0), Some(IBRS_ALL | BHI_NO)] {
        let plan = vmentry_plan(&facts(true, arch));
        let (after_exit, before_guest) = plan.spec_ctrl_expected();
        let mut c = Cpu::default();
        for _ in 0..1000 {
            do_entry(&plan, &mut c);
            do_exit(&plan, &mut c);
        }
        for pair in c.marks.chunks(2) {
            assert_eq!(Some(pair[0].1), before_guest, "before guest, {arch:?}");
            assert_eq!(Some(pair[1].1), after_exit, "after exit, {arch:?}");
        }
        assert_eq!(c.rsb_fills, 1000);
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// Item 4 (F27a checklist, 2026-11-16): SSBD and BHI_DIS_S as bits of the SAME SPEC_CTRL writes. Evidence is REGISTER STATE (the value written, read back), never a leak. Plants: `plant_spec2_skip_ssbd`,
// `plant_spec2_ssbd_wrong_bit` (STIBP instead of SSBD), `plant_spec2_skip_bhi`.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------
const SSBD: u64 = SPEC_CTRL_SSBD;
const BHI: u64 = SPEC_CTRL_BHI_DIS_S;

fn run_once(plan: &VmEntryPlan) -> Cpu {
    let mut c = Cpu::default();
    do_entry(plan, &mut c);
    do_exit(plan, &mut c);
    c
}

#[test]
fn ssbd_rides_in_the_exit_write_on_a_legacy_ibrs_cpu_and_the_guest_value_is_restored() {
    let plan = vmentry_plan(&facts2(true, true, false, Some(0)));
    assert_eq!(plan.spec_mode, SpecMode::IbrsInExit);
    assert!(plan.ssbd && !plan.bhi_dis_s);
    assert!(plan.uncovered[4].is_none(), "SSBD enumerated: Spectre v4 is not left unnamed: {:?}", plan.uncovered);
    assert_eq!(plan.spec_ctrl_expected(), (Some(SPEC_CTRL_IBRS | SSBD), Some(0)));
    let c = run_once(&plan);
    assert_eq!(c.spec_writes, vec![0, SPEC_CTRL_IBRS | SSBD], "entry restores the guest value 0, the exit sets IBRS and SSBD in the SAME write (no extra write)");
    for (what, v) in &c.marks {
        if *what == "first host indirect branch" {
            assert_eq!(*v, SPEC_CTRL_IBRS | SSBD, "the host runs with IBRS and SSBD when its first indirect branch runs");
        }
    }
}

#[test]
fn ssbd_stays_set_across_the_entry_on_an_eibrs_cpu() {
    let plan = vmentry_plan(&facts2(true, true, false, Some(IBRS_ALL | BHI_NO)));
    assert_eq!(plan.spec_mode, SpecMode::Eibrs);
    assert_eq!(plan.spec_ctrl_expected(), (Some(SPEC_CTRL_IBRS | SSBD), Some(SPEC_CTRL_IBRS | SSBD)));
    let c = run_once(&plan);
    assert_eq!(c.spec_writes, vec![SPEC_CTRL_IBRS | SSBD], "eIBRS: one idempotent write at the entry carrying IBRS and SSBD, none at the exit");
}

#[test]
fn an_unenumerated_ssbd_is_named_not_written() {
    let plan = vmentry_plan(&facts2(true, false, false, Some(0)));
    assert!(!plan.ssbd);
    assert!(plan.uncovered[4].is_some_and(|s| s.contains("SSBD")), "{:?}", plan.uncovered);
    assert_eq!(plan.spec_ctrl_expected(), (Some(SPEC_CTRL_IBRS), Some(0)));
    let c = run_once(&plan);
    assert!(c.spec_writes.iter().all(|v| v & SSBD == 0), "no SSBD bit may be written when it is not enumerated (it would #GP): {:?}", c.spec_writes);
}

#[test]
fn no_spec_ctrl_means_no_ssbd_write_whatever_cpuid_says_about_ssbd() {
    let plan = vmentry_plan(&facts2(false, true, true, Some(0)));
    assert_eq!(plan.spec_mode, SpecMode::Absent);
    assert!(!plan.ssbd && !plan.bhi_dis_s);
    assert!(plan.uncovered[4].is_some());
    assert!(run_once(&plan).spec_writes.is_empty(), "nothing is written to an MSR that is not enumerated");
}

#[test]
fn bhi_dis_s_is_set_on_an_eibrs_part_that_needs_it_and_has_the_control() {
    let plan = vmentry_plan(&facts2(true, true, true, Some(IBRS_ALL))); // eIBRS, no BHI_NO, BHI_CTRL enumerated
    assert!(plan.bhi_dis_s);
    assert!(plan.uncovered[3].is_none(), "BHI is covered by BHI_DIS_S: {:?}", plan.uncovered);
    assert_eq!(plan.spec_ctrl_expected(), (Some(SPEC_CTRL_IBRS | SSBD | BHI), Some(SPEC_CTRL_IBRS | SSBD | BHI)));
    let c = run_once(&plan);
    assert_eq!(c.spec_writes, vec![SPEC_CTRL_IBRS | SSBD | BHI]);
}

#[test]
fn an_eibrs_part_without_bhi_ctrl_still_names_bhi_and_the_clear_sequence_is_not_built() {
    let plan = vmentry_plan(&facts2(true, true, false, Some(IBRS_ALL)));
    assert!(!plan.bhi_dis_s);
    assert!(plan.uncovered[3].is_some_and(|s| s.contains("BHI") && s.contains("not built")), "{:?}", plan.uncovered);
}

#[test]
fn a_part_that_is_not_susceptible_or_is_legacy_ibrs_never_gets_the_bhi_bit() {
    let no = vmentry_plan(&facts2(true, true, true, Some(IBRS_ALL | BHI_NO)));
    assert!(!no.bhi_dis_s && no.uncovered[3].is_none(), "BHI_NO: nothing to do: {:?}", no.uncovered);
    let legacy = vmentry_plan(&facts2(true, true, true, Some(0)));
    assert!(!legacy.bhi_dis_s, "a legacy-IBRS part is not an eIBRS part: BHI_DIS_S is not used");
    let c = run_once(&legacy);
    assert!(c.spec_writes.iter().all(|v| v & BHI == 0), "{:?}", c.spec_writes);
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! N-SMT (HOST): the SMT gate every guest entry goes through, and the guard that every VM entry path ASKS it.
//! The defect it closes (ARC-KERN-031-FINDINGS-1): `check_smt_confinement` existed and no VM path called it.
use synthyrion_hal::smt_gate::{host_cpu_parked, host_cpu_runs_domain, smt_gate_decision};

// CPUID leaf 0BH sub-leaf 0: SMT level (type 1), shift 1, 2 logical processors
const SMT_S0: (u32, u32, u32) = (1, 2, 0x0100);
// ... and a core without SMT: type 2 at sub-leaf 0 (the Core domain), the SMT bit still reserved
const NOSMT_S0: (u32, u32, u32) = (1, 1, 0x0200);

fn gate(s0: (u32, u32, u32), this: u32, running: u64, overflow: bool) -> bool {
    smt_gate_decision(0xB, 1 << 28, 0, s0.0, s0.1, s0.2, this, running, overflow).is_ok()
}

#[test]
fn an_smt_core_whose_sibling_runs_another_domain_refuses_the_guest() {
    assert!(!gate(SMT_S0, 4, 1 << 5, false), "id 5 is the sibling of id 4 and runs another domain");
    assert!(!gate(SMT_S0, 5, 1 << 4, false));
}

#[test]
fn a_parked_sibling_or_another_core_or_no_smt_lets_it_run() {
    assert!(gate(SMT_S0, 4, 0, false), "nothing registered: the sibling is parked");
    assert!(gate(SMT_S0, 4, (1 << 2) | (1 << 6), false), "other cores' threads");
    assert!(gate(NOSMT_S0, 4, 1 << 6, false), "no SMT: no sibling");
}

#[test]
fn an_unrepresentable_registration_fails_closed() {
    assert!(!gate(SMT_S0, 4, 0, true), "overflow: every sibling counts as running another domain");
    host_cpu_runs_domain(200);
    host_cpu_parked(200);
}

/// The body of `fn <name>` in `src` (from its signature to the first line that is just `}`), or None.
fn body<'a>(src: &'a str, head: &str) -> Option<&'a str> {
    let i = src.find(head)?;
    let rest = &src[i..];
    let j = rest.find("\n}\n")?;
    Some(&rest[..j])
}

/// Does `src`'s function `head` ask the gate?
fn asks_gate(src: &str, head: &str) -> bool {
    body(src, head).is_some_and(|b| b.contains("vm_smt_gate_here("))
}

const LIB: &str = include_str!("../src/lib.rs");
const SVM: &str = include_str!("../src/svm_hw.rs");

#[test]
fn every_vm_entry_path_asks_the_smt_gate() {
    for head in ["fn vmx_bringup_flat(", "pub fn demo_vmxon(", "pub fn demo_vmx_launch(", "fn ept_launch_once("] {
        assert!(asks_gate(LIB, head), "{head} does not call vm_smt_gate_here: a guest could run beside a sibling thread of another domain");
    }
    assert!(asks_gate(SVM, "pub fn svm_vcpu_run("), "svm_vcpu_run does not call vm_smt_gate_here");
    // the run loops all start through vmx_bringup_flat; if one grew its own VMXON the scan below would say so
    for head in ["pub fn vmx_vcpu_run_with(", "pub fn vmx_vcpu_run_smp("] {
        let b = body(LIB, head).expect(head);
        assert!(b.contains("vmx_bringup_flat("), "{head} no longer enters through vmx_bringup_flat (the gated path)");
        assert!(!b.contains("vmxon("), "{head} calls vmxon directly, bypassing the gate");
    }
}

#[test]
fn a_function_that_skips_the_gate_is_convicted_by_the_scan() {
    // PLANT: the call removed from the source text of the very function the guard checks
    let planted = LIB.replacen("if !smt_gate::vm_smt_gate_here(serial) {", "if false && !smt_gate::vm_smt_gate_here_REMOVED(serial) {", 1);
    let removed = ["fn vmx_bringup_flat(", "pub fn demo_vmxon(", "pub fn demo_vmx_launch(", "fn ept_launch_once("].iter().filter(|h| !asks_gate(&planted, h)).count();
    assert_eq!(removed, 1, "the scan must convict exactly the function whose call was removed");
}

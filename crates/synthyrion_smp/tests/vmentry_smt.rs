// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! N-SMT (HOST): the VM-entry SMT gate. A guest may be entered only while no sibling hardware thread of its core can run another domain (TIME-PROT-1: "SMT OFF, or sibling threads
//! confined to one domain"). RED on the pre-fix behaviour (plant `plant_vmentry_skip_smt_gate`: the gate accepts everything, as the VM path did when nothing asked the rule).
use synthyrion_smp::timeprot::{SmtTopology, SmtViolation};
use synthyrion_smp::vmentry::{siblings_of, vm_smt_gate, DOMAIN_UNKNOWN, GUEST_DOMAIN, MAX_SMT_THREADS};

const SMT2: SmtTopology = SmtTopology { threads_per_core: 2, core_shift: 1, from_leaf_0b: true };
const NO_SMT: SmtTopology = SmtTopology { threads_per_core: 1, core_shift: 1, from_leaf_0b: true };

#[test]
fn a_guest_is_refused_when_its_sibling_thread_runs_another_domain() {
    // x2APIC ids 4 and 5 are the two threads of core 2; id 5 runs domain 7
    assert!(matches!(vm_smt_gate(&SMT2, 4, &[(5, 7)]), Err(SmtViolation::SiblingsDifferentDomains { .. })));
}

#[test]
fn a_sibling_whose_domain_is_unknown_is_a_violation() {
    assert!(vm_smt_gate(&SMT2, 4, &[(5, DOMAIN_UNKNOWN)]).is_err());
}

#[test]
fn a_sibling_confined_to_the_guests_own_domain_is_accepted() {
    assert_eq!(vm_smt_gate(&SMT2, 4, &[(5, GUEST_DOMAIN)]), Ok(()));
}

#[test]
fn a_sibling_that_runs_nothing_is_accepted_and_so_is_another_core() {
    assert_eq!(vm_smt_gate(&SMT2, 4, &[]), Ok(()));
    assert_eq!(vm_smt_gate(&SMT2, 4, &[(2, 7), (3, 7), (6, 9)]), Ok(()), "other cores' threads share no core resource with this one");
}

#[test]
fn a_core_without_smt_has_no_sibling_to_refuse() {
    assert_eq!(vm_smt_gate(&NO_SMT, 4, &[(6, 7)]), Ok(()), "a core without SMT reserves the SMT id bit (ids 4, 6, 8 ...), so the other ids are other cores");
}

#[test]
fn a_topology_that_cannot_be_enumerated_is_refused_never_passed() {
    let huge = SmtTopology { threads_per_core: MAX_SMT_THREADS as u32 + 1, core_shift: 4, from_leaf_0b: true };
    assert!(vm_smt_gate(&huge, 0, &[]).is_err());
}

#[test]
fn the_siblings_of_a_thread_are_the_other_ids_of_its_core() {
    let mut out = [0u32; MAX_SMT_THREADS];
    assert_eq!(siblings_of(&SMT2, 5, &mut out), 1);
    assert_eq!(out[0], 4);
    assert_eq!(siblings_of(&SMT2, 4, &mut out), 1);
    assert_eq!(out[0], 5);
    assert_eq!(siblings_of(&NO_SMT, 4, &mut out), 0);
    let four = SmtTopology { threads_per_core: 4, core_shift: 2, from_leaf_0b: true };
    assert_eq!(siblings_of(&four, 9, &mut out), 3);
    assert_eq!(&out[..3], &[8, 10, 11]);
}

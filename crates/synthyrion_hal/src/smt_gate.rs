// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **N-SMT: the SMT gate in front of EVERY guest entry (ARC-KERN-031-FINDINGS-1; TIME-PROT-1: "SMT/Hyper-Threading OFF, or sibling threads confined to one domain").**
//! `synthyrion_smp::timeprot::check_smt_confinement` existed and was host-tested, and no VM path asked it. Now `vmx_bringup_flat` (the one entry every VMX run goes through: `vmx_vcpu_run`,
//! `vmx_vcpu_run_with`, `vmx_vcpu_run_smp`, the bring-up probe) and `svm_vcpu_run` call [`vm_smt_gate_here`] BEFORE they touch VMX/SVM, and REFUSE (named, printed, `NoVmx` / `NoSvm`) when a
//! sibling hardware thread of the CPU about to run the guest may run another domain.
//!
//! What "may run another domain" means here: the host logical processors that run code are the ones THIS kernel started and registered ([`host_cpu_runs_domain`]); a sibling thread that nobody
//! registered is parked (firmware idle), because SYNTHYRION itself starts every host application processor. STATED LIMIT: this rests on that invariant. A kernel that starts a host AP must register
//! it, with the domain it runs, or the gate cannot see it; no host AP is started anywhere in this tree today (the guest's APs are virtual: VMCS, not threads). A registered sibling counts as
//! [`DOMAIN_UNKNOWN`] unless it is registered as the guest's own domain. Apic ids at or above 64, or more registrations than the 64-bit set holds, set the overflow flag, and then EVERY sibling
//! counts as running another domain (fail closed). No silicon run.
use synthyrion_smp::timeprot::{smt_from_cpuid, SmtViolation};
use synthyrion_smp::vmentry::{siblings_of, vm_smt_gate, DOMAIN_UNKNOWN, MAX_SMT_THREADS};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// Bit `n` = the host logical processor with x2APIC id `n` runs code of a domain other than the guest's.
static HOST_RUNNING: AtomicU64 = AtomicU64::new(0);
/// A registration that did not fit the set: every sibling is then treated as running another domain.
static HOST_OVERFLOW: AtomicBool = AtomicBool::new(false);
/// How many guest entries this gate refused (the scene and the tests read it).
static REFUSALS: AtomicU64 = AtomicU64::new(0);

/// A host logical processor (x2APIC id `apic_id`) now runs code of another domain: call this when the kernel starts a host AP.
pub fn host_cpu_runs_domain(apic_id: u32) {
    if apic_id >= 64 {
        HOST_OVERFLOW.store(true, Ordering::SeqCst);
    } else {
        HOST_RUNNING.fetch_or(1u64.wrapping_shl(apic_id & 63), Ordering::SeqCst);
    }
}

/// The host logical processor is parked again (the kernel stopped it).
pub fn host_cpu_parked(apic_id: u32) {
    if apic_id < 64 {
        HOST_RUNNING.fetch_and(!1u64.wrapping_shl(apic_id & 63), Ordering::SeqCst);
    }
}

/// How many guest entries the gate has refused since boot.
pub fn smt_gate_refusals() -> u64 {
    REFUSALS.load(Ordering::SeqCst)
}

/// The decision, pure: the CPUID words, this CPU's x2APIC id and the registered set. `Err` = refuse the guest.
#[allow(clippy::too_many_arguments)]
pub fn smt_gate_decision(max_leaf: u32, l1_edx: u32, l1_ebx: u32, s0a: u32, s0b: u32, s0c: u32, this_apic: u32, running: u64, overflow: bool) -> Result<(), SmtViolation> {
    let topo = smt_from_cpuid(max_leaf, l1_edx, l1_ebx, s0a, s0b, s0c);
    let mut sib = [0u32; MAX_SMT_THREADS];
    let n = siblings_of(&topo, this_apic, &mut sib);
    let mut others = [(0u32, 0u64); MAX_SMT_THREADS];
    let mut m = 0;
    for &id in sib.iter().take(n) {
        let busy = overflow || (id < 64 && running.wrapping_shr(id) & 1 != 0);
        if busy {
            if let Some(slot) = others.get_mut(m) {
                *slot = (id, DOMAIN_UNKNOWN);
                m += 1;
            }
        }
    }
    let Some(listed) = others.get(..m) else { return Err(SmtViolation::SiblingsDifferentDomains { first: 0, second: 0 }) };
    vm_smt_gate(&topo, this_apic, listed)
}

/// May a guest be entered on THIS logical processor? Reads CPUID leaves 0, 1 and 0BH and asks [`smt_gate_decision`]; a refusal is printed and counted.
#[cfg(target_arch = "x86_64")]
pub fn vm_smt_gate_here(serial: &crate::Serial) -> bool {
    let (max_leaf, ..) = crate::cpuid(0, 0);
    let (_, l1_ebx, _, l1_edx) = crate::cpuid(1, 0);
    let (s0a, s0b, s0c, x2apic) = if max_leaf >= 0xB {
        let (a, b, c, d) = crate::cpuid(0xB, 0);
        (a, b, c, d)
    } else {
        (0, 0, 0, l1_ebx >> 24 & 0xff)
    };
    match smt_gate_decision(max_leaf, l1_edx, l1_ebx, s0a, s0b, s0c, x2apic, HOST_RUNNING.load(Ordering::SeqCst), HOST_OVERFLOW.load(Ordering::SeqCst)) {
        Ok(()) => true,
        Err(v) => {
            REFUSALS.fetch_add(1, Ordering::SeqCst);
            serial.write_str("  SMT gate REFUSED the guest: a sibling hardware thread of this core may run another domain (");
            match v {
                SmtViolation::SiblingsDifferentDomains { .. } => serial.write_str("siblings, different domains"),
            }
            serial.write_str("); SMT OFF or the sibling confined to one domain is required\n");
            false
        }
    }
}

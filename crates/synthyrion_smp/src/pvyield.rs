// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F23 item 4: which paravirtual yield a platform offers (pure).** The lock's waiter offers its CPU through a caller-supplied call ([`crate::lock::TicketLock::wait_poll`]); this module decides, from
//! CPUID values the caller read, whether the platform is one that honours such an offer. Only KVM's `KVM_HC_SCHED_YIELD` is known: CPUID leaf 0x4000_0000 returns the signature `KVMKVMKVM\0\0\0` in
//! EBX:ECX:EDX, and leaf 0x4000_0001 EAX bit 13 (`KVM_FEATURE_PV_SCHED_YIELD`) says the hypercall exists. QEMU TCG answers `TCGTCGTCGTCG`, Hyper-V `Microsoft Hv`: neither is KVM, so a guest on them
//! offers nothing (the loop stays the plain spin). Anything unknown is `None`: a wrong guess would issue a hypercall the host does not implement.

/// KVM's CPUID signature, as the 12 bytes EBX, ECX, EDX hold them.
pub const KVM_SIGNATURE: [u8; 12] = *b"KVMKVMKVM\0\0\0";
/// `KVM_FEATURE_PV_SCHED_YIELD`: bit 13 of CPUID 0x4000_0001 EAX.
pub const KVM_FEATURE_PV_SCHED_YIELD: u32 = 1 << 13;
/// The hypercall number of KVM's directed yield (`KVM_HC_SCHED_YIELD`): rax = 11, rbx = the APIC id of the vCPU to yield to.
pub const KVM_HC_SCHED_YIELD: u64 = 11;

/// What the platform offers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PvYield {
    /// Nothing known: the waiter only spins.
    None,
    /// KVM's `KVM_HC_SCHED_YIELD`.
    KvmSchedYield,
}

/// Decide from the values the caller read: `hypervisor_present` is CPUID.1:ECX bit 31, `signature` the 12 bytes of leaf 0x4000_0000 (EBX, ECX, EDX in order), `kvm_features` EAX of leaf 0x4000_0001.
pub const fn detect(hypervisor_present: bool, signature: [u8; 12], kvm_features: u32) -> PvYield {
    // PLANT (`plant_pv_detect_any_hypervisor`): any hypervisor is taken for a cooperating KVM (a TCG or Hyper-V guest would issue a hypercall nobody implements).
    if cfg!(feature = "plant_pv_detect_any_hypervisor") {
        return if hypervisor_present { PvYield::KvmSchedYield } else { PvYield::None };
    }
    if !hypervisor_present {
        return PvYield::None;
    }
    let mut i = 0;
    while i < 12 {
        if signature[i] != KVM_SIGNATURE[i] {
            return PvYield::None;
        }
        i += 1;
    }
    if kvm_features & KVM_FEATURE_PV_SCHED_YIELD == 0 {
        return PvYield::None;
    }
    PvYield::KvmSchedYield
}

/// The register arguments of the directed yield to the vCPU whose APIC id is `dest_apic`: `(rax, rbx)`.
pub const fn kvm_yield_args(dest_apic: u32) -> (u64, u64) {
    (KVM_HC_SCHED_YIELD, dest_apic as u64)
}

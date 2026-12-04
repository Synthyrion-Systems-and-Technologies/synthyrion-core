// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a SMP phase 2b (HOST tests): the VMCS an application processor is entered with after INIT + SIPI (real mode, unrestricted guest, IA-32e entry CLEAR).
//! Plant `plant_real_keeps_ia32e`: the builder leaves the IA-32e-mode-guest entry control set, which fails VM-entry for a CR0.PG = 0 guest; the real-mode-entry test goes RED.

use hypervisor::vmcs_field as f;
use hypervisor::{build_vmcs_real_ept, vmcs_value, GuestState, HostState, VmcsError, VmxCaps, CPU2_UNRESTRICTED_GUEST, ENTRY_IA32E_MODE_GUEST, ENTRY_LOAD_IA32_EFER, EXIT_LOAD_IA32_EFER, EXIT_SAVE_IA32_EFER};

const HOST_EFER: u64 = 0xD01; // SCE | LME | LMA | NXE

fn permissive() -> VmxCaps {
    let all = 0xFFFF_FFFFu64 << 32;
    VmxCaps { pinbased: all, procbased: all, procbased2: all, exit: all, entry: all }
}

fn host() -> HostState {
    HostState { cr0: 0x8005_0033, cr3: 0x1000, cr4: 0x2000, rip: 0, rsp: 0, cs: 8, ss: 16, ds: 16, es: 16, fs: 16, gs: 16, tr: 24, fs_base: 0, gs_base: 0, tr_base: 0, gdtr_base: 0, idtr_base: 0 }
}

#[test]
fn the_ap_vmcs_enters_real_mode_not_long_mode() {
    let w = build_vmcs_real_ept(&permissive(), 0x1_001E, &GuestState::real_mode_sipi(0x08), &host(), HOST_EFER).unwrap();
    let entry = vmcs_value(&w, f::VM_ENTRY_CONTROLS).unwrap() as u32;
    assert_eq!(entry & ENTRY_IA32E_MODE_GUEST, 0, "a real-mode AP is entered with the IA-32e-mode-guest control CLEAR");
    assert_eq!(vmcs_value(&w, f::GUEST_CS_BASE), Some(0x8000));
    assert_eq!(vmcs_value(&w, f::GUEST_RIP), Some(0));
    assert_eq!(vmcs_value(&w, f::GUEST_CR0).unwrap() & 1, 0, "CR0.PE is clear");
}

#[test]
fn the_ap_vmcs_asks_for_unrestricted_guest_and_ept() {
    let w = build_vmcs_real_ept(&permissive(), 0x1_001E, &GuestState::real_mode_sipi(0x08), &host(), HOST_EFER).unwrap();
    let p2 = vmcs_value(&w, f::SECONDARY_VM_EXEC_CONTROL).unwrap() as u32;
    assert_ne!(p2 & CPU2_UNRESTRICTED_GUEST, 0, "real mode with CR0.PE = 0 needs the unrestricted-guest control");
    assert_eq!(vmcs_value(&w, f::EPT_POINTER), Some(0x1_001E), "the AP shares the BSP's EPT");
}

#[test]
fn a_cpu_without_unrestricted_guest_is_a_typed_error() {
    let mut c = permissive();
    c.procbased2 &= !((CPU2_UNRESTRICTED_GUEST as u64) << 32);
    assert_eq!(build_vmcs_real_ept(&c, 1, &GuestState::real_mode_sipi(0x08), &host(), HOST_EFER), Err(VmcsError::RealModeEntryUnsupported));
}

#[test]
fn a_cpu_that_forces_ia32e_entry_on_is_a_typed_error() {
    let mut c = permissive();
    c.entry |= u64::from(ENTRY_IA32E_MODE_GUEST); // must-be-1
    assert_eq!(build_vmcs_real_ept(&c, 1, &GuestState::real_mode_sipi(0x08), &host(), HOST_EFER), Err(VmcsError::RealModeEntryUnsupported));
}

#[test]
fn the_ap_has_an_efer_of_its_own() {
    let w = build_vmcs_real_ept(&permissive(), 0x1_001E, &GuestState::real_mode_sipi(0x08), &host(), HOST_EFER).unwrap();
    let entry = vmcs_value(&w, f::VM_ENTRY_CONTROLS).unwrap() as u32;
    let exit = vmcs_value(&w, f::VM_EXIT_CONTROLS).unwrap() as u32;
    assert_ne!(entry & ENTRY_LOAD_IA32_EFER, 0, "the guest's EFER is loaded from the VMCS on entry");
    assert_eq!(exit & (EXIT_SAVE_IA32_EFER | EXIT_LOAD_IA32_EFER), EXIT_SAVE_IA32_EFER | EXIT_LOAD_IA32_EFER, "saved on exit, the host's put back");
    assert_eq!(vmcs_value(&w, f::GUEST_IA32_EFER), Some(0), "a reset CPU has no long mode");
    assert_eq!(vmcs_value(&w, f::HOST_IA32_EFER), Some(HOST_EFER));
}

#[test]
fn a_cpu_without_the_efer_controls_is_a_typed_error() {
    let mut c = permissive();
    c.entry &= !((ENTRY_LOAD_IA32_EFER as u64) << 32);
    assert_eq!(build_vmcs_real_ept(&c, 1, &GuestState::real_mode_sipi(0x08), &host(), HOST_EFER), Err(VmcsError::RealModeEntryUnsupported));
    let mut c = permissive();
    c.exit &= !((EXIT_SAVE_IA32_EFER as u64) << 32);
    assert_eq!(build_vmcs_real_ept(&c, 1, &GuestState::real_mode_sipi(0x08), &host(), HOST_EFER), Err(VmcsError::RealModeEntryUnsupported));
}

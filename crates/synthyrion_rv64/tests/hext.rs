// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F25d / F22 on RISC-V: the hypervisor-extension encodings. Facts: RISC-V Privileged spec, Hypervisor Extension chapter. Host test strength.
#![forbid(unsafe_code)]
use synthyrion_rv64::hext::*;

#[test]
fn hgatp_packs_mode_vmid_and_the_root_page_number() {
    let v = hgatp(HGATP_MODE_SV39X4, 5, 0x8000_4000).unwrap();
    assert_eq!(v >> 60, 8);
    assert_eq!(decode_hgatp(v), (8, 5, 0x8000_4000 >> 12));
    assert_eq!(hgatp(HGATP_MODE_BARE, 0, 0).unwrap(), 0, "Bare with an empty root is the all-zero register");
}

#[test]
fn hgatp_refuses_what_the_specification_reserves() {
    // an Sv39x4 root is 16 KiB aligned: a 4 KiB-aligned address is refused, not rounded
    assert_eq!(hgatp(HGATP_MODE_SV39X4, 0, 0x8000_1000), Err(HextError::RootMisaligned(0x8000_1000)));
    assert_eq!(hgatp(HGATP_MODE_SV39X4, VMID_MAX + 1, 0x8000_4000), Err(HextError::VmidTooWide(VMID_MAX + 1)));
    assert_eq!(hgatp(HGATP_MODE_SV39X4, 0, 0x8000_4001), Err(HextError::RootMisaligned(0x8000_4001)));
    assert_eq!(hgatp(HGATP_MODE_SV39X4, 0, 1 << 60), Err(HextError::PpnTooWide(1 << 60)));
    assert!(hgatp(HGATP_MODE_SV39X4, VMID_MAX, 0x8000_4000).is_ok());
}

#[test]
fn a_g_stage_leaf_always_carries_u_and_never_w_with_x() {
    let code = g_leaf(0x8010_0000, GPerms::RX).unwrap();
    assert!(code & PTE_U != 0, "a G-stage leaf without U takes a guest page fault on every access");
    assert!(code & PTE_X != 0 && code & PTE_W == 0 && code & PTE_R != 0);
    assert_eq!(code >> 10, 0x8010_0000 >> 12);
    let data = g_leaf(0x8010_1000, GPerms::RW).unwrap();
    assert!(data & PTE_W != 0 && data & PTE_X == 0 && data & PTE_D != 0 && data & PTE_A != 0);
    assert_eq!(g_leaf(0x8010_0000, GPerms { r: true, w: true, x: true }), Err(HextError::WriteAndExecute));
    assert_eq!(g_leaf(0x8010_0000, GPerms { r: false, w: true, x: false }), Err(HextError::WriteWithoutRead));
    assert_eq!(g_leaf(0x8010_0000, GPerms { r: false, w: false, x: false }), Err(HextError::NoPermission));
    assert_eq!(g_leaf(0x8010_0010, GPerms::RX), Err(HextError::Misaligned(0x8010_0010)));
}

#[test]
fn a_table_entry_is_a_pointer_not_a_leaf() {
    let t = g_table(0x8020_0000).unwrap();
    assert_eq!(t & (PTE_R | PTE_W | PTE_X), 0, "R=W=X=0 marks a pointer to the next level");
    assert_eq!(t & PTE_V, PTE_V);
    assert_eq!(t >> 10, 0x8020_0000 >> 12);
    assert_eq!(g_table(0x8020_0008), Err(HextError::Misaligned(0x8020_0008)));
}

#[test]
fn the_root_has_eleven_index_bits_and_the_address_space_is_41_bits() {
    assert_eq!(gpa_index(2, 0x1_0000_0000), Ok(4));
    assert_eq!(gpa_index(2, GPA_LIMIT - 1), Ok(2047), "the x4: 2048 root entries");
    assert_eq!(gpa_index(1, 0x20_0000), Ok(1));
    assert_eq!(gpa_index(0, 0x3000), Ok(3));
    assert_eq!(gpa_index(2, GPA_LIMIT), Err(HextError::GpaTooWide(GPA_LIMIT)));
}

#[test]
fn guest_page_fault_causes_are_20_21_and_23_only() {
    assert_eq!(guest_fault(20), Some(GuestFault::Instruction));
    assert_eq!(guest_fault(21), Some(GuestFault::Load));
    assert_eq!(guest_fault(23), Some(GuestFault::Store));
    assert_eq!(guest_fault(22), None, "22 is the virtual-instruction exception, not a page fault");
    assert_eq!(guest_fault(13), None, "an ordinary load page fault is not a guest page fault");
    assert_eq!(guest_fault((1 << 63) | 21), None, "an interrupt with code 21 is not an exception");
}

#[test]
fn htval_holds_the_guest_physical_address_shifted_right_by_two() {
    assert_eq!(guest_fault_gpa(0x3000 >> 2, 0x3000), 0x3000);
    assert_eq!(guest_fault_gpa(0x3000 >> 2, 0x3002), 0x3002, "a misaligned access keeps the low two bits from stval");
}

fn designed() -> Observed {
    Observed { scause: 21, stval: 0x3000, htval: 0x3000 >> 2, sepc: 0x1010, hstatus: HSTATUS_SPV | HSTATUS_GVA | (2 << 32) }
}

#[test]
fn the_designed_fault_is_recognised() {
    assert_eq!(judge(&designed(), GuestFault::Load, 0x3000, 0x1010), Verdict::AsDesigned);
    assert_eq!(hstatus_vsxl(designed().hstatus), 2);
}

#[test]
fn every_way_the_run_can_differ_from_the_design_is_named() {
    // PLANT: the G-stage root was never installed -> the very first fetch is an instruction guest-page fault at the code page
    let mut o = designed();
    o.scause = 20;
    o.htval = 0x1000 >> 2;
    o.stval = 0x1000;
    o.sepc = 0x1000;
    assert_eq!(judge(&o, GuestFault::Load, 0x3000, 0x1010), Verdict::WrongCause(20));
    // the trap did not come from the guest
    let mut o = designed();
    o.hstatus &= !HSTATUS_SPV;
    assert_eq!(judge(&o, GuestFault::Load, 0x3000, 0x1010), Verdict::NotFromGuest);
    // the right cause at the wrong guest-physical address
    let mut o = designed();
    o.htval = 0x4000 >> 2;
    assert_eq!(judge(&o, GuestFault::Load, 0x3000, 0x1010), Verdict::WrongGpa(0x4000));
    // GVA clear
    let mut o = designed();
    o.hstatus &= !HSTATUS_GVA;
    assert_eq!(judge(&o, GuestFault::Load, 0x3000, 0x1010), Verdict::GvaClear);
    // the wrong guest pc
    let mut o = designed();
    o.sepc = 0x1014;
    assert_eq!(judge(&o, GuestFault::Load, 0x3000, 0x1010), Verdict::WrongPc(0x1014));
}

// ───────────────────────── two-stage translation and virtual interrupts ─────────────────────────

#[test]
fn vsatp_is_a_satp_with_a_guest_physical_root() {
    assert_eq!(vsatp_sv39(0x4000, 0).unwrap(), (8u64 << 60) | 4);
    assert_eq!(vsatp_sv39(0x4001, 0), Err(HextError::Misaligned(0x4001)));
    assert_eq!(vsatp_sv39(GPA_LIMIT, 0), Err(HextError::GpaTooWide(GPA_LIMIT)));
}

#[test]
fn the_store_verdict_names_what_the_data_page_holds() {
    assert_eq!(judge_store(0xB0B, 0xB0B), StoreVerdict::Reached);
    assert_eq!(judge_store(0, 0xB0B), StoreVerdict::Missing(0));
}

#[test]
fn a_vs_stage_miss_is_a_page_fault_at_the_guests_level_not_a_guest_page_fault() {
    assert_eq!(judge_vs_fault(13, 0x9000, 0x9000), VsFaultVerdict::AtTheGuestLevel);
    assert_eq!(judge_vs_fault(0, 0, 0x9000), VsFaultVerdict::NotTakenByTheGuest, "an empty record: the guest handler never ran");
    assert_eq!(judge_vs_fault(21, 0x9000, 0x9000), VsFaultVerdict::WrongCause(21), "21 is the G-stage's fault: the wrong stage missed");
    assert_eq!(judge_vs_fault(13, 0xA000, 0x9000), VsFaultVerdict::WrongAddress(0xA000));
}

#[test]
fn a_virtual_interrupt_is_delivered_only_with_the_guest_ssip_cause() {
    assert_eq!(judge_interrupt(GUEST_SCAUSE_SSIP), InterruptVerdict::Delivered);
    assert_eq!(judge_interrupt(0), InterruptVerdict::NeverSeen, "plant: injected through hvip but never delegated, so the guest's record stays empty");
    assert_eq!(judge_interrupt((1 << 63) | 5), InterruptVerdict::WrongCause((1 << 63) | 5));
    assert_eq!(judge_interrupt(1), InterruptVerdict::WrongCause(1), "an exception with code 1 is not the interrupt");
    assert_eq!(VSSIP, 4);
    assert_eq!(VSTIP, 64);
    assert_eq!(VSEIP, 1024);
}

#[test]
fn a_g_stage_miss_behind_a_valid_vs_mapping_tells_the_gpa_from_the_gva() {
    let o = Observed { scause: 21, stval: 0xA000, htval: 0x3000 >> 2, sepc: 0x1040, hstatus: HSTATUS_SPV | HSTATUS_GVA };
    assert_eq!(judge_two_stage_exit(&o, 0x3000, 0xA000, 0x1040), Verdict::AsDesigned);
    // the VS-stage address reported where the guest-physical one belongs
    let mut w = o;
    w.stval = 0x3000;
    assert_eq!(judge_two_stage_exit(&w, 0x3000, 0xA000, 0x1040), Verdict::WrongGva(0x3000));
    // PLANT shape: the VS table itself was not backed by the G-stage -> an instruction guest-page fault at the table's guest-physical page
    let mut p = o;
    p.scause = 20;
    p.htval = 0x4000 >> 2;
    p.stval = 0x1004;
    assert_eq!(judge_two_stage_exit(&p, 0x3000, 0xA000, 0x1040), Verdict::WrongCause(20));
    assert_eq!(HEDELEG_VS_PAGE_FAULTS, (1 << 12) | (1 << 13) | (1 << 15));
}

/// The VS CSR numbers are the privileged specification's (hypervisor extension, "Virtual Supervisor Registers"; Sstc for `vstimecmp`), in the order `microkernel::RvVsCsrs` holds them.
#[test]
fn the_vs_csr_numbers_are_the_specifications() {
    use synthyrion_rv64::hext::{CSR_HCOUNTEREN, CSR_HENVCFG, HCOUNTEREN_TM, HENVCFG_STCE, VS_CSRS};
    let want: [(&str, u16); 9] = [("vsstatus", 0x200), ("vsie", 0x204), ("vstvec", 0x205), ("vsscratch", 0x240), ("vsepc", 0x241), ("vscause", 0x242), ("vstval", 0x243), ("vsatp", 0x280), ("vstimecmp", 0x24D)];
    assert_eq!(VS_CSRS, want);
    assert_eq!((CSR_HENVCFG, CSR_HCOUNTEREN), (0x60A, 0x606));
    assert_eq!((HENVCFG_STCE, HCOUNTEREN_TM), (1 << 63, 2), "STCE is henvcfg bit 63, TM is hcounteren bit 1");
}

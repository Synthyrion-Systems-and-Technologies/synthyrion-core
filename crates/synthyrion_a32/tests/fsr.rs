// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B18: LPAE-format DFSR/IFSR decoding. Facts: Arm ARM ARMv7-A B3.13.3. `plant_a32_fsr_wrong` reports a write as a read and must go RED.
#![forbid(unsafe_code)]
use synthyrion_a32::*;

const LPAE: u32 = FSR_LPAE;

#[test]
fn a_store_to_a_read_only_page_is_a_write_permission_fault_at_level_3() {
    // status 0b001111 = permission fault level 3, WnR (bit 11) set, LPAE format (bit 9)
    let a = decode_fsr(LPAE | DFSR_WNR | 0b001111, false, false).unwrap();
    assert_eq!(a, Abort { access: Access::Write, status: FaultStatus::Permission { level: 3 }, from_lower_el: false });
}

#[test]
fn a_load_from_an_unmapped_address_is_a_translation_fault_at_level_1() {
    let a = decode_fsr(LPAE | 0b000101, false, false).unwrap();
    assert_eq!(a, Abort { access: Access::Read, status: FaultStatus::Translation { level: 1 }, from_lower_el: false });
}

#[test]
fn an_instruction_abort_is_an_exec_fault_whatever_wnr_says_and_user_is_distinguished() {
    let a = decode_fsr(LPAE | DFSR_WNR | 0b001111, true, true).unwrap();
    assert_eq!(a.access, Access::Exec);
    assert!(a.from_lower_el);
    assert_eq!(a.status, FaultStatus::Permission { level: 3 });
}

#[test]
fn access_flag_and_other_families_are_told_apart() {
    assert_eq!(decode_fsr(LPAE | 0b001010, false, false).unwrap().status, FaultStatus::AccessFlag { level: 2 });
    assert_eq!(decode_fsr(LPAE | 0b010000, false, false).unwrap().status, FaultStatus::Other(0b010000));
}

#[test]
fn a_short_format_register_is_refused_not_guessed_at() {
    assert_eq!(decode_fsr(0b0111, false, false), None);
}

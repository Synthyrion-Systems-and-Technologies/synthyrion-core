// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B17: the EL0 attribute combinations, the SVC decoder and the lower-EL vector range. `plant_user_attrs_wrong` makes a user data page executable; the tests must go RED.
#![forbid(unsafe_code)]
use synthyrion_a64::user::*;
use synthyrion_a64::{page_desc_l3, Ap};

#[test]
fn a_user_code_page_is_read_only_executable_at_el0_and_never_by_the_kernel() {
    let d = page_desc_l3(0x4F00_0000, user_attrs(false, true).unwrap()).unwrap();
    assert_eq!((d >> 6) & 3, 0b11, "AP[2:1] = read-only at EL1 and EL0");
    assert_eq!(d & (1 << 54), 0, "UXN clear: EL0 may execute it");
    assert_ne!(d & (1 << 53), 0, "PXN set: EL1 never executes user memory");
}

#[test]
fn a_user_data_page_is_read_write_and_not_executable_by_anyone() {
    let a = user_attrs(true, false).unwrap();
    assert_eq!(a.ap, Ap::AllRw);
    let d = page_desc_l3(0x4F00_1000, a).unwrap();
    assert_eq!((d >> 6) & 3, 0b01, "AP[2:1] = read/write at EL1 and EL0");
    assert_ne!(d & (1 << 54), 0, "UXN set");
    assert_ne!(d & (1 << 53), 0, "PXN set");
}

#[test]
fn writable_and_executable_together_is_refused() {
    assert!(user_attrs(true, true).is_none());
}

#[test]
fn svc_decode_reads_the_immediate_and_nothing_else() {
    assert_eq!(decode_svc((0x15 << 26) | (1 << 25) | 0x7b), Some(0x7b));
    assert_eq!(decode_svc((0x16 << 26) | 5), None); // HVC
    assert_eq!(decode_svc((0x24 << 26) | 5), None); // data abort
}

#[test]
fn lower_el_vector_range_and_el0t_spsr() {
    assert!(is_lower_el_a64_vector(8) && is_lower_el_a64_vector(9) && is_lower_el_a64_vector(11));
    assert!(!is_lower_el_a64_vector(4) && !is_lower_el_a64_vector(5) && !is_lower_el_a64_vector(12));
    assert_eq!(SPSR_EL0T & 0xf, 0, "M[3:0] = 0b0000 is EL0t");
    assert_eq!(SPSR_EL0T & 0x3c0, 0, "D, A, I, F unmasked");
}

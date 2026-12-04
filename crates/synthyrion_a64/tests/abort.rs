// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B17: abort decoding and the W^X attribute combinations. Each expectation is a fact from the Arm manual; `plant_abort_wrong` makes a write look like a read and must go RED.
#![forbid(unsafe_code)]
use synthyrion_a64::abort::*;
use synthyrion_a64::{page_desc_l3, Ap};

fn esr(ec: u64, iss: u64) -> u64 {
    (ec << 26) | (1 << 25) | iss
}

#[test]
fn a_write_to_a_read_only_page_is_a_same_el_permission_write_abort() {
    // EC 0x25, WnR = 1, FSC 0b001111 (permission fault, level 3)
    let a = decode_abort(esr(0x25, (1 << 6) | 0b001111)).unwrap();
    assert_eq!(a, Abort { access: Access::Write, status: FaultStatus::Permission { level: 3 }, from_lower_el: false });
}

#[test]
fn a_read_of_an_unmapped_address_is_a_translation_read_abort() {
    let a = decode_abort(esr(0x25, 0b000101)).unwrap(); // translation fault, level 1
    assert_eq!(a, Abort { access: Access::Read, status: FaultStatus::Translation { level: 1 }, from_lower_el: false });
}

#[test]
fn a_fetch_from_a_no_execute_page_is_an_exec_permission_abort_and_lower_el_is_distinguished() {
    let a = decode_abort(esr(0x21, 0b001111)).unwrap();
    assert_eq!(a.access, Access::Exec);
    assert_eq!(a.status, FaultStatus::Permission { level: 3 });
    assert!(!a.from_lower_el);
    let l = decode_abort(esr(0x20, 0b000100)).unwrap();
    assert!(l.from_lower_el);
    assert_eq!(l.status, FaultStatus::Translation { level: 0 });
    // a lower-EL data abort too
    assert!(decode_abort(esr(0x24, 0b000111)).unwrap().from_lower_el);
}

#[test]
fn other_classes_and_other_status_codes_are_not_misread() {
    assert_eq!(decode_abort(esr(0x3c, 0)), None); // BRK
    assert_eq!(decode_abort(esr(0x15, 0)), None); // SVC
    assert_eq!(decode_abort(esr(0x25, 0b100001)).unwrap().status, FaultStatus::Other(0b100001)); // alignment
    assert_eq!(decode_abort(esr(0x25, 0b001010)).unwrap().status, FaultStatus::AccessFlag { level: 2 });
}

#[test]
fn w_xor_x_is_enforced_in_both_regimes() {
    for el2 in [false, true] {
        assert_eq!(normal(el2, true, true), None, "a page that is both writable and executable is refused (el2={el2})");
    }
    // EL1 regime: read-only is AP[2] (bit 7); no-exec is PXN (bit 53)
    let ro = page_desc_l3(0x4000_0000, normal(false, false, false).unwrap()).unwrap();
    assert_ne!(ro & (1 << 7), 0, "read-only sets AP[2]");
    assert_ne!(ro & (1 << 53), 0, "non-executable sets PXN");
    let rw = page_desc_l3(0x4000_0000, normal(false, true, false).unwrap()).unwrap();
    assert_eq!(rw & (1 << 7), 0);
    assert_ne!(rw & (1 << 53), 0);
    let rx = page_desc_l3(0x4000_0000, normal(false, false, true).unwrap()).unwrap();
    assert_eq!(rx & (1 << 53), 0, "executable clears PXN");
    assert_ne!(rx & (1 << 7), 0, "executable text is read-only");
    // EL2 regime: one XN bit = bit 54
    let rx2 = page_desc_l3(0x4000_0000, normal(true, false, true).unwrap()).unwrap();
    assert_eq!(rx2 & (1 << 54), 0, "EL2: executable clears XN");
    let rw2 = page_desc_l3(0x4000_0000, normal(true, true, false).unwrap()).unwrap();
    assert_ne!(rw2 & (1 << 54), 0, "EL2: non-executable sets XN");
    assert_eq!(rw2 & (1 << 7), 0);
    let ro2 = page_desc_l3(0x4000_0000, normal(true, false, false).unwrap()).unwrap();
    assert_ne!(ro2 & (1 << 7), 0);
    assert_eq!(normal(false, true, false).unwrap().ap, Ap::El1Rw);
}

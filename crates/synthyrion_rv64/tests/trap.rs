// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! scause decoding, memory-fault classification, the SBI ids and the user gate. Facts: RISC-V Privileged spec (scause table), SBI spec.
#![forbid(unsafe_code)]
use synthyrion_rv64::*;

#[test]
fn the_page_fault_codes_name_the_right_access() {
    assert_eq!(mem_fault(12), Some(MemFault { access: Access::Exec, class: FaultClass::Page }));
    assert_eq!(mem_fault(13), Some(MemFault { access: Access::Read, class: FaultClass::Page }));
    assert_eq!(mem_fault(15), Some(MemFault { access: Access::Write, class: FaultClass::Page }), "code 15 is a STORE page fault");
    assert_eq!(decode_scause(15), Cause::StorePageFault);
    assert_eq!(decode_scause(13), Cause::LoadPageFault);
}

#[test]
fn access_faults_are_distinct_from_page_faults() {
    assert_eq!(mem_fault(1), Some(MemFault { access: Access::Exec, class: FaultClass::AccessFault }));
    assert_eq!(mem_fault(5), Some(MemFault { access: Access::Read, class: FaultClass::AccessFault }));
    assert_eq!(mem_fault(7), Some(MemFault { access: Access::Write, class: FaultClass::AccessFault }));
    assert_eq!(mem_fault(2), None);
    assert_eq!(mem_fault(8), None);
}

#[test]
fn interrupts_are_told_from_exceptions_by_the_top_bit() {
    assert_eq!(decode_scause(SCAUSE_INTERRUPT | 5), Cause::SupervisorTimerInterrupt);
    assert_eq!(decode_scause(5), Cause::LoadAccessFault, "same code, no top bit: an exception");
    assert_eq!(decode_scause(SCAUSE_INTERRUPT | 1), Cause::SupervisorSoftwareInterrupt);
    assert_eq!(decode_scause(SCAUSE_INTERRUPT | 9), Cause::SupervisorExternalInterrupt);
    assert_eq!(decode_scause(SCAUSE_INTERRUPT | 3), Cause::Other(true, 3));
    assert_eq!(decode_scause(3), Cause::Breakpoint);
    assert_eq!(decode_scause(2), Cause::IllegalInstruction);
}

#[test]
fn the_user_gate_is_ecall_from_u_only() {
    assert!(is_user_gate(8));
    assert!(!is_user_gate(9), "an ecall from S-mode is SBI, not the task gate");
    assert!(!is_user_gate(SCAUSE_INTERRUPT | 8));
    assert_eq!(decode_scause(8), Cause::EcallFromU);
    assert_eq!(decode_scause(9), Cause::EcallFromS);
}

#[test]
fn sbi_ids_are_the_ascii_names() {
    let name = |v: u64| -> [u8; 4] { [(v >> 24) as u8, (v >> 16) as u8, (v >> 8) as u8, v as u8] };
    assert_eq!(&name(sbi::EID_TIME), b"TIME");
    assert_eq!(&name(sbi::EID_SRST), b"SRST");
    assert_eq!(&name(sbi::EID_IPI)[1..], b"sPI");
    assert_eq!(&name(sbi::EID_HSM)[1..], b"HSM");
}

#[test]
fn sstatus_bits_and_the_user_start_state() {
    assert_eq!(SSTATUS_SIE, 2);
    assert_eq!(SSTATUS_SPIE, 0x20);
    assert_eq!(SSTATUS_SPP, 0x100);
    assert_eq!(USER_SSTATUS & SSTATUS_SPP, 0, "sret goes to U-mode");
    assert_ne!(USER_SSTATUS & SSTATUS_SPIE, 0, "interrupts come back on in U-mode");
    assert_eq!(USER_SSTATUS & SSTATUS_SUM, 0, "S-mode does not get to read user memory by accident");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use synthyrion_a64::{exception_class, esr_il_32bit, esr_iss, ExceptionClass};

#[test]
fn test_exception_class() {
    // Test each ExceptionClass variant with specific ESR values
    assert_eq!(exception_class(0x00 << 26), ExceptionClass::Unknown);
    assert_eq!(exception_class(0x01 << 26), ExceptionClass::WfiWfe);
    assert_eq!(exception_class(0x15 << 26), ExceptionClass::Svc64);
    assert_eq!(exception_class(0x16 << 26), ExceptionClass::Hvc64);
    assert_eq!(exception_class(0x17 << 26), ExceptionClass::Smc64);
    assert_eq!(exception_class(0x18 << 26), ExceptionClass::TrappedSysReg);
    assert_eq!(exception_class(0x20 << 26), ExceptionClass::InstructionAbortLowerEl);
    assert_eq!(exception_class(0x21 << 26), ExceptionClass::InstructionAbortSameEl);
    assert_eq!(exception_class(0x22 << 26), ExceptionClass::PcAlignment);
    assert_eq!(exception_class(0x24 << 26), ExceptionClass::DataAbortLowerEl);
    assert_eq!(exception_class(0x25 << 26), ExceptionClass::DataAbortSameEl);
    assert_eq!(exception_class(0x26 << 26), ExceptionClass::SpAlignment);
    assert_eq!(exception_class(0x2f << 26), ExceptionClass::SError);
    assert_eq!(exception_class(0x3c << 26), ExceptionClass::Brk64);
    assert_eq!(exception_class(0x0e << 26), ExceptionClass::Other(0x0e));
}

#[test]
fn test_esr_il_32bit() {
    // Test with ESR values that should return true and false
    assert!(esr_il_32bit(1 << 25));
    assert!(!esr_il_32bit(0));
}

#[test]
fn test_esr_iss() {
    // Test with ESR values and expected ISS field values
    let esr = (0x3cu64 << 26) | (1 << 25) | 7;
    assert_eq!(esr_iss(esr), 7);
    assert_eq!(esr_iss(0), 0);
    assert_eq!(esr_iss(0x1ff_ffff), 0x1ff_ffff);
}

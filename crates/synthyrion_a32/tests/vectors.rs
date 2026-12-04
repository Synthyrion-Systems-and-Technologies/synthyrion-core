// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B18: exception vector offsets, the banked-LR return rules and the SVC decode. Facts: Arm ARM ARMv7-A B1.8 (exception entry, preferred return addresses) and A8 (SVC encoding).
//! `plant_a32_vector_adjust` gives a prefetch abort the data-abort bias and must go RED.
#![forbid(unsafe_code)]
use synthyrion_a32::*;

#[test]
fn the_vector_table_offsets_are_the_architected_eight() {
    assert_eq!([VEC_RESET, VEC_UNDEF, VEC_SVC, VEC_PREFETCH_ABORT, VEC_DATA_ABORT, VEC_HYP_TRAP, VEC_IRQ, VEC_FIQ], [0, 4, 8, 0xC, 0x10, 0x14, 0x18, 0x1C]);
}

#[test]
fn the_faulting_instruction_is_found_from_the_banked_lr() {
    assert_eq!(faulting_pc(Exc::DataAbort, 0x4001_0008), 0x4001_0000, "data abort: LR = insn + 8");
    assert_eq!(faulting_pc(Exc::PrefetchAbort, 0x4001_0004), 0x4001_0000, "prefetch abort: LR = insn + 4");
    assert_eq!(faulting_pc(Exc::Irq, 0x4001_0004), 0x4001_0000, "irq: LR = interrupted insn + 4");
    assert_eq!(faulting_pc(Exc::Svc, 0x4001_0004), 0x4001_0000, "svc: LR = next insn, the svc is LR - 4");
}

#[test]
fn svc_and_undef_resume_at_the_next_instruction_and_the_rest_retry() {
    assert_eq!(retry_or_next_pc(Exc::Svc, 0x1004), 0x1004);
    assert_eq!(retry_or_next_pc(Exc::Undef, 0x1004), 0x1004);
    assert_eq!(retry_or_next_pc(Exc::Irq, 0x1004), 0x1000);
    assert_eq!(retry_or_next_pc(Exc::DataAbort, 0x1008), 0x1000);
    assert_eq!(retry_or_next_pc(Exc::PrefetchAbort, 0x1004), 0x1000);
}

#[test]
fn svc_decode_takes_the_24_bit_immediate_and_refuses_the_unconditional_space() {
    assert_eq!(decode_svc(0xEF00_0000), Some(0));
    assert_eq!(decode_svc(0xEF12_3456), Some(0x12_3456));
    assert_eq!(decode_svc(0x0F00_0001), Some(1), "an conditional svc (cond EQ) is still an svc");
    assert_eq!(decode_svc(0xFF00_0000), None, "cond 0b1111 is not an svc");
    assert_eq!(decode_svc(0xE12F_FF1E), None, "bx lr");
}

#[test]
fn cpsr_modes_and_the_user_start_state() {
    assert_eq!([MODE_USR, MODE_FIQ, MODE_IRQ, MODE_SVC, MODE_ABT, MODE_UND, MODE_SYS, MODE_HYP], [0x10, 0x11, 0x12, 0x13, 0x17, 0x1B, 0x1F, 0x1A]);
    assert!(is_user(CPSR_USER_START));
    assert_eq!(CPSR_USER_START & (CPSR_I | CPSR_F | CPSR_A), 0, "a user task runs with interrupts unmasked");
    assert!(!is_user(MODE_SVC | CPSR_I));
    assert_eq!(CPSR_I, 0x80);
}

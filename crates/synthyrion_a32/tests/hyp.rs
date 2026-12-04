// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Hyp mode: HSR decode and the HVC dispatcher's pure part. Facts: Arm ARM ARMv7-A (HSR, exception classes). Plants: `plant_a32_hsr_wrong`, `plant_a32_hvc_echo_wrong`.
#![forbid(unsafe_code)]
use synthyrion_a32::*;

#[test]
fn the_exception_class_is_the_top_six_bits_of_the_hsr() {
    assert_eq!(hsr_ec(0x4800_0000 | 0x1234), HSR_EC_HVC, "0b010010 << 26 is an HVC");
    assert_eq!(hsr_ec(0x0400_0000), HSR_EC_WFX);
    assert_eq!(hsr_ec(0x4C00_0000), HSR_EC_SMC);
    assert_eq!([HSR_EC_WFX, HSR_EC_HVC, HSR_EC_SMC], [0x01, 0x12, 0x13]);
}

#[test]
fn the_hvc_immediate_is_the_low_sixteen_bits_and_only_for_an_hvc() {
    assert_eq!(hsr_hvc_imm(0x4800_0000 | 0xBEEF), Some(0xBEEF));
    assert_eq!(hsr_hvc_imm(0x4800_0000), Some(0));
    assert_eq!(hsr_hvc_imm(0x0400_0001), None, "a WFI trap is not an HVC");
    assert_eq!(hsr_hvc_imm(0x4C00_0001), None, "an SMC trap is not an HVC");
}

#[test]
fn the_hvc_dispatcher_answers_version_and_complements_the_echo_and_leaves_the_rest() {
    assert_eq!(hvc_pure(HVC_FN_VERSION, 0), Some(HVC_VERSION));
    assert_eq!(hvc_pure(HVC_FN_ECHO, 0x1234_5678), Some(0xEDCB_A987));
    assert_eq!(hvc_pure(HVC_FN_ECHO, 0), Some(0xFFFF_FFFF));
    assert_eq!(hvc_pure(HVC_FN_MODE, 0), None, "needs the machine: the handler answers it");
    assert_eq!(hvc_pure(0x1234_0000, 0), None);
    assert_ne!(HVC_ERR_UNKNOWN, HVC_VERSION);
}

#[test]
fn hcr_twi_is_bit_13() {
    assert_eq!(HCR_TWI, 0x2000);
}

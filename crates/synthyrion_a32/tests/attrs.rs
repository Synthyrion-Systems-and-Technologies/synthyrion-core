// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B18: the AArch32 PL1&0 long-descriptor attribute rules. Each expectation is a fact from the Arm ARM ARMv7-A (B3.6.2): XN (bit 54) forbids execution at EVERY privilege level, PXN (bit 53)
//! forbids it at PL1. `plant_a32_xn_a64_rule` spells the AArch64 rule and must make the kernel-text test RED.
#![forbid(unsafe_code)]
use synthyrion_a32::*;

fn bits(a: Attrs) -> u64 {
    page_desc_l3(0x4000_1000, a).unwrap()
}

#[test]
fn kernel_text_is_executable_at_pl1_so_neither_xn_nor_pxn_is_set() {
    let d = bits(kernel_attrs(false, true).unwrap());
    assert_eq!(d & (1 << 54), 0, "XN must be clear on kernel text");
    assert_eq!(d & (1 << 53), 0, "PXN must be clear on kernel text");
    assert_eq!((d >> 6) & 3, 0b10, "AP[2:1] = read-only at PL1");
}

#[test]
fn kernel_data_is_never_executable() {
    for w in [false, true] {
        let d = bits(kernel_attrs(w, false).unwrap());
        assert_ne!(d & (1 << 54), 0);
        assert_ne!(d & (1 << 53), 0);
    }
    assert_eq!((bits(kernel_attrs(true, false).unwrap()) >> 6) & 3, 0b00, "writable data: AP[2:1] = RW at PL1 only");
}

#[test]
fn write_plus_execute_is_refused_for_kernel_and_user() {
    assert!(kernel_attrs(true, true).is_none());
    assert!(user_attrs(true, true).is_none());
}

#[test]
fn user_code_is_executable_at_pl0_and_never_by_the_kernel() {
    let d = bits(user_attrs(false, true).unwrap());
    assert_eq!(d & (1 << 54), 0, "XN clear: PL0 may run it");
    assert_ne!(d & (1 << 53), 0, "PXN set: PL1 may not");
    assert_eq!((d >> 6) & 3, 0b11, "read-only at both levels");
}

#[test]
fn user_data_is_read_write_at_both_levels_and_not_executable() {
    let d = bits(user_attrs(true, false).unwrap());
    assert_ne!(d & (1 << 54), 0);
    assert_eq!((d >> 6) & 3, 0b01);
}

#[test]
fn device_is_never_executable_and_uses_attr_index_zero() {
    let d = bits(DEVICE);
    assert_eq!((d >> 2) & 7, 0);
    assert_ne!(d & (1 << 54), 0);
    assert_ne!(d & (1 << 53), 0);
}

#[test]
fn ttbcr_selects_the_long_format_one_32_bit_range_and_no_ttbr1_walk() {
    assert_ne!(TTBCR_LPAE & (1 << 31), 0, "EAE");
    assert_eq!(TTBCR_LPAE & 7, 0, "T0SZ = 0: the whole 4 GiB");
    assert_ne!(TTBCR_LPAE & (1 << 23), 0, "EPD1");
    assert_eq!((TTBCR_LPAE >> 12) & 3, 0b11, "SH0 inner shareable");
    assert_eq!((MAIR0_VALUE >> 8) & 0xff, 0xff);
    assert_eq!(MAIR0_VALUE & 0xff, 0);
}

#[test]
fn ttbr0_keeps_a_40_bit_table_address_and_the_asid() {
    assert_eq!(ttbr0_value(0x4000_0020, 0), 0x4000_0020);
    assert_eq!(ttbr0_value(0xff_ffff_ffff, 5) >> 48, 5);
    assert_eq!(ttbr0_value(0x4000_003f, 0) & 0x1f, 0, "a 32-byte aligned table: the low five bits are dropped");
}

#[test]
fn a_32_bit_va_has_a_four_entry_level_one_and_physical_addresses_are_40_bit() {
    assert_eq!(va_indices(0x4008_0000), [1, 0, 0x80]);
    assert_eq!(va_indices(0xffff_f000), [3, 0x1ff, 0x1ff]);
    assert!(pa_fits_lpae(0xff_ffff_ffff));
    assert!(!pa_fits_lpae(1 << 40));
}

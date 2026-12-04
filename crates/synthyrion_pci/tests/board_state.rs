// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DESKTOP-NIC-REGRESSION-1: CMOS is read-only to SYNTHYRION; the dump format is fixed; the CMOS checksum is the AT-compatible one.
#![forbid(unsafe_code)]
use synthyrion_pci::board_state::*;

#[test]
fn no_cmos_write_is_ever_allowed() {
    for idx in [0x00u8, 0x0E, 0x0F, 0x2E, 0x34, 0x7F, 0x80, 0xFF] {
        for val in [0u8, 1, 0xFF] {
            assert_eq!(cmos_write_allowed(idx, val), Err(Refusal::CmosWrite), "{idx:#x}={val:#x}");
        }
    }
    assert_eq!(Refusal::CmosWrite.label(), "cmos-write-forbidden");
}

#[test]
fn the_time_accessor_reads_only_the_rtc_time_registers() {
    for idx in [0x00u8, 0x02, 0x04, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x80, 0x82] {
        assert_eq!(check_time_read(idx), Ok(()), "{idx:#x}"); // bit 7 is the NMI mask, not part of the index
    }
    for idx in [0x01u8, 0x03, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F, 0x10, 0x2E, 0x2F, 0x34, 0x7F] {
        assert_eq!(check_time_read(idx), Err(Refusal::CmosIndexNotTime), "{idx:#x}");
    }
}

#[test]
fn the_diagnostic_dump_reads_every_index_but_the_one_with_a_read_side_effect() {
    for idx in 0u8..0x80 {
        assert_eq!(check_diag_read(idx).is_ok(), idx != 0x0C, "{idx:#x}");
    }
    assert_eq!(check_diag_read(0x80), Err(Refusal::CmosDiagIndex));
    assert_eq!(check_diag_read(0xFF), Err(Refusal::CmosDiagIndex));
}

#[test]
fn the_checksum_is_the_sum_of_0x10_to_0x2d_stored_big_endian_at_0x2e() {
    let mut bank = [0u8; 128];
    for (i, b) in bank.iter_mut().enumerate().take(0x2E).skip(0x10) {
        *b = i as u8;
    }
    let sum: u16 = (0x10u16..=0x2D).sum();
    assert_eq!(checksum(&bank), sum);
    bank[0x2E] = (sum >> 8) as u8;
    bank[0x2F] = sum as u8;
    assert!(sum_line(0, &bank).ends_with("ok=1\n"));
    bank[0x20] ^= 1; // one bit flipped inside the summed range
    assert!(sum_line(0, &bank).ends_with("ok=0\n"));
    bank[0x20] ^= 1;
    bank[0x0F] = 0xFF; // outside the summed range: not part of the checksum
    assert!(sum_line(0, &bank).ends_with("ok=1\n"));
}

#[test]
fn the_row_format_is_fixed_and_diffable() {
    let row: Vec<Option<u8>> = (0..16).map(|i| if i == 12 { None } else { Some(i as u8 * 0x11) }).collect();
    assert_eq!(render("CMOS0", 0x10, &row), "CMOS0 010: 00 11 22 33 44 55 66 77 88 99 aa bb -- dd ee ff\n");
}

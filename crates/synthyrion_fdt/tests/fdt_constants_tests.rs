// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use synthyrion_fdt::{FDT_MAGIC, MAX_DEPTH, cells_to_u64};

#[test]
fn test_fdt_magic() {
    assert_eq!(FDT_MAGIC, 0xd00d_feed);
}

#[test]
fn test_max_depth() {
    assert_eq!(MAX_DEPTH, 32);
}

#[test]
fn test_cells_to_u64() {
    // Test 1-cell (4-byte) big-endian integer
    let one_cell = [0x00, 0x00, 0x00, 0x01];
    assert_eq!(cells_to_u64(&one_cell), Some(1));

    // Test 2-cell (8-byte) big-endian integer
    let two_cells = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01];
    assert_eq!(cells_to_u64(&two_cells), Some(1));

    // Test other widths (should return None)
    let zero_cells = [];
    assert_eq!(cells_to_u64(&zero_cells), None);

    let three_cells = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00];
    assert_eq!(cells_to_u64(&three_cells), None);
}

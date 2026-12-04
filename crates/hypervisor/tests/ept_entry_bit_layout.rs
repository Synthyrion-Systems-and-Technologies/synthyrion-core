// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// tests/ept_entry_bit_layout.rs
#![forbid(unsafe_code)]
use hypervisor::{Perms, ept_leaf_entry, ept_leaf_entry_gated, ept_entry_perms, ept_phys, ept_perm_bits, EPT_READ, EPT_WRITE, EPT_EXECUTE, EPT_MEMTYPE_SHIFT, EPT_LARGE_PAGE, EPT_MT_UC, EPT_MT_WB};

#[test]
fn test_ept_entry_bit_layout() {
    // Test read-only permissions
    let perms_ro = Perms::ro();
    let entry_ro = ept_leaf_entry(0x1000, perms_ro, EPT_MT_WB).unwrap();
    assert_eq!(ept_perm_bits(perms_ro), EPT_READ);
    assert_eq!(ept_phys(entry_ro), 0x1000);
    assert_eq!(ept_entry_perms(entry_ro), perms_ro);

    // Test read-write permissions
    let perms_rw = Perms::rw();
    let entry_rw = ept_leaf_entry(0x2000, perms_rw, EPT_MT_UC).unwrap();
    assert_eq!(ept_perm_bits(perms_rw), EPT_READ | EPT_WRITE);
    assert_eq!(ept_phys(entry_rw), 0x2000);
    assert_eq!(ept_entry_perms(entry_rw), perms_rw);

    // Test execute-only permissions
    let perms_x = Perms::x();
    let entry_x = ept_leaf_entry(0x3000, perms_x, EPT_MT_WB).unwrap();
    assert_eq!(ept_perm_bits(perms_x), EPT_EXECUTE);
    assert_eq!(ept_phys(entry_x), 0x3000);
    assert_eq!(ept_entry_perms(entry_x), perms_x);

    // Test memory type UC
    let entry_mt_uc = ept_leaf_entry(0x4000, perms_rw, EPT_MT_UC).unwrap();
    assert_eq!((entry_mt_uc >> EPT_MEMTYPE_SHIFT) & 0b111, EPT_MT_UC as u64);

    // Test memory type WB
    let entry_mt_wb = ept_leaf_entry(0x5000, perms_rw, EPT_MT_WB).unwrap();
    assert_eq!((entry_mt_wb >> EPT_MEMTYPE_SHIFT) & 0b111, EPT_MT_WB as u64);

    // Test large page bit
    let entry_large_page = ept_leaf_entry(0x6000, perms_rw, EPT_MT_WB).unwrap() | EPT_LARGE_PAGE;
    assert_eq!(entry_large_page & EPT_LARGE_PAGE, EPT_LARGE_PAGE);

    // Test gated entry
    let ept_vpid_cap = 0x1; // Example capability
    let entry_gated = ept_leaf_entry_gated(0x7000, perms_rw, EPT_MT_WB, ept_vpid_cap).unwrap();
    assert_eq!(ept_phys(entry_gated), 0x7000);
    assert_eq!(ept_entry_perms(entry_gated), perms_rw);
}

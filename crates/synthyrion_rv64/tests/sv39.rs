// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Sv39 entries: W^X at construction, field placement, table pointers, satp. Facts: RISC-V Privileged spec, Sv39.
#![forbid(unsafe_code)]
use synthyrion_rv64::*;

#[test]
fn a_writable_executable_leaf_is_refused() {
    let p = Perms { r: true, w: true, x: true, user: false };
    assert_eq!(leaf_pte(0x8020_0000, p, PAGE_4K), Err(PteError::BadPerms));
    assert_eq!(leaf_pte(0x8020_0000, Perms { r: false, w: true, x: true, user: true }, PAGE_4K), Err(PteError::BadPerms));
}

#[test]
fn write_without_read_and_no_permission_are_refused() {
    assert_eq!(leaf_pte(0x8020_0000, Perms { r: false, w: true, x: false, user: false }, PAGE_4K), Err(PteError::BadPerms));
    assert_eq!(leaf_pte(0x8020_0000, Perms { r: false, w: false, x: false, user: false }, PAGE_4K), Err(PteError::BadPerms));
}

#[test]
fn kernel_text_is_rx_rodata_ro_data_rw_nx() {
    let t = leaf_pte(0x8020_1000, Perms::KERN_RX, PAGE_4K).unwrap();
    assert!(t & PTE_X != 0 && t & PTE_W == 0 && t & PTE_R != 0 && t & PTE_U == 0);
    let r = leaf_pte(0x8020_2000, Perms::KERN_RO, PAGE_4K).unwrap();
    assert!(r & (PTE_W | PTE_X) == 0 && r & PTE_R != 0);
    let d = leaf_pte(0x8020_3000, Perms::KERN_RW, PAGE_4K).unwrap();
    assert!(d & PTE_W != 0 && d & PTE_X == 0 && d & PTE_D != 0);
    for e in [t, r, d] {
        assert!(pte_valid(e) && pte_is_leaf(e) && !pte_violates_wx(e) && e & PTE_A != 0);
    }
}

#[test]
fn the_physical_page_number_round_trips() {
    for pa in [0x8020_1000u64, 0x8F00_4000, 0x1000, 0xFF_FFFF_F000] {
        let e = leaf_pte(pa, Perms::KERN_RW, PAGE_4K).unwrap();
        assert_eq!(pte_addr(e), pa);
        assert_eq!(e >> 10 & ((1 << 44) - 1), pa >> 12);
    }
}

#[test]
fn alignment_per_level_is_enforced() {
    assert_eq!(leaf_pte(0x8020_1000, Perms::KERN_RW, PAGE_2M), Err(PteError::BadAddress));
    assert!(leaf_pte(0x8020_0000, Perms::KERN_RW, PAGE_2M).is_ok());
    assert_eq!(leaf_pte(0x8020_0000, Perms::KERN_RW, PAGE_1G), Err(PteError::BadAddress));
    assert!(leaf_pte(0x8000_0000, Perms::KERN_RW, PAGE_1G).is_ok());
    assert_eq!(leaf_pte(1 << 56, Perms::KERN_RW, PAGE_4K), Err(PteError::BadAddress));
}

#[test]
fn a_table_pointer_has_no_rwx_and_is_not_a_leaf() {
    let t = table_pte(0x8030_0000).unwrap();
    assert!(pte_valid(t) && !pte_is_leaf(t) && t & (PTE_R | PTE_W | PTE_X | PTE_U) == 0);
    assert_eq!(pte_addr(t), 0x8030_0000);
    assert_eq!(table_pte(0x8030_0800), Err(PteError::BadAddress));
}

#[test]
fn user_pages_are_wx_exclusive_and_u_marked() {
    assert!(user_perms(true, true).is_none());
    let code = user_perms(false, true).unwrap();
    let data = user_perms(true, false).unwrap();
    assert!(code.x && !code.w && code.user);
    assert!(data.w && !data.x && data.user, "a user data page must never be executable");
    let ec = leaf_pte(0x8E00_0000, code, PAGE_4K).unwrap();
    let ed = leaf_pte(0x8E00_1000, data, PAGE_4K).unwrap();
    assert!(ec & PTE_U != 0 && ec & PTE_X != 0 && ec & PTE_W == 0);
    assert!(ed & PTE_U != 0 && ed & PTE_X == 0 && ed & PTE_W != 0);
}

#[test]
fn the_wx_audit_convicts_a_planted_entry() {
    assert!(pte_violates_wx(PTE_V | PTE_R | PTE_W | PTE_X));
    assert!(!pte_violates_wx(PTE_R | PTE_W | PTE_X), "an invalid entry grants nothing");
    assert!(!pte_violates_wx(PTE_V | PTE_R | PTE_W));
}

#[test]
fn indices_canonical_and_satp() {
    assert_eq!(va_indices(0x8020_3000), [2, 1, 3]);
    assert_eq!(va_indices(0xFFFF_FFC0_0000_0000), [256, 0, 0], "the upper half of Sv39 starts at VPN2 = 256");
    assert!(va_canonical(0x0000_003F_FFFF_FFFF) && va_canonical(0xFFFF_FFC0_0000_0000));
    assert!(!va_canonical(0x0000_0040_0000_0000) && !va_canonical(0x8000_0000_0000_0000));
    let s = satp_sv39(0x8040_0000, 0);
    assert_eq!(s >> 60, SATP_MODE_SV39);
    assert_eq!(s & ((1 << 44) - 1), 0x8040_0000 >> 12);
    assert_eq!((satp_sv39(0x8040_0000, 5) >> 44) & 0xffff, 5);
}

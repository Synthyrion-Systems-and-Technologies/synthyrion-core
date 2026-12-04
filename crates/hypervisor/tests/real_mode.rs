// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a SMP phase 2a (HOST tests): the architectural state an application processor starts in after INIT + STARTUP IPI, as a VMCS guest state (Intel SDM Vol.3 §9.4.4.2, Table 9-1, §9.1.4).
//! The AP is a REAL-MODE guest: the VMCS needs the unrestricted-guest control (already requested by `build_vmcs`) and an entry state with CR0.PE = 0, real-mode segment caches and access rights.
//! Plant `plant_real_base_not_shifted`: the CS base is the selector instead of selector << 4 (the AP would run from the wrong physical address): every assertion on the base turns RED.

use hypervisor::{GuestState, SegAccessRights, SegmentState};

#[test]
fn a_sipi_with_vector_08_starts_the_ap_at_physical_0x8000_in_real_mode() {
    let g = GuestState::real_mode_sipi(0x08);
    // CS selector = vector << 8 = 0x0800, base = vector << 12 = 0x8000, IP = 0: the first instruction is fetched from physical 0x8000
    assert_eq!(g.cs.selector, 0x0800);
    assert_eq!(g.cs.base, 0x8000, "CS base is selector << 4 = vector << 12");
    assert_eq!(g.rip, 0);
    assert_eq!(g.cs.base + g.rip, 0x8000);
    assert_eq!(g.cs.limit, 0xFFFF);
    // real mode: PE and PG clear, NE (the VMX fixed bit) set; VMXE in CR4 (fixed) and nothing else
    assert_eq!(g.cr0 & 1, 0, "CR0.PE is clear");
    assert_eq!(g.cr0 >> 31 & 1, 0, "CR0.PG is clear");
    assert_ne!(g.cr0 & 0x20, 0, "CR0.NE is set (VMX fixed-1 bit)");
    assert_eq!(g.cr4, 1 << 13);
    assert_eq!(g.rflags, 2);
    // the other segment registers are zero with base 0 and limit 0xFFFF; IDTR is the real-mode IVT
    for s in [g.es, g.ss, g.ds, g.fs, g.gs] {
        assert_eq!((s.selector, s.base, s.limit), (0, 0, 0xFFFF));
    }
    assert_eq!((g.idtr_base, g.idtr_limit), (0, 0x3FF));
    assert_eq!(g.gdtr_limit, 0xFFFF);
}

#[test]
fn the_start_address_follows_the_vector() {
    for v in [0x01u8, 0x08, 0x9F, 0xFF] {
        let g = GuestState::real_mode_sipi(v);
        assert_eq!(g.cs.base, u64::from(v) << 12, "vector {v:#x}");
    }
}

#[test]
fn real_mode_access_rights_are_the_real_mode_values() {
    // code: execute/read accessed (type 0xB), S = 1, present, 16-bit, byte granularity; data: type 0x3
    let c: SegAccessRights = SegmentState::real(0x0800, true).access_rights;
    let d: SegAccessRights = SegmentState::real(0, false).access_rights;
    assert_eq!((c.segment_type, c.code_or_data, c.present, c.db, c.long_mode, c.granularity, c.unusable), (0xB, true, true, false, false, false, false));
    assert_eq!((d.segment_type, d.code_or_data, d.present, d.db, d.long_mode, d.granularity, d.unusable), (0x3, true, true, false, false, false, false));
}

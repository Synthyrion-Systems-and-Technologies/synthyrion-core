// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F27a U2c -- MSR PASSTHROUGH: the MSR bitmap and the swapped-MSR areas** (a guest OS sets FS/GS base, KERNEL_GS_BASE, STAR, LSTAR, CSTAR, SFMASK and the SYSENTER MSRs and expects them to HOLD; a VMM
//! that swallowed those writes left the Linux guest's per-CPU base at 0 and it died in the page allocator). Pure logic here, from the SDM's layout (Vol.3 24.6.9: read-low 0x000, read-high 0x400,
//! write-low 0x800, write-high 0xC00; 26.4 / 27.4 for the load and store areas). The plants (see `90_support/parity/sel4test/plants_virt_msr.py`): a bitmap bit computed wrongly, an MSR dropped from the
//! passthrough set, the control left unchecked, the host-restore count dropped.
#![forbid(unsafe_code)]

use hypervisor::runloop::{
    apply_msr_passthrough, msr_bitmap_all_exit, msr_bitmap_allow, msr_bitmap_exits, msr_bitmap_for_guest, MsrBitmapError, MSRS_IN_VMCS, MSRS_SWAPPED, PROC_USE_MSR_BITMAPS,
};
use hypervisor::vmcs_field as f;

#[test]
fn a_fresh_bitmap_exits_for_everything_and_allow_clears_exactly_one_msrs_two_bits() {
    let mut bm = msr_bitmap_all_exit();
    for m in [0x10u32, 0x1B, 0x277, 0xC000_0080, 0xC000_0101, 0x1FFF, 0xC000_1FFF] {
        assert!(msr_bitmap_exits(&bm, m, false) && msr_bitmap_exits(&bm, m, true), "{m:#x}");
    }
    msr_bitmap_allow(&mut bm, 0xC000_0101).unwrap(); // GS_BASE
    assert!(!msr_bitmap_exits(&bm, 0xC000_0101, false) && !msr_bitmap_exits(&bm, 0xC000_0101, true));
    // the neighbours (same byte, adjacent bit; the other half of the range) still exit
    for m in [0xC000_0100u32, 0xC000_0102, 0x101, 0xC000_0081] {
        assert!(msr_bitmap_exits(&bm, m, false) && msr_bitmap_exits(&bm, m, true), "{m:#x} must still exit");
    }
    // the exact bytes: GS_BASE = high range index 0x101 -> read byte 0x400 + 0x20, write byte 0xC00 + 0x20, bit 1
    assert_eq!(bm[0x420], 0xFF & !(1 << 1));
    assert_eq!(bm[0xC20], 0xFF & !(1 << 1));
    // low range: SYSENTER_CS (0x174) = byte 0x174/8 = 0x2E, bit 4; write half at +0x800
    msr_bitmap_allow(&mut bm, 0x174).unwrap();
    assert_eq!(bm[0x2E], 0xFF & !(1 << 4));
    assert_eq!(bm[0x82E], 0xFF & !(1 << 4));
}

#[test]
fn an_msr_outside_the_two_ranges_cannot_be_allowed_and_always_exits() {
    let mut bm = msr_bitmap_all_exit();
    for m in [0x2000u32, 0x4000_0000, 0xC000_2000, 0xFFFF_FFFF] {
        assert_eq!(msr_bitmap_allow(&mut bm, m), Err(MsrBitmapError::OutOfRange), "{m:#x}");
        assert!(msr_bitmap_exits(&bm, m, false) && msr_bitmap_exits(&bm, m, true));
    }
    assert_eq!(bm, msr_bitmap_all_exit(), "a refused allow changed nothing");
}

#[test]
fn the_guest_bitmap_passes_exactly_the_ten_msrs_a_64bit_os_sets_up_and_nothing_else() {
    let bm = msr_bitmap_for_guest();
    let allowed: Vec<u32> = MSRS_IN_VMCS.iter().chain(MSRS_SWAPPED.iter()).copied().collect();
    assert_eq!(allowed.len(), 10);
    for m in &allowed {
        assert!(!msr_bitmap_exits(&bm, *m, false) && !msr_bitmap_exits(&bm, *m, true), "{m:#x} is passed through, read and write");
    }
    // every OTHER MSR in both ranges exits (EFER, PAT, APIC_BASE, MTRRs, TSC_AUX, ...)
    let mut other_exit = 0;
    for m in (0u32..0x2000).chain(0xC000_0000..0xC000_2000) {
        if !allowed.contains(&m) {
            assert!(msr_bitmap_exits(&bm, m, false) && msr_bitmap_exits(&bm, m, true), "{m:#x} must exit");
            other_exit += 1;
        }
    }
    assert_eq!(other_exit, 0x4000 - 10);
}

fn base_writes() -> Vec<(u64, u64)> {
    vec![(f::CPU_BASED_VM_EXEC_CONTROL, 0x0401_E172), (f::VM_EXIT_MSR_STORE_COUNT, 0), (f::VM_EXIT_MSR_LOAD_COUNT, 0), (f::VM_ENTRY_MSR_LOAD_COUNT, 0)]
}

fn caps_allowing_msr_bitmaps() -> u64 {
    // IA32_VMX_PROCBASED_CTLS: low 32 = must-be-1, high 32 = may-be-1; allow every bit
    (0xFFFF_FFFFu64 << 32) | 0x0401_E172
}

#[test]
fn apply_sets_the_control_the_addresses_and_the_counts_and_the_host_is_restored_on_exit() {
    let mut w = base_writes();
    apply_msr_passthrough(&mut w, caps_allowing_msr_bitmaps(), 0x1000, 0x2000, 0x3000, 5, true).unwrap();
    let get = |field: u64| w.iter().find(|x| x.0 == field).map(|x| x.1);
    assert_ne!(get(f::CPU_BASED_VM_EXEC_CONTROL).unwrap() as u32 & PROC_USE_MSR_BITMAPS, 0, "bit 28 is set");
    assert_eq!(get(f::MSR_BITMAPS), Some(0x1000));
    assert_eq!(get(f::VM_ENTRY_MSR_LOAD_ADDR), Some(0x2000), "the guest's values are loaded on entry from the guest area");
    assert_eq!(get(f::VM_EXIT_MSR_STORE_ADDR), Some(0x2000), "and stored back into it on exit");
    assert_eq!(get(f::VM_EXIT_MSR_LOAD_ADDR), Some(0x3000), "the HOST's values are loaded on exit from the host area");
    assert_eq!((get(f::VM_ENTRY_MSR_LOAD_COUNT), get(f::VM_EXIT_MSR_STORE_COUNT), get(f::VM_EXIT_MSR_LOAD_COUNT)), (Some(5), Some(5), Some(5)));
}

#[test]
fn a_cpu_that_withholds_msr_bitmaps_is_an_error_not_a_silent_fall_back() {
    let mut w = base_writes();
    let caps = (0xFFFF_FFFFu64 & !(PROC_USE_MSR_BITMAPS as u64)) << 32 | 0x0401_E172; // may-be-1 bit 28 cleared
    assert!(apply_msr_passthrough(&mut w, caps, 0x1000, 0x2000, 0x3000, 5, true).is_err());
    // a list with no primary controls is refused too
    let mut empty: Vec<(u64, u64)> = Vec::new();
    assert!(apply_msr_passthrough(&mut empty, caps_allowing_msr_bitmaps(), 0x1000, 0x2000, 0x3000, 5, true).is_err());
}

#[test]
fn the_plant_knob_that_drops_the_host_restore_is_visible_in_the_exit_load_count() {
    let mut w = base_writes();
    apply_msr_passthrough(&mut w, caps_allowing_msr_bitmaps(), 0x1000, 0x2000, 0x3000, 5, false).unwrap();
    assert_eq!(w.iter().find(|x| x.0 == f::VM_EXIT_MSR_LOAD_COUNT).map(|x| x.1), Some(0), "no restore: the guest's MSRs stay in the CPU after the exit");
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_hal_arch` (x86-64 GDT/IDT descriptor ENCODING) via `synthyrion_verify`.
//! These are the exact bytes the box's `lgdt`/`lidt` load, so the packing must be bit-perfect.
//!   P1 segment_descriptor packs base/limit/access/flags so every field extracts back unchanged (exhaustive
//!      over the access byte, with a rich base/limit that exercises every packed byte).
//!   P2 the canonical constants + selectors + STAR decode to their documented fields (the sysret layout).
//!   P3 interrupt_gate's 16-byte layout round-trips the handler offset, selector, IST, and type/attr.

use synthyrion_hal_arch::{
    interrupt_gate, segment_descriptor, syscall_star, tss_descriptor, Gdt, GATE_INTERRUPT, KERNEL_CODE,
    KERNEL_DATA, SEL_KERNEL_CODE, SEL_KERNEL_DATA, SEL_TSS, SEL_USER_CODE, SEL_USER_DATA, USER_CODE, USER_DATA,
};
use synthyrion_verify::for_all_in;

#[test]
fn proof_segment_descriptor_fields_extract_unchanged() {
    let base: u32 = 0xDEAD_BEEF; // exercises base[31:24] and base[23:0]
    let limit: u32 = 0x000A_BCDE; // 20-bit limit exercises both limit halves
    let flags: u8 = 0xA;
    let v = for_all_in(0, 255, |access| {
        let access = access as u8;
        let d = segment_descriptor(base, limit, access, flags);
        (d & 0xFFFF) == (limit & 0xFFFF) as u64
            && ((d >> 16) & 0xFF_FFFF) == (base & 0xFF_FFFF) as u64
            && ((d >> 40) & 0xFF) == access as u64
            && ((d >> 48) & 0xF) == ((limit >> 16) & 0xF) as u64
            && ((d >> 52) & 0xF) == (flags & 0xF) as u64
            && ((d >> 56) & 0xFF) == ((base >> 24) & 0xFF) as u64
    });
    assert!(v.is_proven_nonvacuous(), "segment packing wrong at access={:?}", v.counterexample());
    assert_eq!(v.cases(), 256);

    // A TSS system descriptor's high qword carries base[63:32].
    let (lo, hi) = tss_descriptor(0x1122_3344_5566_7788, 0x67, 0x89, 0);
    assert_eq!(lo & 0xFFFF, 0x67, "limit low 16 in the low qword");
    assert_eq!(hi, 0x1122_3344, "base bits 63:32 in the high qword");
}

#[test]
fn proof_canonical_segments_and_sysret_layout() {
    // access byte = bits 47:40; flags = bits 55:52 of each canonical descriptor.
    let access = |d: u64| ((d >> 40) & 0xFF) as u8;
    let flags = |d: u64| ((d >> 52) & 0xF) as u8;
    assert_eq!((access(KERNEL_CODE), flags(KERNEL_CODE)), (0x9A, 0xA), "ring0 code: present/exec, G|L");
    assert_eq!((access(KERNEL_DATA), flags(KERNEL_DATA)), (0x92, 0xC), "ring0 data: present/rw, G|DB");
    assert_eq!(access(USER_CODE), 0xFA, "ring3 code (DPL 3)");
    assert_eq!(access(USER_DATA), 0xF2, "ring3 data (DPL 3)");

    // sysret requires user data at 0x18 and user code at 0x20; selectors carry RPL 3.
    assert_eq!(SEL_USER_DATA, 0x18 | 3);
    assert_eq!(SEL_USER_CODE, 0x20 | 3);
    // STAR: kernel CS/SS in bits 47:32, and the sysret base (kernel data) in bits 63:48.
    let star = syscall_star();
    assert_eq!((star >> 32) & 0xFFFF, SEL_KERNEL_CODE as u64);
    assert_eq!((star >> 48) & 0xFFFF, SEL_KERNEL_DATA as u64);

    // The canonical GDT lays out the segments in the required order.
    let gdt = Gdt::new();
    assert_eq!(gdt.entry(1), KERNEL_CODE);
    assert_eq!(gdt.entry(4), USER_CODE);
    assert_eq!(SEL_TSS, 0x28);
}

#[test]
fn proof_interrupt_gate_layout_round_trips() {
    let handler: u64 = 0x0000_7FFF_1234_5678;
    let selector: u16 = SEL_KERNEL_CODE;
    let v = for_all_in(0, 7, |ist| {
        let g = interrupt_gate(handler, selector, ist as u8, GATE_INTERRUPT);
        // Reassemble the handler offset from its three fragments.
        let off0 = u16::from_le_bytes([g[0], g[1]]) as u64;
        let off1 = u16::from_le_bytes([g[6], g[7]]) as u64;
        let off2 = u32::from_le_bytes([g[8], g[9], g[10], g[11]]) as u64;
        let recon = off0 | (off1 << 16) | (off2 << 32);
        let sel = u16::from_le_bytes([g[2], g[3]]);
        recon == handler
            && sel == selector
            && g[4] == ist as u8
            && g[5] == GATE_INTERRUPT
            && g[12..16] == [0, 0, 0, 0]
    });
    assert!(v.is_proven_nonvacuous(), "gate layout wrong at ist={:?}", v.counterexample());
    assert_eq!(v.cases(), 8);
}

/// KERNEL-MATH-5: `Gdt::entry` is total -- every in-range index reads its slot exactly as before, and an index past the seven slots reads
/// the null descriptor instead of panicking.
#[test]
fn entry_is_total_and_unchanged_in_range() {
    let gdt = Gdt::new();
    assert_eq!(gdt.entry(0), 0);
    assert_eq!(gdt.entry(1), KERNEL_CODE);
    assert_eq!(gdt.entry(2), KERNEL_DATA);
    assert_eq!(gdt.entry(3), USER_DATA);
    assert_eq!(gdt.entry(4), USER_CODE);
    assert_eq!(gdt.entry(5), 0);
    assert_eq!(gdt.entry(6), 0);
    for out in [7usize, 8, 255, usize::MAX] {
        assert_eq!(gdt.entry(out), 0, "index {out}");
    }
}

/// KERNEL-MATH-5: the constant-index `interrupt_gate` is byte for byte the original `copy_from_slice` construction, over a dense sweep.
#[test]
fn interrupt_gate_layout_is_the_documented_bytes() {
    fn original(handler: u64, selector: u16, ist: u8, type_attr: u8) -> [u8; 16] {
        let mut g = [0u8; 16];
        let off0 = (handler & 0xFFFF) as u16;
        let off1 = ((handler >> 16) & 0xFFFF) as u16;
        let off2 = ((handler >> 32) & 0xFFFF_FFFF) as u32;
        g[0..2].copy_from_slice(&off0.to_le_bytes());
        g[2..4].copy_from_slice(&selector.to_le_bytes());
        g[4] = ist & 0x7;
        g[5] = type_attr;
        g[6..8].copy_from_slice(&off1.to_le_bytes());
        g[8..12].copy_from_slice(&off2.to_le_bytes());
        g
    }
    let handlers = [0u64, 1, 0xFFFF, 0x1_0000, 0xDEAD_BEEF_CAFE_F00D, 0xFFFF_FFFF_FFFF_FFFF, 0x8000_0000_0000_0000];
    for h in handlers {
        for sel in [0u16, 8, 0x10, 0xFFFF] {
            for ist in 0..=255u8 {
                for ty in [0u8, GATE_INTERRUPT, synthyrion_hal_arch::GATE_TRAP, 0xFF] {
                    assert_eq!(interrupt_gate(h, sel, ist, ty), original(h, sel, ist, ty));
                }
            }
        }
    }
}

/// KERNEL-MATH-5: the byte-by-byte `check_exception_stubs` equals the original slice form on valid blocks, every single-byte corruption of a
/// valid block, every truncation, and the empty block.
#[test]
fn check_exception_stubs_equals_the_slice_form() {
    use synthyrion_hal_arch::{check_exception_stubs, exception_stub_prefix, EXCEPTION_VECTORS, EX_STUB_STRIDE};
    fn original(code: &[u8]) -> Result<(), u8> {
        for v in 0..EXCEPTION_VECTORS as u8 {
            let off = v as usize * EX_STUB_STRIDE;
            let (want, n) = exception_stub_prefix(v);
            let Some(stub) = code.get(off..off + n + 1) else { return Err(v) };
            if stub[..n] != want[..n] || !(stub[n] == 0xE9 || stub[n] == 0xEB) {
                return Err(v);
            }
        }
        Ok(())
    }
    let mut good = vec![0u8; EXCEPTION_VECTORS as usize * EX_STUB_STRIDE];
    for v in 0..EXCEPTION_VECTORS as u8 {
        let (want, n) = exception_stub_prefix(v);
        let off = v as usize * EX_STUB_STRIDE;
        good[off..off + n].copy_from_slice(&want[..n]);
        good[off + n] = if v % 2 == 0 { 0xE9 } else { 0xEB };
    }
    assert_eq!(check_exception_stubs(&good), Ok(()));
    assert_eq!(check_exception_stubs(&good), original(&good));
    for i in 0..good.len() {
        for b in [0u8, 0x6A, 0xE9, 0xEB, 0xFF] {
            let mut c = good.clone();
            c[i] = b;
            assert_eq!(check_exception_stubs(&c), original(&c), "byte {i} = {b:#x}");
        }
    }
    for len in 0..good.len() {
        assert_eq!(check_exception_stubs(&good[..len]), original(&good[..len]), "truncated to {len}");
    }
}

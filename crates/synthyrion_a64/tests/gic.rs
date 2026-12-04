// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B17: the GICv2 / generic-timer encodings the AArch64 boot root relies on. Each value is a fact from the Arm manuals; the plant build (`plant_gic_wrong`) corrupts one and the
//! tests must go RED.
#![forbid(unsafe_code)]
use synthyrion_a64::gic::*;

#[test]
fn iar_decode_separates_real_interrupts_from_spurious() {
    assert_eq!(decode_iar(30), Ack::Irq { id: 30, source: 0 });
    assert_eq!(decode_iar(1023), Ack::Spurious);
    assert_eq!(decode_iar(1020), Ack::Spurious);
    assert_eq!(decode_iar(1019), Ack::Irq { id: 1019, source: 0 });
    // the CPU-source field (bits 12:10) is carried for SGIs and does not leak into the id
    assert_eq!(decode_iar((3 << 10) | 5), Ack::Irq { id: 5, source: 3 });
    // bits above 12 are not part of the id
    assert_eq!(decode_iar(0xFFFF_E000 | 30), Ack::Irq { id: 30, source: 0 });
}

#[test]
fn enable_bit_position() {
    assert_eq!(isenabler(30), (GICD_ISENABLER, 1 << 30));
    assert_eq!(isenabler(26), (GICD_ISENABLER, 1 << 26));
    assert_eq!(isenabler(32), (GICD_ISENABLER + 4, 1));
    assert_eq!(isenabler(1019), (GICD_ISENABLER + 4 * 31, 1 << (1019 % 32)));
}

#[test]
fn qemu_virt_map_and_ppi_numbers() {
    assert_eq!(GICD_BASE, 0x0800_0000);
    assert_eq!(GICC_BASE, 0x0801_0000);
    assert_eq!(INTID_TIMER_PHYS, 16 + 14);
    assert_eq!(INTID_TIMER_HYP, 16 + 10);
    assert_eq!(GICC_IAR, 0x0C);
    assert_eq!(GICC_EOIR, 0x10);
}

#[test]
fn tval_saturates_and_scales() {
    assert_eq!(tval_for_ms(62_500_000, 10), 625_000);
    assert_eq!(tval_for_ms(62_500_000, 1), 62_500);
    assert_eq!(tval_for_ms(u64::MAX / 2, 1_000_000), 0x7fff_ffff);
    assert_eq!(TIMER_CTL_ENABLE | TIMER_CTL_IMASK, 3);
}

#[test]
fn sgir_puts_the_target_list_in_bits_23_16_and_the_id_in_3_0() {
    assert_eq!(sgir(0b0010, 1), Some((0b0010 << 16) | 1));
    assert_eq!(sgir(0b1110, 15), Some((0b1110 << 16) | 15));
    assert_eq!(sgir(0, 1), None, "an empty target list signals nobody");
    assert_eq!(sgir(1, 16), None, "SGI ids are 0..=15");
    // TargetListFilter (bits 25:24) stays 0: the list is honoured
    assert_eq!(sgir(0xff, 3).unwrap() >> 24, 0);
}

#[test]
fn mpidr_aff0_is_the_core_number_and_psci_codes_are_the_specified_ones() {
    assert_eq!(core_of_mpidr(0x8000_0003), 3);
    assert_eq!(core_of_mpidr(0x8000_0100), 0, "Aff1 is not part of the core number");
    assert_eq!(PSCI_ALREADY_ON, -4);
    assert_eq!(PSCI_INVALID_PARAMETERS, -2);
    assert_eq!(GICD_SGIR, 0xF00);
}

// ───────────────────────────── GICv3 ─────────────────────────────

#[test]
fn arch_rev_reads_bits_7_4_of_pidr2() {
    assert_eq!(arch_rev(0x0000_003B), Some(3), "QEMU gic-version=3 reports 0x3B (ArchRev 3)");
    assert_eq!(arch_rev(0x0000_002B), Some(2));
    assert_eq!(arch_rev(0x0000_004B), Some(4));
    assert_eq!(arch_rev(0), None, "an all-zero id is not a GIC");
    assert_eq!(arch_rev(0xFFFF_FFFF), None, "ArchRev 0xF is not a revision (a bus error reads as ones)");
}

#[test]
fn redistributor_register_map_is_the_documented_one() {
    assert_eq!(GICR_BASE, 0x080A_0000);
    assert_eq!(GICR_STRIDE, 0x20000);
    assert_eq!(GICR_SGI_FRAME, 0x10000);
    assert_eq!((GICR_TYPER, GICR_WAKER, GICR_IGROUPR0, GICR_ISENABLER0, GICR_IPRIORITYR), (0x08, 0x14, 0x80, 0x100, 0x400));
    assert_eq!((GICD_PIDR2, GICD_PIDR2_V2), (0xFFE8, 0xFE8));
    assert_eq!(GICD_CTLR_ARE | GICD_CTLR_ENABLE_GRP1, 0x12);
}

#[test]
fn mpidr_affinity_takes_aff3_from_bits_39_32() {
    assert_eq!(mpidr_affinity(0x0000_0000_8000_0003), 3, "U/RES1 bit 31 is not an affinity field");
    assert_eq!(mpidr_affinity(0x0000_0000_0001_0200), 0x0001_0200);
    assert_eq!(mpidr_affinity(0x0000_0007_0000_0002), (7 << 24) | 2, "Aff3 lives at 39:32");
    assert_eq!(mpidr_affinity(0x0000_0000_8100_0001), 1, "a stray byte at 31:24 must not become Aff3");
}

#[test]
fn the_redistributor_walk_matches_by_affinity_and_stops_at_last() {
    // four frames, affinities 0..3, the fourth flagged Last
    let typer = |i: usize| -> u64 { ((i as u64) << 32) | if i == 3 { 1 << 4 } else { 0 } };
    for core in 0..4u64 {
        assert_eq!(find_redistributor(0x8000_0000 | core, 16, typer), Some(core as usize));
    }
    assert_eq!(find_redistributor(0x8000_0004, 16, typer), None, "no frame for core 4: the walk stops at Last instead of reading on");
    assert_eq!(find_redistributor(0x8000_0002, 1, typer), None, "the bound is honoured");
    assert_eq!(typer_affinity(0x0000_0102_0000_0000), 0x0000_0102);
    assert!(typer_last(1 << 4) && !typer_last(0));
}

#[test]
fn sgi1r_field_layout() {
    // TargetList 15:0, Aff1 23:16, INTID 27:24, Aff2 39:32, IRM 40, Aff3 55:48
    assert_eq!(sgi1r((0, 0, 0), 0b0010, 1), Some((1 << 24) | 0b0010));
    assert_eq!(sgi1r((0, 0, 1), 0b1000, 15), Some((15 << 24) | (1 << 16) | 0b1000));
    assert_eq!(sgi1r((3, 2, 0), 1, 2), Some((3 << 48) | (2 << 32) | (2 << 24) | 1));
    assert_eq!(sgi1r((0, 0, 0), 0, 1), None, "an empty list signals nobody");
    assert_eq!(sgi1r((0, 0, 0), 1, 16), None, "SGI ids are 0..=15");
    assert_eq!(sgi1r((0, 0, 0), 0xffff, 5).unwrap() & (1 << 40), 0, "IRM stays 0: the list is honoured, not 'all but self'");
}

#[test]
fn iar_v3_has_a_24_bit_id_and_no_source_field() {
    assert_eq!(decode_iar_v3(30), Ack::Irq { id: 30, source: 0 });
    assert_eq!(decode_iar_v3(1023), Ack::Spurious);
    assert_eq!(decode_iar_v3(1020), Ack::Spurious);
    assert_eq!(decode_iar_v3(8192), Ack::Spurious, "LPIs start at 8192 and are special for this kernel: only ids below 1020 are served");
    assert_eq!(decode_iar_v3(0xFF00_0000 | 30), Ack::Irq { id: 30, source: 0 }, "bits above 23 are not part of the id");
}

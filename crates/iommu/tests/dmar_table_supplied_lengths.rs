// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Missing from this file when
// `9775aad4` landed it; added 2026-09-10 to match every other file in this directory.
#![forbid(unsafe_code)]

//! **The DMAR walk against a table that chose its own bounds.**
//!
//! Every number the walk reads comes from the firmware, including the numbers that decide which
//! addresses it reads next. The pre-2026-09-10 walk in `boot_uefi::probe_dmar` guarded its loop
//! with `off + 4 <= dlen` and then read the first remapping unit's 64-bit register base at
//! `off + 8 .. off + 16`, with `slen >= 16` — a field out of the same table — as the only thing
//! standing between it and twelve bytes past the end. It ran before `ExitBootServices`, so those
//! bytes are read with firmware's IDT live and firmware's ACPI reclaim region as the only thing
//! that might be behind them.
//!
//! **THE HONEST DEVICE IS NOT INVENTED, AND THE PART OF IT THAT IS NOT MEASURED SAYS SO.**
//! `qemu_intel_iommu_dmar` reproduces the four facts SYNTHYRION's own boot measured off QEMU's emulated
//! VT-d on 2026-09-10 (`-machine q35 -device intel-iommu`, serial captured to a file), which that
//! boot printed as:
//!
//! ```text
//! iommu    : ACPI probe — rsdp=true xsdt=true tables=7 DMAR=PRESENT len=120 drhd=1 base=0xFED90000 walk=COMPLETE
//! ```
//!
//! So: declared length 120, one DRHD, register base `0xFED90000`, walk complete. What is NOT
//! asserted, because the boot does not report it and this lane did not dump the table's bytes, is
//! how the 72 bytes after the fixed part divide between the DRHD's own header and its device-scope
//! entries — the fixture models them as one 72-byte DRHD. Every rule under test here is about
//! lengths and offsets, none of which that split can change; saying which half was measured is the
//! difference between a fixture and a guess wearing a fixture's name.
//!
//! It is the negative control every hostile case is measured against: a bound that also throws out
//! the real machine's table is not a bound, it is an outage.

use iommu::dmar::{
    walk_dmar, AcpiBytes, AcpiSlice, DmarFault, RemapRefusal, ACPI_TABLE_READ_MAX, DMAR_FIXED_LEN,
};

/// Build a DMAR: the 48-byte fixed part with `Length` set to `declared`, then the given remapping
/// structure bytes appended.
fn dmar_with(declared: u32, structures: &[u8]) -> Vec<u8> {
    let mut t = vec![0u8; DMAR_FIXED_LEN];
    t[0..4].copy_from_slice(b"DMAR");
    t[4..8].copy_from_slice(&declared.to_le_bytes());
    t[36] = 39; // HostAddressWidth, as QEMU reports it
    t.extend_from_slice(structures);
    t
}

/// A DRHD (`Type` 0) of `len` bytes carrying `base`, padded out with zeros when `len > 16`.
fn drhd(len: u16, base: u64) -> Vec<u8> {
    let mut s = vec![0u8; len as usize];
    if len as usize >= 4 {
        s[0..2].copy_from_slice(&0u16.to_le_bytes()); // Type = DRHD
        s[2..4].copy_from_slice(&len.to_le_bytes());
    }
    if len as usize >= 16 {
        s[4] = 1; // Flags: INCLUDE_PCI_ALL
        s[8..16].copy_from_slice(&base.to_le_bytes());
    }
    s
}

/// The table QEMU's emulated VT-d publishes, at the granularity the boot measured it: total length
/// 120, one DRHD, register base `0xFED90000`. The 72 bytes past the fixed part are modelled as one
/// DRHD carrying device scope — see the module header for what that does and does not claim.
fn qemu_intel_iommu_dmar() -> Vec<u8> {
    dmar_with(120, &drhd(72, 0xFED9_0000))
}

// ── THE NEGATIVE CONTROL, FIRST ─────────────────────────────────────────────────────────────────

#[test]
fn the_real_qemu_table_walks_and_reports_the_address_the_boot_printed() {
    let t = qemu_intel_iommu_dmar();
    let w = walk_dmar(&AcpiSlice(&t)).expect("the real table is not refused");
    assert_eq!(w.declared_len, 120);
    assert_eq!(w.structures, 1);
    assert_eq!(w.drhd_count, 1);
    // Asserted as the ADDRESS, not as "some base was found": a walk with the wrong offset does not
    // fail, it prints a confident number, and that is exactly how this probe's `+12` bug survived
    // its first run.
    assert_eq!(w.first_drhd_base, Some(0xFED9_0000));
    assert_eq!(w.refusal, None);
    assert!(w.complete());
}

#[test]
fn a_table_with_several_units_counts_all_of_them() {
    let mut s = drhd(16, 0xFED9_0000);
    s.extend_from_slice(&drhd(24, 0xFED9_1000)); // a longer unit, e.g. with a device scope
    s.extend_from_slice(&drhd(16, 0xFED9_2000));
    let t = dmar_with((DMAR_FIXED_LEN + 56) as u32, &s);
    let w = walk_dmar(&AcpiSlice(&t)).unwrap();
    assert_eq!(w.structures, 3);
    assert_eq!(w.drhd_count, 3);
    assert_eq!(w.first_drhd_base, Some(0xFED9_0000));
    assert!(w.complete());
}

#[test]
fn a_non_drhd_structure_is_stepped_over_without_being_decoded_as_one() {
    // Type 1 = RMRR. Length 32. It must be COUNTED and STEPPED, never mistaken for a DRHD, and the
    // DRHD after it must still be found — the walk must not stop at the first thing it does not
    // recognise.
    let mut rmrr = vec![0u8; 32];
    rmrr[0..2].copy_from_slice(&1u16.to_le_bytes());
    rmrr[2..4].copy_from_slice(&32u16.to_le_bytes());
    rmrr[8..16].copy_from_slice(&0xDEAD_BEEFu64.to_le_bytes());
    let mut s = rmrr;
    s.extend_from_slice(&drhd(16, 0xFED9_0000));
    let t = dmar_with((DMAR_FIXED_LEN + 48) as u32, &s);
    let w = walk_dmar(&AcpiSlice(&t)).unwrap();
    assert_eq!(w.structures, 2);
    assert_eq!(w.drhd_count, 1);
    assert_eq!(w.first_drhd_base, Some(0xFED9_0000));
}

// ── THE ESCAPE THE OLD WALK PERFORMED ───────────────────────────────────────────────────────────

#[test]
fn a_drhd_claiming_more_than_the_table_holds_does_not_get_its_base_read() {
    // THE DEFECT, AS A NUMBER. The table declares 52 bytes: the 48-byte fixed part plus four more.
    // At `off = 48` the old loop's guard `off + 4 <= dlen` is `52 <= 52` — SATISFIED. The structure
    // there declares itself 4096 bytes long, which passes `slen >= 16`, so the old walk read a u64
    // at `off + 8 = 56 .. 64`: twelve bytes past a table that ends at 52.
    let mut four = vec![0u8; 4];
    four[0..2].copy_from_slice(&0u16.to_le_bytes());
    four[2..4].copy_from_slice(&4096u16.to_le_bytes());
    let t = dmar_with((DMAR_FIXED_LEN + 4) as u32, &four);
    assert_eq!(t.len(), 52);

    let w = walk_dmar(&AcpiSlice(&t)).unwrap();
    assert_eq!(
        w.refusal,
        Some(RemapRefusal::RunsPastTable { at: 48, ends_at: 48 + 4096, table_len: 52 })
    );
    // The half that matters: NO BASE. The old walk would have reported whatever eight bytes follow
    // the table in ACPI reclaim memory as this machine's IOMMU register base.
    assert_eq!(w.first_drhd_base, None);
    assert_eq!(w.structures, 0);
    assert!(!w.complete());
}

#[test]
fn the_off_by_one_case_is_refused_too() {
    // One byte short of holding the DRHD. `slen >= 16` is satisfied; `off + slen <= declared` is
    // not, by exactly one. This is the case a bound written as `>=` instead of `>` would let past.
    let t = dmar_with((DMAR_FIXED_LEN + 15) as u32, &drhd(16, 0xFED9_0000));
    let w = walk_dmar(&AcpiSlice(&t)).unwrap();
    assert_eq!(
        w.refusal,
        Some(RemapRefusal::RunsPastTable { at: 48, ends_at: 64, table_len: 63 })
    );
    assert_eq!(w.first_drhd_base, None);

    // ...and one byte MORE is admitted, so the bound is not simply refusing everything.
    let t = dmar_with((DMAR_FIXED_LEN + 16) as u32, &drhd(16, 0xFED9_0000));
    let w = walk_dmar(&AcpiSlice(&t)).unwrap();
    assert_eq!(w.refusal, None);
    assert_eq!(w.first_drhd_base, Some(0xFED9_0000));
}

#[test]
fn a_truncated_last_unit_does_not_discard_the_good_units_before_it() {
    // A real table with one honest unit, then a lying one. The honest unit's base must survive: a
    // walk that threw the whole table away on the first bad structure would turn a machine WITH an
    // IOMMU into one reported as having none, which is the failure direction that matters here.
    let mut s = drhd(16, 0xFED9_0000);
    let mut lying = vec![0u8; 4];
    lying[2..4].copy_from_slice(&0xFFFFu16.to_le_bytes());
    s.extend_from_slice(&lying);
    let t = dmar_with((DMAR_FIXED_LEN + 20) as u32, &s);
    let w = walk_dmar(&AcpiSlice(&t)).unwrap();
    assert_eq!(w.drhd_count, 1);
    assert_eq!(w.first_drhd_base, Some(0xFED9_0000));
    assert_eq!(
        w.refusal,
        Some(RemapRefusal::RunsPastTable { at: 64, ends_at: 64 + 0xFFFF, table_len: 68 })
    );
    assert!(!w.complete()); // and the count is a FLOOR, and says so
}

// ── THE LENGTH FIELD ITSELF ─────────────────────────────────────────────────────────────────────

#[test]
fn a_declared_length_that_cannot_hold_the_fixed_part_is_refused_by_name() {
    for declared in [0u32, 1, 35, 36, 47] {
        let t = dmar_with(declared, &[]);
        assert_eq!(
            walk_dmar(&AcpiSlice(&t)),
            Err(DmarFault::LengthBelowFixedPart { declared: declared as usize }),
            "declared = {declared}"
        );
    }
    // 48 is the floor and is ADMITTED — a DMAR with no remapping structures at all is legal and
    // means "no units", which is a different fact from a refusal.
    let t = dmar_with(DMAR_FIXED_LEN as u32, &[]);
    let w = walk_dmar(&AcpiSlice(&t)).unwrap();
    assert_eq!(w.structures, 0);
    assert_eq!(w.drhd_count, 0);
    assert_eq!(w.first_drhd_base, None);
    assert!(w.complete());
}

#[test]
fn a_length_field_the_ceiling_refuses_is_a_fault_not_a_zero() {
    // An implementation that admits nothing must not be read as "a table declaring length 0".
    struct Nothing;
    impl AcpiBytes for Nothing {
        fn u8_at(&self, _off: usize) -> Option<u8> {
            None
        }
    }
    assert_eq!(walk_dmar(&Nothing), Err(DmarFault::LengthUnreadable));
}

#[test]
fn an_enormous_declared_length_walks_to_the_ceiling_and_says_the_count_is_a_floor() {
    // The old walk capped at `off < 0x1000` and reported nothing about having done so: a table
    // declaring 4 GiB and a table declaring 4 KiB produced identical output. Here the cap is the
    // same number and the truncation is a field.
    let mut s = Vec::new();
    for i in 0..8 {
        s.extend_from_slice(&drhd(16, 0xFED9_0000 + (i as u64) * 0x1000));
    }
    let t = dmar_with(u32::MAX, &s);
    let w = walk_dmar(&AcpiSlice(&t)).unwrap();
    assert_eq!(w.declared_len, u32::MAX as usize);
    assert_eq!(w.walked_len, ACPI_TABLE_READ_MAX);
    assert!(w.truncated_by_ceiling);
    assert!(!w.complete());
    // It still decoded what it could actually read, and stopped when the slice ran out rather than
    // walking on: the eight real units, then a refusal.
    assert_eq!(w.drhd_count, 8);
    assert_eq!(w.first_drhd_base, Some(0xFED9_0000));
    assert_eq!(w.refusal, Some(RemapRefusal::BeyondReadCeiling { at: 48 + 8 * 16 }));
}

// ── THE STRUCTURE LENGTH THAT CANNOT BE STEPPED ─────────────────────────────────────────────────

#[test]
fn a_structure_shorter_than_its_own_header_stops_the_walk_instead_of_spinning() {
    // `slen = 0` is the classic ACPI walk hang: `off += slen` never advances. The old code broke
    // out of the loop with a comment saying so and reported nothing; the reason it is reported now
    // is that a table which contains one is a table whose remaining units were never counted, and
    // the count is what the operator reads.
    for bad in [0u16, 1, 2, 3] {
        let mut s = drhd(16, 0xFED9_0000);
        let mut stub = vec![0u8; 4];
        stub[2..4].copy_from_slice(&bad.to_le_bytes());
        s.extend_from_slice(&stub);
        s.extend_from_slice(&drhd(16, 0xFED9_9000)); // a unit the walk must NOT reach
        let t = dmar_with((DMAR_FIXED_LEN + 36) as u32, &s);
        let w = walk_dmar(&AcpiSlice(&t)).unwrap();
        assert_eq!(
            w.refusal,
            Some(RemapRefusal::LengthBelowHeader { at: 64, declared: bad }),
            "slen = {bad}"
        );
        assert_eq!(w.drhd_count, 1, "slen = {bad}");
        assert!(!w.complete(), "slen = {bad}");
    }
}

#[test]
fn a_drhd_too_short_to_carry_a_base_is_counted_and_not_read() {
    // Length 8: a legal step, a DRHD by type, and four bytes short of holding a register base. It
    // must be COUNTED (the firmware listed a unit) and must NOT produce a base out of the four
    // bytes that follow it — which happen to be the next structure's header.
    let mut s = drhd(8, 0);
    s.extend_from_slice(&drhd(16, 0xFED9_0000));
    let t = dmar_with((DMAR_FIXED_LEN + 24) as u32, &s);
    let w = walk_dmar(&AcpiSlice(&t)).unwrap();
    assert_eq!(w.drhd_count, 2);
    assert_eq!(w.refusal, Some(RemapRefusal::DrhdTooShortForBase { at: 48, declared: 8 }));
    // The walk CONTINUES past it — the short unit is a refusal, not a stop — so the real unit
    // behind it is still found.
    assert_eq!(w.first_drhd_base, Some(0xFED9_0000));
}

// ── THE ACCESSORS THEMSELVES ────────────────────────────────────────────────────────────────────

#[test]
fn every_multi_byte_read_refuses_unless_all_of_its_bytes_are_admitted() {
    // Composed from single bytes on purpose: an ACPI table is packed, so a `u64` at offset 56 is
    // not 8-byte aligned and an unaligned load would be undefined behaviour rather than merely
    // slow. The property that matters for the bound is that a PARTIAL read is a refusal, never a
    // value with the missing bytes zeroed.
    let t = vec![0xAAu8; 10];
    let s = AcpiSlice(&t);
    assert_eq!(s.u16_at(8), Some(0xAAAA));
    assert_eq!(s.u16_at(9), None); // one byte in, one byte out
    assert_eq!(s.u32_at(6), Some(0xAAAA_AAAA));
    assert_eq!(s.u32_at(7), None);
    assert_eq!(s.u64_at(2), Some(0xAAAA_AAAA_AAAA_AAAA));
    assert_eq!(s.u64_at(3), None);
    assert_eq!(s.u8_at(usize::MAX), None);
    assert_eq!(s.u16_at(usize::MAX), None); // the `checked_add` path, driven
    assert_eq!(s.u64_at(usize::MAX - 3), None);
}

#[test]
fn the_slice_accessor_refuses_at_the_ceiling_even_when_the_slice_is_longer() {
    // The ceiling is not the slice's length: it is a bound the TABLE did not choose, and it must
    // hold against an implementation that could physically return the byte.
    let t = vec![0x5Au8; ACPI_TABLE_READ_MAX + 64];
    let s = AcpiSlice(&t);
    assert_eq!(s.u8_at(ACPI_TABLE_READ_MAX - 1), Some(0x5A));
    assert_eq!(s.u8_at(ACPI_TABLE_READ_MAX), None);
    assert_eq!(s.u64_at(ACPI_TABLE_READ_MAX - 8), Some(0x5A5A_5A5A_5A5A_5A5A));
    assert_eq!(s.u64_at(ACPI_TABLE_READ_MAX - 7), None);
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Moved from the unit tests of `synthyrion_vmm` (F29-MAP host split): they need the host table memory, which lives in `synthyrion_vmm_host`.
use synthyrion_vmm::{MapError, NO_EXECUTE, PRESENT, WRITABLE};
use synthyrion_vmm_host::{AddressSpace, HostSpace};

// ---- AddressSpace: per-process page-table trees ----

#[test]
fn map_then_translate_round_trips_with_offset() {
    let mut a = AddressSpace::new(0x1000);
    let vaddr = 0x0000_0000_DEAD_B000; // 4 KiB-aligned, canonical
    a.map(vaddr, 0x0000_0000_00AB_C000, PRESENT | WRITABLE | NO_EXECUTE).unwrap();
    // The offset within the page is carried through the translation.
    let (phys, flags) = a.translate(vaddr + 0x123).expect("mapped");
    assert_eq!(phys, 0x0000_0000_00AB_C123);
    assert!(flags & WRITABLE != 0 && flags & NO_EXECUTE != 0);
    assert!(a.translate(vaddr + 0x2000).is_none(), "an unmapped page does not translate");
}

#[test]
fn two_address_spaces_are_isolated() {
    let vaddr = 0x0000_0000_0040_0000; // same virtual address in both
    let mut p = AddressSpace::new(0x1000);
    let mut q = AddressSpace::new(0x9000);
    assert_ne!(p.root(), q.root(), "each process gets a DISTINCT page-table root");
    p.map(vaddr, 0x0000_0000_0011_1000, PRESENT).unwrap();
    q.map(vaddr, 0x0000_0000_0022_2000, PRESENT).unwrap();
    // The SAME virtual address resolves to DIFFERENT physical memory in each space — real isolation.
    assert_eq!(p.translate(vaddr).unwrap().0, 0x0000_0000_0011_1000);
    assert_eq!(q.translate(vaddr).unwrap().0, 0x0000_0000_0022_2000);
    // A mapping in p is invisible to q.
    let other = 0x0000_0000_0080_0000;
    p.map(other, 0x0000_0000_0033_3000, PRESENT).unwrap();
    assert!(q.translate(other).is_none(), "q cannot see p's mapping");
}

#[test]
fn unmap_removes_a_mapping() {
    let mut a = AddressSpace::new(0x1000);
    let v = 0x0000_0000_0040_0000;
    a.map(v, 0x0011_1000, PRESENT).unwrap();
    assert!(a.translate(v).is_some());
    assert!(a.unmap(v), "a present mapping is removed");
    assert!(a.translate(v).is_none(), "the page is now absent — a touch would fault");
    assert!(!a.unmap(v), "already absent");
}

#[test]
fn rejects_non_canonical_and_unaligned() {
    let mut a = AddressSpace::new(0x1000);
    assert_eq!(a.map(0x0000_8000_0000_0000, 0x1000, PRESENT), Err(MapError::NonCanonical));
    assert_eq!(a.map(0x1234, 0x1000, PRESENT), Err(MapError::Unaligned)); // not 4 KiB-aligned
}

#[test]
fn w_xor_x_can_be_asserted_per_page() {
    let mut a = AddressSpace::new(0x1000);
    let code = 0x0000_0000_0000_1000;
    let data = 0x0000_0000_0000_2000;
    a.map(code, 0x00A0_0000, PRESENT).unwrap(); // executable (NX clear), not writable
    a.map(data, 0x00B0_0000, PRESENT | WRITABLE | NO_EXECUTE).unwrap(); // writable, not executable
    assert!(a.is_executable(code) && !a.is_writable(code), "code page: X, not W");
    assert!(a.is_writable(data) && !a.is_executable(data), "data page: W, not X");
    // No page is both writable and executable.
    for v in [code, data] {
        assert!(!(a.is_writable(v) && a.is_executable(v)), "W^X holds");
    }
}

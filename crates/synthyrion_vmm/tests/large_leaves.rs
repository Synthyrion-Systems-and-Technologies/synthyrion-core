// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B13: 2 MiB / 1 GiB LEAVES in the page-table model (`AddressSpace::map_large`, `unmap_large`, `leaf_maps`, and `translate` / `map` / `leaf_frames` taking them into account).
#![forbid(unsafe_code)]

use synthyrion_vmm::bigpage::PageSize;
use synthyrion_vmm_host::{AddressSpace, HostSpace};
use synthyrion_vmm::{MapError, NO_EXECUTE, PRESENT, USER, WRITABLE};

const M2: u64 = 2 << 20;
const G1: u64 = 1 << 30;

/// A 2 MiB leaf translates every byte inside it to `pa + offset`, carries its flags, and a 1 GiB leaf does the same at its own size.
#[test]
fn a_large_leaf_translates_every_byte_inside_it() {
    let mut s = AddressSpace::new(0x1_0000);
    assert_eq!(s.map_large(4 * M2, 64 * M2, PRESENT | WRITABLE | USER, PageSize::M2), Ok(()));
    assert_eq!(s.translate(4 * M2 + 0x1234).map(|x| x.0), Some(64 * M2 + 0x1234));
    assert_eq!(s.translate(5 * M2 - 1).map(|x| x.0), Some(65 * M2 - 1));
    assert!(s.translate(5 * M2).is_none());
    assert!(s.is_writable(4 * M2 + 99) && s.is_executable(4 * M2));
    assert_eq!(s.map_large(8 * G1, 4 * G1, PRESENT | NO_EXECUTE, PageSize::G1), Ok(()));
    assert_eq!(s.translate(8 * G1 + 0x1234_5678).map(|x| x.0), Some(4 * G1 + 0x1234_5678));
    assert!(!s.is_executable(8 * G1 + 5));
}

/// Misaligned virtual or physical addresses and non-canonical addresses are refused and install nothing.
#[test]
fn a_misaligned_or_non_canonical_large_leaf_is_refused() {
    let mut s = AddressSpace::new(0x1_0000);
    assert_eq!(s.map_large(4 * M2 + 4096, 64 * M2, PRESENT, PageSize::M2), Err(MapError::Unaligned));
    assert_eq!(s.map_large(4 * M2, 64 * M2 + 4096, PRESENT, PageSize::M2), Err(MapError::Unaligned));
    assert_eq!(s.map_large(4 * G1 + M2, 4 * G1, PRESENT, PageSize::G1), Err(MapError::Unaligned));
    assert_eq!(s.map_large(0x0000_8000_0000_0000, 0, PRESENT, PageSize::M2), Err(MapError::NonCanonical));
    assert!(leaf_maps(&s).is_empty());
}

/// A leaf never replaces or hides anything: over a 4 KiB page, over another leaf, under a 1 GiB leaf, and a 4 KiB page under a leaf are all `Occupied`.
#[test]
fn a_large_leaf_never_overlaps_anything() {
    let mut s = AddressSpace::new(0x1_0000);
    assert_eq!(s.map(4 * M2 + 5 * 4096, 0x9000, PRESENT), Ok(()));
    assert_eq!(s.map_large(4 * M2, 64 * M2, PRESENT, PageSize::M2), Err(MapError::Occupied), "over a 4 KiB page");
    assert_eq!(s.map_large(6 * M2, 70 * M2, PRESENT, PageSize::M2), Ok(()));
    assert_eq!(s.map_large(6 * M2, 80 * M2, PRESENT, PageSize::M2), Err(MapError::Occupied), "over another leaf");
    assert_eq!(s.map(6 * M2 + 4096, 0xA000, PRESENT), Err(MapError::Occupied), "a 4 KiB page under a 2 MiB leaf");
    assert_eq!(s.map_large(0, 8 * G1, PRESENT, PageSize::G1), Err(MapError::Occupied), "a 1 GiB leaf over a PD that holds entries");
    assert_eq!(s.map_large(8 * G1, 4 * G1, PRESENT, PageSize::G1), Ok(()));
    assert_eq!(s.map_large(8 * G1 + 2 * M2, 70 * M2, PRESENT, PageSize::M2), Err(MapError::Occupied), "a 2 MiB leaf under a 1 GiB leaf");
    assert_eq!(s.map(8 * G1 + 4096, 0xB000, PRESENT), Err(MapError::Occupied), "a 4 KiB page under a 1 GiB leaf");
    assert_eq!(s.translate(4 * M2 + 5 * 4096).map(|x| x.0), Some(0x9000), "the 4 KiB page that was there is untouched");
}

/// `unmap_large` removes a leaf only by its BASE; `leaf_maps` reads the tables (4 KiB, 2 MiB and 1 GiB entries, canonical addresses); `leaf_frames` leaves large leaves out (they are an
/// object's memory, not 4 KiB frames to hand back).
#[test]
fn unmapping_and_listing_large_leaves_read_the_tables() {
    let mut s = AddressSpace::new(0x1_0000);
    s.map(0x7000, 0x9000, PRESENT).expect("4 KiB");
    s.map_large(4 * M2, 64 * M2, PRESENT | WRITABLE, PageSize::M2).expect("2 MiB");
    s.map_large(8 * G1, 4 * G1, PRESENT, PageSize::G1).expect("1 GiB");
    let mut maps: Vec<(u64, u64, PageSize)> = leaf_maps(&s).into_iter().map(|(v, p, z, _)| (v, p, z)).collect();
    maps.sort_by_key(|m| m.0);
    assert_eq!(maps, vec![(0x7000, 0x9000, PageSize::K4), (4 * M2, 64 * M2, PageSize::M2), (8 * G1, 4 * G1, PageSize::G1)]);
    assert_eq!(s.leaf_frames(), vec![0x9000], "only the 4 KiB frame is a frame to give back");
    assert!(!s.unmap_large(4 * M2 + 4096, PageSize::M2), "an address inside the leaf is not its base");
    assert!(!s.unmap(4 * M2 + 4096), "a 4 KiB unmap does not carve a hole in a large leaf");
    assert!(s.unmap_large(4 * M2, PageSize::M2));
    assert!(s.translate(4 * M2).is_none());
    assert!(!s.unmap_large(4 * M2, PageSize::M2), "already gone");
    assert!(s.unmap_large(8 * G1, PageSize::G1));
    assert_eq!(leaf_maps(&s).len(), 1);
}

/// Every leaf of the space, collected by the visitor (the space itself no longer hands out an allocating list).
fn leaf_maps(s: &AddressSpace) -> Vec<(u64, u64, PageSize, u64)> {
    let mut v = Vec::new();
    s.for_each_leaf(&mut |a, b, c, d| v.push((a, b, c, d)));
    v
}

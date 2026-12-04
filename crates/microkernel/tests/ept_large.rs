// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F27a U2b -- LARGE (2 MiB) EPT MAPPINGS** (HYPERVISOR-PLACE-1). A Linux guest needs about a hundred MiB; mapped page by page that is tens of thousands of model entries and table pages.
//! `ept_map` now takes a B13 `Frame2M` frame capability and maps the WHOLE 2 MiB at a 2 MiB-aligned guest address (the hardware tables emit one PD leaf, see `hypervisor::build_tables`).
//! Host evidence: no hardware is entered. Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test ept_large --features plant_hv_large_noalign   (a 2 MiB frame maps at an address that is not 2 MiB-aligned)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use hypervisor::{Access, AccessFault, Perms};
use microkernel::{HvError, Kernel, RetypeKind};

const M2: u64 = 2 << 20;

struct W {
    k: Kernel,
    ut: SealedCap,
    ept: SealedCap,
}

fn world() -> W {
    // HEAP-1 E1: the EPT's root and the tables a legacy EPT provisions come from the allocator, so the arena has room beyond the region, and the region is taken FIRST (it must start 2 MiB-aligned)
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.ept.large.00001synt.microkernel.ept.large.00001", 1040 + microkernel::EPOCH_TABLE_FRAMES + microkernel::MODEL_BOOT_RESERVE_FRAMES); // EPOCHS-WIRE-1 epoch table; HEAPROW-INBOX unit 6: plus the 16-task boot reserve
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ut = k.create_root_untyped(1021).expect("an untyped region that holds a 2 MiB frame");
    let ept = k.ept_create(&hv).expect("an EPT");
    W { k, ut, ept }
}

/// **A 2 MiB frame maps as one 2 MiB mapping**: every address in it translates (to the frame's base plus the offset), the byte just past it does not, and the permissions are the ones asked for.
#[test]
fn a_2mib_frame_maps_the_whole_2mib_at_an_aligned_address() {
    let mut w = world();
    let big = w.k.retype(&w.ut, RetypeKind::Frame2M, 1).expect("a 2 MiB frame").remove(0);
    let base = w.k.frame_base(&big).expect("its base");
    assert_eq!(w.k.ept_map(&w.ept, 0x4000_0000, &big, Perms::rw()), Ok(()));
    for off in [0, 0x1000, M2 / 2, M2 - 8] {
        assert_eq!(w.k.ept_access(&w.ept, 0x4000_0000 + off, Access::Write), Ok(base + off), "offset {off:#x}");
    }
    assert_eq!(w.k.ept_access(&w.ept, 0x4000_0000 + M2, Access::Read), Err(AccessFault::Unmapped), "the byte after the frame is not mapped");
    assert_eq!(w.k.ept_access(&w.ept, 0x4000_0000 - 8, Access::Read), Err(AccessFault::Unmapped), "nor the one before");
    // a second mapping that overlaps any part of it is refused
    let other = w.k.retype(&w.ut, RetypeKind::Frame, 1);
    if let Ok(mut f) = other {
        assert_eq!(w.k.ept_map(&w.ept, 0x4000_0000 + 0x8000, &f.remove(0), Perms::rw()), Err(HvError::AlreadyMapped));
    }
    // read-only stays read-only across the whole frame
    let mut w = world();
    let big = w.k.retype(&w.ut, RetypeKind::Frame2M, 1).expect("a 2 MiB frame").remove(0);
    assert_eq!(w.k.ept_map(&w.ept, 0x20_0000, &big, Perms::ro()), Ok(()));
    assert!(w.k.ept_access(&w.ept, 0x20_0000 + M2 - 4096, Access::Read).is_ok());
    assert_eq!(w.k.ept_access(&w.ept, 0x20_0000 + M2 - 4096, Access::Write), Err(AccessFault::Protection));
}

/// **An unaligned guest address for a large frame is refused**, and nothing is left mapped.
#[test]
fn a_2mib_frame_refuses_an_address_that_is_not_2mib_aligned() {
    let mut w = world();
    let big = w.k.retype(&w.ut, RetypeKind::Frame2M, 1).expect("a 2 MiB frame").remove(0);
    for gpa in [0x1000, 0x20_1000, M2 + 0x1000, 0x1F_F000] {
        assert_eq!(w.k.ept_map(&w.ept, gpa, &big, Perms::rw()), Err(HvError::Invalid), "{gpa:#x}");
        assert_eq!(w.k.ept_access(&w.ept, gpa, Access::Read), Err(AccessFault::Unmapped), "nothing mapped at {gpa:#x}");
    }
}

/// **A large mapping unmaps whole, by its start**, and a 4 KiB frame still maps one 4 KiB page (the old behaviour is unchanged).
#[test]
fn a_large_mapping_unmaps_whole_and_a_small_frame_still_maps_4kib() {
    let mut w = world();
    let big = w.k.retype(&w.ut, RetypeKind::Frame2M, 1).expect("a 2 MiB frame").remove(0);
    w.k.ept_map(&w.ept, M2, &big, Perms::rw()).unwrap();
    assert_eq!(w.k.ept_unmap(&w.ept, M2), Ok(()));
    assert_eq!(w.k.ept_access(&w.ept, M2 + 0x1000, Access::Read), Err(AccessFault::Unmapped));
    let small = w.k.retype(&w.ut, RetypeKind::Frame, 1).expect("a frame").remove(0);
    w.k.ept_map(&w.ept, M2, &small, Perms::rw()).unwrap();
    assert!(w.k.ept_access(&w.ept, M2, Access::Write).is_ok());
    assert_eq!(w.k.ept_access(&w.ept, M2 + 0x1000, Access::Read), Err(AccessFault::Unmapped), "a 4 KiB frame maps 4 KiB, not 2 MiB");
}

/// **A large frame cannot reach a protected host range**: the protection check covers the whole 2 MiB, not its first page.
#[test]
fn a_large_frame_overlapping_a_protected_range_is_refused() {
    let mut w = world();
    let hv = w.k.sealed_hv_cap(Rights::WRITE);
    let big = w.k.retype(&w.ut, RetypeKind::Frame2M, 1).expect("a 2 MiB frame").remove(0);
    let base = w.k.frame_base(&big).expect("its base");
    // protect a page in the MIDDLE of the frame: the first page is clean, so only a whole-range check refuses it
    let _ = w.k.hv_protect(&hv, base + M2 / 2, 4096);
    assert_eq!(w.k.ept_map(&w.ept, 0x4000_0000, &big, Perms::rw()), Err(HvError::HitsProtected));
}

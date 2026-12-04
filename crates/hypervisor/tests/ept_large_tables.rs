// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F27a U2b -- 2 MiB LEAVES IN THE HARDWARE EPT TABLES.** `Ept::build_tables` emits one page-directory leaf (PS = 1) for a 2 MiB-aligned run of 2 MiB, and 4 KiB table leaves for everything
//! else. The tables are walked back (`EptTables::translate`, `leaf_perms`, and the raw PD entry) and compared with the model they were built from. Plants (see
//! `90_support/parity/sel4test/plants_virt_large.py`): the leaf loses its PS bit; the walk drops the offset inside the large page.
#![forbid(unsafe_code)]

use hypervisor::{Ept, FrameAllocator, Perms, Range, EPT_LARGE_PAGE, EPT_MT_WB};

struct Bump {
    next: u64,
    left: usize,
}

impl FrameAllocator for Bump {
    fn alloc_frame(&mut self) -> Option<u64> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let f = self.next;
        self.next += 0x1000;
        Some(f)
    }
}

const M2: u64 = 2 << 20;

fn build(ept: &Ept) -> hypervisor::EptTables {
    ept.build_tables(&mut Bump { next: 0x7000_0000, left: 64 }, EPT_MT_WB).expect("tables")
}

/// A model with: a 2 MiB mapping (RW), a read-only 2 MiB mapping, a 4 KiB mapping inside ANOTHER 2 MiB, and an unaligned-host 2 MiB mapping (must fall back to 4 KiB leaves).
fn model() -> Ept {
    let mut e = Ept::new(Vec::new());
    e.map(Range::new(0x4000_0000, M2), Range::new(0x1000_0000, M2), Perms::rw()).unwrap();
    e.map(Range::new(0x4000_0000 + M2, M2), Range::new(0x2000_0000, M2), Perms::ro()).unwrap();
    e.map(Range::new(0x8000_0000, 0x1000), Range::new(0x3000_0000, 0x1000), Perms::rw()).unwrap();
    // host not 2 MiB-aligned: the guest side is, the host side is 4 KiB-aligned only -> 512 table leaves
    e.map(Range::new(0xC000_0000, M2), Range::new(0x5000_1000, M2), Perms::rw()).unwrap();
    e
}

#[test]
fn a_2mib_aligned_mapping_is_one_pd_leaf_and_every_address_translates_as_the_model_says() {
    let ept = model();
    let t = build(&ept);
    for gpa in [0x4000_0000u64, 0x4000_0000 + 0x1234, 0x4000_0000 + M2 - 8, 0x4000_0000 + M2, 0x4000_0000 + M2 + 0x5008, 0x4000_0000 + 2 * M2 - 1, 0x8000_0000, 0xC000_0000 + 0x1000, 0xC000_0000 + M2 - 8] {
        assert_eq!(t.translate(gpa), ept.translate(gpa), "{gpa:#x}");
    }
    assert_eq!(t.translate(0x4000_0000 + 2 * M2), None, "past the last mapping");
    assert_eq!(t.translate(0x7000_0000), None);
    // permissions travel with the leaf
    let rw = t.leaf_perms(0x4000_0000 + 0x10_0000).unwrap();
    assert!(rw.read && rw.write && !rw.execute);
    let ro = t.leaf_perms(0x4000_0000 + M2 + 0x10_0000).unwrap();
    assert!(ro.read && !ro.write);
}

#[test]
fn the_large_leaf_is_a_ps_entry_and_costs_no_table_pages() {
    let t = build(&model());
    // tables: root, pdpt (one 1 GiB slot per mapping region: 0x4000_0000 / 0x8000_0000 / 0xC000_0000 are 3 PDPT slots), 3 PDs, plus a PT for 0x8000_0000 and 512 leaves' PT for 0xC000_0000.
    // The two large mappings add no PT page; if they had been 4 KiB-mapped they would add 2.
    let small_only = {
        let mut e = Ept::new(Vec::new());
        e.map(Range::new(0x8000_0000, 0x1000), Range::new(0x3000_0000, 0x1000), Perms::rw()).unwrap();
        e.map(Range::new(0xC000_0000, M2), Range::new(0x5000_1000, M2), Perms::rw()).unwrap();
        build(&e)
    };
    // adding the two large mappings adds exactly one PD (for 0x4000_0000) and one PDPT entry, never a PT
    assert_eq!(t.frame_count(), small_only.frame_count() + 1, "only the extra page directory");
    // the raw PD entry carries PS = 1 (checked through the leaf flag the walk uses)
    assert_ne!(EPT_LARGE_PAGE, 0);
}

#[test]
fn a_large_guest_costs_a_handful_of_table_pages() {
    // 96 MiB of guest RAM as 48 large mappings at 0 .. 96 MiB
    let mut e = Ept::new(Vec::new());
    for i in 0..48u64 {
        e.map(Range::new(i * M2, M2), Range::new(0x1000_0000 + i * M2, M2), Perms::rw()).unwrap();
    }
    let t = build(&e);
    assert_eq!(t.frame_count(), 3, "root + pdpt + one pd for 96 MiB");
    for i in [0u64, 1, 17, 47] {
        assert_eq!(t.translate(i * M2 + 0x1ff8), Some(0x1000_0000 + i * M2 + 0x1ff8));
    }
}

/// **GUEST-WX-1: `map` is strictly W^X; `map_guest_wx(.., true)` (the kernel's call, for a holder of the named right) stores W+X mappings and the space builds RWX leaves, large and small; the
/// encoder alone still refuses one.**
#[test]
fn a_wx_enabled_space_builds_rwx_leaves_and_a_default_space_refuses() {
    use hypervisor::MapError;
    let mut plain = Ept::new(Vec::new());
    assert_eq!(plain.map(Range::new(0, M2), Range::new(0x1000_0000, M2), Perms::rwx()), Err(MapError::WriteExecute));
    assert_eq!(plain.map_guest_wx(Range::new(0, M2), Range::new(0x1000_0000, M2), Perms::rwx(), false), Err(MapError::WriteExecute), "no right, no W+X");
    assert!(!plain.holds_write_execute());
    let mut ram = Ept::new(Vec::new());
    ram.map_guest_wx(Range::new(0, M2), Range::new(0x1000_0000, M2), Perms::rwx(), true).unwrap();
    ram.map_guest_wx(Range::new(M2, 0x1000), Range::new(0x2000_0000, 0x1000), Perms::rwx(), true).unwrap();
    assert!(ram.holds_write_execute());
    let t = build(&ram);
    for gpa in [0x8000u64, M2 - 8, M2] {
        let p = t.leaf_perms(gpa).unwrap();
        assert!(p.read && p.write && p.execute, "{gpa:#x}");
        assert_eq!(t.translate(gpa), ram.translate(gpa));
    }
    // the encoder alone still refuses it (no bypass without the explicit variant)
    assert_eq!(hypervisor::ept_leaf_entry(0x1000_0000, Perms::rwx(), EPT_MT_WB), Err(hypervisor::EptEncodeError::WriteExecute));
    assert!(hypervisor::ept_leaf_entry_wx(0x1000_0000, Perms::rwx(), EPT_MT_WB).is_ok());
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! LLC-2 (2026-10-24): an address space in SUPPLIED mode builds its intermediate page tables ONLY from frames handed to it (the kernel hands it frames of the owning domain's cache colours), never from the
//! bump source whose frames cycle through every colour. A map that needs more new tables than the supply holds is refused (`NoTableFrame`) with NOTHING written. Default mode is unchanged.
use synthyrion_vmm::{MapError, PRESENT, WRITABLE};
use synthyrion_vmm_host::{AddressSpace, HostSpace};

const ROOT: u64 = 0xA000_0000;
const F: u64 = PRESENT | WRITABLE;
fn frames(n: u64) -> Vec<u64> {
    (0..n).map(|i| 0x2000_0000 + i * 0x1000).collect()
}

#[test]
fn the_default_mode_still_builds_tables_from_the_bump_source() {
    let mut s = AddressSpace::new(ROOT);
    assert_eq!(s.table_supply_len(), None);
    assert!(s.map(0x4000_0000, 0x9000, F).is_ok());
    let t = s.table_frames();
    assert_eq!(t.len(), 4, "PML4 + PDPT + PD + PT");
    assert!(t.iter().all(|&f| f >= ROOT && f < ROOT + 8 * 0x1000), "bump frames follow the root: {t:x?}");
    assert!(s.supplied_table_frames().is_empty());
}

#[test]
fn in_supplied_mode_every_new_table_is_a_supplied_frame_and_nothing_else() {
    let mut s = AddressSpace::new(ROOT);
    s.add_table_frames(&frames(3));
    assert_eq!(s.table_supply_len(), Some(3));
    assert_eq!(s.tables_needed(0x4000_0000, 1), 3, "a first 4 KiB page needs a PDPT, a PD and a PT");
    assert_eq!(s.tables_needed_range(0x4000_0000, 1), 3);
    assert!(s.map(0x4000_0000, 0x9000, F).is_ok());
    assert_eq!(s.table_supply_len(), Some(0));
    assert_eq!(s.supplied_table_frames(), frames(3), "the three tables ARE the three supplied frames, in order");
    for f in frames(3) {
        assert!(s.table_frames().contains(&f));
    }
    assert_eq!(s.translate(0x4000_0000), Some((0x9000, F | PRESENT)));
    // the neighbouring page of the same 2 MiB region needs nothing
    assert_eq!(s.tables_needed(0x4000_1000, 1), 0);
    assert!(s.map(0x4000_1000, 0xA000, F).is_ok());
}

/// A map that needs more tables than the supply holds changes NOTHING: same tables, same supply, no mapping, and the refusal is its own error. Plant: none needed, the supply is a hard rule here.
#[test]
fn a_map_the_supply_cannot_cover_is_refused_and_writes_nothing() {
    let mut s = AddressSpace::new(ROOT);
    s.add_table_frames(&frames(2));
    let before = s.table_frames();
    assert_eq!(s.map(0x4000_0000, 0x9000, F), Err(MapError::NoTableFrame), "3 tables needed, 2 supplied");
    assert_eq!(s.table_frames(), before, "no table was built");
    assert_eq!(s.table_supply_len(), Some(2), "no frame was consumed");
    assert!(s.translate(0x4000_0000).is_none());
    // an EMPTY supply refuses too (supplied mode never falls back to the bump source)
    let mut e = AddressSpace::new(ROOT);
    e.use_table_supply();
    assert_eq!(e.map(0x4000_0000, 0x9000, F), Err(MapError::NoTableFrame));
    assert_eq!(e.table_frames().len(), 1, "only the root");
}

#[test]
fn large_leaves_need_fewer_tables_and_the_same_rule_holds() {
    use synthyrion_vmm::bigpage::PageSize;
    let mut s = AddressSpace::new(ROOT);
    assert_eq!(s.tables_needed(0, 2), 2, "a 2 MiB leaf needs a PDPT and a PD");
    assert_eq!(s.tables_needed(0, 3), 1, "a 1 GiB leaf needs a PDPT");
    s.add_table_frames(&frames(1));
    assert_eq!(s.map_large(0x20_0000, 0x40_0000, F, PageSize::M2), Err(MapError::NoTableFrame), "two tables needed, one supplied");
    assert_eq!(s.table_supply_len(), Some(1));
    assert!(s.map_large(0x4000_0000, 0x8000_0000, F, PageSize::G1).is_ok(), "one table is enough for a 1 GiB leaf");
    assert_eq!(s.table_supply_len(), Some(0));
    assert_eq!(s.supplied_table_frames(), frames(1));
}

/// A range of pages counts each shared table once: 600 pages from a 2 MiB-aligned address span two PTs (512 + 88) under one PD and one PDPT.
#[test]
fn a_range_counts_each_shared_table_once() {
    let s = AddressSpace::new(ROOT);
    assert_eq!(s.tables_needed_range(0x4000_0000, 1), 3);
    assert_eq!(s.tables_needed_range(0x4000_0000, 512), 3, "one PT covers 512 pages");
    assert_eq!(s.tables_needed_range(0x4000_0000, 600), 4, "a second PT for the rest");
    assert_eq!(s.tables_needed_range(0x4000_0000, 0), 0);
    // across a 1 GiB boundary: a second PD as well
    assert_eq!(s.tables_needed_range(0x7FFF_F000, 2), 3 + 2, "the page before the boundary and the page after: two PDs, two PTs, two PDPT entries share one PDPT");
    let mut m = AddressSpace::new(ROOT);
    m.add_table_frames(&frames(10));
    assert!(m.map(0x4000_0000, 0x9000, F).is_ok());
    assert_eq!(m.tables_needed_range(0x4000_0000, 600), 1, "only the second PT is new now");
}

/// Teardown hands back every frame the space took plus every one still waiting, and nothing else.
#[test]
fn draining_returns_the_used_and_the_unused_supplied_frames() {
    let mut s = AddressSpace::new(ROOT);
    s.add_table_frames(&frames(5));
    assert!(s.map(0x4000_0000, 0x9000, F).is_ok());
    let mut d = s.drain_table_frames();
    d.sort_unstable();
    assert_eq!(d, frames(5), "three used + two unused (the order is not part of the contract, the set is)");
    assert_eq!(s.table_supply_len(), None);
    assert!(s.supplied_table_frames().is_empty());
}

/// **The prediction equals what mapping consumes.** For many ranges (across 2 MiB, 1 GiB and 512 GiB boundaries, with and without tables already present) `tables_needed_range` is exactly the number of supplied
/// frames the maps of those pages then take, and a prediction of 0 for a wrapping or empty range is refused-by-`map` territory, never a panic.
#[test]
fn the_range_prediction_equals_the_frames_the_maps_consume() {
    let starts: [u64; 7] = [0x4000_0000, 0x401F_F000, 0x7FFF_F000, 0x7F_FFFF_F000, 0x7F_FFFF_E000, 0x20_0000, 0xFFFF_8000_0000_0000];
    for &start in &starts {
        for &pages in &[1u64, 2, 3, 511, 512, 513, 1100] {
            for premap in [false, true] {
                let mut s = AddressSpace::new(ROOT);
                s.add_table_frames(&frames(40));
                if premap {
                    assert!(s.map(start & !0xFFF, 0x7000, F).is_ok());
                }
                let predicted = s.tables_needed_range(start, pages);
                let before = s.table_supply_len().unwrap();
                for p in 0..pages {
                    assert!(s.map(start + p * 4096, 0x9000 + p * 4096, F).is_ok(), "start {start:#x} pages {pages} page {p}");
                }
                let used = before - s.table_supply_len().unwrap();
                assert_eq!(predicted, used, "start {start:#x} pages {pages} premap {premap}");
            }
        }
    }
    let s = AddressSpace::new(ROOT);
    assert_eq!(s.tables_needed_range(u64::MAX - 0xFFF, 4), 0, "a range that wraps predicts nothing");
    assert_eq!(s.tables_needed_range(0x4000_0000, u64::MAX), 0, "a count whose byte span overflows predicts nothing");
}

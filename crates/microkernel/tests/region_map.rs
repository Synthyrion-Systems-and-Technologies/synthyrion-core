// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! F29-MAP (map_of): refreshing the window's entry map allocates NOTHING and costs a counted loop. The old form (`map_of`: `iter().map(..).collect()` into a fresh `Vec`) allocated on every refresh; the
//! oracle below is that form, measured too, so a counter that cannot count would fail this test (RED on the old tree: `RegionMap` did not exist and the refresh was the allocating form).
use microkernel::{RegionMap, MAX_MEM_REGIONS};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const FRAME_ARENA_BASE: u64 = 0x1000_0000;
const FRAME_SIZE: u64 = 4096;

/// The old `Spaces::map_of`, kept as the oracle.
fn oracle(mem_map: &[(u64, u64, u64)]) -> Vec<(u64, u64, u64)> {
    mem_map.iter().map(|&(first, real, frames)| (FRAME_ARENA_BASE.saturating_add(first.saturating_mul(FRAME_SIZE)), real, frames.saturating_mul(FRAME_SIZE))).collect()
}

fn regions(n: usize) -> Vec<(u64, u64, u64)> {
    (0..n as u64).map(|i| (i * 100, 0x8000_0000 + i * 0x100_0000, 90 + i % 7)).collect()
}

#[test]
fn a_refresh_equals_the_old_collect_and_allocates_nothing() {
    let mut m = RegionMap::new();
    assert!(m.is_empty());
    for n in [0usize, 1, 3, 17, MAX_MEM_REGIONS] {
        let r = regions(n);
        let (ok, counts) = synthyrion_testalloc::measure(|| m.load(&r));
        assert!(ok, "{n} regions fit");
        assert_eq!(counts.allocs, 0, "refreshing the map for {n} regions allocated");
        assert_eq!(m.as_slice(), oracle(&r).as_slice(), "same rows as the old collect for {n} regions");
        assert_eq!(m.len(), n);
    }
    // the oracle (the old form) DOES allocate: the counter counts
    let r = regions(17);
    let (_, counts) = synthyrion_testalloc::measure(|| oracle(&r));
    assert!(counts.allocs >= 1, "the old collect allocates, so a zero above means something");
}

#[test]
fn a_region_list_past_the_room_is_refused_and_changes_nothing() {
    let mut m = RegionMap::new();
    assert!(m.load(&regions(5)));
    let before = m.as_slice().to_vec();
    assert!(!m.load(&regions(MAX_MEM_REGIONS + 1)), "one region too many is refused");
    assert_eq!(m.as_slice(), before.as_slice(), "a refused load changes nothing");
}

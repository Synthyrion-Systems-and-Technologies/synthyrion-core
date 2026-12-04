// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELF-HEAL fault injection on the page tables (L5-PREFREEZE-1): flip chosen bits in EVERY table of a real 4-level tree (PML4, PDPT, PD, PT and the
//! large-leaf levels), in every field class (entry word, its check word, the parity word, the parity's check word), and require that every flip is
//! caught, that a repairable one is repaired to the exact old tree, that an unrepairable one POISONS the space and refuses `map`, and that a bad entry
//! reads as ABSENT (fail closed), never as the corrupt value.
use synthyrion_kheal::Target;
use synthyrion_vmm::*;
use synthyrion_vmm_host::{AddressSpace, HostSpace};

/// A tree with 4 KiB pages, a 2 MiB leaf and a 1 GiB leaf, under three different PML4 slots.
fn tree() -> (AddressSpace, Vec<u64>) {
    let mut s = AddressSpace::new(0x10_0000);
    let mut probes = vec![];
    for k in 0..6u64 {
        let va = 0x40_0000 + k * 0x1000;
        s.map(va, 0x2000_0000 + k * 0x1000, PRESENT | WRITABLE | USER).unwrap();
        probes.push(va);
    }
    // another PT under another PD, another PDPT
    s.map(0x80_0000_0000, 0x3000_0000, PRESENT | USER).unwrap();
    probes.push(0x80_0000_0000);
    s.map_large(0x4000_0000, 0x1_0000_0000, PRESENT | WRITABLE, bigpage::PageSize::M2).unwrap();
    probes.push(0x4000_0000 + 0x1234);
    s.map_large(0x80_4000_0000, 0x2_0000_0000, PRESENT | WRITABLE, bigpage::PageSize::G1).unwrap();
    probes.push(0x80_4000_0000 + 0x77);
    (s, probes)
}

/// The entries flipped in every table: every index a probe's walk uses at any level, the first and the last entry, and a few spread ones. (The generic
/// table code is proven over every field class in synthyrion_kheal's own tests; this proves the page tables USE it on every path.)
fn entry_set(probes: &[u64]) -> Vec<usize> {
    let mut v: Vec<usize> = vec![0, 1, 255, 256, 300, 510, 511];
    for &p in probes {
        let (a, b, c, d) = indices(p);
        v.extend([a, b, c, d]);
    }
    v.sort_unstable();
    v.dedup();
    v
}

fn view(s: &AddressSpace, probes: &[u64]) -> (Vec<Option<(u64, u64)>>, Vec<(u64, u64, bigpage::PageSize, u64)>, Vec<u64>) {
    (probes.iter().map(|&v| s.translate(v)).collect(), leaf_maps(&s), s.leaf_frames())
}

#[test]
fn the_pristine_tree_has_a_clean_scrub_and_no_faults() {
    let (mut s, probes) = tree();
    let before = view(&s, &probes);
    assert!(before.0.iter().all(|t| t.is_some()), "every probe is mapped");
    assert_eq!(s.integrity(), IntegrityStats::default());
    let st = s.heal();
    assert_eq!((st.repaired, st.unrepairable), (0, 0));
    assert_eq!(st.checked as usize, s.scrub_slots());
    assert!(!s.is_poisoned() && !s.needs_heal());
    assert_eq!(view(&s, &probes), before);
}

/// THE TABLE: tables x field class x bit position. Every cell is a planted flip that must be caught and, being single, repaired to the exact tree.
#[test]
fn every_flip_in_every_table_and_field_class_is_caught_and_repaired() {
    let (pristine, probes) = tree();
    let want = view(&pristine, &probes);
    let frames = pristine.table_frames();
    assert!(frames.len() >= 7, "a tree deep enough to hold all levels: {} tables", frames.len());
    let mut cells = 0u64;
    let mut excluded = 0u64;
    let mut on_path_refused = 0u64;
    for &t in &frames {
        let mut classes = vec![];
        for &i in &entry_set(&probes) {
            for bit in 0..64u32 {
                classes.push((Target::Word(i), bit));
            }
            for bit in 0..32u32 {
                classes.push((Target::Sum(i), bit));
            }
        }
        for bit in 0..64u32 {
            classes.push((Target::Parity, bit));
        }
        for bit in 0..32u32 {
            classes.push((Target::ParitySum, bit));
        }
        for (target, bit) in classes {
            let mut s = pristine.clone();
            assert!(s.inject(t, target, bit));
            // bits the CPU writes itself (ACCESSED = 5, DIRTY = 6) are outside the check BY DESIGN
            let ad = matches!(target, Target::Word(_)) && (bit == 5 || bit == 6);
            if ad {
                excluded += 1;
                assert!(s.heal().repaired == 0 && !s.is_poisoned());
                continue;
            }
            // 1. fail closed on read: no probe may translate through a value that fails its check. A probe either reads exactly as before or is refused.
            let got = view(&s, &probes);
            for (k, g) in got.0.iter().enumerate() {
                if *g != want.0[k] {
                    assert!(g.is_none(), "table {t:#x} {target:?} bit {bit}: probe {k} translated to a DIFFERENT value {g:?}");
                    on_path_refused += 1;
                }
            }
            // 2. caught: a full scrub finds exactly one thing and repairs it
            let st = s.heal();
            assert_eq!((st.repaired, st.unrepairable), (1, 0), "table {t:#x} {target:?} bit {bit} not caught and repaired");
            assert!(!s.is_poisoned() && !s.needs_heal());
            // 3. repaired to the exact tree, and nothing left to find
            assert_eq!(view(&s, &probes), want, "table {t:#x} {target:?} bit {bit}: tree differs after repair");
            assert_eq!(s.heal().repaired, 0);
            assert_eq!(s.integrity().repaired, 1);
            cells += 1;
        }
    }
    // per table: |entries| x 64 entry bits (2 excluded per entry) + |entries| x 32 check bits + 64 + 32
    let n = entry_set(&probes).len() as u64;
    let per_table = n * 62 + n * 32 + 64 + 32;
    assert_eq!(cells, frames.len() as u64 * per_table);
    assert_eq!(excluded, frames.len() as u64 * n * 2);
    assert!(on_path_refused > 0, "no flip ever hit a mapped path: the probes do not exercise check-on-read");
    eprintln!("PT COVERAGE: {} tables, {cells} flips caught+repaired, {excluded} A/D bits excluded by design, {on_path_refused} on-path reads refused", frames.len());
}

/// A flip on the walk path makes the page read as ABSENT at once (check on read), before any scrub, and a scrub restores it.
#[test]
fn a_flipped_leaf_reads_as_absent_then_is_restored() {
    let (mut s, probes) = tree();
    let want = s.translate(probes[0]);
    // find the table holding the 4 KiB leaf of probes[0] by flipping and seeing which one makes the probe vanish
    let mut hit = None;
    for &t in &s.table_frames() {
        let mut c = s.clone();
        c.inject(t, Target::Word(((probes[0] >> 12) & 0x1FF) as usize), 12);
        if c.translate(probes[0]).is_none() {
            hit = Some(t);
        }
    }
    let t = hit.expect("the leaf table is found");
    s.inject(t, Target::Word(((probes[0] >> 12) & 0x1FF) as usize), 12);
    assert_eq!(s.translate(probes[0]), None, "a corrupt leaf must read as absent");
    assert!(!s.is_writable(probes[0]) && !s.is_executable(probes[0]), "and grant nothing");
    assert!(s.needs_heal());
    assert!(s.integrity().read_faults >= 1);
    s.heal();
    assert_eq!(s.translate(probes[0]), want);
    assert!(!s.needs_heal());
}

/// CONTAIN: two bad words in one table cannot be repaired. The space is poisoned, `map` is refused, the corrupt entries read as absent, the
/// counters say so, and nothing is repaired wrongly.
#[test]
fn an_unrepairable_table_poisons_the_space_and_refuses_map() {
    let (mut s, probes) = tree();
    let want = view(&s, &probes);
    let leaf_table = s.table_frames().into_iter().find(|&t| {
        let mut c = s.clone();
        c.inject(t, Target::Word(((probes[0] >> 12) & 0x1FF) as usize), 12);
        c.translate(probes[0]).is_none()
    });
    let t = leaf_table.unwrap();
    let i = ((probes[0] >> 12) & 0x1FF) as usize;
    s.inject(t, Target::Word(i), 12);
    s.inject(t, Target::Word((i + 100) % 512), 30);
    let st = s.heal();
    assert!(st.unrepairable >= 2, "both bad words are reported: {st:?}");
    assert!(s.is_poisoned());
    assert_eq!(s.integrity().contained, 1);
    assert_eq!(s.translate(probes[0]), None, "the corrupt entry is not trusted");
    assert_eq!(s.map(0x1_0000_0000, 0x5000, PRESENT), Err(MapError::Corrupt));
    assert_eq!(s.map(0x40_0000 + 0x1000 * 9, 0x5000, PRESENT), Err(MapError::Corrupt), "a poisoned space takes no more mappings");
    // entries elsewhere in the space are untouched by the failed repair
    let after = view(&s, &probes);
    for k in 1..probes.len() {
        if after.0[k].is_some() {
            assert_eq!(after.0[k], want.0[k]);
        }
    }
}

/// A map or unmap THROUGH a repairable flip repairs it first (a write never folds a flip into the parity).
#[test]
fn a_write_through_a_flipped_entry_repairs_it_first() {
    let (mut s, probes) = tree();
    let t = s
        .table_frames()
        .into_iter()
        .find(|&t| {
            let mut c = s.clone();
            c.inject(t, Target::Word(((probes[1] >> 12) & 0x1FF) as usize), 20);
            c.translate(probes[1]).is_none()
        })
        .unwrap();
    // flip a DIFFERENT entry of that table, then write a neighbour: the flipped entry must still repair to its old value
    let victim = ((probes[2] >> 12) & 0x1FF) as usize;
    let want2 = s.translate(probes[2]);
    s.inject(t, Target::Word(victim), 25);
    s.map(probes[1], 0x7000_0000, PRESENT).unwrap();
    assert!(!s.is_poisoned());
    assert_eq!(s.translate(probes[1]).map(|x| x.0), Some(0x7000_0000));
    s.heal();
    assert_eq!(s.translate(probes[2]), want2);
    assert!(s.integrity().repaired >= 1);
}

/// The budgeted scrubber over a space: one call checks at most its budget, successive calls cover every slot, and a flip in the LAST table is found.
#[test]
fn the_budgeted_scrub_covers_every_table_including_the_last() {
    let (pristine, probes) = tree();
    let want = view(&pristine, &probes);
    let frames = pristine.table_frames();
    let last = *frames.last().unwrap();
    for &t in &[frames[0], last] {
        let mut s = pristine.clone();
        s.inject(t, Target::Word(511), 40); // the last entry of the table
        let total = s.scrub_slots();
        let mut from = 0;
        let mut found = 0;
        while from < total {
            let r = s.scrub(from, 97);
            assert!(r.stats.checked <= 97);
            found += r.stats.repaired;
            from += 97;
        }
        assert_eq!(found, 1, "table {t:#x}: the flip in the last entry was not found by a full budgeted pass");
        assert_eq!(view(&s, &probes), want);
    }
}

/// Every leaf of the space, collected by the visitor (the space itself no longer hands out an allocating list).
fn leaf_maps(s: &AddressSpace) -> Vec<(u64, u64, bigpage::PageSize, u64)> {
    let mut v = Vec::new();
    s.for_each_leaf(&mut |a, b, c, d| v.push((a, b, c, d)));
    v
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DESTROY-HEAP-1 kind B (U-B3): the `_into` walks of a space (`leaf_frames_into`, `table_frames_into`, `drain_table_frames_with_pairs_into`) answer EXACTLY what the `Vec`-returning walks answer, and a sink that is too small
//! REFUSES by name (`false` / `None`) with the sink as it was and, for the drain, NOTHING unlinked.
//!
//! Plant `plant_framesink_cap_unchecked` (a full sink overwrites its last place instead of refusing) turns the refusal tests RED by name.
#![forbid(unsafe_code)]

use synthyrion_vmm::{FrameSink, PRESENT, WRITABLE};
use synthyrion_vmm_host::{AddressSpace, HostSpace};

const ROOT: u64 = 0xA000_0000;
const F: u64 = PRESENT | WRITABLE;

fn supply(n: u64) -> Vec<u64> {
    (0..n).map(|i| 0x2000_0000 + i * 0x1000).collect()
}

/// A space with a supply, mappings in several regions (three PTs, two PDs), a frame mapped at TWO addresses (the dedup case) and spare supply left over.
fn build() -> AddressSpace {
    let mut s = AddressSpace::new(ROOT);
    s.add_table_frames(&supply(14));
    let spots: [(u64, u64); 9] = [
        (0x4000_0000, 0x9000),
        (0x4000_1000, 0xB000),
        (0x4000_2000, 0xA000),
        (0x4020_0000, 0xD000),
        (0x4020_1000, 0xC000),
        (0x8000_0000, 0xF000),
        (0x8000_1000, 0xE000),
        (0x4000_3000, 0x9000), // the same frame as 0x4000_0000: listed once
        (0x8040_0000, 0x11000),
    ];
    for (v, p) in spots {
        assert!(s.map(v, p, F).is_ok(), "map {v:#x}");
    }
    s
}

fn into_vec(cap: usize, f: impl FnOnce(&mut FrameSink<'_>) -> bool) -> Option<Vec<u64>> {
    let mut buf = vec![0u64; cap];
    let mut n = 0usize;
    let ok = f(&mut FrameSink::new(&mut buf, &mut n));
    ok.then(|| buf[..n].to_vec())
}

#[test]
fn the_leaf_frames_into_a_sink_are_the_leaf_frames_of_the_vec_walk() {
    let s = build();
    let want = s.leaf_frames();
    assert_eq!(want.len(), 8, "nine mappings, one frame aliased: eight distinct leaf frames");
    assert_eq!(into_vec(64, |o| s.leaf_frames_into(o)), Some(want.clone()));
    // exactly the room needed is enough
    assert_eq!(into_vec(want.len(), |o| s.leaf_frames_into(o)), Some(want));
}

#[test]
fn the_table_frames_into_a_sink_are_the_table_frames_of_the_vec_walk() {
    let s = build();
    let want = s.table_frames();
    assert!(want.len() >= 8, "root + PDPT + two PDs + four PTs");
    assert_eq!(into_vec(64, |o| s.table_frames_into(o)), Some(want.clone()));
    assert_eq!(into_vec(want.len(), |o| s.table_frames_into(o)), Some(want));
}

#[test]
fn the_drained_frames_into_a_sink_are_the_drained_frames_of_the_vec_walk() {
    let mut a = build();
    let mut b = build();
    let (want, pairs) = a.drain_table_frames_with_pairs();
    assert!(!want.is_empty());
    let mut buf = vec![0u64; 64];
    let mut n = 0usize;
    let got_pairs = b.drain_table_frames_with_pairs_into(&mut FrameSink::new(&mut buf, &mut n));
    assert_eq!(got_pairs, Some(pairs));
    assert_eq!(&buf[..n], &want[..], "the same list in the same order");
    // the space is drained in both: nothing is on any chain now
    assert_eq!(b.table_supply_len(), a.table_supply_len());
    assert!(b.supplied_table_frames().is_empty());
}

#[test]
fn a_sink_one_place_short_refuses_the_leaf_walk_and_the_table_walk_with_the_sink_as_it_was() {
    let s = build();
    let leaves = s.leaf_frames().len();
    let tables = s.table_frames().len();
    // a sink that already holds two frames keeps them
    let mut buf = vec![7u64; leaves.saturating_add(2).saturating_sub(1)];
    let mut n = 2usize;
    assert!(!s.leaf_frames_into(&mut FrameSink::new(&mut buf, &mut n)), "one place short: refused");
    assert_eq!(n, 2, "the sink is as it was");
    assert_eq!(&buf[..2], &[7, 7]);
    let mut buf = vec![7u64; tables.saturating_add(2).saturating_sub(1)];
    let mut n = 2usize;
    assert!(!s.table_frames_into(&mut FrameSink::new(&mut buf, &mut n)));
    assert_eq!(n, 2);
    assert_eq!(&buf[..2], &[7, 7]);
}

#[test]
fn a_sink_too_small_for_the_drain_refuses_before_it_unlinks_anything() {
    let mut s = build();
    let mut twin = build();
    let (want, pairs) = twin.drain_table_frames_with_pairs();
    // one place short of the whole list: refused, by name
    let mut buf = vec![9u64; want.len().saturating_sub(1)];
    let mut n = 0usize;
    assert_eq!(s.drain_table_frames_with_pairs_into(&mut FrameSink::new(&mut buf, &mut n)), None, "refused");
    assert_eq!(n, 0, "the sink is as it was");
    // NOTHING was unlinked: the space still holds its chains, so a drain with room returns the whole list
    assert!(s.table_supply_len().is_some(), "the supply mode is untouched");
    let mut buf = vec![0u64; want.len()];
    let mut n = 0usize;
    assert_eq!(s.drain_table_frames_with_pairs_into(&mut FrameSink::new(&mut buf, &mut n)), Some(pairs));
    assert_eq!(&buf[..n], &want[..], "the refused attempt unlinked nothing: the drain that followed is whole");
}

/// A tree whose pre-dedup leaf list would not fit but whose DISTINCT frames do: the walk compacts once and carries on (a frame mapped at two addresses is one frame).
#[test]
fn the_leaf_walk_deduplicates_before_it_refuses() {
    let mut s = AddressSpace::new(ROOT);
    s.add_table_frames(&supply(6));
    for i in 0..6u64 {
        assert!(s.map(0x4000_0000 + i * 0x1000, 0x9000, F).is_ok());
    }
    assert!(s.map(0x4000_6000, 0xA000, F).is_ok());
    let want = s.leaf_frames();
    assert_eq!(want, vec![0x9000, 0xA000], "seven mappings, two distinct frames");
    assert_eq!(into_vec(2, |o| s.leaf_frames_into(o)), Some(want), "two places are enough for two distinct frames");
    assert_eq!(into_vec(1, |o| s.leaf_frames_into(o)), None, "one place is not");
}

/// F29-SYSCALL: `sort_dedup_from` sorts with a counted heap sort (not `slice::sort_unstable`): the result must equal the standard sort and dedup of the tail, for every length up to 40, for a seeded
/// pseudo-random 6,000-entry list with many duplicates, and for the already-sorted, reversed and all-equal lists; the entries before `from` are untouched.
#[test]
fn sort_dedup_from_equals_the_standard_sort_and_dedup() {
    fn run(prefix: &[u64], tail: &[u64]) {
        let mut buf = vec![0u64; prefix.len() + tail.len()];
        let mut n = 0usize;
        {
            let mut s = FrameSink::new(&mut buf, &mut n);
            for &f in prefix.iter().chain(tail.iter()) {
                assert!(s.push(f));
            }
            s.sort_dedup_from(prefix.len());
        }
        let mut want = tail.to_vec();
        want.sort_unstable();
        want.dedup();
        assert_eq!(n, prefix.len() + want.len(), "the length after the dedup");
        assert_eq!(&buf[..prefix.len()], prefix, "the entries before `from` are untouched");
        assert_eq!(&buf[prefix.len()..n], &want[..], "the tail is sorted ascending and deduplicated");
    }
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed >> 33
    };
    for len in 0..=40usize {
        let tail: Vec<u64> = (0..len).map(|_| next() % 17 * 4096).collect();
        run(&[], &tail);
        run(&[0xFFFF_F000, 0x1000], &tail);
    }
    let big: Vec<u64> = (0..6000).map(|_| next() % 2500 * 4096).collect();
    run(&[7 * 4096], &big);
    let sorted: Vec<u64> = (0..500u64).map(|i| i * 4096).collect();
    run(&[], &sorted);
    let rev: Vec<u64> = sorted.iter().rev().copied().collect();
    run(&[], &rev);
    run(&[], &vec![42 * 4096; 300]);
}

#[test]
fn the_table_count_refusal_is_unreachable_for_a_valid_tree_and_fails_closed_past_it() {
    let s = build();
    let want = s.leaf_frames();
    // tables below the root = the table frames minus the root: a valid tree opens exactly one page per table frame
    let tables = (s.table_frames().len() - 1) as u64;
    assert!(tables >= 7 && tables < synthyrion_vmm::LEAF_WALK_TABLES, "a valid tree opens far fewer than the ceiling");
    // (2) equivalence with the Vec walk, at the real ceiling and with exactly the pages needed: the same leaf list
    assert_eq!(into_vec(64, |o| s.leaf_frames_into_capped(o, synthyrion_vmm::LEAF_WALK_TABLES)), Some(want.clone()));
    assert_eq!(into_vec(64, |o| s.leaf_frames_into_capped(o, tables)), Some(want.clone()), "exactly the pages a valid tree has: not refused");
    // (1) one page fewer: REFUSED, the sink as it was (a prefilled entry stays, nothing of the walk is left in it), and the tree is read-only so it still walks the same
    let mut buf = vec![0u64; 64];
    let mut n = 0usize;
    let mut sink = FrameSink::new(&mut buf, &mut n);
    assert!(sink.push(0x77_000), "prefill");
    assert!(!s.leaf_frames_into_capped(&mut sink, tables - 1), "past the cap is refused");
    assert_eq!(sink.len(), 1, "the sink as it was");
    assert_eq!(buf[0], 0x77_000);
    assert_eq!(s.leaf_frames(), want, "nothing lost: the walk read only");
    assert_eq!(into_vec(64, |o| s.leaf_frames_into(o)), Some(want), "and the public walk still answers the same");
    // a cap above the ceiling is clamped to it, so the walk's cost bound holds whatever a caller passes
    assert_eq!(into_vec(64, |o| s.leaf_frames_into_capped(o, u64::MAX)).map(|v| v.len()), Some(8));
}

/// R14 (LEAF-PASSES-1): the compaction of a full sink happens BETWEEN passes of the walk, and the next pass resumes after the entries already taken. A mix of distinct and repeated frames walked into a sink that
/// holds only the distinct ones needs several passes; the answer is the same as the `Vec` walk's, whole (a pass that resumed one entry too late would lose a frame: plant `plant_leaf_skip_off_by_one`).
#[test]
fn the_leaf_walk_resumes_after_each_compaction_and_loses_no_frame() {
    let mut s = AddressSpace::new(ROOT);
    s.add_table_frames(&supply(6));
    // 30 mappings of a repeating pattern over FOUR distinct frames: a sink of five places fills at every fifth entry, so the walk compacts many times and every frame must survive them
    let frames = [0x9000u64, 0xA000, 0xB000, 0xC000];
    for i in 0..30u64 {
        assert!(s.map(0x4000_0000 + i * 0x1000, frames[(i % 4) as usize], F).is_ok());
    }
    let want = s.leaf_frames();
    assert_eq!(want, frames.to_vec(), "thirty mappings, four distinct frames");
    assert_eq!(into_vec(5, |o| s.leaf_frames_into(o)), Some(want.clone()), "five places hold four distinct frames: every one of them listed after the compactions");
    assert_eq!(into_vec(4, |o| s.leaf_frames_into(o)), None, "four places are full of distinct frames when the next entry comes: refused, as before");
    // a sink that is already part-way used keeps its first entries and the walk appends after them
    let mut buf = vec![0u64; 6];
    let mut n = 1usize;
    buf[0] = 0x1;
    assert!(s.leaf_frames_into(&mut FrameSink::new(&mut buf, &mut n)));
    assert_eq!(&buf[..n], &[vec![0x1], want].concat()[..], "the entry that was there stays, the frames follow it");
}

/// R14 (LEAF-PASSES-1): a tree that needs more compactions than `LEAF_WALK_PASSES` is REFUSED with the sink as it was (never a partial list called complete: plant `plant_leaf_passes_ignored`). With a sink of two
/// places and ONE frame mapped at many addresses, every pass takes the places that are free (one) and then compacts: it needs one pass per entry.
#[test]
fn a_walk_that_needs_more_passes_than_the_limit_is_refused_and_leaves_the_sink_alone() {
    let mut s = AddressSpace::new(ROOT);
    s.add_table_frames(&supply(6));
    let many = synthyrion_vmm::LEAF_WALK_PASSES + 6;
    for i in 0..many {
        assert!(s.map(0x4000_0000 + i * 0x1000, 0x9000, F).is_ok());
    }
    assert_eq!(s.leaf_frames(), vec![0x9000], "one frame, many addresses");
    let mut buf = vec![7u64; 2];
    let mut n = 0usize;
    assert!(!s.leaf_frames_into(&mut FrameSink::new(&mut buf, &mut n)), "more compactions than the limit: refused");
    assert_eq!(n, 0, "the sink is as it was");
    // just inside the limit it is answered whole
    let mut ok = AddressSpace::new(ROOT);
    ok.add_table_frames(&supply(6));
    for i in 0..(synthyrion_vmm::LEAF_WALK_PASSES - 2) {
        assert!(ok.map(0x4000_0000 + i * 0x1000, 0x9000, F).is_ok());
    }
    assert_eq!(into_vec(2, |o| ok.leaf_frames_into(o)), Some(vec![0x9000]), "inside the limit: answered");
}

/// LEAF-WALK-NO-REFUSAL-1: a tree of DISTINCT frames (every tree the kernel builds) is walked in ONE pass whatever the sink size that holds it, so the pass limit is a guard a legal tree never reaches.
#[test]
fn a_tree_of_distinct_frames_is_one_pass_and_is_never_near_the_pass_limit() {
    let mut s = AddressSpace::new(ROOT);
    s.add_table_frames(&supply(8));
    for i in 0..1000u64 {
        assert!(s.map(0x4000_0000 + i * 0x1000, 0x10_0000 + i * 0x1000, F).is_ok());
    }
    let want = s.leaf_frames();
    assert_eq!(want.len(), 1000);
    let mut buf = vec![0u64; 1000];
    let mut n = 0usize;
    let (ok, passes) = s.leaf_frames_into_counted(&mut FrameSink::new(&mut buf, &mut n), synthyrion_vmm::LEAF_WALK_TABLES);
    assert!(ok && passes == 1, "ok={ok} passes={passes}");
    assert_eq!(&buf[..n], &want[..]);
    assert!(passes < synthyrion_vmm::LEAF_WALK_PASSES);
}

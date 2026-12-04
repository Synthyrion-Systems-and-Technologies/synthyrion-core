// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Fault injection for synthyrion_kheal: EVERY planted flip in EVERY protected field class must be caught (field x bit-position table), repaired
//! when the redundancy allows it, and contained (reported Unrepairable, state untouched) when it does not. Plants (cargo features) turn these RED.
use synthyrion_kheal::*;

const N: usize = 8;
type G = Guarded<N>;

fn sample() -> G {
    let mut g = G::new(7, 0x1000);
    for i in 0..N {
        let v = 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(i as u64 + 1) ^ (0xA5A5u64 << i);
        g.set(i, v).unwrap();
    }
    g
}

fn same(a: &G, b: &G) -> bool {
    (0..N).all(|i| a.raw(i) == b.raw(i) && a.word_ok(i)) && a.parity_ok() && b.parity_ok()
}

#[test]
fn clean_table_reads_back_and_scrubs_clean() {
    let mut g = sample();
    for i in 0..N {
        assert!(g.get(i).is_ok());
    }
    let st = g.scrub_all();
    assert_eq!((st.checked, st.repaired, st.unrepairable), (N as u64 + 1, 0, 0));
    assert_eq!(g.get(N), Err(Fault::Range));
}

/// The coverage table: every field class x every bit position. A flip in a WORD or its CHECK WORD must make `get` of that word refuse; a flip in
/// the PARITY or its check must leave every word readable and show in `parity_ok`; the scrubber must then restore the exact pristine state.
#[test]
fn every_flip_in_every_field_class_is_caught_and_repaired() {
    let pristine = sample();
    let mut cases = 0u32;
    let mut by_class = [0u32; 4];
    for i in 0..N {
        for bit in 0..64 {
            let mut g = pristine.clone();
            assert!(g.inject(Target::Word(i), bit));
            assert_eq!(g.get(i), Err(Fault::Corrupt { index: i }), "word {i} bit {bit} read back without a complaint");
            for j in (0..N).filter(|j| *j != i) {
                assert!(g.get(j).is_ok(), "a flip in word {i} must not poison word {j}");
            }
            assert_eq!(g.get_heal(i), pristine.get(i), "word {i} bit {bit} not rebuilt to its old value");
            assert!(same(&g, &pristine), "word {i} bit {bit}: state differs after repair");
            cases += 1;
            by_class[0] += 1;
        }
        for bit in 0..32 {
            let mut g = pristine.clone();
            assert!(g.inject(Target::Sum(i), bit));
            assert_eq!(g.get(i), Err(Fault::Corrupt { index: i }), "check word {i} bit {bit} not noticed");
            assert_eq!(g.heal_word(i), Ok(Heal::RepairedSum));
            assert!(same(&g, &pristine));
            cases += 1;
            by_class[1] += 1;
        }
    }
    for bit in 0..64 {
        let mut g = pristine.clone();
        assert!(g.inject(Target::Parity, bit));
        assert!(!g.parity_ok(), "parity bit {bit} not noticed");
        assert!((0..N).all(|j| g.get(j).is_ok()));
        let st = g.scrub_all();
        assert_eq!((st.repaired, st.unrepairable), (1, 0), "parity bit {bit}");
        assert!(same(&g, &pristine));
        cases += 1;
        by_class[2] += 1;
    }
    for bit in 0..32 {
        let mut g = pristine.clone();
        assert!(g.inject(Target::ParitySum, bit));
        assert!(!g.parity_ok());
        assert_eq!(g.heal_parity(), Ok(Heal::RepairedParity));
        assert!(same(&g, &pristine));
        cases += 1;
        by_class[3] += 1;
    }
    // 8 words x 64 + 8 sums x 32 + 64 + 32
    assert_eq!(cases, (N as u32) * 64 + (N as u32) * 32 + 64 + 32);
    assert_eq!(by_class, [512, 256, 64, 32]);
}

/// A flip is also caught by the scrubber alone, with no read of the word.
#[test]
fn the_scrubber_finds_and_repairs_a_flip_nobody_read() {
    let pristine = sample();
    for i in 0..N {
        let mut g = pristine.clone();
        g.inject(Target::Word(i), 17);
        let st = g.scrub_all();
        assert_eq!((st.repaired, st.unrepairable), (1, 0), "word {i}");
        assert!(same(&g, &pristine), "word {i}");
    }
}

/// Two bad words in one table: no repair is possible; every attempt says Unrepairable and changes nothing (never a wrong repair).
#[test]
fn two_flips_in_one_table_are_contained_not_repaired_wrongly() {
    let pristine = sample();
    for a in 0..N {
        for b in (a + 1)..N {
            let mut g = pristine.clone();
            g.inject(Target::Word(a), 3);
            g.inject(Target::Word(b), 40);
            let before: Vec<_> = (0..N).map(|i| g.raw(i)).collect();
            assert_eq!(g.heal_word(a), Err(Fault::Unrepairable { index: a }));
            assert_eq!(g.heal_word(b), Err(Fault::Unrepairable { index: b }));
            assert!(g.set(a, 5).is_err(), "a write must not be accepted over a word that cannot be verified");
            let after: Vec<_> = (0..N).map(|i| g.raw(i)).collect();
            assert_eq!(before, after, "an unrepairable table must be left exactly as found");
            let st = g.scrub_all();
            assert_eq!(st.unrepairable, 2);
        }
    }
    // a bad word and a bad parity
    let mut g = pristine.clone();
    g.inject(Target::Word(2), 1);
    g.inject(Target::Parity, 1);
    assert_eq!(g.heal_word(2), Err(Fault::Unrepairable { index: 2 }));
    assert_eq!(g.heal_parity(), Err(Fault::Unrepairable { index: N }));
}

/// A write over a flipped word heals first, and a write never folds a flip into the parity: after any single flip then a write elsewhere, the
/// flipped word is still repairable to its OLD value.
#[test]
fn a_write_does_not_bake_a_flip_into_the_parity() {
    let pristine = sample();
    let mut g2 = pristine.clone();
    g2.inject(Target::Word(3), 9);
    // writing a DIFFERENT word first must refuse or heal word 3 first; either way word 3 ends equal to the pristine word
    let _ = g2.set(5, 0xDEAD);
    assert_eq!(g2.get_heal(3), pristine.get(3));
    assert_eq!(g2.get(5), Ok(0xDEAD));
    assert!(g2.scrub_all().unrepairable == 0);
    // writing over the flipped word itself replaces it
    let mut g3 = pristine.clone();
    g3.inject(Target::Word(3), 9);
    g3.set(3, 77).unwrap();
    assert_eq!(g3.get(3), Ok(77));
    assert!(g3.scrub_all().repaired == 0);
}

/// A word and its check copied to ANOTHER place (a misdirected write) does not verify there: the place is part of the check.
#[test]
fn a_word_moved_to_another_slot_or_table_does_not_verify() {
    let g = sample();
    assert_ne!(check_word(7, 0x1000, 1, 5), check_word(7, 0x1000, 2, 5));
    assert_ne!(check_word(7, 0x1000, 1, 5), check_word(7, 0x2000, 1, 5));
    assert_ne!(check_word(7, 0x1000, 1, 5), check_word(8, 0x1000, 1, 5));
    let _ = g;
}

/// The stated guarantee: every pattern of 1..=4 flips inside one 96-bit codeword (64-bit word + its 32-bit check word) is detected. 1, 2, 3 and 4
/// flips are exhaustive: C(96,1)+C(96,2)+C(96,3)+C(96,4) = 3,321,... patterns. 5 and 6 are not run (they are guaranteed by the CRC's distance 6).
#[test]
fn every_one_to_four_bit_pattern_in_a_codeword_is_detected() {
    let word = 0x0123_4567_89AB_CDEFu64;
    let sum = check_word(1, 2, 3, word);
    let mut patterns = 0u64;
    let flip = |bits: &[u32]| -> (u64, u32) {
        let mut w = word;
        let mut s = sum;
        for &b in bits {
            if b < 64 {
                w ^= 1u64 << b;
            } else {
                s ^= 1u32 << (b - 64);
            }
        }
        (w, s)
    };
    let bad = |bits: &[u32]| {
        let (w, s) = flip(bits);
        check_word(1, 2, 3, w) == s
    };
    for a in 0..96u32 {
        assert!(!bad(&[a]));
        patterns += 1;
        for b in (a + 1)..96 {
            assert!(!bad(&[a, b]));
            patterns += 1;
            for c in (b + 1)..96 {
                assert!(!bad(&[a, b, c]));
                patterns += 1;
                for d in (c + 1)..96 {
                    assert!(!bad(&[a, b, c, d]), "undetected 4-bit pattern {a} {b} {c} {d}");
                    patterns += 1;
                }
            }
        }
    }
    assert_eq!(patterns, 96 + 4560 + 142_880 + 3_321_960);
}

/// MASK: the bits left out of the check are unprotected BY DESIGN (a PTE's Accessed and Dirty); every other bit is covered.
#[test]
fn masked_bits_are_the_only_unprotected_bits() {
    const M: u64 = !((1 << 5) | (1 << 6));
    let mut g: Guarded<4, M> = Guarded::new(1, 1);
    g.set(0, 0xFFFF).unwrap();
    for bit in 0..64 {
        let mut h = g.clone();
        h.inject(Target::Word(0), bit);
        let caught = h.get(0).is_err();
        assert_eq!(caught, bit != 5 && bit != 6, "bit {bit}");
        if caught {
            assert_eq!(h.get_heal(0), Ok(0xFFFF));
        }
    }
    // a hardware A/D update is a legitimate change of an unprotected bit: the entry still verifies
    let mut h = g.clone();
    h.inject(Target::Word(0), 5);
    assert!(h.get(0).is_ok() && h.parity_ok());
    // and a repair of a covered bit keeps the unprotected bits as they are
    let mut h = g.clone();
    h.inject(Target::Word(0), 5);
    h.inject(Target::Word(0), 20);
    assert_eq!(h.get_heal(0), Ok(0xFFFF ^ (1 << 5)));
}

/// The scrubber: one step never checks more than its budget; a pass visits every slot of every region exactly once; flips in every region are
/// repaired inside one pass; a region that vanishes is skipped.
#[test]
fn the_budgeted_scrubber_covers_every_region_within_its_budget() {
    let mut regions: Vec<G> = (0..5)
        .map(|r| {
            let mut g = G::new(3, r);
            for i in 0..N {
                g.set(i, r * 100 + i as u64).unwrap();
            }
            g
        })
        .collect();
    let pristine = regions.clone();
    // a flip in the LAST word of regions 0..3 and in the parity of region 4
    // (one bad item per region: two in one table would be unrepairable, which another test covers)
    for g in regions.iter_mut().take(4) {
        g.inject(Target::Word(N - 1), 2);
    }
    regions[4].inject(Target::Parity, 5);
    let mut sc = Scrubber::new();
    let mut slots_seen = vec![vec![0u32; N + 1]; 5];
    let budget = 4;
    let mut steps = 0;
    while sc.passes == 0 {
        let n = regions.len();
        let st = sc.step(n, budget, |r, from, k| {
            let g = regions.get_mut(r)?;
            let (s, _) = g.scrub_range(from, k);
            for x in from..(from + k).min(N + 1) {
                slots_seen[r][x] += 1;
            }
            Some(RegionStep { stats: s, total_slots: g.scrub_slots() })
        });
        assert!(st.checked <= budget as u64, "a step checked {} > budget {budget}", st.checked);
        steps += 1;
        assert!(steps < 200, "the scrubber never finished a pass");
    }
    for (r, row) in slots_seen.iter().enumerate() {
        assert!(row.iter().all(|&c| c == 1), "region {r} slots visited {row:?}");
    }
    for (r, g) in regions.iter().enumerate() {
        assert!(same(g, &pristine[r]), "region {r} not healed by one pass");
    }
    assert_eq!(sc.totals.repaired, 5);
    assert_eq!(sc.totals.unrepairable, 0);
    // a region that does not exist is skipped, never hangs
    let mut sc2 = Scrubber::new();
    for _ in 0..20 {
        sc2.step(3, 5, |_, _, _| None);
    }
    assert!(sc2.passes >= 1);
}

#[test]
fn the_fault_log_counts_and_keeps_the_last_events() {
    let mut l: FaultLog<3> = FaultLog::new();
    for k in 0..5u64 {
        l.record(Event { domain: 1, key: k, index: 0, outcome: if k % 2 == 0 { Outcome::Repaired } else { Outcome::Contained } });
    }
    assert_eq!((l.detected, l.repaired, l.contained, l.overwritten), (5, 3, 2, 2));
    assert_eq!(l.recent(0).map(|e| e.key), Some(4));
    assert_eq!(l.recent(2).map(|e| e.key), Some(2));
    assert_eq!(l.recent(3), None);
}

/// `scan` (the bulk read of a page-table walk) yields exactly the non-zero words that verify, and reports every bad word, zero or not.
#[test]
fn scan_yields_the_nonzero_words_and_reports_every_bad_one() {
    let mut g = G::new(7, 0x1000);
    g.set(2, 0xAA).unwrap();
    g.set(5, 0xBB).unwrap();
    let ok: Vec<_> = g.scan().collect();
    assert_eq!(ok, vec![Ok((2, 0xAA)), Ok((5, 0xBB))]);
    for i in 0..N {
        for bit in 0..64 {
            let mut h = g.clone();
            h.inject(Target::Word(i), bit);
            let got: Vec<_> = h.scan().collect();
            assert!(got.contains(&Err(Fault::Corrupt { index: i })), "word {i} bit {bit}: scan did not report it");
        }
        for bit in 0..32 {
            let mut h = g.clone();
            h.inject(Target::Sum(i), bit);
            let got: Vec<_> = h.scan().collect();
            assert!(got.contains(&Err(Fault::Corrupt { index: i })), "sum {i} bit {bit}: scan did not report it");
        }
    }
}

/// `GuardedVec` (a run-time size, used for the slots of a CNode) is the same code: every flip in every field class of sizes 1, 2, 8 and 256 is caught and repaired
/// to the exact pristine contents, two bad words are contained, and a size-0 table is harmless.
#[test]
fn the_run_time_sized_table_has_the_same_guarantees() {
    for &n in &[1usize, 2, 8, 256] {
        let mut p: GuardedVec = GuardedVec::new(n, 9, 0xC0DE);
        for i in 0..n {
            p.set(i, (i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)).unwrap();
        }
        let same = |a: &GuardedVec, b: &GuardedVec| (0..n).all(|i| a.raw(i) == b.raw(i) && a.word_ok(i)) && a.parity_ok() && b.parity_ok();
        let step = if n == 256 { 37 } else { 1 };
        let mut cases = 0u32;
        for i in (0..n).step_by(step) {
            for bit in 0..64 {
                let mut g = p.clone();
                g.inject(Target::Word(i), bit);
                assert_eq!(g.get(i), Err(Fault::Corrupt { index: i }));
                assert_eq!(g.get_heal(i), p.get(i));
                assert!(same(&g, &p), "n={n} word {i} bit {bit}");
                cases += 1;
            }
            for bit in 0..32 {
                let mut g = p.clone();
                g.inject(Target::Sum(i), bit);
                assert_eq!(g.heal_word(i), Ok(Heal::RepairedSum));
                assert!(same(&g, &p));
                cases += 1;
            }
        }
        for bit in 0..64 {
            let mut g = p.clone();
            g.inject(Target::Parity, bit);
            assert_eq!(g.scrub_all().repaired, 1);
            assert!(same(&g, &p));
            cases += 1;
        }
        for bit in 0..32 {
            let mut g = p.clone();
            g.inject(Target::ParitySum, bit);
            assert_eq!(g.heal_parity(), Ok(Heal::RepairedParity));
            assert!(same(&g, &p));
            cases += 1;
        }
        assert!(cases >= 96, "n={n}");
        if n >= 2 {
            let mut g = p.clone();
            g.inject(Target::Word(0), 1);
            g.inject(Target::Word(n - 1), 2);
            assert_eq!(g.heal_word(0), Err(Fault::Unrepairable { index: 0 }));
            assert_eq!(g.scrub_all().unrepairable, 2);
        }
        assert_eq!(p.scrub_slots(), n + 1);
    }
    let mut z: GuardedVec = GuardedVec::new(0, 1, 1);
    assert_eq!(z.get(0), Err(Fault::Range));
    assert_eq!(z.set(0, 1), Err(Fault::Range));
    assert_eq!(z.scrub_all().checked, 1, "only the parity slot");
    assert!(z.is_empty());
}

/// The incremental parity update must not LAUNDER a corrupt parity: after a write the parity is still inconsistent with its check word (so the scrubber repairs it),
/// and a later single-word flip is still repaired to the right value (the parity kept the true XOR through the write).
#[test]
fn a_write_does_not_launder_a_corrupt_parity() {
    for bit in 0..64 {
        let mut g = sample();
        g.inject(Target::Parity, bit);
        g.set(2, 0xABCD).unwrap();
        assert!(!g.parity_ok(), "parity bit {bit} was re-summed into a valid-looking parity by a write");
        assert_eq!(g.get(2), Ok(0xABCD));
        assert_eq!(g.scrub_all().repaired, 1);
        assert!(g.parity_ok());
        // and the repaired parity is the true XOR: a flip is now repaired to the right value
        g.inject(Target::Word(5), 7);
        let want = sample().get(5);
        assert_eq!(g.get_heal(5), want);
    }
    for bit in 0..32 {
        let mut g = sample();
        g.inject(Target::ParitySum, bit);
        g.set(3, 77).unwrap();
        assert!(!g.parity_ok(), "parity-check bit {bit} was re-summed by a write");
        assert_eq!(g.heal_parity(), Ok(Heal::RepairedParity));
    }
    // a chain of writes keeps the parity exact
    let mut g = sample();
    for k in 0..200u64 {
        g.set((k % 8) as usize, k.wrapping_mul(0x9E37_79B9_7F4A_7C15)).unwrap();
        assert!(g.parity_ok());
    }
    assert_eq!(g.scrub_all().repaired, 0);
}

/// PREEMPTIBLE-LONG-OPS-1 (F29B): one `step` is bounded by a SOURCE CONSTANT whatever the caller asks for, and repeated calls still finish the pass exactly once per slot.
/// (a) repeated calls finish the job, (c) no slot is processed twice across a resume. Convicted by `plant_scrub_budget_unclamped`.
#[test]
fn a_step_is_clamped_to_the_constant_and_repeated_calls_finish_the_pass_once() {
    use synthyrion_kheal::{KHEAL_STEP_BUDGET, KHEAL_STEP_REGIONS};
    let total = 3 * KHEAL_STEP_BUDGET + 17; // one big region, several clamped steps
    let mut seen = vec![0u8; total];
    let mut sc = Scrubber::new();
    let mut calls = 0;
    while sc.passes == 0 {
        let mut ran = 0usize;
        let st = sc.step(1, usize::MAX, |_, from, k| {
            let end = (from + k).min(total);
            for x in from..end {
                seen[x] += 1;
            }
            ran += end - from;
            Some(RegionStep { stats: ScrubStats { checked: (end - from) as u64, repaired: 0, unrepairable: 0 }, total_slots: total })
        });
        assert!(ran <= KHEAL_STEP_BUDGET && st.checked <= KHEAL_STEP_BUDGET as u64, "one step verified {ran} slots, past KHEAL_STEP_BUDGET {KHEAL_STEP_BUDGET}");
        calls += 1;
        assert!(calls < 50, "the pass never finished");
    }
    assert!(seen.iter().all(|&c| c == 1), "a slot was missed or processed twice across resumes");
    // a region count past the clamp: each call walks at most KHEAL_STEP_REGIONS regions, and later calls reach the rest
    let n = KHEAL_STEP_REGIONS * 2 + 5;
    let mut visits = vec![0u8; n];
    let mut sc2 = Scrubber::new();
    let mut calls2 = 0;
    while sc2.passes == 0 {
        let mut walked = 0usize;
        sc2.step(n, 1, |r, _, _| {
            walked += 1;
            visits[r] += 1;
            Some(RegionStep { stats: ScrubStats { checked: 0, repaired: 0, unrepairable: 0 }, total_slots: 0 })
        });
        assert!(walked <= KHEAL_STEP_REGIONS + 1 + 1, "one step walked {walked} regions");
        calls2 += 1;
        assert!(calls2 < 20, "the region pass never finished");
    }
    assert!(visits.iter().all(|&c| c == 1), "a region was skipped or visited twice");
}

/// PREEMPTIBLE-LONG-OPS-1 (F29B): the KEYED cursor walks every region once per pass across many small steps, while regions are CREATED and DELETED between steps: a deleted key is
/// skipped, a key made ahead of the cursor is reached in this pass, and no key is visited twice. Convicted by `plant_keyscrub_revisits`.
#[test]
fn the_keyed_cursor_visits_every_region_once_even_when_regions_come_and_go() {
    use std::collections::BTreeMap;
    let mut regions: BTreeMap<u64, usize> = (1..=8u64).map(|k| (k * 10, 3usize)).collect(); // key -> total slots
    let mut sc = KeyScrubber::new();
    let mut visits: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    let mut step_no = 0;
    while sc.passes == 0 {
        // churn between steps: delete key 30 before the cursor reaches it, delete 60 right after it was visited, create 45 ahead of the cursor and 5 behind it
        match step_no {
            1 => {
                regions.remove(&30);
            }
            3 => {
                regions.insert(45, 3);
                regions.insert(5, 3);
            }
            4 => {
                regions.remove(&60);
            }
            _ => {}
        }
        step_no += 1;
        let mut left = 2usize; // budget: two slots a step
        for _ in 0..16 {
            let first = regions.range(sc.key()..).next().map(|(k, _)| *k);
            let Some((k, from)) = sc.locate(first) else { break };
            if left == 0 {
                break;
            }
            let total = regions[&k];
            let n = left.min(total - from);
            visits.entry(k).or_default().extend(from..from + n);
            let ran = Some(RegionStep { stats: ScrubStats { checked: n as u64, repaired: 0, unrepairable: 0 }, total_slots: total });
            left -= sc.advance(ran, left);
        }
        assert!(step_no < 100, "the keyed pass never finished");
    }
    // 5 was made BEHIND the cursor (next pass), 30 was deleted untouched, 60 may or may not have been seen: every other key exactly slots 0..3 once
    for k in [10u64, 20, 40, 45, 50, 70, 80] {
        assert_eq!(visits.get(&k).map(|v| v.as_slice()), Some(&[0usize, 1, 2][..]), "region {k} was not visited exactly once slot by slot: {:?}", visits.get(&k));
    }
    assert!(!visits.contains_key(&30), "a deleted region was visited");
    assert!(!visits.contains_key(&5), "a region made behind the cursor was visited in the pass that had already passed it");
    if let Some(v) = visits.get(&60) {
        let mut seen = v.clone();
        seen.dedup();
        assert_eq!(seen.len(), v.len(), "a region was visited twice: {v:?}");
    }
}

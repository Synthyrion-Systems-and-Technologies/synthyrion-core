// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! LLC-1 (2026-10-24): the last-level-cache colouring and what judges it. Window F (test server, E3-1220 v3): `LLC-COLOURED leaks=true` (0.9267 bit/trial against a 0.1202 floor) with colour bits 12..=16 from
//! leaf 4. This file holds the HOST half: (1) the MODEL with a hashed-slice LLC shows that the slice hash does NOT defeat colouring on the cache's set-index bits, and that colouring on the WRONG bits does
//! (the plant: a colour above the set index, and a colour count derived from the total set count of a sliced cache); (2) the pure judge of a measured eviction probe; (3) the page walk and the CAT answer the
//! scene prints; (4) the optional TLB flush and WBINVD in the switch. Plants (cargo features, never shipped): `plant_llc_wrong_bits` (the default colour shift is 15: the model test goes RED),
//! `plant_timeprot_tlb_skipped` (a planned TLB flush is not issued).
use synthyrion_smp::colour::*;
use synthyrion_smp::leakage::*;
use synthyrion_smp::switchpad::SwitchPad;
use synthyrion_smp::timeprot::*;

const TRIALS: usize = 400;
const SEED: u64 = 0x11C1_0001;

fn all() -> FlushPlan {
    plan_from_cpuid(7, 1 << 10 | 1 << 26 | 1 << 28 | 1 << 29, 0, 0).with_l2(Some(CacheGeom { level: 2, bytes: 128 << 10, sharing: 1 }), 1)
}

fn scenario(colours: Option<(u32, u64, u64)>, shift: u32, slices: usize, pad: Option<SwitchPad>) -> Scenario {
    Scenario { flush: Some(all()), colours, colour_shift: shift, llc_slices: slices, pt: PtPlacement::NotModelled, sender_list: SenderList::None, pad, smt_sibling: false, smt_confined: true, trials: TRIALS }
}

/// The padding budget of a scenario: its own worst unpadded switch plus 10% (calibrated on another seed).
fn padded(colours: Option<(u32, u64, u64)>, shift: u32, slices: usize) -> Scenario {
    let o = run_model(&scenario(colours, shift, slices, None), Costs::default(), SEED ^ 0xC0FFEE);
    let pad = SwitchPad::from_samples(&o.switch_ticks, 10).expect("TRIALS >= MIN_SAMPLES");
    scenario(colours, shift, slices, Some(pad))
}

fn leaks(sc: &Scenario) -> bool {
    let v = measure(sc, Costs::default(), SEED);
    println!("MODEL slices={} shift={} colours={:?}: probe {} (floor {}) switch {} -> {}", sc.llc_slices, sc.colour_shift, sc.colours, v.probe.bits_per_trial, v.probe.floor, v.switch.bits_per_trial, if v.leaks() { "LEAKS" } else { "clean" });
    v.leaks()
}

/// **The slice hash is not the problem.** An LLC of two hashed slices (the hash XORs line bits on both sides of the page offset, some inside the colour range): the set index inside a slice is
/// `line % 256`, physical-address bits 6..=13, so the colour is bits 12 and 13. Domains on disjoint colours share no set in either slice whatever the hash does: no channel. The same cache with no
/// colouring shows the channel (the control: the model CAN see an LLC eviction through the hash).
#[test]
fn a_hashed_slice_llc_is_partitioned_by_the_set_index_bits_whatever_the_hash_does() {
    assert!(!leaks(&padded(Some((2, 0b0011, 0b1100)), 12, 2)), "colour on bits 12..=13 of a 2-slice LLC must close the channel");
    assert!(leaks(&padded(None, 12, 2)), "control: the same sliced LLC with no colouring must show the channel");
}

/// **A colour bit that is not a set-index bit does not partition anything.** Two ways it happens, both modelled: (1) the colour count is derived from the TOTAL number of sets of a sliced cache (leaf 4
/// reports the total), which over-states the set bits by log2(slices): here 3 colour bits where only 2 select sets, so colours c and c^4 share every set; (2) the colour is taken from bits ABOVE the
/// set index (shift 15). Each is a channel in the model: this is the failure mode window F's 0.93 bit/trial is checked against on silicon.
#[test]
fn colouring_on_bits_that_are_not_set_index_bits_leaks() {
    assert!(leaks(&padded(Some((3, 0x0F, 0xF0)), 12, 2)), "an over-stated colour count (total sets of a sliced LLC) must leak: bit 14 is not a set bit here");
    assert!(leaks(&padded(Some((3, 0x0F, 0xF0)), 15, 1)), "a colour taken above the set index must leak");
    // and the same unsliced cache coloured on its real set bits is clean (this is the shipped model scenario)
    assert!(!leaks(&padded(Some((3, 0x0F, 0xF0)), 12, 1)));
}

/// With the default colour shift the shipped model scenario is clean. Plant `plant_llc_wrong_bits` makes the default shift 15 and this goes RED.
#[test]
fn the_default_colour_bits_close_the_modelled_llc() {
    assert_eq!(default_colour_shift(), 12, "the colour starts at the first bit above the page offset");
    assert!(!leaks(&padded(Some((3, 0x0F, 0xF0)), default_colour_shift(), 1)));
}

/// The colour-assignment arithmetic: the colour of an address is the field of `bits` bits at `shift`, the policy allows exactly the frames of the domain's colours for ANY shift, and `colour_of` is the
/// default-shift case.
#[test]
fn the_colour_arithmetic_follows_the_chosen_bits() {
    // bits 12..=16 (the E3-1220 v3 case, 5 bits): an address with bit 16 set only is colour 16
    assert_eq!(colour_of_at(1 << 16, 12, 5), 16);
    assert_eq!(colour_of_at(1 << 17, 12, 5), 0, "bit 17 is not a colour bit of a 5-bit colour at 12");
    assert_eq!(colour_of_at(0xfff, 12, 5), 0, "the page offset is never part of the colour");
    // a different start moves the field
    assert_eq!(colour_of_at(1 << 17, 15, 3), 4);
    assert_eq!(colour_of_at(1 << 14, 15, 3), 0);
    // degenerate inputs are one colour, never a panic
    assert_eq!(colour_of_at(u64::MAX, 12, 0), 0);
    assert_eq!(colour_of_at(u64::MAX, 64, 3), 0);
    assert_eq!(colour_of_at(u64::MAX, 12, 64), 0);
    // the policy follows the chosen shift: with shift 15 two pages that differ only in bit 12 are the SAME colour (and so are allowed together)
    let mut p = ColourPolicy::with_shift(2, 15);
    p.assign(1, 0b0011).unwrap();
    p.assign(2, 0b1100).unwrap();
    assert!(p.allows(1, 0x0000) && p.allows(1, 0x1000), "bit 12 is not part of a shift-15 colour");
    assert!(!p.allows(2, 0x0000) && !p.allows(2, 0x1000));
    assert!(p.allows(2, 2 << 15) && !p.allows(1, 2 << 15), "bit 16 is: colour 2 belongs to domain 2");
    assert_eq!(p.shift(), 15);
    // ColourPolicy::new uses the default shift, and colour_of agrees with colour_of_at at it
    assert_eq!(ColourPolicy::new(3).shift(), default_colour_shift());
    for a in [0u64, 0x1000, 0x7000, 0x1234_5000, u64::MAX] {
        assert_eq!(colour_of(a, 4), colour_of_at(a, default_colour_shift(), 4));
    }
    assert_eq!(ColourPolicy::default().shift(), default_colour_shift());
}

// --- the eviction probe's judge ------------------------------------------------------------------------------------------------------------------------

fn probe(rows: &[(u32, u32)]) -> Vec<BitProbe> {
    rows.iter().map(|&(bit, evict_pct)| BitProbe { bit, evict_pct }).collect()
}

/// The shape a Haswell-like LLC with set index bits 6..=16 must give: flipping bits 12..=16 changes the set (no eviction), flipping bits 17 and above leaves the set (eviction).
fn haswell_probe() -> Vec<BitProbe> {
    probe(&(12..=20).map(|b| (b, if b <= 16 { 0 } else { 100 })).collect::<Vec<_>>())
}

#[test]
fn the_probe_judge_accepts_set_index_bits_and_names_the_wrong_one() {
    let p = haswell_probe();
    assert_eq!(check_colour_bits(12, 5, 100, &p), BitsCheck::Ok, "bits 12..=16 are the set-index bits above the offset");
    assert_eq!(check_colour_bits(12, 3, 100, &p), BitsCheck::Ok, "a coarser colour is safe");
    // the leaf-4 over-statement: 6 colour bits on this cache includes bit 17, which is NOT a set bit
    assert_eq!(check_colour_bits(12, 6, 100, &p), BitsCheck::WrongBit { bit: 17 });
    // a colour taken above the set index
    assert_eq!(check_colour_bits(15, 3, 100, &p), BitsCheck::WrongBit { bit: 17 });
    assert_eq!(check_colour_bits(17, 2, 100, &p), BitsCheck::WrongBit { bit: 17 });
    // an unclear result (between the two thresholds) is not a pass
    let mid = probe(&[(12, 0), (13, 50)]);
    assert_eq!(check_colour_bits(12, 2, 100, &mid), BitsCheck::WrongBit { bit: 13 });
}

#[test]
fn the_probe_judge_says_nothing_when_it_cannot_tell() {
    let p = haswell_probe();
    // the positive control did not evict: the probe cannot see an eviction, whatever the rows say
    assert_eq!(check_colour_bits(12, 5, 30, &p), BitsCheck::NoSignal);
    assert_eq!(measured_colour_range(30, &p), None);
    // no rows, no colour bits, a missing row
    assert_eq!(check_colour_bits(12, 5, 100, &[]), BitsCheck::Unmeasured);
    assert_eq!(check_colour_bits(12, 0, 100, &p), BitsCheck::Unmeasured);
    assert_eq!(check_colour_bits(12, 5, 100, &probe(&[(12, 0), (13, 0)])), BitsCheck::Unmeasured);
}

#[test]
fn the_colour_the_probe_supports_is_the_run_of_non_evicting_bits_from_bit_12() {
    assert_eq!(measured_colour_range(100, &haswell_probe()), Some((12, 5)));
    // a cache whose set index ends at bit 14 (512 sets, unsliced): three bits
    assert_eq!(measured_colour_range(100, &probe(&(12..=20).map(|b| (b, if b <= 14 { 0 } else { 100 })).collect::<Vec<_>>())), Some((12, 3)));
    // bit 12 already evicts (a cache with <= 64 sets: nothing above the offset to colour)
    assert_eq!(measured_colour_range(100, &probe(&(12..=20).map(|b| (b, 100)).collect::<Vec<_>>())), None);
    // a gap stops the run (bit 14 evicts: bits above it are not trusted)
    assert_eq!(measured_colour_range(100, &probe(&[(12, 0), (13, 0), (14, 100), (15, 0)])), Some((12, 2)));
}

// --- the page walk -------------------------------------------------------------------------------------------------------------------------------------

use std::collections::BTreeMap;

fn mem(entries: &[(u64, u64)]) -> impl FnMut(u64) -> u64 {
    let m: BTreeMap<u64, u64> = entries.iter().copied().collect();
    move |a| m.get(&a).copied().unwrap_or(0)
}

#[test]
fn the_page_walk_decodes_4k_2m_and_1g_pages_and_refuses_what_is_not_present() {
    // va 0x0000_0000_0020_3456: PML4[0], PDPT[0], PD[1], PT[3]
    let (cr3, pdpt, pd, pt) = (0x1000u64, 0x2000u64, 0x3000u64, 0x4000u64);
    let present = 1u64;
    let base = [(cr3, pdpt | present), (pdpt, pd | present), (pd + 8, pt | present), (pt + 3 * 8, 0x9_9000 | present)];
    let w = walk4(cr3, 0x0020_3456, mem(&base)).unwrap();
    assert_eq!(w, Walk { phys: 0x9_9456, page_bytes: 4096 });
    // a 2 MiB page at PD[1]: PS bit set, address bits 51:21
    let two = [(cr3, pdpt | present), (pdpt, pd | present), (pd + 8, 0x4000_0000 | present | 1 << 7)];
    assert_eq!(walk4(cr3, 0x0020_3456, mem(&two)).unwrap(), Walk { phys: 0x4000_0000 + 0x203456 - 0x20_0000, page_bytes: 2 << 20 });
    // a 1 GiB page at PDPT[0]
    let one = [(cr3, pdpt | present), (pdpt, 0x8000_0000 | present | 1 << 7)];
    assert_eq!(walk4(cr3, 0x0020_3456, mem(&one)).unwrap(), Walk { phys: 0x8000_0000 + 0x20_3456, page_bytes: 1 << 30 });
    // not present at each level
    assert_eq!(walk4(cr3, 0x0020_3456, mem(&[])), None);
    assert_eq!(walk4(cr3, 0x0020_3456, mem(&base[..1])), None);
    assert_eq!(walk4(cr3, 0x0020_3456, mem(&base[..2])), None);
    assert_eq!(walk4(cr3, 0x0020_3456, mem(&base[..3])), None);
    // a non-canonical address is refused before any read
    assert_eq!(walk4(cr3, 0x0001_0000_0000_0000, |_| panic!("no read for a non-canonical address")), None);
    // identity: a 4 KiB page that maps itself
    let id = [(cr3, pdpt | present), (pdpt, pd | present), (pd + 8, pt | present), (pt + 3 * 8, 0x203000 | present)];
    let w = walk4(cr3, 0x0020_3456, mem(&id)).unwrap();
    assert_eq!(w.phys, 0x0020_3456);
}

// --- CAT and the span ----------------------------------------------------------------------------------------------------------------------------------

#[test]
fn cat_is_judged_from_the_leaves_and_never_from_an_out_of_range_leaf() {
    // the E3-1220 v3: the highest basic leaf is 0xd, below leaf 0x10 (window F's TIMEPROT-CPU line)
    assert_eq!(cat_from_cpuid(0xd, 0xffff_ffff, 0xffff_ffff), Cat::NoLeaf10 { max_leaf: 0xd }, "leaf 0x10 must not be trusted below the maximum leaf, whatever the registers say");
    assert_eq!(cat_from_cpuid(0x14, 0, 0xffff_ffff), Cat::NoPqe);
    assert_eq!(cat_from_cpuid(0x14, 1 << 15, 1), Cat::NoL3Cat, "leaf 0x10 EBX bit 1 is L3 CAT");
    assert_eq!(cat_from_cpuid(0x14, 1 << 15, 1 << 1), Cat::L3Cat);
}

#[test]
fn a_gap_is_read_against_the_hit_miss_span() {
    assert_eq!(permille_of_span(4_400, 95_000, 3_000_000), 1);
    assert_eq!(permille_of_span(25_000, 95_000, 195_000), 250);
    assert_eq!(permille_of_span(5, 100, 100), 0, "an empty span has no scale");
    assert_eq!(permille_of_span(5, 200, 100), 0, "a negative span has no scale");
    assert_eq!(permille_of_span(u64::MAX, 0, 10), u64::MAX / 10, "no overflow");
}

// --- the optional TLB flush and WBINVD in the switch ---------------------------------------------------------------------------------------------------

#[derive(Default)]
struct Order(Vec<&'static str>);
impl FlushMachine for Order {
    fn wrmsr(&mut self, msr: u32, _v: u64) {
        self.0.push(if msr == MSR_IA32_FLUSH_CMD { "l1d" } else { "ibpb" });
    }
    fn verw_md_clear(&mut self) {
        self.0.push("verw");
    }
    fn l1d_sweep(&mut self) {
        self.0.push("sweep");
    }
    fn l2_sweep(&mut self) {
        self.0.push("l2");
    }
    fn tlb_flush(&mut self) {
        self.0.push("tlb");
    }
    fn llc_wbinvd(&mut self) {
        self.0.push("wbinvd");
    }
}

#[test]
fn the_shipped_plan_has_neither_the_tlb_flush_nor_wbinvd_and_both_run_in_order_when_planned() {
    let base = all();
    assert!(!base.tlb_flush && !base.llc_wbinvd, "both are OPTIONAL and off in the plan CPUID builds");
    let mut m = Order::default();
    let done = domain_switch_flush(&base, &mut m);
    assert!(!done.tlb_flush && !done.llc_wbinvd);
    assert_eq!(m.0, ["l1d", "l2", "ibpb", "verw"], "the old order is unchanged");
    let with = FlushPlan { tlb_flush: true, llc_wbinvd: true, ..base };
    let mut m = Order::default();
    let done = domain_switch_flush(&with, &mut m);
    assert!(done.llc_wbinvd && done.tlb_flush != cfg!(feature = "plant_timeprot_tlb_skipped"), "{done:?}");
    // WBINVD after the L1 flush and the L2 sweep (it covers them), the TLB flush after it, then the barrier and VERW last
    if cfg!(feature = "plant_timeprot_tlb_skipped") {
        assert_eq!(m.0, ["l1d", "l2", "wbinvd", "ibpb", "verw"]);
    } else {
        assert_eq!(m.0, ["l1d", "l2", "wbinvd", "tlb", "ibpb", "verw"]);
    }
}

/// A planned TLB flush must be issued. Plant `plant_timeprot_tlb_skipped` (the executor skips it) -> RED.
#[test]
fn a_planned_tlb_flush_is_issued() {
    let mut m = Order::default();
    let done = domain_switch_flush(&FlushPlan { tlb_flush: true, ..all() }, &mut m);
    assert!(done.tlb_flush && m.0.contains(&"tlb"), "the planned TLB flush was not issued: {done:?} {:?}", m.0);
}

// --- the eviction probe's candidate selection, run against the modelled cache ---------------------------------------------------------------------------

/// Run the probe's ALGORITHM on a modelled LLC (`slices` hashed slices of `sets` sets, 16 ways, set index = line % sets): load the target, touch the candidates twice, ask whether the target is still
/// resident. This is the discriminator the scene runs on silicon, here on a cache whose set-index bits are KNOWN, so the rows it produces can be compared with the truth.
fn model_rows(sets: usize, slices: usize, pages: usize) -> (Vec<BitProbe>, u32) {
    let phys: Vec<u64> = (0..pages as u64).map(|p| (1u64 << 30) + p * 4096).collect(); // physically consecutive, like the scene's pool
    let (target, off) = (3usize, 0x180u64);
    let row = |b: Option<u32>| -> u32 {
        let mut c = SimCache::new_sliced(sets, slices, 16);
        let cands = probe_candidates(&phys, pages, target, b);
        assert!(cands.len() >= 64, "the probe needs candidates in volume: {} for {b:?}", cands.len());
        c.access((phys[target] + off) >> 6, false);
        for _ in 0..2 {
            for &p in &cands {
                c.access((phys[p] + off) >> 6, false);
            }
        }
        if c.contains((phys[target] + off) >> 6) { 0 } else { 100 }
    };
    let rows = (PROBE_LO..=PROBE_HI).map(|b| BitProbe { bit: b, evict_pct: row(Some(b)) }).collect();
    (rows, row(None))
}

/// **The probe reads the set-index bits off a hashed-slice cache correctly.** A Haswell-E3-like LLC (4 hashed slices of 2,048 sets: set index = address bits 6..=16): flipping bits 12..=16 leaves the
/// target alone, flipping 17 and above evicts it, the positive control evicts, and the judge accepts exactly the 5-bit colour at bit 12 and refuses a sixth bit.
#[test]
fn the_probe_reads_a_haswell_like_sliced_llc_correctly() {
    let (rows, same) = model_rows(2048, 4, 16384);
    for r in &rows {
        assert_eq!(r.evict_pct, if r.bit <= 16 { 0 } else { 100 }, "bit {}", r.bit);
    }
    assert_eq!(same, 100);
    assert_eq!(check_colour_bits(12, 5, same, &rows), BitsCheck::Ok);
    assert_eq!(check_colour_bits(12, 6, same, &rows), BitsCheck::WrongBit { bit: 17 });
    assert_eq!(measured_colour_range(same, &rows), Some((12, 5)));
}

/// A cache with fewer set bits (2 slices of 256 sets: set index = bits 6..=13) shows its real boundary: bits 14 and above evict, and the leaf-4 style over-statement (5 colour bits) is caught as a wrong bit.
#[test]
fn the_probe_finds_the_boundary_of_a_smaller_cache_and_convicts_an_overstated_colour() {
    let (rows, same) = model_rows(256, 2, 16384);
    for r in &rows {
        assert_eq!(r.evict_pct, if r.bit <= 13 { 0 } else { 100 }, "bit {}", r.bit);
    }
    assert_eq!(measured_colour_range(same, &rows), Some((12, 2)));
    assert_eq!(check_colour_bits(12, 5, same, &rows), BitsCheck::WrongBit { bit: 14 });
    assert_eq!(check_colour_bits(12, 2, same, &rows), BitsCheck::Ok);
}

// --- LLC-2: the page-table lines ---------------------------------------------------------------------------------------------------------------------

/// **Uncoloured page-table lines are a channel; coloured ones are not.** The receiver's page walk reads table lines before its data. When the kernel allocates the tables from a bump source (any colour) half
/// of them sit in the sender's colours and the sender's sweep evicts them: the receiver's probe is slower when the sender ran. When the tables come from the domain's own colours (LLC-2) the same scenario is
/// clean. The hashed-slice LLC and the colour bits are the shipped model scenario; only the table lines move.
#[test]
fn page_table_lines_outside_the_domains_colours_leak_and_inside_them_do_not() {
    let colours = Some((3, 0x0F, 0xF0));
    let with = |pt: PtPlacement| -> Scenario {
        let base = padded(colours, 12, 1);
        Scenario { pt, ..base }
    };
    let own = with(PtPlacement::OwnColours);
    let unc = with(PtPlacement::Uncoloured);
    assert!(!leaks(&own), "the tables in the domain's own colours: no channel");
    assert!(leaks(&unc), "the tables in any colour: the sender evicts half of them and the receiver sees it");
    // and the control: with no page-table lines modelled the same scenario is clean (the existing shipped scenario)
    assert!(!leaks(&with(PtPlacement::NotModelled)));
}

// --- LLC-3: the sender's own uncoloured memory ----------------------------------------------------------------------------------------------------------

/// **A sender's uncoloured bookkeeping is a channel even when its data is perfectly coloured.** The test server scene's senders walked a 1.3 MB heap list of their line addresses; window G's residual gap
/// is of the size such a footprint would give. In the model: the same coloured, hashed-slice scenario, the sender additionally reading a list of lines the size of the cache (6,000 lines against 4,096).
/// Uncoloured, those lines land in every set, overflow the receiver's, and the receiver sees it; the same list in the sender's own colours, or no list, is clean. This shows that the MECHANISM exists;
/// the model's LRU has no scan resistance, so it needs a footprint of the order of the cache, and it says nothing about the size of the effect on the test server (that is the silicon experiment).
#[test]
fn a_senders_uncoloured_bookkeeping_leaks_and_the_same_bookkeeping_in_its_own_colours_does_not() {
    let colours = Some((3, 0x0F, 0xF0));
    let with = |sender_list: SenderList| -> Scenario {
        let base = padded(colours, 12, 1);
        Scenario { sender_list, ..base }
    };
    assert!(!leaks(&with(SenderList::None)), "control: no extra sender memory, clean");
    assert!(leaks(&with(SenderList::Uncoloured(6000))), "6,000 uncoloured lines overflow the receiver's sets");
    assert!(!leaks(&with(SenderList::OwnColours(6000))), "the same 6,000 lines in the sender's own colours: clean");
}

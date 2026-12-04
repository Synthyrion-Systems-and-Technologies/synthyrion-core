// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! TIME-PROT-1 (unit 1): the domain-switch flush executes exactly what the CPU supports, the ARCH_CAPABILITIES bits decode as the SDM says, and the SMT confinement rule refuses two domains on
//! sibling threads. Plants (cargo features, never shipped): `plant_timeprot_noflush`, `plant_timeprot_smt_blind`, `plant_timeprot_ignore_cpuid` (in smp_logic.rs).
use synthyrion_smp::timeprot::*;

#[derive(Default)]
struct Rec {
    ops: Vec<(u32, u64)>,
    verw: usize,
    sweeps: usize,
    l2: usize,
    order: Vec<&'static str>,
}
impl FlushMachine for Rec {
    fn wrmsr(&mut self, msr: u32, value: u64) {
        self.ops.push((msr, value));
        self.order.push(if msr == MSR_IA32_FLUSH_CMD { "l1d" } else { "ibpb" });
    }
    fn verw_md_clear(&mut self) {
        self.verw += 1;
        self.order.push("verw");
    }
    fn l1d_sweep(&mut self) {
        self.sweeps += 1;
        self.order.push("sweep");
    }
    fn l2_sweep(&mut self) {
        self.l2 += 1;
        self.order.push("l2");
    }
    fn tlb_flush(&mut self) {
        self.order.push("tlb");
    }
    fn llc_wbinvd(&mut self) {
        self.order.push("wbinvd");
    }
}

// CPUID.7.0:EDX of a Skylake-SP with the microcode that adds the three bits: MD_CLEAR(10), IBRS/IBPB(26), L1D_FLUSH(28), ARCH_CAPABILITIES(29).
const EDX_ALL: u32 = 1 << 10 | 1 << 26 | 1 << 28 | 1 << 29;

#[test]
fn the_flush_issues_exactly_what_the_cpu_supports_in_a_fixed_order() {
    let all = plan_from_cpuid(7, EDX_ALL, 0, 0);
    let mut m = Rec::default();
    let done = domain_switch_flush(&all, &mut m);
    assert_eq!(done, FlushDone { l1d_flush: true, ibpb: true, md_clear: true, l1d_sweep: false, l2_sweep: false, tlb_flush: false, llc_wbinvd: false }, "all three are issued on a CPU that has all three, and no software sweep is needed");
    assert_eq!(m.sweeps, 0);
    assert_eq!(m.ops, vec![(0x10B, 1), (0x49, 1)], "L1D flush writes MSR 0x10B bit 0, IBPB writes MSR 0x49 bit 0");
    assert_eq!(m.verw, 1);
    assert_eq!(m.order, vec!["l1d", "ibpb", "verw"], "VERW is last");

    // MD_CLEAR only (an older Intel part with the MDS microcode but no L1D_FLUSH): no MSR write at all (it would #GP); the L1D is covered by the software sweep instead.
    let md = plan_from_cpuid(7, 1 << 10, 0, 0);
    let mut m = Rec::default();
    let done = domain_switch_flush(&md, &mut m);
    assert_eq!(done, FlushDone { l1d_flush: false, ibpb: false, md_clear: true, l1d_sweep: true, l2_sweep: false, tlb_flush: false, llc_wbinvd: false });
    assert!(m.ops.is_empty(), "no MSR is written that CPUID did not enumerate");
    assert_eq!((m.verw, m.sweeps), (1, 1));
    assert_eq!(m.order, vec!["sweep", "verw"], "the sweep stands where the L1D flush would");

    // AMD: IBPB through CPUID.80000008:EBX[12], nothing else.
    let amd = plan_from_cpuid(0xd, 0, 0x8000_0020, 1 << 12);
    let mut m = Rec::default();
    let done = domain_switch_flush(&amd, &mut m);
    assert_eq!(done, FlushDone { l1d_flush: false, ibpb: true, md_clear: false, l1d_sweep: true, l2_sweep: false, tlb_flush: false, llc_wbinvd: false });
    assert_eq!(m.ops, vec![(0x49, 1)]);

    // A CPU with none of them (QEMU qemu64): no MSR write and no VERW is issued, ALL THREE are named as missing (never silent), and the L1D is still covered by the software sweep.
    let none = plan_from_cpuid(0xd, 0, 0x8000_0008, 0);
    let mut m = Rec::default();
    assert_eq!(domain_switch_flush(&none, &mut m), FlushDone { l1d_sweep: true, ..FlushDone::default() });
    assert!(m.ops.is_empty() && m.verw == 0 && m.sweeps == 1);
    assert_eq!(none.missing().iter().flatten().count(), 3);
    assert!(none.l1d_covered() && !none.l1d_flush);
    // an explicit "do nothing" plan (what a scenario with the flush removed uses) issues nothing at all
    let off = FlushPlan { l1d_flush: false, ibpb: false, md_clear: false, l1d_sweep: false, l2_sweep: false, tlb_flush: false, llc_wbinvd: false };
    let mut m = Rec::default();
    assert_eq!(domain_switch_flush(&off, &mut m), FlushDone::default());
    assert!(m.ops.is_empty() && m.verw == 0 && m.sweeps == 0 && !off.l1d_covered());
}

#[test]
fn the_arch_capabilities_msr_decodes_to_the_sdm_bits() {
    assert_eq!(ArchCap::from_msr(None), ArchCap::default(), "no MSR (CPUID says absent): the CPU claims nothing");
    assert!(!ArchCap::from_msr(None).present);
    // bit 0 RDCL_NO, bit 5 MDS_NO, bit 8 TAA_NO, bit 17 FB_CLEAR, bit 28 RFDS_CLEAR: one at a time, nothing else moves.
    for (bit, get) in [
        (0u32, (|a: ArchCap| a.rdcl_no) as fn(ArchCap) -> bool),
        (2, |a| a.rsba),
        (5, |a| a.mds_no),
        (8, |a| a.taa_no),
        (13, |a| a.sbdr_ssdp_no),
        (14, |a| a.fbsdp_no),
        (15, |a| a.psdp_no),
        (17, |a| a.fb_clear),
        (27, |a| a.rfds_no),
        (28, |a| a.rfds_clear),
    ] {
        let a = ArchCap::from_msr(Some(1u64 << bit));
        assert!(a.present && get(a), "bit {bit} sets its own field");
        let set = [a.rdcl_no, a.rsba, a.mds_no, a.taa_no, a.sbdr_ssdp_no, a.fbsdp_no, a.psdp_no, a.fb_clear, a.rfds_no, a.rfds_clear].iter().filter(|&&b| b).count();
        assert_eq!(set, 1, "bit {bit} sets ONLY its own field");
    }
    // reserved / unlisted bits (e.g. bit 3 SKIP_L1DFL_VMENTRY, bit 40) set no field.
    assert_eq!(ArchCap::from_msr(Some(1 << 3 | 1 << 40)), ArchCap { present: true, ..ArchCap::default() });
}

#[test]
fn the_open_list_names_what_a_flush_does_not_cover() {
    assert!(OPEN_AFTER_FLUSH.len() >= 6);
    for needle in ["last-level cache", "TLB", "branch history", "shared buffers", "prefetcher", "simultaneous multithreading"] {
        assert!(OPEN_AFTER_FLUSH.iter().any(|s| s.contains(needle)), "the OPEN list names {needle}");
    }
}

// --- SMT -------------------------------------------------------------------------------------------------------------------------------------------

/// Intel client part with Hyper-Threading: CPUID.(0BH,0) EAX=1 (shift 1 bit), EBX=2 threads, ECX level type 1 (SMT) at bits 15:8.
fn ht_cpu() -> SmtTopology {
    smt_from_cpuid(0x16, 1 << 28, 8 << 16, 1, 2, 1 << 8)
}

#[test]
fn smt_topology_is_decoded_from_leaf_0b_and_falls_back_conservatively() {
    let t = ht_cpu();
    assert_eq!((t.threads_per_core, t.core_shift, t.from_leaf_0b, t.has_smt()), (2, 1, true, true));
    assert_eq!(t.core_of(4), t.core_of(5), "x2APIC ids 4 and 5 are siblings of one core");
    assert_ne!(t.core_of(5), t.core_of(6));
    // A CPU whose sub-leaf 0 is the Core level (type 2): no SMT (an AMD FX-class module part, or an Intel part with HT off in firmware).
    let no = smt_from_cpuid(0xd, 1 << 28, 6 << 16, 3, 6, 2 << 8);
    assert!(!no.has_smt() && no.from_leaf_0b);
    // A CPU with no leaf 0BH but HTT set: SMT is ASSUMED (2 per core, shift 1), flagged as not from leaf 0BH.
    let legacy = smt_from_cpuid(4, 1 << 28, 2 << 16, 0, 0, 0);
    assert_eq!((legacy.threads_per_core, legacy.core_shift, legacy.from_leaf_0b), (2, 1, false));
    // No HTT at all: one thread per core.
    assert!(!smt_from_cpuid(4, 0, 1 << 16, 0, 0, 0).has_smt());
}

#[test]
fn two_domains_on_sibling_threads_are_refused() {
    let t = ht_cpu();
    // domains A=1 on apic 0, B=2 on apic 1: siblings of core 0 -> refused.
    assert_eq!(check_smt_confinement(&t, &[(0, 1), (1, 2)]), Err(SmtViolation::SiblingsDifferentDomains { first: 0, second: 1 }));
    // the same domain on both siblings is allowed (they may share L1/L2: one trust domain).
    assert_eq!(check_smt_confinement(&t, &[(0, 1), (1, 1)]), Ok(()));
    // different domains on DIFFERENT cores are allowed.
    assert_eq!(check_smt_confinement(&t, &[(0, 1), (2, 2), (4, 3)]), Ok(()));
    // sibling NOT USED (not listed) is allowed.
    assert_eq!(check_smt_confinement(&t, &[(0, 1)]), Ok(()));
    // on a CPU without SMT every logical processor is its own core.
    let no = smt_from_cpuid(0xd, 0, 1 << 16, 3, 6, 2 << 8);
    assert_eq!(check_smt_confinement(&no, &[(0, 1), (1, 2)]), Ok(()));
}

// --- colouring ---------------------------------------------------------------------------------------------------------------------------------

use synthyrion_smp::colour::*;

#[test]
fn colour_bits_come_from_leaf_4_rounded_down_and_capped() {
    // 8 MiB, 16-way, 64 B lines -> 8192 sets -> 8192*64/4096 = 128 colours -> capped at 5 bits.
    assert_eq!(colour_bits_from_leaf4(63 | 15 << 22, 8191), MAX_COLOUR_BITS);
    // 256 KiB, 4-way, 64 B -> 1024 sets -> 16 colours -> 4 bits.
    assert_eq!(colour_bits_from_leaf4(63 | 3 << 22, 1023), 4);
    // 48 sets of 64 B: less than one page spans: one colour (nothing to partition).
    assert_eq!(colour_bits_from_leaf4(63, 47), 0);
    // a non-power-of-two colour count rounds DOWN (an under-statement is safe): 96 colours -> 64 -> capped 5; 24 colours -> 16 -> 4 bits.
    assert_eq!(colour_bits_from_leaf4(63, 24 * 64 - 1), 4);
    assert_eq!(colour_of(0x1000, 4), 1);
    assert_eq!(colour_of(0x11000, 4), 1, "colour wraps at 16 pages");
    assert_eq!(colour_of(0xfff, 4), 0, "the page offset is not part of the colour");
}

#[test]
fn a_domain_gets_frames_only_of_its_own_colours() {
    let mut p = ColourPolicy::new(2); // 4 colours
    assert!(p.allows(7, 0x1000), "no assignment: colouring is off, behaviour is as before");
    assert_eq!(p.assign(7, 0b0011), Ok(()));
    assert_eq!(p.assign(8, 0b1100), Ok(()));
    for page in 0u64..16 {
        let phys = page << 12;
        let c = page & 3;
        assert_eq!(p.allows(7, phys), c < 2, "domain 7 owns colours 0,1: page {page}");
        assert_eq!(p.allows(8, phys), c >= 2, "domain 8 owns colours 2,3: page {page}");
        assert!(!(p.allows(7, phys) && p.allows(8, phys)), "no frame is allowed to both domains");
    }
    assert!(!p.allows(9, 0x1000), "a domain with no colours owns no frame once any domain is coloured");
    assert_eq!(p.share_percent(7), 50);
}

#[test]
fn colour_assignments_must_be_disjoint_non_empty_and_in_range() {
    let mut p = ColourPolicy::new(2);
    assert_eq!(p.assign(1, 0), Err(ColourError::Empty));
    assert_eq!(p.assign(1, 1 << 4), Err(ColourError::OutOfRange));
    assert_eq!(p.assign(1, 0b0110), Ok(()));
    assert_eq!(p.assign(2, 0b0100), Err(ColourError::Overlap { other: 1 }), "an overlapping colour is refused and changes nothing");
    assert_eq!(p.mask_of(2), 0);
    assert_eq!(p.assign(1, 0b0001), Ok(()), "a domain may change its own set");
    assert_eq!(p.assign(2, 0b0110), Ok(()));
}

// --- the fixed-time switch -----------------------------------------------------------------------------------------------------------------------

use synthyrion_smp::switchpad::*;
use std::cell::Cell;
use std::rc::Rc;

/// A simulated TSC. The "machine" advances it by a cost that depends on a SECRET (how many dirty L1D lines the outgoing domain left): the flush takes longer when there is more to write back.
struct SimClock(Rc<Cell<u64>>);
impl Clock for SimClock {
    fn now(&mut self) -> u64 {
        let t = self.0.get();
        self.0.set(t + 1); // reading the clock costs a tick (so spin loops terminate)
        t
    }
}
struct SecretCost {
    clock: Rc<Cell<u64>>,
    dirty_lines: u64,
}
impl FlushMachine for SecretCost {
    fn wrmsr(&mut self, msr: u32, _v: u64) {
        let cost = if msr == MSR_IA32_FLUSH_CMD { 1000 + 37 * self.dirty_lines } else { 200 };
        self.clock.set(self.clock.get() + cost);
    }
    fn verw_md_clear(&mut self) {
        self.clock.set(self.clock.get() + 300);
    }
    fn l1d_sweep(&mut self) {
        self.clock.set(self.clock.get() + 1000 + 37 * self.dirty_lines);
    }
    fn l2_sweep(&mut self) {
        self.clock.set(self.clock.get() + 2000);
    }
    fn tlb_flush(&mut self) {
        self.clock.set(self.clock.get() + 500);
    }
    fn llc_wbinvd(&mut self) {
        self.clock.set(self.clock.get() + 5000 + 37 * self.dirty_lines);
    }
}

fn run_switch(pad: &SwitchPad, dirty: u64) -> SwitchReport {
    let clk = Rc::new(Cell::new(10_000));
    let mut c = SimClock(clk.clone());
    let mut m = SecretCost { clock: clk.clone(), dirty_lines: dirty };
    let plan = plan_from_cpuid(7, EDX_ALL, 0, 0);
    let start = clk.get();
    switch_padded(pad, &plan, &mut m, &mut c, start)
}

#[test]
fn a_padded_switch_takes_the_same_time_whatever_the_outgoing_domain_did() {
    // calibrate: 64+ switches over the whole range of the secret (0..=512 dirty lines), unpadded budget huge so nothing is padded yet.
    let probe = SwitchPad { budget: 0 };
    let samples: Vec<u64> = (0..=512u64).map(|d| run_switch(&probe, d).work_ticks).collect();
    assert!(samples.iter().max() > samples.iter().min(), "the unpadded work depends on the secret (that is the leak)");
    let pad = SwitchPad::from_samples(&samples, 5).expect("enough samples");
    assert!(pad.budget >= *samples.iter().max().unwrap());
    let totals: std::collections::BTreeSet<u64> = (0..=512u64).map(|d| run_switch(&pad, d).total_ticks).collect();
    assert_eq!(totals.len(), 1, "every secret gives the SAME switch duration; got {} distinct durations: {:?}", totals.len(), totals.iter().take(5).collect::<Vec<_>>());
    for d in [0u64, 100, 512] {
        let r = run_switch(&pad, d);
        assert!(!r.overrun, "the budget (worst case + 5%) held at {d} dirty lines");
        assert_eq!(r.total_ticks, pad.budget + 1, "exactly the budget (+1 for the final clock read)");
    }
}

#[test]
fn an_overrun_is_reported_and_too_few_samples_are_refused() {
    let tiny = SwitchPad { budget: 500 };
    let r = run_switch(&tiny, 400); // costs 1000 + 37*400 + 200 + 300
    assert!(r.overrun, "the work took longer than the budget: reported, not swallowed");
    assert!(r.total_ticks > tiny.budget, "an overrun is not hidden by pretending the budget held");
    assert_eq!(SwitchPad::from_samples(&[10; 63], 5), Err(PadError::TooFewSamples));
    assert_eq!(SwitchPad::from_samples(&[100; 64], 5), Ok(SwitchPad { budget: 105 }));
    assert_eq!(SwitchPad::from_samples(&[101; 64], 5), Ok(SwitchPad { budget: 107 }), "the margin is rounded UP");
}

// --- L2 sweep and the prefetcher control (u3) --------------------------------------------------------------------------------------------------

/// CPUID leaf 4 level-2 entries: a Haswell-like private 256 KiB L2 (8 ways, 64 B lines, 512 sets, shared by 1 thread -> EAX[25:14]=0), a Skylake-SP-like 1 MiB L2 (16 ways, 1024 sets), and an L2 shared by 8
/// logical processors (a cluster L2).
#[test]
fn the_l2_decision_follows_leaf_4_and_never_sweeps_a_shared_l2() {
    // EAX: type 3 (unified) | level 2 << 5 | self-init << 8 | (sharing-1) << 14
    let eax = |sharing: u32| 3 | 2 << 5 | 1 << 8 | (sharing - 1) << 14;
    let haswell = cache_from_leaf4(eax(1), 63 | 7 << 22, 511).expect("a cache");
    assert_eq!((haswell.level, haswell.bytes, haswell.sharing), (2, 256 << 10, 1));
    let skx = cache_from_leaf4(eax(2), 63 | 15 << 22, 1023).expect("a cache");
    assert_eq!(skx.bytes, 1 << 20);
    let cluster = cache_from_leaf4(eax(8), 63 | 15 << 22, 2047).expect("a cache");
    assert_eq!(cache_from_leaf4(0, 0, 0), None, "a null sub-leaf");
    let base = plan_from_cpuid(7, 0, 0, 0);
    assert!(!base.l2_sweep, "no L2 decision without leaf 4");
    assert!(base.with_l2(Some(haswell), 1).l2_sweep, "private L2, no SMT: swept");
    assert!(base.with_l2(Some(skx), 2).l2_sweep, "private L2 shared only by the two threads of ONE core: swept");
    assert!(!base.with_l2(Some(skx), 1).l2_sweep, "shared by 2 logical processors but the core has 1 thread: it is shared with another core, not swept");
    assert!(!base.with_l2(Some(cluster), 2).l2_sweep, "a cluster L2 is shared with other cores: sweeping it would flush a neighbour");
    assert!(!base.with_l2(None, 1).l2_sweep, "no L2 found");
    let l3 = CacheGeom { level: 3, ..haswell };
    assert!(!base.with_l2(Some(l3), 1).l2_sweep, "only a level-2 entry counts");
}

#[test]
fn the_flush_runs_the_l2_sweep_between_the_l1_flush_and_the_barrier() {
    let l2 = CacheGeom { level: 2, bytes: 256 << 10, sharing: 1 };
    let plan = plan_from_cpuid(7, EDX_ALL, 0, 0).with_l2(Some(l2), 1);
    let mut m = Rec::default();
    let done = domain_switch_flush(&plan, &mut m);
    assert!(done.l2_sweep);
    assert_eq!(m.order, vec!["l1d", "l2", "ibpb", "verw"], "L1 flush, L2 sweep, IBPB, VERW");
    // without the L2 decision nothing is swept
    let mut m = Rec::default();
    assert!(!domain_switch_flush(&plan_from_cpuid(7, EDX_ALL, 0, 0), &mut m).l2_sweep);
    assert_eq!(m.l2, 0);
}

// --- prefetchers ---

/// A recording MSR file: remembers every access, and can be told to swallow writes (a CPU or hypervisor that ignores them).
#[derive(Default)]
struct Msrs {
    value: u64,
    reads: usize,
    writes: usize,
    swallow: bool,
}
impl MsrAccess for Msrs {
    fn rdmsr(&mut self, msr: u32) -> u64 {
        assert_eq!(msr, MSR_MISC_FEATURE_CONTROL, "only MSR 0x1A4 is ever touched");
        self.reads += 1;
        self.value
    }
    fn wrmsr(&mut self, msr: u32, value: u64) {
        assert_eq!(msr, MSR_MISC_FEATURE_CONTROL);
        self.writes += 1;
        if !self.swallow {
            self.value = value;
        }
    }
}

#[test]
fn the_cpu_model_is_decoded_from_cpuid_1_eax() {
    // Haswell E3-1220 v3: family 6, extended model 3, model C -> 06_3CH (signature 0x000306C3)
    assert_eq!(family_model(0x0003_06C3), (6, 0x3c));
    // 06_45H and 06_46H
    assert_eq!(family_model(0x0004_0651), (6, 0x45));
    assert_eq!(family_model(0x0004_0661), (6, 0x46));
    // a Raptor Lake P-core: 06_B7H (0x000B0671)
    assert_eq!(family_model(0x000B_0671), (6, 0xb7));
    // family 0Fh adds the extended family: AMD Zen 3 = family 19h, model 21h (0x00A20F10 is family 19h)
    assert_eq!(family_model(0x00A2_0F10).0, 0x19);
    assert!(prefetch_msr_known(6, 0x3c) && prefetch_msr_known(6, 0x45) && prefetch_msr_known(6, 0x46));
    assert!(!prefetch_msr_known(6, 0xb7) && !prefetch_msr_known(0x19, 0x3c) && !prefetch_msr_known(5, 0x3c), "an unknown model is UNKNOWN, never assumed");
}

/// Prefetchers go OFF by default where the MSR is known to exist: the four bits set, preserved bits kept, read back. An unknown model is never touched (a rdmsr of a missing MSR faults). Policy `On` never
/// touches it. A write that does not stick is reported. Plant `plant_timeprot_prefetch_ignored` (the write is skipped) -> the read-back catches it and this goes RED.
#[test]
fn the_prefetcher_control_disables_them_on_a_known_model_reads_back_and_never_touches_an_unknown_one() {
    let mut m = Msrs { value: 0x0000_0020_0000_0000, ..Msrs::default() }; // a reserved bit already set: must survive
    let r = apply_prefetch_policy(6, 0x3c, PrefetchPolicy::Off, &mut m);
    assert_eq!(r, PrefetchOutcome::Applied { before: 0x20_0000_0000, after: 0x20_0000_000f });
    assert!(r.satisfied());
    assert_eq!(m.value, 0x20_0000_000f, "four disable bits set, the other bit preserved");
    assert_eq!((m.reads, m.writes), (2, 1), "read-modify-write, then read back");
    // unknown model: no MSR access at all
    let mut m = Msrs::default();
    let r = apply_prefetch_policy(6, 0xb7, PrefetchPolicy::Off, &mut m);
    assert_eq!(r, PrefetchOutcome::Unknown);
    assert!(!r.satisfied(), "an uncontrollable prefetcher is a missing mitigation (RED)");
    assert_eq!((m.reads, m.writes), (0, 0), "an MSR the model is not known to have is never touched");
    // policy On: left alone, even on a known model
    let mut m = Msrs::default();
    assert_eq!(apply_prefetch_policy(6, 0x3c, PrefetchPolicy::On, &mut m), PrefetchOutcome::LeftOn);
    assert_eq!((m.reads, m.writes), (0, 0));
    // a write that does not stick is reported
    let mut m = Msrs { swallow: true, ..Msrs::default() };
    let r = apply_prefetch_policy(6, 0x3c, PrefetchPolicy::Off, &mut m);
    assert_eq!(r, PrefetchOutcome::ReadbackMismatch { wrote: 0xf, read: 0 });
    assert!(!r.satisfied());
    assert_eq!(PrefetchPolicy::default(), PrefetchPolicy::Off, "the default is OFF");
}

/// **The silicon bug (test server, Xeon E3-1220 v3, 2026-10-23).** Leaf 4 said `sharing = 2` for a core-private L2 on a CPU with NO Hyper-Threading (`threads_per_core = 1`), and the plan refused to sweep it, so the
/// full mechanism left the L2 channel open. The test decodes the machine's own CPUID words (leaf 0BH sub-leaf 0: EAX = 1 shift bit, EBX = 1 thread, ECX level type 1; leaf 4 L2: 256 KiB, 8 ways, EAX[25:14] = 1).
/// A private L2 on a no-SMT part is swept; the same L2 on a real SMT part is swept; an L2 that really is shared with other cores (sharing 8 on an SMT part, 4 on a no-SMT part, and 2 on a part whose core has ONE
/// ID) is refused. Plant: a plan that compares thread COUNTS (the old code) would refuse the first case: `plant_timeprot_nol2sweep` also turns the swept cases RED.
#[test]
fn a_core_private_l2_on_a_no_smt_cpu_is_swept_and_a_shared_one_is_not() {
    let eax = |sharing: u32| 3 | 2 << 5 | 1 << 8 | (sharing - 1) << 14;
    let l2 = |sharing: u32| cache_from_leaf4(eax(sharing), 63 | 7 << 22, 511).expect("a cache");
    let base = plan_from_cpuid(7, 0, 0, 0);
    // E3-1220 v3 as read from the silicon: SMT level present (type 1) with ONE thread but a 1-bit ID shift
    let no_smt_part = smt_from_cpuid(0xd, 1 << 28, 4 << 16, 1, 1, 1 << 8);
    assert_eq!((no_smt_part.threads_per_core, no_smt_part.core_shift, no_smt_part.ids_per_core()), (1, 1, 2), "no Hyper-Threading, but the SMT ID bit is reserved");
    assert!(base.with_l2(Some(l2(2)), no_smt_part.ids_per_core()).l2_sweep, "the E3-1220 v3 case: sharing 2 beside threads_per_core 1 is a PRIVATE L2");
    assert!(!base.with_l2(Some(l2(4)), no_smt_part.ids_per_core()).l2_sweep, "shared by 4 IDs: other cores share it");
    // a real SMT part
    let smt_part = smt_from_cpuid(0x16, 1 << 28, 8 << 16, 1, 2, 1 << 8);
    assert_eq!(smt_part.ids_per_core(), 2);
    assert!(base.with_l2(Some(l2(2)), smt_part.ids_per_core()).l2_sweep, "an L2 shared by the two threads of one core is private to the core");
    assert!(!base.with_l2(Some(l2(8)), smt_part.ids_per_core()).l2_sweep, "an L2 shared by 8 IDs is shared with other cores: refused");
    // a part whose core has ONE ID (leaf 0BH level type 2 at sub-leaf 0 = no SMT level at all): sharing 2 is another core
    let one_id = smt_from_cpuid(0xd, 0, 4 << 16, 0, 4, 2 << 8);
    assert_eq!(one_id.ids_per_core(), 1);
    assert!(!base.with_l2(Some(l2(2)), one_id.ids_per_core()).l2_sweep, "two IDs share it and a core has one: it is shared with a neighbour core");
    assert!(base.with_l2(Some(l2(1)), one_id.ids_per_core()).l2_sweep);
    // legacy (no leaf 0BH): conservative, HTT set means two IDs per core
    let legacy = smt_from_cpuid(4, 1 << 28, 2 << 16, 0, 0, 0);
    assert_eq!(legacy.ids_per_core(), 2);
}

/// The padding budget rule shared by the time-protection scene and the SMP tick: refused under 64 samples (one sample has no worst case), else the 99th percentile plus 50 percent.
#[test]
fn the_padding_budget_is_the_99th_percentile_plus_half_and_needs_enough_samples() {
    use synthyrion_smp::switchpad::{budget_from, MIN_SAMPLES};
    assert_eq!(budget_from(&vec![100u64; MIN_SAMPLES - 1]), None);
    assert_eq!(budget_from(&vec![100u64; MIN_SAMPLES]), Some(SwitchPad { budget: 150 }));
    // 1000 samples 1..=1000: p99 is index 990 -> 991; budget 991 + 495
    let v: Vec<u64> = (1..=1000).collect();
    assert_eq!(budget_from(&v), Some(SwitchPad { budget: 991 + 991 / 2 }));
    // the worst case is NOT thrown away as a stall: a sample set whose slow half is 5x the fast half keeps the slow value in the budget
    let mut w = vec![1000u64; 500];
    w.extend(vec![5000u64; 500]);
    assert!(budget_from(&w).expect("enough").budget >= 5000, "a worst-case input slower than 4x the median must survive into the budget");
}

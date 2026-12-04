// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! TIME-PROT-1 (unit 4, MODEL half): the prime-and-probe leakage experiment run on the simulated two-level cache with the REAL mechanism decisions. This is a MODEL ("model, not silicon"): it proves the
//! mechanisms compose -- the full mechanism shows no channel above the stated noise floor, and removing any ONE mechanism (flush, colouring, padding, SMT confinement) opens the channel that mechanism
//! exists to close. The same estimator runs on real TSC samples in `boot_uefi/src/timeprot_scene.rs` (VM on this PC's CPU under WHPX, and the test server silicon kit).
//! Plants here are SCENARIO switches (the test itself removes one mechanism and demands a channel), so no cargo feature is needed: a scenario with a mechanism removed must LEAK.
use synthyrion_smp::leakage::*;
use synthyrion_smp::switchpad::SwitchPad;
use synthyrion_smp::timeprot::{plan_from_cpuid, FlushPlan};

const TRIALS: usize = 400;
const SEED: u64 = 0x7154_0001;

fn all() -> FlushPlan {
    // a core-private 128 KiB L2 (one thread per core): the plan sweeps it
    plan_from_cpuid(7, 1 << 10 | 1 << 26 | 1 << 28 | 1 << 29, 0, 0).with_l2(Some(synthyrion_smp::timeprot::CacheGeom { level: 2, bytes: 128 << 10, sharing: 1 }), 1)
}

/// Flush + 8 colours split 4/4 + (budget calibrated below) + no SMT sibling.
fn full(pad: SwitchPad) -> Scenario {
    Scenario { flush: Some(all()), colours: Some((3, 0x0F, 0xF0)), colour_shift: synthyrion_smp::colour::default_colour_shift(), llc_slices: 1, pt: PtPlacement::NotModelled, sender_list: SenderList::None, pad: Some(pad), smt_sibling: false, smt_confined: true, trials: TRIALS }
}

/// The budget: the worst switch the model produces with the flush and no padding, plus 10% (calibration run on a different seed from the measurement).
fn calibrated_pad() -> SwitchPad {
    let sc = Scenario { pad: None, ..full(SwitchPad { budget: 0 }) };
    let o = run_model(&sc, Costs::default(), SEED ^ 0xC0FFEE);
    SwitchPad::from_samples(&o.switch_ticks, 10).expect("TRIALS >= MIN_SAMPLES")
}

fn show(name: &str, v: &ScenarioVerdict) {
    println!(
        "MODEL {name:<34} probe {} (floor {}) switch {} (floor {}) -> {}",
        v.probe.bits_per_trial,
        v.probe.floor,
        v.switch.bits_per_trial,
        v.switch.floor,
        if v.leaks() { "LEAKS" } else { "no channel above the floor" }
    );
}

#[test]
fn the_estimator_sees_a_planted_channel_and_nothing_in_independent_noise() {
    // a perfectly informative observation: 1 bit; the estimator must say so, above its floor
    let bits: Vec<u8> = (0..400u32).map(|i| (i.wrapping_mul(2654435761) >> 7 & 1) as u8).collect();
    let obs: Vec<u64> = bits.iter().map(|&b| 100 + 1000 * b as u64).collect();
    let v = verdict(&bits, &obs, 1);
    assert!(v.bits_per_trial > Q16::from_milli(950) && v.leaks, "{v:?}");
    // an observation independent of the bits (a hash of the index): no channel above the floor
    let noise: Vec<u64> = (0..400u64).map(|i| (i.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 40) % 1000).collect();
    let v = verdict(&bits, &noise, 1);
    assert!(!v.leaks, "independent data must not be called a channel: {v:?}");
    // a constant observation carries nothing
    assert_eq!(mutual_information(&bits, &vec![7u64; 400]), Q16(0));
}

#[test]
fn the_full_mechanism_shows_no_channel_above_the_noise_floor() {
    let v = measure(&full(calibrated_pad()), Costs::default(), SEED);
    show("FULL (flush+colour+pad)", &v);
    assert!(!v.leaks(), "the full mechanism leaks: probe {:?} switch {:?}", v.probe, v.switch);
}

#[test]
fn without_the_flush_the_l1_channel_is_measurable() {
    let sc = Scenario { flush: None, ..full(calibrated_pad()) };
    let v = measure(&sc, Costs::default(), SEED);
    show("PLANT no flush", &v);
    assert!(v.probe.leaks && v.probe.bits_per_trial > Q16::from_milli(900), "removing the flush must open the L1 channel: {:?}", v.probe);
}

#[test]
fn without_colouring_the_llc_channel_is_measurable_even_with_the_flush() {
    let sc = Scenario { colours: None, ..full(calibrated_pad()) };
    let v = measure(&sc, Costs::default(), SEED);
    show("PLANT colouring off", &v);
    assert!(v.probe.leaks && v.probe.bits_per_trial > Q16::from_milli(900), "removing colouring must open the LLC channel: {:?}", v.probe);
}

#[test]
fn without_padding_the_switch_duration_is_a_measurable_channel() {
    let sc = Scenario { pad: None, ..full(SwitchPad { budget: 0 }) };
    let v = measure(&sc, Costs::default(), SEED);
    show("PLANT padding off", &v);
    assert!(v.switch.leaks && v.switch.bits_per_trial > Q16::from_milli(900), "removing the padding must expose the flush duration: {:?}", v.switch);
}

#[test]
fn two_domains_on_sibling_threads_leak_through_the_shared_l1_and_the_confinement_rule_closes_it() {
    let open = Scenario { smt_sibling: true, smt_confined: false, ..full(calibrated_pad()) };
    let v = measure(&open, Costs::default(), SEED);
    show("PLANT two domains on siblings", &v);
    assert!(v.probe.leaks && v.probe.bits_per_trial > Q16::from_milli(900), "a concurrent sibling must show a channel: {:?}", v.probe);
    // the same placement with the confinement rule applied: the placement is refused, the sender is time-shared and the flush protects the receiver
    let confined = Scenario { smt_sibling: true, smt_confined: true, ..full(calibrated_pad()) };
    let v = measure(&confined, Costs::default(), SEED);
    show("siblings + confinement rule", &v);
    assert!(!v.leaks(), "with the confinement rule the sibling is not run beside the receiver: probe {:?} switch {:?}", v.probe, v.switch);
}

/// The verdict does not depend on a lucky seed: the full mechanism over 8 different seeds never reports a channel, and each single-mechanism removal reports one on every seed.
#[test]
fn the_verdicts_hold_across_seeds() {
    let pad = calibrated_pad();
    for k in 0..8u64 {
        let seed = SEED.wrapping_add(k.wrapping_mul(0x9E37_79B9));
        assert!(!measure(&full(pad), Costs::default(), seed).leaks(), "FULL leaked at seed {seed:#x}");
        assert!(measure(&Scenario { flush: None, ..full(pad) }, Costs::default(), seed).probe.leaks, "no-flush did not leak at seed {seed:#x}");
        assert!(measure(&Scenario { colours: None, ..full(pad) }, Costs::default(), seed).probe.leaks, "colouring-off did not leak at seed {seed:#x}");
        assert!(measure(&Scenario { pad: None, ..full(pad) }, Costs::default(), seed).switch.leaks, "no-pad did not leak at seed {seed:#x}");
        assert!(measure(&Scenario { smt_sibling: true, smt_confined: false, ..full(pad) }, Costs::default(), seed).probe.leaks, "siblings did not leak at seed {seed:#x}");
    }
}

/// A CPU with NO `IA32_FLUSH_CMD` (every AMD part, and a VM whose host hides L1D_FLUSH) covers the L1D with the software sweep: the model shows the sweep closes the same channel the MSR does.
#[test]
fn the_software_l1d_sweep_closes_the_l1_channel_on_a_cpu_without_the_flush_msr() {
    let sweep_plan = plan_from_cpuid(7, 1 << 26 | 1 << 10, 0, 0).with_l2(Some(synthyrion_smp::timeprot::CacheGeom { level: 2, bytes: 128 << 10, sharing: 1 }), 1);
    assert!(!sweep_plan.l1d_flush && sweep_plan.l1d_sweep, "no L1D_FLUSH bit: the plan falls back to the sweep");
    let sc = Scenario { flush: Some(sweep_plan), ..full(calibrated_pad()) };
    // the calibrated budget came from the MSR flush; the sweep costs more in the model, so recalibrate on the sweep (what the boot code does)
    let cal = Scenario { pad: None, ..sc.clone() };
    let o = run_model(&cal, Costs::default(), SEED ^ 0xC0FFEE);
    let pad = SwitchPad::from_samples(&o.switch_ticks, 10).expect("samples");
    let v = measure(&Scenario { pad: Some(pad), ..sc.clone() }, Costs::default(), SEED);
    show("FULL with the software L1D sweep", &v);
    assert!(!v.leaks(), "the sweep must close the L1 channel: probe {:?} switch {:?}", v.probe, v.switch);
    // and with the sweep REMOVED (the CPU has neither): the channel is open
    let none = synthyrion_smp::timeprot::FlushPlan { l1d_flush: false, ibpb: false, md_clear: false, l1d_sweep: false, l2_sweep: false, tlb_flush: false, llc_wbinvd: false };
    let v = measure(&Scenario { flush: Some(none), pad: Some(pad), ..sc }, Costs::default(), SEED);
    show("PLANT neither MSR nor sweep", &v);
    assert!(v.probe.leaks, "with neither, the L1 channel is open: {:?}", v.probe);
}

/// **The L2 channel (model).** The L1 flush alone leaves the receiver's lines in the core-private L2, so what the sender evicted from the L2 shows in the receiver's probe time; the L2 sweep closes it.
/// Plant `plant_timeprot_nol2sweep` (the decision is never made) and `plant_timeprot_l2sweep_skipped` (the executor skips it) -> the FULL scenarios in this file leak and go RED.
#[test]
fn without_the_l2_sweep_the_l2_channel_is_measurable_even_with_the_l1_flush() {
    let mut no_l2 = all();
    no_l2.l2_sweep = false;
    let sc = Scenario { flush: Some(no_l2), ..full(calibrated_pad()) };
    let v = measure(&sc, Costs::default(), SEED);
    show("PLANT no L2 sweep (L1 flushed)", &v);
    assert!(v.probe.leaks && v.probe.bits_per_trial > Q16::from_milli(900), "the L2 channel must show when only the L1 is flushed: {:?}", v.probe);
    // and with the sweep the same scenario is clean (the control)
    let v = measure(&full(calibrated_pad()), Costs::default(), SEED);
    assert!(!v.leaks(), "FULL with the L2 sweep: probe {:?} switch {:?}", v.probe, v.switch);
}

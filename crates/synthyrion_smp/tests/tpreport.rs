// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! TIME-PROT-1 (u3i): the lines that decide the test server question must survive the 7,000-byte `SynthyrionDomLog`. The first T1B run lost FULL#0's R3, FULL#1/#2, all NOFLUSH lines and every PADONLY
//! RESULT/R2/R3 line to the rolling log's ageing (only the VERDICT lines survived). This test REPLAYS a full-length T1B run through the real `synthyrion_driver::crumblog::PinnedLog` with the real pinned
//! layout and demands that every pinned line is in the variable, within the cap. Plant `plant_tpreport_nopin` (no line is pinned) -> RED.
use synthyrion_driver::crumblog::PinnedLog;
use synthyrion_smp::tpreport::*;

/// What `boot_uefi/src/crumb.rs` does with a scene line: the rolling log gets `TIMEPROT <line>` (cut to 160 bytes); a pinned line also goes into its slot.
struct Var {
    buf: Vec<u8>,
    len: usize,
}
impl Var {
    fn new() -> Var {
        let mut v = Var { buf: vec![0u8; CRUMB_CAP], len: 0 };
        v.log().init();
        v
    }
    fn log(&mut self) -> PinnedLog<'_> {
        PinnedLog { buf: &mut self.buf, len: &mut self.len, slots: PIN_SLOTS, width: PIN_WIDTH, head_keep: 2200 }
    }
    fn scene_line(&mut self, line: &str) {
        let mut l = self.log();
        l.note(format!("TIMEPROT {line}").as_bytes(), 160);
        if let Some(s) = slot_of(line) {
            l.pin(s, line.as_bytes());
        }
    }
    fn raw_note(&mut self, line: &str) {
        self.log().note(line.as_bytes(), 160);
    }
    fn text(&mut self) -> String {
        let n = self.log().text_len();
        String::from_utf8_lossy(&self.buf[..n]).into_owned()
    }
}

/// The lines of a full T1B run on the test server (the real formats and magnitudes: the CALIB numbers and medians are the ones the silicon printed).
fn t1b_lines() -> Vec<String> {
    let rl = "bm";
    let mut v: Vec<String> = Vec::new();
    v.push("TIMEPROT-CPU run=bare metal Intel(R) Xeon(R) CPU E3-1220 v3 @ 3.10GHz max_leaf=0xd hypervisor=false".into());
    v.push(format!("TIMEPROT-ARCHCAP run={rl} present=false rdcl_no=false mds_no=false taa_no=false sbdr_ssdp_no=false fbsdp_no=false psdp_no=false fb_clear=false rfds_clear=false"));
    v.push(format!("TIMEPROT-SMT run={rl} threads_per_core=1 core_shift=1 from_leaf_0b=true has_smt=false"));
    v.push(format!("TIMEPROT-L2 run={rl} ids_per_core=2 bytes=262144 sharing=2 core_private=true fits_sweep_area=true swept=true"));
    v.push(format!("TIMEPROT-PLAN run={rl} l1d_flush=true l1d_sweep=false l2_sweep=true ibpb=true md_clear=true supported=3/3"));
    v.push(format!("TIMEPROT-PREFETCH run={rl} family=0x6 model=0x3c applied before=0x0 after=0xf"));
    v.push(format!("TIMEPROT-RED run={rl} no IBPB (indirect branch predictors are not cleared on a switch)"));
    v.push(format!("TIMEPROT-COLOUR run={rl} llc_bytes=8388608 colour_bits=5 colours=32"));
    v.push(open_line(rl));
    v.push(calib_line(rl, None, 1000, 996, 58000, 175588, 87228));
    v.push(calib_line(rl, Some("L2NOSWEEP"), 1000, 998, 9788, 20123, 18000));
    for name in ["FULL", "NOFLUSH", "PADONLY", "NOPAD", "L2FULL", "L2NOSWEEP"] {
        for k in 0..ATTEMPTS {
            let s = format!("{name}#{k}");
            v.push(result_line(rl, &s, 995, 5, 1, false));
            v.push(r2_line(&s, "0.0140", "0.0200", "0.0059", "0.0106"));
            v.push(r3_line(&s, 4223, 4270, 2557488, 2557676, 0, 0));
            v.push(r4_line(&s, [87100, 87110], [87300, 87420], [175000, 175588]));
        }
    }
    v.push(format!("TIMEPROT-LLC-SETUP run={rl} scenario=LLC-SHARED recv_lines=40960 send_lines=327680 first_recv_colour=6"));
    for name in ["LLC-SHARED", "LLC-COLOURED"] {
        v.push(result_line(rl, name, 199, 1, 15, true));
        v.push(r2_line(name, "0.9300", "0.1055", "0.0248", "0.0508"));
        v.push(r3_line(name, 123456, 234567, 2557488, 2557676, 0, 0));
    }
    v.push(llc_cal_line(rl, 16384, 94_960, 3_100_000, 140));
    v.push(llc_bits_line(rl, &(12..=20).map(|b| (b, if b <= 16 { 0 } else { 100 })).collect::<Vec<_>>(), 100));
    v.push(llc_walk_line(rl, 0x1234_5000, "2m", true, true));
    v.push(llc_cat_line(rl, 0xd, "NoLeaf10"));
    for (i, n) in DX_ORDER.iter().enumerate() {
        v.push(llc_dx_line(rl, n, 4_400 + i as u64, 40, "0.9267", "0.1202", 4, true));
    }
    v.push(llc_wbcal_line(rl, 2_000_000, 3_500_000, 5_000_000));
    v.push(llc_verdict_line(rl, true, true, "ok", "leaf4"));
    v.push(format!("TIMEPROT-NOT-RUN run={rl} SMT sibling pair (one hardware thread here; the model and the dispatcher cover it)"));
    v.push(verdict_line(rl, "FULL", Some(false), Some(false)));
    v.push(verdict_line(rl, "NOFLUSH", Some(true), Some(true)));
    v.push(verdict_line(rl, "PADONLY", None, Some(true)));
    v.push(verdict_line(rl, "NOPAD", Some(false), Some(true)));
    v.push(verdict_line(rl, "L2FULL", Some(false), Some(false)));
    v.push(verdict_line(rl, "L2NOSWEEP", Some(true), None));
    v.push(padres_line(rl, 24, 49_000));
    v.push(final_line(rl, "PASS", 1, ""));
    v
}

#[test]
fn every_pinned_line_is_at_most_one_slot_wide() {
    for l in t1b_lines() {
        if slot_of(&l).is_some() {
            assert!(l.len() < PIN_WIDTH, "a pinned line must fit its slot ({} bytes): {l}", l.len());
        }
    }
    // the widest magnitudes the silicon could print (8-digit tick counts)
    assert!(r3_line("PADONLY#2", 99_999_999, 99_999_999, 99_999_999, 99_999_999, 0xff, 0xff).len() < PIN_WIDTH);
    assert!(r4_line("PADONLY#2", [99_999_999; 2], [99_999_999; 2], [99_999_999; 2]).len() < PIN_WIDTH);
    assert!(r2_line("PADONLY#2", "12.3456", "12.3456", "12.3456", "12.3456").len() < PIN_WIDTH);
    assert!(calib_line("bm", Some("L2NOSWEEP"), 1000, 1000, 99_999_999, 99_999_999, 99_999_999).len() < PIN_WIDTH);
    assert!(padres_line("bm", 99_999_999, 99_999_999).len() < PIN_WIDTH);
    // LLC-1: the widest of the new lines (8-digit ticks, the longest names)
    assert!(llc_cal_line("bm", 99_999, 99_999_999, 99_999_999, 99_999).len() < PIN_WIDTH);
    assert!(llc_bits_line("bm", &(12..=20).map(|b| (b, 100)).collect::<Vec<_>>(), 100).len() < PIN_WIDTH);
    assert!(llc_walk_line("bm", 0xffff_ffff_f000, "1g", false, false).len() < PIN_WIDTH);
    assert!(llc_cat_line("bm", 0x1f, "NoLeaf10").len() < PIN_WIDTH);
    assert!(llc_dx_line("bm", "WBINVD", 99_999_999, 9_999, "12.3456", "12.3456", 99_999_999, false).len() < PIN_WIDTH);
    assert!(llc_wbcal_line("bm", 99_999_999, 99_999_999, 99_999_999).len() < PIN_WIDTH);
    assert!(llc_verdict_line("bm", false, false, "WRONG:20", "probe").len() < PIN_WIDTH);
    assert!(r2_line("LLC-COLOURED", "12.3456", "12.3456", "12.3456", "12.3456").len() < PIN_WIDTH);
    // the LLC probe is 16,384 lines: even all-DRAM it is under 10 million ticks, and the padded switch under a million; the core type is 0x0 on a part that does not enumerate it, 0x40/0x20 on a hybrid one
    assert!(r3_line("LLC-COLOURED", 9_999_999, 9_999_999, 999_999, 999_999, 0x40, 0x20).len() < PIN_WIDTH);
    assert!(final_line("bm", "INCONCLUSIVE", 12, "no-raw-L1,no-raw-dur,no-raw-L2,pad-unmeasured").len() < PIN_WIDTH);
}

#[test]
fn the_slot_map_is_one_to_one_and_every_slot_is_used() {
    let mut seen = vec![0u32; PIN_SLOTS];
    for l in t1b_lines() {
        if let Some(s) = slot_of(&l) {
            assert!(s < PIN_SLOTS);
            seen[s] += 1;
        }
    }
    // FULL and PADONLY R2/R3 have three attempts each; every other pinned line is printed once per slot
    assert!(seen.iter().all(|&c| c == 1), "each slot is written by exactly one line of a run: {seen:?}");
    assert_eq!(OPEN_CODES.len(), synthyrion_smp::timeprot::OPEN_AFTER_FLUSH.len(), "the compact OPEN codes track the OPEN list");
}

/// **A full-length T1B log keeps the lines that decide the question, within the cap.** The sanity check first: the run really overflows (without the pinned area it WOULD age lines out: the log
/// announces dropped lines), and the early rolling lines are gone. Then every pinned line must be in the variable text, the variable must fit the cap, and NOFLUSH and PADONLY, whose rolling lines the
/// first run lost, are readable. Plant `plant_tpreport_nopin` -> the pinned lines are missing and this goes RED.
#[test]
fn a_full_length_t1b_log_keeps_the_pinned_lines_within_the_cap() {
    let mut v = Var::new();
    // the boot stage marks a hardware run writes before the scene
    for i in 0..30 {
        v.raw_note(&format!("STAGE {i} some-stage-name OK"));
    }
    for l in t1b_lines() {
        v.scene_line(&l);
    }
    let text = v.text();
    assert!(text.len() <= CRUMB_CAP, "the variable fits its cap: {} bytes", text.len());
    assert!(text.contains("[earlier lines dropped]"), "the run overflows the rolling log (otherwise this test proves nothing)");
    assert!(!text.contains("TIMEPROT TIMEPROT-RESULT r=bm scenario=NOFLUSH#1 "), "the middle rolling lines HAVE aged out (so only the pinned copies can carry the answer)");
    // every line the plan pins is present, in the pinned area (the first PIN_SLOTS * PIN_WIDTH bytes)
    let pinned = &text[..PIN_SLOTS * PIN_WIDTH];
    for l in t1b_lines() {
        if slot_of(&l).is_some() {
            assert!(pinned.contains(&l), "pinned line missing from the pinned area: {l}");
        }
    }
    // and in particular the discriminator the first run lost
    for k in 0..ATTEMPTS {
        assert!(pinned.contains(&format!("TIMEPROT-R3 s=PADONLY#{k} ")), "PADONLY#{k} R3");
        assert!(pinned.contains(&format!("TIMEPROT-R4 s=PADONLY#{k} ")), "PADONLY#{k} R4");
        assert!(pinned.contains(&format!("TIMEPROT-R3 s=FULL#{k} ")), "FULL#{k} R3");
    }
    assert!(pinned.contains("TIMEPROT-FINAL run=bm PASS red=1 why=-"));
    assert!(pinned.contains("TIMEPROT-PADRES run=bm resid=24 gap=49000 limit=1pct ok=true"));
    // LLC-1: the pair, the calibrations and every discriminating scenario survive too
    for must in ["TIMEPROT-R2 s=LLC-SHARED ", "TIMEPROT-R3 s=LLC-SHARED ", "TIMEPROT-R2 s=LLC-COLOURED ", "TIMEPROT-R3 s=LLC-COLOURED ", "TIMEPROT-LLC-CAL ", "TIMEPROT-LLC-BITS ", "TIMEPROT-LLC-WALK ", "TIMEPROT-LLC-CAT ", "TIMEPROT-LLC-VERDICT ", "TIMEPROT-LLC-WBCAL "] {
        assert!(pinned.contains(must), "{must}");
    }
    for n in DX_ORDER {
        assert!(pinned.contains(&format!("TIMEPROT-LLC-DX run=bm s={n} ")), "LLC-DX {n}");
    }
    for n in VERDICT_ORDER {
        assert!(pinned.contains(&format!(" {n} probe=")), "VERDICT {n}");
    }
}


// --- the verdict (u3k) ---------------------------------------------------------------------------------------------------------------------------

/// The facts window F printed on the test server (E3-1220 v3, bare metal): FULL and L2FULL clean, the controls show their channels, PADONLY's switch duration offset 24 ticks, NOPAD's gap about 49,000.
fn window_f_l1_l2() -> Facts {
    Facts {
        full_probe: false,
        full_switch: false,
        raw_probe: true,
        raw_switch: true,
        padonly_residual: 24,
        padonly_switch_leaks: true, // window F: the estimator DID flag it (0.73 to 0.85 bit/trial on a 24-tick offset): a finding, not a failure
        nopad_gap: 49_000,
        l2: Some(L2Facts { full_probe: false, full_switch: false, raw_probe: true }),
        llc: None,
        llc_expected: false,
    }
}

/// Window F's facts INCLUDING the LLC pair it measured (bare metal: LLC-SHARED 0.7862 bit/trial against a 0.1138 floor, LLC-COLOURED 0.9267 against 0.1202): the shared control showed its channel and the
/// coloured scenario ALSO leaked. Under the rule written in LLC-1 that is a FAIL; under the rule that was in force before, FINAL ignored the LLC and printed PASS.
fn window_f() -> Facts {
    Facts { llc: Some(LlcFacts { shared_leaks: true, coloured_leaks: true, kernel_bits_wrong: false, probe_no_signal: false }), llc_expected: true, ..window_f_l1_l2() }
}

/// **Window F, judged by the rule written for it.** The shipped mechanism (flush + L2 sweep + pad) is clean on every channel and padding without the flush leaves a 24-tick residual against a 49,000-tick
/// gap: that is a PASS with the residual REPORTED, where the old rule ("PADONLY switch must be false") printed `FAIL red=0` for it. A pad that has stopped working leaves the whole gap and FAILS.
/// Plant `plant_tpreport_padres_ignored` (the residual check always passes) -> the broken-pad case below passes and this goes RED.
#[test]
fn window_f_passes_with_the_residual_reported_and_a_broken_pad_fails() {
    let v = verdict_of(&window_f_l1_l2());
    assert_eq!((v.word, v.why.as_str()), ("PASS", ""), "{v:?}");
    assert_eq!(padres_line("bm", 24, 49_000), "TIMEPROT-PADRES run=bm resid=24 gap=49000 limit=1pct ok=true");
    // the pad stops working: PADONLY keeps the whole unpadded gap
    let broken = Facts { padonly_residual: 48_000, ..window_f_l1_l2() };
    let v = verdict_of(&broken);
    assert_eq!((v.word, v.why.as_str()), ("FAIL", "PAD-resid"), "a pad that leaves the gap must FAIL: {v:?}");
    // a residual past the limit that the estimator does NOT see (a noisy timer, e.g. a VM) is not judged either way
    let noisy = Facts { padonly_residual: 214, padonly_switch_leaks: false, nopad_gap: 2_251, ..window_f_l1_l2() };
    let v = verdict_of(&noisy);
    assert_eq!((v.word, v.why.as_str()), ("INCONCLUSIVE", "pad-noise"), "{v:?}");
    assert!(padres_line("bm", 48_000, 49_000).ends_with("ok=false"));
}

/// The threshold is 1 percent of the unpadded gap, inclusive: at a gap of 4,900 ticks a residual of 49 passes and 50 does not; a zero gap cannot be judged (None) and is INCONCLUSIVE, not a pass.
#[test]
fn the_residual_limit_is_one_percent_of_the_gap_and_a_zero_gap_cannot_be_judged() {
    assert_eq!(padonly_residual_ok(49, 4_900), Some(true));
    assert_eq!(padonly_residual_ok(50, 4_900), Some(false));
    assert_eq!(padonly_residual_ok(0, 4_900), Some(true));
    assert_eq!(padonly_residual_ok(1, 0), None);
    let v = verdict_of(&Facts { nopad_gap: 0, ..window_f_l1_l2() });
    assert_eq!((v.word, v.why.as_str()), ("INCONCLUSIVE", "pad-unmeasured"));
}

/// **A verdict word never comes without its reason, and a PASS never with one.** This is the defect of the first silicon run: `TIMEPROT-FINAL ... FAIL red=0` named nothing, because `red` counts missing
/// mitigations while the FAIL came from a measured duration channel. Every combination of the facts is run: FAIL and INCONCLUSIVE carry a non-empty `why`, PASS an empty one, and the FINAL line
/// always prints a `why=` field (`-` for a PASS), so `FAIL red=0` can only appear as `FAIL red=0 why=<reason>`.
#[test]
fn every_verdict_carries_its_reason_so_a_fail_with_zero_reds_explains_itself() {
    for bits in 0u32..(1 << 10) {
        let b = |i: u32| bits >> i & 1 != 0;
        let l2 = if b(8) { Some(L2Facts { full_probe: b(5), full_switch: b(6), raw_probe: b(7) }) } else { None };
        for (resid, gap) in [(24u64, 49_000u64), (48_000, 49_000), (5, 0)] {
            let f = Facts { full_probe: b(0), full_switch: b(1), raw_probe: b(2), raw_switch: b(3), padonly_residual: resid + u64::from(b(4)), padonly_switch_leaks: b(9), nopad_gap: gap, l2, llc: None, llc_expected: false };
            let v = verdict_of(&f);
            match v.word {
                "PASS" => assert!(v.why.is_empty(), "{f:?} -> {v:?}"),
                "FAIL" | "INCONCLUSIVE" => assert!(!v.why.is_empty(), "a {} with no reason: {f:?}", v.word),
                w => panic!("unknown verdict word {w}"),
            }
            let line = final_line("bm", v.word, 0, &v.why);
            assert!(line.contains(" why="), "{line}");
            if v.word == "FAIL" {
                assert!(!line.ends_with("why=-"), "FAIL red=0 must say why: {line}");
            }
        }
    }
    // FAIL beats INCONCLUSIVE: a leak in the shipped configuration is reported even when a control also failed to show
    let f = Facts { full_switch: true, raw_probe: false, ..window_f_l1_l2() };
    assert_eq!(verdict_of(&f).word, "FAIL");
    assert_eq!(final_line("bm", "FAIL", 0, "PAD-resid"), "TIMEPROT-FINAL run=bm FAIL red=0 why=PAD-resid");
}

// --- LLC-1 (2026-10-24): FINAL covers the LLC channel -----------------------------------------------------------------------------------------------

/// **THE MEANING CHANGE.** Before LLC-1 `verdict_of` had no LLC input, so window F's silicon facts (L1, L2 and the switch clean, the LLC pair leaking at 0.93 bit/trial) printed `PASS`: a verdict that could
/// not fail on the channel the run had just found open. Now the same facts are a `FAIL` with `why=LLC`, and the pinned FINAL line says so. The L1/L2/pad part of window F is unchanged (still PASS without the LLC).
#[test]
fn window_f_with_its_llc_pair_now_fails_why_llc_where_it_used_to_pass() {
    let v = verdict_of(&window_f());
    assert_eq!((v.word, v.why.as_str()), ("FAIL", "LLC"), "{v:?}");
    assert_eq!(final_line("bm", v.word, 0, &v.why), "TIMEPROT-FINAL run=bm FAIL red=0 why=LLC");
    // the same facts with the LLC not run and not expected (a VM) are the old PASS: a VM's FINAL says nothing about the LLC
    let v = verdict_of(&window_f_l1_l2());
    assert_eq!(v.word, "PASS");
    // closing the LLC (coloured clean, control showing) is a PASS
    let closed = Facts { llc: Some(LlcFacts { shared_leaks: true, coloured_leaks: false, kernel_bits_wrong: false, probe_no_signal: false }), ..window_f() };
    assert_eq!(verdict_of(&closed).word, "PASS");
}

/// A bare-metal run whose LLC pair did not run is INCONCLUSIVE (`llc-unrun`), never a pass; a clean coloured scenario beside a shared scenario that showed NOTHING cannot say the colouring closed anything
/// (`no-raw-LLC`); a probe whose positive control did not evict says nothing about the bits (`llc-nosig`); the kernel's own colour bits not being set-index bits is a FAIL (`LLC-bits`) even when the
/// scenario happened to be clean.
#[test]
fn the_llc_fact_cannot_pass_unmeasured_or_without_its_control() {
    let ok = LlcFacts { shared_leaks: true, coloured_leaks: false, kernel_bits_wrong: false, probe_no_signal: false };
    let w = |llc: Option<LlcFacts>, expected: bool| verdict_of(&Facts { llc, llc_expected: expected, ..window_f_l1_l2() });
    assert_eq!(w(None, true).why, "llc-unrun");
    assert_eq!(w(None, true).word, "INCONCLUSIVE");
    assert_eq!(w(Some(LlcFacts { shared_leaks: false, ..ok }), true).why, "no-raw-LLC");
    assert_eq!(w(Some(LlcFacts { probe_no_signal: true, ..ok }), true).why, "llc-nosig");
    let v = w(Some(LlcFacts { kernel_bits_wrong: true, ..ok }), true);
    assert_eq!((v.word, v.why.as_str()), ("FAIL", "LLC-bits"));
    let v = w(Some(LlcFacts { coloured_leaks: true, kernel_bits_wrong: true, ..ok }), true);
    assert_eq!((v.word, v.why.as_str()), ("FAIL", "LLC,LLC-bits"));
    assert_eq!(w(Some(ok), true).word, "PASS");
}

/// Every combination of the LLC facts: a FAIL/INCONCLUSIVE carries a reason, a PASS none, and the pinned FINAL line always fits its slot, even for the longest list of reasons (the cut keeps a count
/// of what it dropped, `,+N`).
#[test]
fn every_llc_combination_has_a_reason_and_its_final_line_fits_the_slot() {
    for bits in 0u32..(1 << 8) {
        let b = |i: u32| bits >> i & 1 != 0;
        let l2 = Some(L2Facts { full_probe: b(0), full_switch: b(1), raw_probe: b(2) });
        let llc = if b(3) { Some(LlcFacts { shared_leaks: b(4), coloured_leaks: b(5), kernel_bits_wrong: b(6), probe_no_signal: b(7) }) } else { None };
        for expected in [false, true] {
            let f = Facts { full_probe: b(0), full_switch: b(1), raw_probe: b(2), raw_switch: b(3), padonly_residual: 5, padonly_switch_leaks: false, nopad_gap: 0, l2, llc, llc_expected: expected };
            let v = verdict_of(&f);
            match v.word {
                "PASS" => assert!(v.why.is_empty()),
                _ => assert!(!v.why.is_empty(), "{f:?}"),
            }
            let line = final_line("bm", v.word, 12, &v.why);
            assert!(line.len() < PIN_WIDTH, "{} bytes: {line}", line.len());
        }
    }
    // the cut: a very long list keeps whole reasons and counts the rest
    let line = final_line("bm", "INCONCLUSIVE", 12, "no-raw-L1,no-raw-dur,no-raw-L2,no-raw-LLC,llc-nosig,pad-unmeasured");
    assert!(line.len() < PIN_WIDTH && line.contains(",+"), "{line}");
    assert!(line.contains("no-raw-L1,no-raw-dur"), "{line}");
}

/// The LLC lines are pinned in slots 25..=40 and nowhere else, and the slot map has no gap.
#[test]
fn the_llc_lines_have_their_own_slots() {
    assert_eq!(slot_of(&llc_verdict_line("bm", true, true, "ok", "leaf4")), Some(25));
    assert_eq!(slot_of(&r2_line("LLC-SHARED", 1, 1, 1, 1)), Some(26));
    assert_eq!(slot_of(&r3_line("LLC-SHARED", 1, 1, 1, 1, 0, 0)), Some(27));
    assert_eq!(slot_of(&r2_line("LLC-COLOURED", 1, 1, 1, 1)), Some(28));
    assert_eq!(slot_of(&r3_line("LLC-COLOURED", 1, 1, 1, 1, 0, 0)), Some(29));
    assert_eq!(slot_of(&llc_cal_line("bm", 1, 1, 2, 3)), Some(30));
    assert_eq!(slot_of(&llc_bits_line("bm", &[(12, 0)], 100)), Some(31));
    assert_eq!(slot_of(&llc_walk_line("bm", 0, "2m", true, true)), Some(32));
    assert_eq!(slot_of(&llc_cat_line("bm", 0xd, "NoLeaf10")), Some(33));
    for (i, n) in DX_ORDER.iter().enumerate() {
        assert_eq!(slot_of(&llc_dx_line("bm", n, 1, 1, 1, 1, 1, true)), Some(34 + i), "{n}");
    }
    assert_eq!(slot_of(&llc_wbcal_line("bm", 1, 2, 3)), Some(41));
    assert_eq!(PIN_SLOTS, 42);
    assert_eq!(slot_of("TIMEPROT-LLC-DX run=bm s=NOSUCH gap=1"), None, "an unknown discriminator has no slot");
}

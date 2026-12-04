// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The time-protection scene's report lines, and which of them are PINNED (TIME-PROT-1, u3i).** The test server has no serial cable: its only record is the non-volatile variable `SynthyrionDomLog`, capped at
//! [`CRUMB_CAP`] = 7,000 bytes, whose rolling log drops its OLDEST lines when full (`synthyrion_driver::crumblog`). MEASURED 2026-10-23, the first T1B run built from 2d8b12915: the log overflowed and
//! the lines that decide the question were gone -- FULL#0's R3, FULL#1 and #2, every NOFLUSH line and every PADONLY RESULT/R2/R3 line (the PADONLY `switch_med` bit0/bit1 numbers are the discriminator
//! for the one finding still RED) -- while their VERDICT lines survived.
//!
//! The fix is the pinned area of `synthyrion_driver::crumblog::PinnedLog`: [`PIN_SLOTS`] fixed-width ([`PIN_WIDTH`]) lines in front of the log, rewritten in place and never aged out. This module is the PURE
//! half: it formats the lines (the scene prints exactly these strings) and says, for a line, which slot it belongs in ([`slot_of`]). The pinned set:
//!
//! | slots | line |
//! |---|---|
//! | 0 | `TIMEPROT-FINAL` |
//! | 1..=6 | `TIMEPROT-VERDICT` of FULL, NOFLUSH, PADONLY, NOPAD, L2FULL, L2NOSWEEP |
//! | 7..=12 | `TIMEPROT-R2` then `-R3` of FULL#0..2 (R2 in 7..=9, R3 in 10..=12) |
//! | 13..=18 | `TIMEPROT-R2` then `-R3` of PADONLY#0..2 (R2 in 13..=15, R3 in 16..=18) |
//! | 19, 20 | `TIMEPROT-CALIB` of the full mechanism and of the L2NOSWEEP control |
//! | 21..=23 | `TIMEPROT-R4` of PADONLY#0..2 (the spread of the padded switch duration: 10th and 90th percentile per secret bit, max) |
//! | 24 | `TIMEPROT-PADRES` (u3k: the residual of padding without the flush, beside the unpadded gap it is judged against) |
//! | 25 | `TIMEPROT-LLC-VERDICT` (LLC-1: the shared control and the coloured scenario's flags, and the kernel's colour-bit check) |
//! | 26..=29 | `TIMEPROT-R2` then `-R3` of LLC-SHARED (26, 27) and LLC-COLOURED (28, 29) |
//! | 30 | `TIMEPROT-LLC-CAL` (the receiver's all-hit and all-miss probe: the span every LLC gap is read against) |
//! | 31 | `TIMEPROT-LLC-BITS` (the eviction probe: for each physical-address bit 12..=20, the percent of repetitions in which flipping it still evicted) |
//! | 32 | `TIMEPROT-LLC-WALK` (the page-table walk of the LLC pool: virtual = physical? page size) |
//! | 33 | `TIMEPROT-LLC-CAT` (CPUID leaves 7, 0x10: is Cache Allocation Technology there) |
//! | 34..=40 | `TIMEPROT-LLC-DX` of the discriminating scenarios, in [`DX_ORDER`] |
//! | 41 | `TIMEPROT-LLC-WBCAL` (the cost of the WBINVD fallback, calibrated like the padding budget) |
//!
//! Every pinned line is at most [`PIN_WIDTH`] - 1 bytes (a test). PLANT (`plant_tpreport_nopin`): [`slot_of`] says no line is pinned, so the lines above age out of a full log again; the test that
//! replays a full-length T1B log through the real `PinnedLog` goes RED.
use alloc::format;
use alloc::string::String;
use core::fmt::Display;

/// The size of the `SynthyrionDomLog` variable (`boot_uefi/src/crumb.rs` asserts it equals its own `CAP`).
pub const CRUMB_CAP: usize = 7000;
/// Bytes of each pinned line, newline included.
pub const PIN_WIDTH: usize = 96;
/// Pinned lines.
pub const PIN_SLOTS: usize = 42;
/// The discriminating LLC scenarios, in pinned-slot order (slot = 34 + index): the same coloured receiver with a different sender, or a different switch, so the residual's CAUSE can be read off.
/// LOAD (the sender loads instead of stores: no dirty lines), TLB1 (the sender touches ONE line per page of the same pages: TLB and page-walk pressure with almost no cache footprint), SPIN (ALU work for
/// about the same time: frequency, power and clock effects), NULL (the sender does nothing: the estimator must say no channel, the control that CAN'T fire), TLBF (the shipped coloured scenario with the
/// optional TLB flush in the plan: the closure candidate), WBINVD (uncoloured, `WBINVD` on every switch: the costly fallback), LISTED (LLC-3: the coloured scenario with the senders and the receiver walking heap LISTS of line addresses, as every window before LLC-3 did; LLC-SHARED and LLC-COLOURED now walk list-free page arrays kept in their own colours).
pub const DX_ORDER: [&str; 7] = ["LOAD", "TLB1", "SPIN", "NULL", "TLBF", "WBINVD", "LISTED"];
/// The scenario names, in verdict-slot order (slot = 1 + index).
pub const VERDICT_ORDER: [&str; 6] = ["FULL", "NOFLUSH", "PADONLY", "NOPAD", "L2FULL", "L2NOSWEEP"];
/// Attempts per scenario (`timeprot_scene.rs` `ATTEMPTS`).
pub const ATTEMPTS: usize = 3;

/// `TIMEPROT-RESULT`: the counts and the flag of one attempt. `rl` is the short run tag (`bm` / `vm`).
pub fn result_line(rl: &str, name: &str, n: usize, dropped: usize, overruns: usize, leaks: bool) -> String {
    format!("TIMEPROT-RESULT r={rl} scenario={name} n={n} drop={dropped} ov={overruns} leaks={leaks}")
}

/// `TIMEPROT-R2`: the information of both observables and their noise floors.
pub fn r2_line(name: &str, probe_bits: impl Display, probe_floor: impl Display, switch_bits: impl Display, switch_floor: impl Display) -> String {
    format!("TIMEPROT-R2 s={name} probe_bits={probe_bits}/{probe_floor} switch_bits={switch_bits}/{switch_floor} (bits/floor)")
}

/// `TIMEPROT-R3`: the per-secret-bit medians of the probe time and of the switch duration.
pub fn r3_line(name: &str, p0: u64, p1: u64, s0: u64, s1: u64, core0: u32, core1: u32) -> String {
    format!("TIMEPROT-R3 s={name} probe_med={p0}/{p1} switch_med={s0}/{s1} core={core0:#x}/{core1:#x}")
}

/// `TIMEPROT-R4`: the SPREAD of the switch duration, per secret bit (`[bit0, bit1]`): 10th percentile, 90th percentile, maximum. A padded switch that hides its duration has a spread of a few ticks and the
/// same for both bits; a systematic offset between the bits (a store-buffer residual) shows in the percentiles; a budget that is too small shows as a maximum far past the others.
pub fn r4_line(name: &str, p10: [u64; 2], p90: [u64; 2], max: [u64; 2]) -> String {
    format!("TIMEPROT-R4 s={name} p10={}/{} p90={}/{} max={}/{}", p10[0], p10[1], p90[0], p90[1], max[0], max[1])
}

/// `TIMEPROT-VERDICT`: one scenario's verdict, compact. `None` = the observable is not part of that scenario's question (`-`).
pub fn verdict_line(rl: &str, name: &str, probe_leaks: Option<bool>, switch_leaks: Option<bool>) -> String {
    fn f(v: Option<bool>) -> &'static str {
        match v {
            Some(true) => "true",
            Some(false) => "false",
            None => "-",
        }
    }
    format!("TIMEPROT-VERDICT run={rl} {name} probe={} switch={}", f(probe_leaks), f(switch_leaks))
}

/// `TIMEPROT-FINAL`: the verdict word, the number of RED mitigations (`red`: what this CPU does not provide) and WHY (`why`: the measured reasons, `-` for a PASS). Two different things: `red` counts
/// missing mitigations, `why` names measured failures, so `FAIL red=0 why=PAD-resid` reads as what it is.
///
/// The line is pinned in a [`PIN_WIDTH`] slot. When every reason would not fit (only an INCONCLUSIVE with most controls missing can be that long) the reasons are cut at a comma and the rest is counted
/// as `+N` (a reason is never dropped silently); a FAIL's reasons always fit (a test builds the longest).
pub fn final_line(rl: &str, verdict: &str, red: usize, why: &str) -> String {
    let head = format!("TIMEPROT-FINAL run={rl} {verdict} red={red} why=");
    if why.is_empty() {
        return format!("{head}-");
    }
    let room = PIN_WIDTH - 1 - head.len();
    if why.len() <= room {
        return format!("{head}{why}");
    }
    let parts: alloc::vec::Vec<&str> = why.split(',').collect();
    let mut kept = String::new();
    let mut n = 0;
    for (i, p) in parts.iter().enumerate() {
        let left = parts.len() - i;
        // keep a part only if the "+N" marker for the rest still fits after it
        let marker = format!(",+{}", left - 1);
        let need = kept.len() + usize::from(!kept.is_empty()) + p.len() + if left > 1 { marker.len() } else { 0 };
        if need > room {
            break;
        }
        if !kept.is_empty() {
            kept.push(',');
        }
        kept.push_str(p);
        n += 1;
    }
    let rest = parts.len() - n;
    if rest > 0 {
        kept.push_str(&format!(",+{rest}"));
    }
    format!("{head}{kept}")
}

/// `TIMEPROT-CALIB`: the padding budget's calibration. `control` = `Some("L2NOSWEEP")` for the control's own calibration.
pub fn calib_line(rl: &str, control: Option<&str>, n: usize, kept: usize, med: u64, max: u64, budget: u64) -> String {
    match control {
        Some(c) => format!("TIMEPROT-CALIB run={rl} {c} n={n} kept={kept} med={med} max={max} budget={budget}"),
        None => format!("TIMEPROT-CALIB run={rl} n={n} kept={kept} med={med} max={max} budget={budget}"),
    }
}

/// Which pinned slot a printed line belongs in, if any. Pure: it reads only the line's own words.
pub fn slot_of(line: &str) -> Option<usize> {
    if cfg!(feature = "plant_tpreport_nopin") {
        return None;
    }
    let mut w = line.split_whitespace();
    let kind = w.next()?;
    match kind {
        "TIMEPROT-FINAL" => Some(0),
        "TIMEPROT-PADRES" => Some(24),
        "TIMEPROT-LLC-VERDICT" => Some(25),
        "TIMEPROT-LLC-CAL" => Some(30),
        "TIMEPROT-LLC-BITS" => Some(31),
        "TIMEPROT-LLC-WALK" => Some(32),
        "TIMEPROT-LLC-CAT" => Some(33),
        "TIMEPROT-LLC-WBCAL" => Some(41),
        "TIMEPROT-LLC-DX" => {
            let name = w.nth(1)?.strip_prefix("s=")?; // skip `run=..`
            DX_ORDER.iter().position(|v| *v == name).map(|i| 34 + i)
        }
        "TIMEPROT-VERDICT" => {
            let name = w.nth(1)?; // skip `run=..`
            VERDICT_ORDER.iter().position(|v| *v == name).map(|i| 1 + i)
        }
        "TIMEPROT-R2" | "TIMEPROT-R3" | "TIMEPROT-R4" => {
            let s = w.next()?.strip_prefix("s=")?;
            // the LLC pair has no attempt number
            match (kind, s) {
                ("TIMEPROT-R2", "LLC-SHARED") => return Some(26),
                ("TIMEPROT-R3", "LLC-SHARED") => return Some(27),
                ("TIMEPROT-R2", "LLC-COLOURED") => return Some(28),
                ("TIMEPROT-R3", "LLC-COLOURED") => return Some(29),
                _ => {}
            }
            let (name, k) = s.split_once('#')?;
            let k: usize = k.parse().ok().filter(|k| *k < ATTEMPTS)?;
            let base = match (kind, name) {
                ("TIMEPROT-R2", "FULL") => 7,
                ("TIMEPROT-R3", "FULL") => 10,
                ("TIMEPROT-R2", "PADONLY") => 13,
                ("TIMEPROT-R3", "PADONLY") => 16,
                ("TIMEPROT-R4", "PADONLY") => 21,
                _ => return None,
            };
            Some(base + k)
        }
        "TIMEPROT-CALIB" => {
            if line.contains(" L2NOSWEEP ") {
                Some(20)
            } else {
                Some(19)
            }
        }
        _ => None,
    }
}

/// The short codes of the OPEN list, parallel to `timeprot::OPEN_AFTER_FLUSH` (a test keeps them the same length): one compact line replaces seven long ones (about 1.5 KB of a 7 KB log).
pub const OPEN_CODES: [&str; 7] = ["L2/LLC-by-colour-only", "TLB", "BHB-beyond-IBPB", "SBDR/SSDP-buffers", "prefetch/DRAM", "power", "SMT-concurrency"];

/// The one OPEN line.
pub fn open_line(rl: &str) -> String {
    let mut s = format!("TIMEPROT-OPEN run={rl}");
    for c in OPEN_CODES {
        s.push(' ');
        s.push_str(c);
    }
    s
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// THE VERDICT (u3k): what the run concluded, and WHY. A pure function of the measured facts, so it is tested, not trusted.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------

/// How much of the UNPADDED flush-duration gap a padded switch without the flush may leave: [`RESIDUAL_PERCENT`] percent. WINDOW F (test server, E3-1220 v3, bare metal, 2026-10-23): the unpadded switch
/// duration differs by about 49,000 ticks between the two secrets (NOPAD: the flush time depends on how many dirty lines the outgoing domain left); padding WITHOUT the flush (PADONLY) cut that to a
/// constant offset of 24 ticks at every percentile (bit0 p10/p90/max 87372/87384/87396, bit1 87380/87404/87408), a residual of 0.05 percent of the gap. One percent is twenty times that residual and
/// 100 times smaller than the channel the pad exists to hide; a pad that stops working leaves the whole gap (100 percent) and is far past it.
pub const RESIDUAL_PERCENT: u64 = 1;

/// Is the residual duration difference of the padded-but-unflushed switch (`residual` = the largest |median(bit 1) - median(bit 0)| over the attempts, in ticks) small against the unpadded gap
/// (`unpadded_gap` = the smallest |median difference| of the flushed, UNPADDED scenario over the attempts)? `None` when the gap is zero: there is nothing to compare against, and the verdict says so
/// (INCONCLUSIVE), it does not pass. PLANT (`plant_tpreport_padres_ignored`): always `Some(true)`, so a pad that stopped working would pass.
pub fn padonly_residual_ok(residual: u64, unpadded_gap: u64) -> Option<bool> {
    if cfg!(feature = "plant_tpreport_padres_ignored") {
        return Some(true);
    }
    if unpadded_gap == 0 {
        return None;
    }
    Some(residual.saturating_mul(100) <= unpadded_gap.saturating_mul(RESIDUAL_PERCENT))
}

/// `TIMEPROT-PADRES`: the measured residual of padding without the flush, beside the unpadded gap it is judged against. PINNED (slot 24).
pub fn padres_line(rl: &str, residual: u64, unpadded_gap: u64) -> String {
    let ok = match padonly_residual_ok(residual, unpadded_gap) {
        Some(true) => "true",
        Some(false) => "false",
        None => "na",
    };
    format!("TIMEPROT-PADRES run={rl} resid={residual} gap={unpadded_gap} limit={}pct ok={ok}", RESIDUAL_PERCENT)
}

/// The L2 scenarios' facts (present only when the plan sweeps the L2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct L2Facts {
    /// L2FULL showed a probe channel / a switch-duration channel (must be neither).
    pub full_probe: bool,
    pub full_switch: bool,
    /// L2NOSWEEP showed its probe channel (must: the control).
    pub raw_probe: bool,
}

/// Everything the verdict reads. `*_probe` / `*_switch` = "a channel was measured" for that scenario's observable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    pub full_probe: bool,
    pub full_switch: bool,
    /// NOFLUSH (nothing at all): the raw L1 probe channel and the raw duration channel (both must show: they are the controls).
    pub raw_probe: bool,
    pub raw_switch: bool,
    /// PADONLY: the largest |median difference| of its switch duration over the attempts, in ticks, and whether the estimator measured a duration channel there (beyond its noise floor and the 0.10 bit
    /// resolution). A residual past the limit counts as a FAILURE only when the estimator says it is real; past the limit but inside the noise it is `pad-noise` (INCONCLUSIVE): the run cannot tell a
    /// broken pad from a timer that is noisy (a VM), and it says so instead of failing or passing.
    pub padonly_residual: u64,
    pub padonly_switch_leaks: bool,
    /// NOPAD (flush, no pad): the smallest |median difference| of its switch duration over the attempts, in ticks.
    pub nopad_gap: u64,
    pub l2: Option<L2Facts>,
    /// LLC-1: the LLC pair's facts. `None` = the pair did not run.
    pub llc: Option<LlcFacts>,
    /// LLC-1: the pair SHOULD have run (bare metal with a usable LLC geometry). A VM cannot judge the LLC (guest-physical colours are not host colours), so a VM's FINAL says nothing about it and
    /// this is false there; on bare metal a pair that did not run is INCONCLUSIVE (`llc-unrun`), never a pass.
    pub llc_expected: bool,
}

/// What the LLC pair measured (LLC-1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LlcFacts {
    /// LLC-SHARED (both domains share every colour) showed a probe channel (must: the control that proves the receiver can see an LLC eviction at all).
    pub shared_leaks: bool,
    /// LLC-COLOURED (the shipped mechanism: disjoint colours, flush, L2 sweep, pad) showed a probe or switch-duration channel. MUST NOT.
    pub coloured_leaks: bool,
    /// The kernel's colour bits (leaf 4, capped) are NOT all set-index bits of this cache per the eviction probe (`BitsCheck::WrongBit`): the colouring the kernel would apply does not partition it.
    pub kernel_bits_wrong: bool,
    /// The eviction probe's positive control did not evict, so it says nothing about the bits (`BitsCheck::NoSignal`).
    pub probe_no_signal: bool,
}

/// The verdict word and the reasons behind it. `why` is empty only for PASS.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verdict {
    pub word: &'static str,
    pub why: String,
}

/// Reason codes (LLC-1 adds `LLC` / `LLC-bits`: the coloured LLC leaked / the kernel's colour bits are not set-index bits; `no-raw-LLC`: the shared-LLC control did not show; `llc-nosig`: the eviction probe's control did not evict; `llc-unrun`: bare metal but the pair did not run): `FULL-p` / `FULL-s` (the shipped configuration leaked through the probe / the switch duration), `L2-p` / `L2-s` (the same for L2FULL), `PAD-resid` (padding no longer removes the
/// duration gap, measured as a real channel), `pad-noise` (the residual is past the limit but inside the estimator's noise: not judged), `no-raw-L1` / `no-raw-dur` / `no-raw-L2` (a control that must show its channel did not), `pad-unmeasured` (no unpadded gap to judge the residual against). Short on purpose: the
/// FINAL line is pinned in a 96-byte slot (a test builds the longest possible one).
/// **The verdict.** FAIL when a measured channel is open where the shipped mechanism must close it (FULL, L2FULL), or when padding no longer removes the duration gap (PADONLY residual past
/// [`RESIDUAL_PERCENT`] of the unpadded gap). INCONCLUSIVE when nothing leaked in the shipped configuration but a control that must show its channel did not (so the run cannot say what closed it) or the
/// residual could not be judged. PASS otherwise. Every FAIL and INCONCLUSIVE carries its reasons: a verdict word with no reason (the first silicon run printed `FAIL red=0`) cannot be produced.
///
/// NOTE on the PADONLY estimator flag: PADONLY's `switch_leaks` is expected to read TRUE on silicon (window F: 0.73 to 0.85 bit per trial on a 24-tick offset). That is a FINDING, printed as the
/// residual, not a failure: padding without the flush leaves a small secret-correlated offset (the pending-store drain), so the FLUSH is required and the pad alone is not enough. What is judged is the
/// SIZE of the residual against the gap the pad exists to hide.
pub fn verdict_of(f: &Facts) -> Verdict {
    let mut fail: alloc::vec::Vec<&'static str> = alloc::vec::Vec::new();
    if f.full_probe {
        fail.push("FULL-p");
    }
    if f.full_switch {
        fail.push("FULL-s");
    }
    if let Some(l2) = f.l2 {
        if l2.full_probe {
            fail.push("L2-p");
        }
        if l2.full_switch {
            fail.push("L2-s");
        }
    }
    // LLC-1 (2026-10-24): FINAL covers the LLC channel. Until then a coloured LLC that leaked (window F: 0.93 bit/trial) printed PASS, a verdict that could not fail.
    // PLANT (`plant_tpreport_llc_ignored`): the LLC fact is not read, the pre-LLC-1 verdict: window F's facts pass again and the host test goes RED.
    if let Some(llc) = f.llc.filter(|_| !cfg!(feature = "plant_tpreport_llc_ignored")) {
        if llc.coloured_leaks {
            fail.push("LLC");
        }
        if llc.kernel_bits_wrong {
            fail.push("LLC-bits");
        }
    }
    let resid = padonly_residual_ok(f.padonly_residual, f.nopad_gap);
    if resid == Some(false) && f.padonly_switch_leaks {
        fail.push("PAD-resid");
    }
    let mut inc: alloc::vec::Vec<&'static str> = alloc::vec::Vec::new();
    if !f.raw_probe {
        inc.push("no-raw-L1");
    }
    if !f.raw_switch {
        inc.push("no-raw-dur");
    }
    if let Some(l2) = f.l2 {
        if !l2.raw_probe {
            inc.push("no-raw-L2");
        }
    }
    match f.llc {
        Some(llc) => {
            if !llc.shared_leaks {
                inc.push("no-raw-LLC");
            }
            if llc.probe_no_signal {
                inc.push("llc-nosig");
            }
        }
        None if f.llc_expected => inc.push("llc-unrun"),
        None => {}
    }
    if resid.is_none() {
        inc.push("pad-unmeasured");
    }
    if resid == Some(false) && !f.padonly_switch_leaks {
        inc.push("pad-noise");
    }
    let join = |v: &alloc::vec::Vec<&'static str>| -> String {
        let mut s = String::new();
        for (i, w) in v.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            s.push_str(w);
        }
        s
    };
    if !fail.is_empty() {
        Verdict { word: "FAIL", why: join(&fail) }
    } else if !inc.is_empty() {
        Verdict { word: "INCONCLUSIVE", why: join(&inc) }
    } else {
        Verdict { word: "PASS", why: String::new() }
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// The LLC lines (LLC-1, 2026-10-24). Every one is pinned (slots 25..=40) and fits its 96-byte slot (a test builds the widest).
// ---------------------------------------------------------------------------------------------------------------------------------------------------------

/// `TIMEPROT-LLC-VERDICT`: the control, the shipped coloured scenario and the kernel's colour-bit check. `bits` is `ok`, `WRONG:<bit>`, `nosig` or `unmeasured`.
/// `src` is where the pair's colour bits came from: `leaf4` (the kernel's own derivation) or `probe` (the bits the eviction probe measured).
pub fn llc_verdict_line(rl: &str, shared_leaks: bool, coloured_leaks: bool, bits: &str, src: &str) -> String {
    format!("TIMEPROT-LLC-VERDICT run={rl} shared={shared_leaks} coloured={coloured_leaks} bits={bits} src={src}")
}

/// `TIMEPROT-LLC-CAL`: the receiver's probe time with every line an LLC hit (`hit`) and with every line flushed to DRAM (`miss`), in ticks, for `lines` lines (the span `miss - hit` is what every LLC gap
/// is read against), and `thr`, the single-line reload time above which the eviction probe calls a line evicted.
pub fn llc_cal_line(rl: &str, lines: usize, hit: u64, miss: u64, thr: u64) -> String {
    format!("TIMEPROT-LLC-CAL run={rl} lines={lines} hit={hit} miss={miss} thr={thr}")
}

/// `TIMEPROT-LLC-BITS`: the eviction probe. `rows` = `(bit, evict_pct)` for bits 12..=20 in order (`<bit>=<percent>`); `s=` = the positive control's percent (every set-index bit equal: must be high).
pub fn llc_bits_line(rl: &str, rows: &[(u32, u32)], same: u32) -> String {
    let mut s = format!("TIMEPROT-LLC-BITS run={rl}");
    for (b, p) in rows {
        s.push_str(&format!(" {b}={p}"));
    }
    s.push_str(&format!(" s={same}"));
    s
}

/// `TIMEPROT-LLC-WALK`: the page-table walk of the LLC pool. `size` is `4k`, `2m`, `1g` or `-` (not walked); `va_eq_pa` says whether the sampled pages translate to themselves.
pub fn llc_walk_line(rl: &str, cr3: u64, size: &str, va_eq_pa: bool, pool_contig: bool) -> String {
    format!("TIMEPROT-LLC-WALK run={rl} cr3={cr3:#x} page={size} va_eq_pa={va_eq_pa} pool_contig={pool_contig}")
}

/// `TIMEPROT-LLC-CAT`: the Cache Allocation Technology answer.
pub fn llc_cat_line(rl: &str, max_leaf: u32, answer: &str) -> String {
    format!("TIMEPROT-LLC-CAT run={rl} max_leaf={max_leaf:#x} cat={answer}")
}

/// `TIMEPROT-LLC-DX`: one discriminating scenario. `gap` = |median probe(bit 1) - median probe(bit 0)| in ticks, `pm` = that gap in permille of the all-hit/all-miss span, `bits`/`floor` = the
/// estimator's probe information and noise floor (`b=`), `swd` = |median switch duration(bit 1) - (bit 0)|, `lk` = the estimator's flag (1 = a channel on the probe or the duration).
#[allow(clippy::too_many_arguments)] // one argument per field of the one printed record; a wrapper struct would only rename them
pub fn llc_dx_line(rl: &str, name: &str, gap: u64, pm: u64, bits: impl Display, floor: impl Display, swd: u64, leaks: bool) -> String {
    format!("TIMEPROT-LLC-DX run={rl} s={name} gap={gap} pm={pm} b={bits}/{floor} swd={swd} lk={}", u8::from(leaks))
}

/// `TIMEPROT-LLC-WBCAL`: the WBINVD fallback's switch cost, calibrated like the padding budget (a worst case with the LLC dirty): median, maximum, budget, in ticks.
pub fn llc_wbcal_line(rl: &str, med: u64, max: u64, budget: u64) -> String {
    format!("TIMEPROT-LLC-WBCAL run={rl} med={med} max={max} budget={budget}")
}

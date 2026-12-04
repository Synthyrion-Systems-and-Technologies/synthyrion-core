// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F27a two-CPU guest TIME MODEL: the exit budget and wall limit DERIVED from measured per-boot counts (F27A-SMP-DECISION: "time model keeps trapped TSC (deterministic) with a derived exit budget").**
//!
//! The design (decided, not new): the guest's TSC is TRAPPED (RDTSC exiting) and answered from ONE virtual clock that both CPUs share, so virtual time is a function of the guest's own
//! execution (1 us per exit plus the cycles of every full VMX-preemption slice), never of how busy the host was. Offsetting alone is rejected by measurement (an 18,001-cycle cross-CPU warp
//! at AP bring-up; virtual time that depended on host load). The price is one VM exit per TSC read, so the run needs a larger exit budget than the untrapped scene, and that budget must come
//! from the measured counts, not from a guess that quietly runs out (run 45 ran out of 1.6 M exits at 1.51 M reads with the boot unfinished).
//!
//! Measured inputs (every one is a number printed by the two-CPU scene, `rdtsc_exits` and the exit counters; the sources are named so a later measurement replaces them):
//! * `OTHER_EXITS_MEASURED` = 550,000: the non-RDTSC exits of a boot (run 42, 1.27 M exits of which 884 k RDTSC; the untrapped scene's own boots end near 0.5 M).
//! * `RDTSC_READS_FLOOR` = 1,510,000: the reads counted in run 45 UP TO ITS STOPPING POINT with the boot unfinished, so a LOWER bound; the plan's per-boot figure is 1.0 to 1.5 M.
//! * `MARGIN_PERCENT` = 50, the plan's margin.
//! * `WALL_US_PER_EXIT` = 900: the measured cost of one trapped exit under nested VT-x (about 0.7 ms) plus 25 percent.

/// Non-RDTSC exits in one boot (run 42).
pub const OTHER_EXITS_MEASURED: u64 = 550_000;
/// RDTSC exits counted up to the stopping point of run 45 (a lower bound for a whole boot).
pub const RDTSC_READS_FLOOR: u64 = 1_510_000;
/// Margin over the sum, in percent.
pub const MARGIN_PERCENT: u64 = 50;
/// Wall microseconds one trapped exit may cost under nested virtualisation (measured about 700).
pub const WALL_US_PER_EXIT: u64 = 900;
/// The untrapped two-CPU scene's budget (what it ran with since 2026-11-05; 20 of 20 runs finish inside it).
pub const UNTRAPPED_BUDGET: u64 = 1_600_000;

/// The two-CPU scene's exit budget. Untrapped: the proven 1,600,000. With the trapped TSC: every measured read and every other exit, plus the margin, rounded UP to a whole 500,000.
pub const fn smp_exit_budget(virtual_tsc: bool) -> u64 {
    if !virtual_tsc {
        return UNTRAPPED_BUDGET;
    }
    // saturating arithmetic (census R1: a plain multiply carries an overflow assert and the function would be BLOCKED); every operand is a small constant, so nothing ever saturates
    let sum = OTHER_EXITS_MEASURED.saturating_add(RDTSC_READS_FLOOR);
    let with_margin = sum.saturating_add(sum.saturating_mul(MARGIN_PERCENT) / 100);
    with_margin.div_ceil(500_000).saturating_mul(500_000)
}

/// The wall limit (seconds) a run with `budget` exits needs at the measured cost per trapped exit, rounded UP to a whole minute. The scene's stop BY NAME at the budget must come before this limit, never after.
pub const fn smp_wall_limit_secs(budget: u64) -> u64 {
    (budget.saturating_mul(WALL_US_PER_EXIT) / 1_000_000).div_ceil(60).saturating_mul(60)
}

/// The budget as the `u32` the hardware run loop takes, or `None` if it does not FIT. FAILS CLOSED: never a truncation (a smaller budget stops a boot early and reads as a guest failure) and never a
/// silent saturation (a different budget than the one derived and printed). The scene turns `None` into a BUILD error (a const-evaluation panic), so a budget that outgrows `u32` cannot ship.
pub const fn budget_u32(budget: u64) -> Option<u32> {
    if budget > u32::MAX as u64 {
        None
    } else {
        Some(budget as u32)
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// G-TSC (ARC-KERN-031, F27A-NEXT unit D): what the guest reads for RDTSC when the TSC is trapped. RED against stubs first (tests/tsc_granule.rs, log F27A-D_logs/20261114_173710_RED_step1.log: 5 of 5 RED), then these.
// The guest's TSC is the VMM's ONE virtual clock: it advances by `ns_per_exit` per exit (every trapped read is an exit) and by whole VMX-preemption slices, never by anything the host measured. So two reads
// differ by at least G, and the guest cannot time an access shorter than G with the TSC. NOT claimed: that no timing channel remains. The guest's own timer ticks (a loop's iterations per slice: the slice is a
// CYCLE count) and a counting thread on a second vCPU are clocks this does not touch; they are measured and stated in ARC-KERN-031 section 6e.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------

/// The granule G: the least step, in guest TSC cycles, between two consecutive trapped reads: `vmm::DEFAULT_NS_PER_EXIT` (1,000 ns) x `vmm::GUEST_TSC_KHZ` (2,000,000 kHz) / 10^6 = 2,000 cycles = 1 us at the
/// guest's 2 GHz. Not a tunable: it is what the VMM already assumes (pinned by `tests/tsc_granule.rs`). It is about 7 to 10 times the gap between a cache hit and a miss (roughly 4 versus 200 to 300 cycles).
pub const TSC_GRANULE_CYCLES: u64 = 2_000;

/// What the guest reads for RDTSC: the VMM's one virtual clock in guest TSC cycles (`host_tsc` is the hardware counter; the answer must not depend on it).
/// Saturating arithmetic (census R1): a clock is not a range path, and an overflow assert would block the function.
/// PLANT (`plant_tsc_host_leak`, never shipped): the answer carries the host counter's low bits, finer than G and dependent on how busy the host was (what offsetting alone gave: run 31's 18,001-cycle warp).
pub const fn guest_tsc(virt_ns: u64, tsc_khz: u64, host_tsc: u64) -> u64 {
    let v = virt_ns.saturating_mul(tsc_khz) / 1_000_000;
    if cfg!(feature = "plant_tsc_host_leak") {
        return v.saturating_add(host_tsc & 0x3FF);
    }
    let _ = host_tsc;
    v
}

/// The least difference between two consecutive trapped reads: each read is an exit that charges `ns_per_exit`.
pub const fn min_read_delta_cycles(ns_per_exit: u64, tsc_khz: u64) -> u64 {
    ns_per_exit.saturating_mul(tsc_khz) / 1_000_000
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// G-TSC step 2c: the VERDICT on a guest's RDTSC probe. The probe guest reads RDTSC back to back `reads` times and reports the least NONZERO difference between consecutive reads (`min_delta`) and how many
// of the `reads - 1` differences were nonzero (`distinct`). The verdict is a pure function so it is host-tested with planted numbers; the scene only feeds it what the guest printed.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------

/// The ceiling the NATIVE CONTROL's least difference must stay under for the control to count as a native-resolution clock, stated BEFORE any run: 500 cycles, a quarter of the granule and far above what a
/// native back-to-back RDTSC takes (tens of cycles). A control above it cannot discriminate native from trapped, and then no claim is made.
pub const NATIVE_CONTROL_CEILING_CYCLES: u64 = 500;

/// What the probe's two numbers say.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TscProbeVerdict {
    /// Trapped run: every consecutive pair differs and the least difference is at least the granule. The guest cannot time anything shorter than G with its TSC.
    TrappedOk,
    /// Control run (TSC not trapped): the least difference is under the ceiling, so the control shows a native-resolution clock and the trapped run's number means something.
    NativeControlOk,
    /// Control run whose least difference is NOT under the ceiling: the control cannot tell native from trapped on this host, so NO claim is made (a stated limit, not a pass).
    ControlNotNative,
    /// Trapped run whose least difference is below the granule: some read was finer than G (the trap is off, or the answer carries host time).
    NotTrapped,
    /// Trapped run in which some consecutive reads were equal: virtual time stood still between reads.
    Stalled,
    /// The probe made no reads or reported nonsense.
    NoReads,
}

/// Judge a probe. `trapped` = the run had RDTSC exiting on; `reads` = how many RDTSC the guest executed; `min_delta` = least nonzero difference between consecutive reads; `distinct` = nonzero differences.
/// RED first against a stub that always answered NoReads (5 of 6 tests RED, F27A-D_logs/*_RED2C.summary), then this.
/// PLANT (`plant_tsc_verdict_lenient`, never shipped): a trapped run passes with any nonzero least difference.
pub const fn tsc_probe_verdict(trapped: bool, reads: u64, min_delta: u64, distinct: u64) -> TscProbeVerdict {
    if reads < 2 || min_delta == 0 {
        return TscProbeVerdict::NoReads; // no pair to difference, or a least NONZERO difference of 0: nonsense
    }
    if !trapped {
        return if min_delta < NATIVE_CONTROL_CEILING_CYCLES { TscProbeVerdict::NativeControlOk } else { TscProbeVerdict::ControlNotNative };
    }
    if distinct < reads.saturating_sub(1) {
        return TscProbeVerdict::Stalled;
    }
    if cfg!(feature = "plant_tsc_verdict_lenient") {
        return TscProbeVerdict::TrappedOk;
    }
    if min_delta >= TSC_GRANULE_CYCLES {
        TscProbeVerdict::TrappedOk
    } else {
        TscProbeVerdict::NotTrapped
    }
}

/// Parse the probe guest's one output line `T r=<8 hex> m=<16 hex> d=<8 hex>` into `(pairs, least nonzero delta, nonzero deltas)`; `None` if the bytes are not exactly that line.
/// RED first against a stub that answered None (2 of 3 tests RED, F27A-D_logs/*_RED2E.summary), then this. Census-safe: iterators only, no indexing and no shifts (`wrapping_mul` for the digit fold).
pub fn parse_tsc_probe_line(line: &[u8]) -> Option<(u64, u64, u64)> {
    let mut fields = line.split(|b| *b == b' ' || *b == b'\n').filter(|f| !f.is_empty());
    // a slice PATTERN, not `== &b"T"[..]`: that spelling is a call to `Index::index`, which the census counts as a callee-panic site (R6 refusal of 342c6b14f and of its rebase: `parse_tsc_probe_line 1 (new)`)
    if !matches!(fields.next()?, [b'T']) {
        return None;
    }
    let pairs = hex_field(fields.next()?, b"r=", 8)?;
    let min_delta = hex_field(fields.next()?, b"m=", 16)?;
    let distinct = hex_field(fields.next()?, b"d=", 8)?;
    if fields.next().is_some() {
        return None;
    }
    Some((pairs, min_delta, distinct))
}

/// `key` followed by exactly `digits` hex digits (either case), as a number.
fn hex_field(field: &[u8], key: &[u8], digits: usize) -> Option<u64> {
    let value = field.strip_prefix(key)?;
    if value.len() != digits {
        return None;
    }
    value.iter().try_fold(0u64, |acc, b| hex_digit(*b).map(|d| acc.wrapping_mul(16).wrapping_add(d)))
}

/// One hex digit (either case) as its value. A plain `match` and `wrapping_*`: no std radix call and no subtraction that carries an overflow assert. (This was first written believing `char::to_digit` was
/// the census's callee-panic site; it was not: the site was the `Index::index` call of the tag comparison in `parse_tsc_probe_line`, fixed there. This form is kept because it is simpler and census-clean.)
fn hex_digit(b: u8) -> Option<u64> {
    match b {
        b'0'..=b'9' => Some(u64::from(b.wrapping_sub(b'0'))),
        b'a'..=b'f' => Some(u64::from(b.wrapping_sub(b'a')).wrapping_add(10)),
        b'A'..=b'F' => Some(u64::from(b.wrapping_sub(b'A')).wrapping_add(10)),
        _ => None,
    }
}

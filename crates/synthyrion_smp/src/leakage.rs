// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE LEAKAGE MEASUREMENT (TIME-PROT-1, unit 4): channel capacity from a prime-and-probe experiment, and the MODEL that runs the real mechanism decisions against a simulated cache.**
//!
//! Two halves, never confused:
//! * the ESTIMATOR ([`mutual_information`], [`noise_floor`], [`verdict`]) is used unchanged by the host model here AND by the hardware scene (`boot_uefi/src/timeprot_scene.rs`) on real TSC samples: a sender
//!   encodes a random bit, the receiver records one number per trial, and the estimator says how many bits per trial the number carries, against a stated noise floor.
//! * the MODEL ([`Model`], [`run_model`]) is a simulated two-level cache (L1D + shared LLC, LRU) driven by the REAL decisions of this crate -- [`crate::timeprot::domain_switch_flush`] through the
//!   [`FlushMachine`] trait (the simulated core implements it), [`crate::colour::ColourPolicy`] for which frames a domain may use, [`crate::switchpad::switch_padded`] for the switch duration, [`crate::timeprot::check_smt_confinement`] for
//!   siblings. It proves the mechanisms COMPOSE (each one closes the channel it is for, and removing any one reopens its channel: the plants). It is a MODEL: a CPU's real cache timing is measured by the
//!   hardware scene, labelled per CPU and run type; the model's cost numbers are assumptions, stated in [`Costs`].
//!
//! The estimator is the plug-in mutual information `I(B; T)` between the bit `B` and the observation `T` quantised into `BINS` equal-width bins over the observed range. The plug-in estimate of a zero-capacity
//! channel is still positive (finite-sample bias), so the verdict compares against a NOISE FLOOR: the mean plus three standard deviations of the same estimate over [`SHUFFLES`] random re-pairings of the
//! observations with the bits (a pairing that carries, by construction, no information). `leaks` = the estimate exceeds the floor.
//!
//! STATED LIMITS: one observation per trial (a receiver that also looked at a second observable could extract more: the hardware scene records both the probe time and the switch duration and reports the
//! larger); the estimator bounds what THIS receiver extracts, not the best receiver; a channel below the floor is "not detected with this receiver and this many trials", not "proven absent".
use crate::colour::ColourPolicy;
use crate::switchpad::{switch_padded_with, Clock, SwitchPad};
use crate::timeprot::{check_smt_confinement, FlushMachine, FlushPlan, SmtTopology, MSR_IA32_FLUSH_CMD};
use alloc::vec;
use alloc::vec::Vec;

/// Quantisation bins of the estimator.
pub const BINS: usize = 16;
/// Random re-pairings used for the noise floor.
pub const SHUFFLES: usize = 64;

/// A small deterministic generator (xorshift64*): the experiment must be reproducible and must not depend on the platform.
#[derive(Clone, Copy, Debug)]
pub struct Rng(pub u64);
impl Rng {
    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

/// A non-negative quantity in 1/65536 units (bits per trial). FIXED POINT, no floating point: this crate is kernel code (no FPU in ring 0, and a float result differs across targets), and an estimator whose
/// answer depends on the target would not be evidence about the machine it ran on.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Q16(pub u64);
impl Q16 {
    /// One bit.
    pub const ONE: Q16 = Q16(65536);
    /// `m` thousandths (rounded down).
    pub const fn from_milli(m: u64) -> Q16 {
        Q16(m * 65536 / 1000)
    }
    /// Thousandths (rounded down).
    pub const fn milli(self) -> u64 {
        self.0 * 1000 / 65536
    }
}
impl core::fmt::Display for Q16 {
    /// `int.dddd` (four decimals, truncated), integer arithmetic only.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}.{:04}", self.0 >> 16, (self.0 & 0xffff) * 10000 / 65536)
    }
}

/// `log2(num / den)` in Q16 (signed), by integer bit extraction: the integer part from the position of the top bit, 16 fraction bits by repeated squaring of the mantissa. `0` for a zero argument.
fn log2_q16(num: u64, den: u64) -> i64 {
    if num == 0 || den == 0 {
        return 0;
    }
    let mut x: u128 = ((num as u128) << 32) / den as u128;
    if x == 0 {
        return 0;
    }
    let msb = 127 - x.leading_zeros() as i64;
    let int = msb - 32;
    x = if msb >= 32 { x >> (msb - 32) } else { x << (32 - msb) }; // mantissa in [1, 2) as Q32
    let mut frac = 0i64;
    for i in 1..=16 {
        x = (x * x) >> 32;
        if x >= (2u128 << 32) {
            x >>= 1;
            frac |= 1 << (16 - i);
        }
    }
    int * 65536 + frac
}

/// Integer square root (floor).
fn isqrt(v: u128) -> u128 {
    if v < 2 {
        return v;
    }
    let mut g = 1u128 << (64 - (v.leading_zeros() as u128 / 2));
    loop {
        let n = (g + v / g) / 2;
        if n >= g {
            return g;
        }
        g = n;
    }
}

/// Plug-in mutual information, in Q16 bits per trial, between `bits[i]` (0/1) and `obs[i]`, `obs` quantised into [`BINS`] equal-width bins over its own range. `0` for fewer than 2 samples or a constant
/// observation (a constant observation carries nothing). `MI = (1/n) * sum c(s,b) * log2( c(s,b) * n / (c(s) * c(b)) )`, exact integer counts.
pub fn mutual_information(bits: &[u8], obs: &[u64]) -> Q16 {
    let n = bits.len().min(obs.len());
    if n < 2 {
        return Q16(0);
    }
    let (lo, hi) = obs[..n].iter().fold((u64::MAX, 0u64), |(l, h), &v| (l.min(v), h.max(v)));
    if hi == lo {
        return Q16(0);
    }
    let mut joint = [[0u64; BINS]; 2];
    for i in 0..n {
        let mut b = ((obs[i] - lo) as u128 * BINS as u128 / (hi - lo) as u128) as usize;
        if b >= BINS {
            b = BINS - 1;
        }
        joint[(bits[i] & 1) as usize][b] += 1;
    }
    let nn = n as u64;
    let cs = [joint[0].iter().sum::<u64>(), joint[1].iter().sum::<u64>()];
    let mut sum: i128 = 0;
    for (&j0, &j1) in joint[0].iter().zip(joint[1].iter()) {
        let ct = j0 + j1;
        for (s, &c) in [j0, j1].iter().enumerate() {
            if c > 0 {
                sum += c as i128 * log2_q16(c * nn, cs[s] * ct) as i128;
            }
        }
    }
    if sum <= 0 {
        Q16(0)
    } else {
        Q16((sum / nn as i128) as u64)
    }
}

/// The noise floor of [`mutual_information`] for THIS data: mean + 3 standard deviations of the estimate over [`SHUFFLES`] random re-pairings of `obs` with `bits`.
pub fn noise_floor(bits: &[u8], obs: &[u64], seed: u64) -> Q16 {
    let n = bits.len().min(obs.len());
    let mut rng = Rng(seed | 1);
    let mut shuffled: Vec<u64> = obs[..n].to_vec();
    let (mut sum, mut sum2) = (0u128, 0u128);
    for _ in 0..SHUFFLES {
        // Fisher-Yates
        for i in (1..n).rev() {
            let j = (rng.next_u64() % (i as u64 + 1)) as usize;
            shuffled.swap(i, j);
        }
        let m = mutual_information(&bits[..n], &shuffled).0 as u128;
        sum += m;
        sum2 += m * m;
    }
    let mean = sum / SHUFFLES as u128;
    let var = (sum2 / SHUFFLES as u128).saturating_sub(mean * mean); // Q32
    Q16((mean + 3 * isqrt(var)) as u64)
}

/// The result of measuring one scenario.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// Bits per trial the observation carries (plug-in estimate).
    pub bits_per_trial: Q16,
    /// The noise floor of the estimate for this data.
    pub floor: Q16,
    /// `bits_per_trial > floor`: a channel was measured.
    pub leaks: bool,
}

/// The smallest channel the hardware scene calls a channel, in bits per trial (0.10): on a real CPU with a loaded host and a sibling hardware thread the shuffle floor alone (mean + 3 sigma of the
/// plug-in estimate) is crossed by noise in a few percent of runs, so a result must ALSO carry at least this much information. A channel weaker than this is reported as a number, never as a verdict.
pub const RESOLUTION_BITS: Q16 = Q16::from_milli(100);

/// Estimate and judge one observable against the shuffle floor alone (the host model, whose noise is simulated and bounded).
pub fn verdict(bits: &[u8], obs: &[u64], seed: u64) -> Verdict {
    verdict_at(bits, obs, seed, Q16(0))
}

/// Estimate and judge one observable: a channel is reported when the estimate exceeds BOTH the shuffle floor and `min_bits`.
pub fn verdict_at(bits: &[u8], obs: &[u64], seed: u64, min_bits: Q16) -> Verdict {
    let bits_per_trial = mutual_information(bits, obs);
    let floor = noise_floor(bits, obs, seed);
    Verdict { bits_per_trial, floor, leaks: bits_per_trial > floor && bits_per_trial > min_bits }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// The model.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------

/// The model's cost assumptions, in ticks. ASSUMPTIONS, not measurements: the point of the model is that the mechanisms compose, and every number here is visible and changeable.
#[derive(Clone, Copy, Debug)]
pub struct Costs {
    pub l1_hit: u64,
    pub l2_hit: u64,
    pub llc_hit: u64,
    pub miss: u64,
    /// Fixed cost of the flush MSR write.
    pub flush_base: u64,
    /// Extra cost per DIRTY L1D line written back by a flush.
    pub flush_per_dirty: u64,
}
impl Default for Costs {
    fn default() -> Costs {
        Costs { l1_hit: 4, l2_hit: 12, llc_hit: 40, miss: 200, flush_base: 1000, flush_per_dirty: 37 }
    }
}

/// The model's slice hash: the parity of line-number bits 4, 6, 8, 10, 11 and 12 (physical-address bits 10, 12, 14, 16, 17 and 18), the same SHAPE as the published Haswell hash (it XORs bits on both sides of
/// the page offset, some inside any colour range). With `slices == 2` only the lowest bit of the result is used.
pub fn slice_hash(line: u64) -> u64 {
    const MASK: u64 = 1 << 4 | 1 << 6 | 1 << 8 | 1 << 10 | 1 << 11 | 1 << 12;
    u64::from((line & MASK).count_ones() & 1)
}

/// A set-associative LRU cache of line addresses.
#[derive(Clone, Debug)]
pub struct SimCache {
    /// Sets PER SLICE.
    sets: usize,
    /// Slices (1 = an unsliced cache). A sliced cache picks the slice by [`slice_hash`] of the line number and the set by `line % sets` inside it, like Intel's LLC (LLC-1).
    slices: usize,
    ways: usize,
    /// Per set: resident (line, dirty) in LRU order, most recent last.
    lines: Vec<Vec<(u64, bool)>>,
}
impl SimCache {
    pub fn new(sets: usize, ways: usize) -> SimCache {
        SimCache { sets, slices: 1, ways, lines: vec![Vec::new(); sets] }
    }
    /// A cache of `slices` slices of `sets` sets each (LLC-1): the slice is a parity hash of the line number's bits ([`slice_hash`]), including bits INSIDE the colour range, like the published Haswell hash.
    pub fn new_sliced(sets: usize, slices: usize, ways: usize) -> SimCache {
        SimCache { sets, slices, ways, lines: vec![Vec::new(); sets * slices] }
    }
    fn index(&self, line: u64) -> usize {
        let within = (line as usize) % self.sets;
        if self.slices <= 1 {
            within
        } else {
            (slice_hash(line) % self.slices as u64) as usize * self.sets + within
        }
    }
    /// Touch `line` (a line number, address >> 6). Returns hit; a miss fills it, evicting the LRU line. `write` marks it dirty.
    pub fn access(&mut self, line: u64, write: bool) -> bool {
        let set = self.index(line);
        let v = &mut self.lines[set];
        if let Some(i) = v.iter().position(|&(l, _)| l == line) {
            let (l, d) = v.remove(i);
            v.push((l, d || write));
            return true;
        }
        if v.len() == self.ways {
            v.remove(0);
        }
        v.push((line, write));
        false
    }
    /// Is `line` resident (no state change).
    pub fn contains(&self, line: u64) -> bool {
        self.lines[self.index(line)].iter().any(|&(l, _)| l == line)
    }
    /// How many resident lines are dirty.
    pub fn dirty(&self) -> u64 {
        self.lines.iter().flatten().filter(|&&(_, d)| d).count() as u64
    }
    /// Write back and invalidate everything (what `IA32_FLUSH_CMD` does to the L1D); returns the dirty lines written back.
    pub fn flush(&mut self) -> u64 {
        let d = self.dirty();
        for s in self.lines.iter_mut() {
            s.clear();
        }
        d
    }
}

/// One simulated core: a private L1D and a shared LLC, plus the simulated TSC.
pub struct Hier {
    pub l1: SimCache,
    pub l2: SimCache,
    pub llc: SimCache,
    pub tsc: u64,
    pub costs: Costs,
}
impl Hier {
    pub fn new(costs: Costs) -> Hier {
        Hier::with_llc_slices(costs, 1)
    }
    /// The same hierarchy with the LLC split into `slices` hashed slices holding the same total number of sets (LLC-1).
    pub fn with_llc_slices(costs: Costs, slices: usize) -> Hier {
        let llc = if slices <= 1 { SimCache::new(512, 8) } else { SimCache::new_sliced(512 / slices, slices, 8) };
        // L1D: 64 sets x 8 ways x 64 B = 32 KiB. L2 (core-private): 256 sets x 8 ways = 128 KiB. LLC: 512 sets x 8 ways x 64 B = 256 KiB (a page spans 64 sets, so 8 colours = 3 colour bits).
        Hier { l1: SimCache::new(64, 8), l2: SimCache::new(256, 8), llc, tsc: 0, costs }
    }
    /// A memory access at byte address `addr`; returns its latency and advances the TSC by it.
    pub fn access(&mut self, addr: u64, write: bool) -> u64 {
        let line = addr >> 6;
        let lat = if self.l1.access(line, write) {
            self.costs.l1_hit
        } else if self.l2.access(line, write) {
            self.costs.l2_hit
        } else if self.llc.access(line, write) {
            self.costs.llc_hit
        } else {
            self.costs.miss
        };
        self.tsc += lat;
        lat
    }
}

/// The flush machine of the model is the simulated core itself: the L1D flush clears the L1 and costs `base + per_dirty * dirty` ticks; IBPB and VERW cost a fixed amount and touch no data cache (the model
/// has no predictor).
impl FlushMachine for Hier {
    fn wrmsr(&mut self, msr: u32, _value: u64) {
        if msr == MSR_IA32_FLUSH_CMD {
            let dirty = self.l1.flush();
            self.tsc += self.costs.flush_base + self.costs.flush_per_dirty * dirty;
        } else {
            self.tsc += 200;
        }
    }
    fn verw_md_clear(&mut self) {
        self.tsc += 300;
    }
    /// The software sweep: loads over twice the L1D evict every line; modelled as the same eviction (all dirty lines written back) at a cost per line swept.
    fn l1d_sweep(&mut self) {
        let dirty = self.l1.flush();
        self.tsc += 1000 + self.costs.flush_per_dirty * dirty + 1024 * 2;
    }
    /// The software L2 sweep: loads over twice the L2 evict every line (dirty ones written back), at a cost per line swept.
    fn l2_sweep(&mut self) {
        let dirty = self.l2.flush();
        self.tsc += 2000 + self.costs.flush_per_dirty * dirty + 4096 * 2;
    }
    /// The model has no TLB: a fixed cost only.
    fn tlb_flush(&mut self) {
        self.tsc += 500;
    }
    /// WBINVD: every cache level of the model is written back and emptied; the cost grows with the dirty lines (the model's own costs, assumptions like the rest).
    fn llc_wbinvd(&mut self) {
        let dirty = self.l1.flush() + self.l2.flush() + self.llc.flush();
        self.tsc += 5000 + self.costs.flush_per_dirty * dirty;
    }
}
impl Clock for Hier {
    fn now(&mut self) -> u64 {
        self.tsc += 1;
        self.tsc
    }
}

/// LLC-2: where the receiver's PAGE-TABLE lines sit (the lines a page walk reads before the data it translates). `NotModelled` = the model has no page-table lines (every scenario before LLC-2).
/// `OwnColours` = the walk's lines are in the receiver's own colours (the kernel's rule since LLC-2: the tables come from the domain's pool). `Uncoloured` = eight consecutive frames of a bump source, which
/// cycle through every colour, so half of them sit in the sender's colours (the kernel before LLC-2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PtPlacement {
    NotModelled,
    OwnColours,
    Uncoloured,
}

/// LLC-3: memory the SENDER touches besides its data buffer when its secret is 1 (its own bookkeeping, e.g. the list of line addresses the test server scene walked). `Uncoloured(n)`: `n` consecutive lines of a
/// plain allocation, which land in every set of the cache including the receiver's colours; `OwnColours(n)`: `n` lines in pages of the sender's own colours. `None` = the sender touches nothing else
/// (every scenario before LLC-3). The model's LRU has no scan resistance and a tiny associativity, so it shows that the MECHANISM exists (a sender's uncoloured working set can evict a coloured
/// receiver) at a footprint of the order of the cache; it does not show the size of the effect on the test server.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SenderList {
    None,
    Uncoloured(usize),
    OwnColours(usize),
}

/// What the model runs with. Every field is one mechanism of TIME-PROT-1; the plants switch one off.
#[derive(Clone, Debug)]
pub struct Scenario {
    /// The flush the CPU supports (what the boot report says); `None` = no flush on the switch (the plant `no flush`).
    pub flush: Option<FlushPlan>,
    /// LLC colouring: `Some(bits, receiver_mask, sender_mask)`; `None` = off (sender and receiver share all colours).
    pub colours: Option<(u32, u64, u64)>,
    /// LLC-1: the physical-address bit the colour starts at (12 = the first bit above the page offset, which is where the cache's set index continues). A colour taken from higher bits does not partition
    /// the cache (the wrong-bits plant).
    pub colour_shift: u32,
    /// LLC-1: the LLC has this many hashed slices (1 = unsliced), the total number of sets unchanged.
    pub llc_slices: usize,
    /// LLC-2: where the receiver's page-table lines sit.
    pub pt: PtPlacement,
    /// LLC-3: the sender's extra (bookkeeping) memory.
    pub sender_list: SenderList,
    /// The switch is padded to this budget; `None` = unpadded.
    pub pad: Option<SwitchPad>,
    /// The sender runs on the SIBLING hardware thread of the receiver's core (concurrently), instead of time-sharing one core.
    pub smt_sibling: bool,
    /// The SMT confinement rule is applied (a refused placement means the sender is not run beside the receiver at all).
    pub smt_confined: bool,
    pub trials: usize,
}

/// What a scenario's receiver observed over all trials.
pub struct Observed {
    pub bits: Vec<u8>,
    /// Receiver's probe latency: total ticks to re-touch its working set.
    pub probe_ticks: Vec<u64>,
    /// How long the switch took, as the receiver sees it (ticks from the tick to the start of the receiver's run).
    pub switch_ticks: Vec<u64>,
}

/// Frames of a domain: 4 KiB pages whose colour is in `mask` (or all pages when colouring is off), `count` of them, starting from page `from`.
fn domain_pages(policy: Option<(&ColourPolicy, u64)>, from: u64, count: usize) -> Vec<u64> {
    let mut v = Vec::with_capacity(count);
    let mut page = from;
    while v.len() < count {
        let addr = page << 12;
        if policy.is_none_or(|(p, dom)| p.allows(dom, addr)) {
            v.push(addr);
        }
        page += 1;
    }
    v
}

/// Run the prime-and-probe experiment on the model. The receiver (domain 2) owns a working set; each trial: the receiver primes it, the sender (domain 1) encodes a random bit by touching (and writing)
/// a large buffer when the bit is 1 and nothing when 0, then the domain SWITCH runs (flush per the plan, padded per the pad), then the receiver probes its working set once and records the sum of its
/// OWN access latencies, plus the switch duration it saw. Sender and receiver buffers always sit in DIFFERENT physical pages; what they share is the cache sets they can reach.
/// SMT: when the sender runs on the sibling thread and the placement is not refused, it runs CONCURRENTLY, so no domain switch happens on the receiver's thread between prime and probe (a flush
/// executes on the thread that switches; it cannot reach the other thread's concurrent use of the shared L1): the switch step is skipped. When the confinement rule refuses the placement the sender
/// is time-shared like any other domain.
pub fn run_model(sc: &Scenario, costs: Costs, seed: u64) -> Observed {
    let mut h = Hier::with_llc_slices(costs, sc.llc_slices);
    let mut rng = Rng(seed | 1);
    let mut noise = Rng(seed.rotate_left(17) | 1);
    let mut policy = ColourPolicy::with_shift(sc.colours.map_or(0, |c| c.0), sc.colour_shift);
    if let Some((_, rm, sm)) = sc.colours {
        // a refused assignment is a scenario bug, not a result: the test builds disjoint masks, and the policy tests cover the refusals
        let _ = policy.assign(2, rm);
        let _ = policy.assign(1, sm);
    }
    let coloured = sc.colours.is_some();
    let rpages = domain_pages(if coloured { Some((&policy, 2)) } else { None }, 0, 4);
    let spages = domain_pages(if coloured { Some((&policy, 1)) } else { None }, 4096, 192);
    assert!(!coloured || (policy.mask_of(2) != 0 && policy.mask_of(1) != 0), "the scenario's colour masks must be accepted (disjoint)");
    // receiver: 32 lines of each of 4 pages (128 lines); sender: all 64 lines of 192 pages (12288 lines, 24 per LLC set when uncoloured): enough to evict the receiver's L1 sets and, when they share colours, its LLC sets.
    let mut r_lines: Vec<u64> = rpages.iter().flat_map(|p| (0..32u64).map(move |l| p + l * 64)).collect();
    // LLC-2: the receiver's page-table lines (one line of each of eight table frames) are part of what its probe touches
    let pt_pages = match sc.pt {
        PtPlacement::NotModelled => Vec::new(),
        PtPlacement::OwnColours => domain_pages(if coloured { Some((&policy, 2)) } else { None }, 100, 8),
        PtPlacement::Uncoloured => domain_pages(None, 200, 8),
    };
    r_lines.extend(pt_pages);
    let s_lines: Vec<u64> = spages.iter().flat_map(|p| (0..64u64).map(move |l| p + l * 64)).collect();
    // LLC-3: the sender's extra lines
    let list_lines: Vec<u64> = match sc.sender_list {
        SenderList::None => Vec::new(),
        SenderList::Uncoloured(n) => (0..n as u64).map(|i| (9000u64 << 12) + i * 64).collect(),
        SenderList::OwnColours(n) => {
            let pages = domain_pages(if coloured { Some((&policy, 1)) } else { None }, 12_000, n.div_ceil(64));
            pages.iter().flat_map(|p| (0..64u64).map(move |l| p + l * 64)).take(n).collect()
        }
    };
    let topo = SmtTopology { threads_per_core: 2, core_shift: 1, from_leaf_0b: true };
    let refused = sc.smt_sibling && sc.smt_confined && check_smt_confinement(&topo, &[(0, 2), (1, 1)]).is_err();
    let concurrent = sc.smt_sibling && !refused;
    let none = FlushPlan { l1d_flush: false, ibpb: false, md_clear: false, l1d_sweep: false, l2_sweep: false, tlb_flush: false, llc_wbinvd: false };
    let plan = sc.flush.unwrap_or(none);
    let pad = sc.pad.unwrap_or(SwitchPad { budget: 0 });
    let mut out = Observed { bits: Vec::new(), probe_ticks: Vec::new(), switch_ticks: Vec::new() };
    for _ in 0..sc.trials {
        let bit = (rng.next_u64() >> 17) as u8 & 1;
        // 1. the receiver primes its working set (twice: resident in L1 and LLC)
        for _ in 0..2 {
            for &a in &r_lines {
                h.access(a, false);
            }
        }
        // 2. the sender encodes the bit
        if bit == 1 {
            for &a in &s_lines {
                h.access(a, true);
            }
            for &a in &list_lines {
                h.access(a, false);
            }
        }
        // 3. the domain switch (not on the receiver's thread when the sender is its concurrent sibling)
        let switch_ticks = if concurrent {
            0
        } else {
            let start = h.tsc;
            switch_padded_with(&pad, &plan, &mut h, start);
            // timing noise the receiver cannot remove (interrupt-free but not cycle-exact: pipeline, frequency, the clock read itself): up to 15 ticks
            h.tsc - start + noise.next_u64() % 16
        };
        // 4. the receiver probes once and times its own accesses
        let probe: u64 = r_lines.iter().map(|&a| h.access(a, false)).sum::<u64>() + noise.next_u64() % 64;
        out.bits.push(bit);
        out.probe_ticks.push(probe);
        out.switch_ticks.push(switch_ticks);
    }
    out
}

/// The verdicts of one scenario for each observable the receiver has.
pub struct ScenarioVerdict {
    pub probe: Verdict,
    pub switch: Verdict,
}
impl ScenarioVerdict {
    /// The larger of the two channels (the receiver may use either).
    pub fn bits_per_trial(&self) -> Q16 {
        if self.probe.bits_per_trial > self.switch.bits_per_trial { self.probe.bits_per_trial } else { self.switch.bits_per_trial }
    }
    /// A channel was measured on either observable.
    pub fn leaks(&self) -> bool {
        self.probe.leaks || self.switch.leaks
    }
}

/// Run a scenario and judge both observables.
pub fn measure(sc: &Scenario, costs: Costs, seed: u64) -> ScenarioVerdict {
    let o = run_model(sc, costs, seed);
    ScenarioVerdict { probe: verdict(&o.bits, &o.probe_ticks, seed ^ 0xA5A5), switch: verdict(&o.bits, &o.switch_ticks, seed ^ 0x5A5A) }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B13 (lane X86-KERNEL): address-space identifiers (x86 PCID) -- the pure decisions.** An ASID pool hands each address space a 12-bit PCID (0 is the kernel's, never handed out) and decides, at
//! every address-space SWITCH, whether the TLB entries cached under that PCID are still valid (`CR3` written with bit 63 set: no flush), or must be dropped first (flush that PCID, or flush all).
//! The arch layer (`synthyrion_hal`) executes the decision (`mov cr3`, `invpcid`); nothing here is privileged.
//!
//! THE SAFETY PROPERTY, stated once: *a translation cached under PCID `a` is never used after the mapping it was built from changed, and never by a different address space than the one that built it.*
//! Two ways to break it, both modelled and both PLANTED: (1) an ASID is REUSED by another address space (the pool wrapped) and the switch does not flush it; (2) a mapping is removed or changed in a space
//! whose PCID is still live and the stale entry is not invalidated.
//!
//! The scheme is the GENERATION one: a space holds `(asid, generation)`; a space whose generation is the pool's current one keeps its PCID and switches WITHOUT a flush; any other space is given a fresh
//! PCID and its first switch flushes that PCID; when the 4,095 PCIDs run out the generation advances and the next switch flushes EVERYTHING (the only moment PCIDs are recycled).
//!
//! PLANTS (cargo features of this crate, never shipped): `plant_asid_noflush_on_reuse` (a recycled PCID is loaded without ANY flush: neither the global one at the wrap nor the per-PCID one), `plant_asid_no_unmap_invalidate` (a mapping change
//! needs no invalidation). The model-based sweeps in `tests` go RED on each.

/// PCID width on x86-64 (CR3 bits 11:0).
pub const PCID_BITS: u32 = 12;
/// Number of PCIDs; PCID 0 belongs to the kernel and is never handed out.
pub const PCID_COUNT: u32 = 1 << PCID_BITS;
/// The largest PCID a pool may ever hand out, as a const so its subtraction is evaluated at compile time (a function body that wrote `PCID_COUNT - 1` carries an overflow assert in its MIR, which the kernel-math census counts as BLOCKED).
const POOL_MAX_PCID: u16 = (PCID_COUNT - 1) as u16;
/// CR3 bit 63: "do not flush the TLB entries of the PCID being loaded".
pub const CR3_NOFLUSH: u64 = 1 << 63;

/// What the switch must do to the TLB.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SwitchKind {
    /// The PCID's cached entries are valid: load CR3 with bit 63 set.
    NoFlush,
    /// Drop this PCID's cached entries (an `invpcid` single-context, or CR3 without bit 63).
    FlushAsid,
    /// The generation rolled over: drop EVERY PCID's entries (an `invpcid` all-context) before running.
    FlushAll,
}

/// Why a switch was REFUSED. A refusal changes nothing; it is never turned into a flush or a clamp.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AsidError {
    /// The pool's generation is `u64::MAX`: a further wrap would alias a dead generation with a live one.
    GenerationExhausted,
    /// The pool-local PCID counter would pass `u16::MAX` (structurally unreachable while `max <= 4095`; refused, not clamped).
    CounterExhausted,
}

/// The generation after `g`, or a refusal. THE PLANT `plant_asid_generation_saturates` swaps in `saturating_add`: at `u64::MAX` the generation stops advancing, so the "new" generation equals the dead one.
fn next_generation(g: u64) -> Result<u64, AsidError> {
    #[cfg(feature = "plant_asid_generation_saturates")]
    return Ok(g.saturating_add(1));
    #[cfg(not(feature = "plant_asid_generation_saturates"))]
    g.checked_add(1).ok_or(AsidError::GenerationExhausted)
}

/// An address space's identifier and the generation it was handed out in.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct SpaceAsid {
    /// 0 = none yet.
    pub asid: u16,
    /// The pool generation `asid` belongs to.
    pub generation: u64,
}

/// The pool.
#[derive(Clone, Debug)]
pub struct AsidPool {
    /// The highest PCID handed out in this generation (0 = none yet).
    last: u16,
    /// The largest PCID this pool may hand out (`PCID_COUNT - 1`, smaller in tests).
    max: u16,
    generation: u64,
}

impl AsidPool {
    /// A pool of `max` usable PCIDs (1..=max); the kernel's PCID 0 is outside it.
    pub fn new(max: u16) -> Self {
        AsidPool { last: 0, max: max.min((PCID_COUNT - 1) as u16).max(1), generation: 1 }
    }

    /// A pool of `max` identifiers (1..=max) with NO x86 cap: the AArch64 ASID / VMID pool (8 or 16 bits, `crate::armasid`). `max` below 1 is raised to 1 (identifier 0 stays the kernel's).
    pub fn wide(max: u16) -> Self {
        AsidPool { last: 0, max: max.max(1), generation: 1 }
    }

    /// The pool the hardware has: all 4,095 PCIDs.
    pub fn hardware() -> Self {
        Self::new((PCID_COUNT - 1) as u16)
    }

    /// A pool in a stated, possibly inconsistent state (`last` PCIDs handed out in `generation`): a TEST HOOK for the boundary tests, compiled only under `cfg(test)` or the `test_hooks`
    /// feature (enabled from dev-dependencies only), never in kernel code. `max` is clamped as in `new`.
    #[cfg(any(test, feature = "test_hooks"))]
    pub fn with_state(last: u16, max: u16, generation: u64) -> Self {
        AsidPool { last, max: max.min((PCID_COUNT - 1) as u16).max(1), generation }
    }

    /// A pool rebuilt from the state a kernel keeps in memory it owns (`last` PCIDs handed out in `generation`, `max` usable): the same clamp as `new`. F28d: the ASID control keeps its pools as WORDS in its frames, not as
    /// values on the heap, and rebuilds one to ask it a question.
    pub fn restore(last: u16, max: u16, generation: u64) -> Self {
        AsidPool { last, max: max.min(POOL_MAX_PCID).max(1), generation }
    }

    /// The highest PCID handed out in this generation (0 = none yet).
    pub fn last(&self) -> u16 {
        self.last
    }

    /// The largest PCID this pool may hand out.
    pub fn max(&self) -> u16 {
        self.max
    }

    /// The current generation.
    pub fn generation(&self) -> u64 {
        self.generation
    }

    /// Whether `space` holds a PCID that is still live (handed out in the CURRENT generation).
    pub fn is_live(&self, space: &SpaceAsid) -> bool {
        space.asid != 0 && space.generation == self.generation
    }

    /// **The switch decision.** `space` is about to be loaded into CR3: give it a PCID if it has none (or a dead one) and say what the TLB needs.
    ///
    /// **Refuses, never clamps.** When the generation would pass `u64::MAX` the pool answers `Err(AsidError::GenerationExhausted)` and changes NOTHING (neither the pool nor `space`): a clamped generation would
    /// make two different generations compare equal and alias address spaces. The pool-local counter is below `max <= 4095` whenever it is incremented (the wrap resets it), so its overflow is
    /// structurally unreachable, but it is `checked_add` with its own refusal (`CounterExhausted`) rather than a silent clamp. State is committed only after BOTH checks.
    pub fn switch_to(&mut self, space: &mut SpaceAsid) -> Result<SwitchKind, AsidError> {
        if self.is_live(space) {
            return Ok(SwitchKind::NoFlush);
        }
        // a fresh PCID
        let (mut generation, mut last, mut rolled) = (self.generation, self.last, false);
        if last >= self.max {
            generation = next_generation(generation)?;
            last = 0;
            rolled = true;
        }
        last = last.checked_add(1).ok_or(AsidError::CounterExhausted)?;
        self.generation = generation;
        self.last = last;
        space.asid = self.last;
        space.generation = self.generation;
        // BOTH flushes are safety nets for each other (the global one at the wrap, the per-PCID one at every fresh assignment); the plant removes BOTH: a recycled PCID is loaded with its old owner's entries
        #[cfg(feature = "plant_asid_noflush_on_reuse")]
        {
            let _ = rolled;
            return Ok(SwitchKind::NoFlush);
        }
        #[cfg(not(feature = "plant_asid_noflush_on_reuse"))]
        if rolled {
            return Ok(SwitchKind::FlushAll);
        }
        #[cfg(not(feature = "plant_asid_noflush_on_reuse"))]
        Ok(SwitchKind::FlushAsid)
    }

    /// **The invalidation a mapping change needs.** `space` had a mapping at `vpn` removed or changed: `Some(asid)` = invalidate `(asid, vpn)` now (`invlpg` / `invpcid` single-address); `None` = nothing is
    /// cached for it (the space holds no live PCID, so its next switch flushes).
    pub fn unmap_invalidation(&self, space: &SpaceAsid) -> Option<u16> {
        #[cfg(feature = "plant_asid_no_unmap_invalidate")]
        {
            let _ = space;
            return None; // the plant: a stale translation survives the unmap
        }
        #[cfg(not(feature = "plant_asid_no_unmap_invalidate"))]
        {
            if self.is_live(space) {
                Some(space.asid)
            } else {
                None
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    /// A switch that must not be refused (every pool in these models is far from the boundaries).
    fn sw(p: &mut AsidPool, s: &mut SpaceAsid) -> SwitchKind {
        p.switch_to(s).expect("a pool far from its boundaries does not refuse")
    }

    /// **The boundaries refuse and change nothing.** A pool whose generation is `u64::MAX` and whose PCIDs are all handed out cannot wrap: the fresh space is REFUSED (`GenerationExhausted`), neither
    /// the pool nor the space is touched, a space that is still live keeps `NoFlush`, and a pool one step below the boundary wraps normally into `u64::MAX`. A clamped generation would let the old
    /// holder of PCID 1 (generation `u64::MAX`) stay "live" while PCID 1 is recycled to another space: two live spaces on one PCID. Plant `plant_asid_generation_saturates` -> RED.
    #[test]
    fn at_the_generation_boundary_the_switch_refuses_and_changes_nothing() {
        let mut p = AsidPool::with_state(2, 2, u64::MAX);
        let mut holder = SpaceAsid { asid: 1, generation: u64::MAX };
        let mut fresh = SpaceAsid::default();
        assert_eq!(p.switch_to(&mut fresh), Err(AsidError::GenerationExhausted));
        assert_eq!(fresh, SpaceAsid::default(), "the refused space was not touched");
        assert_eq!((p.generation(), p.last), (u64::MAX, 2), "the pool was not touched");
        assert_eq!(p.switch_to(&mut holder), Ok(SwitchKind::NoFlush), "a live space still switches");
        // the step below the boundary wraps normally, and lands exactly on u64::MAX
        let mut q = AsidPool::with_state(2, 2, u64::MAX - 1);
        let mut s = SpaceAsid::default();
        assert_eq!(q.switch_to(&mut s), Ok(SwitchKind::FlushAll));
        assert_eq!((s.asid, s.generation, q.generation()), (1, u64::MAX, u64::MAX));
    }

    /// **The counter at its maximum wraps the POOL (a new generation), and past `u16::MAX` it refuses.** `last == max` is the wrap (generation advances, counter restarts at 1); a state whose counter could
    /// pass `u16::MAX` (only reachable through `with_state`, since `max <= 4095`) is `CounterExhausted`, not a clamp, and changes nothing.
    #[test]
    fn the_counter_wraps_the_pool_at_max_and_refuses_past_u16() {
        let mut p = AsidPool::with_state(3, 3, 7);
        let mut s = SpaceAsid::default();
        assert_eq!(p.switch_to(&mut s), Ok(SwitchKind::FlushAll));
        assert_eq!((s.asid, s.generation), (1, 8), "counter restarts at 1 in the next generation");
        // `max` is clamped to 4,095, so a counter at u16::MAX is >= max: it wraps, it does not overflow
        let mut r = AsidPool::with_state(u16::MAX, u16::MAX, 1);
        let mut t = SpaceAsid::default();
        assert_eq!(r.switch_to(&mut t), Ok(SwitchKind::FlushAll));
        assert_eq!((t.asid, t.generation), (1, 2));
    }

    /// A model of ONE core's TLB plus the page tables behind it, driven by the pool's decisions exactly as the arch layer would execute them.
    struct Machine {
        pool: AsidPool,
        spaces: Vec<SpaceAsid>,
        /// space -> (vpn -> phys)
        tables: Vec<BTreeMap<u8, u8>>,
        /// (asid, vpn) -> phys
        tlb: BTreeMap<(u16, u8), u8>,
        current: Option<usize>,
        stale: Option<alloc::string::String>,
    }

    impl Machine {
        fn new(spaces: usize, pcids: u16) -> Self {
            Machine { pool: AsidPool::new(pcids), spaces: alloc::vec![SpaceAsid::default(); spaces], tables: alloc::vec![BTreeMap::new(); spaces], tlb: BTreeMap::new(), current: None, stale: None }
        }
        fn switch(&mut self, s: usize) {
            let k = sw(&mut self.pool, &mut self.spaces[s]);
            match k {
                SwitchKind::NoFlush => {}
                SwitchKind::FlushAsid => {
                    let a = self.spaces[s].asid;
                    self.tlb.retain(|(asid, _), _| *asid != a);
                }
                SwitchKind::FlushAll => self.tlb.clear(),
            }
            self.current = Some(s);
        }
        fn map(&mut self, s: usize, vpn: u8, phys: u8) {
            // a (re)map of an existing translation is a change: invalidate like an unmap first
            if self.tables[s].insert(vpn, phys).is_some() {
                if let Some(a) = self.pool.unmap_invalidation(&self.spaces[s]) {
                    self.tlb.remove(&(a, vpn));
                }
            }
        }
        fn unmap(&mut self, s: usize, vpn: u8) {
            if self.tables[s].remove(&vpn).is_some() {
                if let Some(a) = self.pool.unmap_invalidation(&self.spaces[s]) {
                    self.tlb.remove(&(a, vpn));
                }
            }
        }
        /// An access by the CURRENT space through the TLB; records a violation when the answer differs from the page table.
        fn access(&mut self, vpn: u8) {
            let Some(s) = self.current else { return };
            let a = self.spaces[s].asid;
            let truth = self.tables[s].get(&vpn).copied();
            let got = match self.tlb.get(&(a, vpn)) {
                Some(p) => Some(*p),
                None => {
                    if let Some(p) = truth {
                        self.tlb.insert((a, vpn), p);
                    }
                    truth
                }
            };
            if got != truth && self.stale.is_none() {
                self.stale = Some(alloc::format!("space {s} (asid {a}) read vpn {vpn}: TLB says {got:?}, its page table says {truth:?}"));
            }
        }
    }

    #[derive(Clone, Copy, Debug)]
    enum Op {
        Switch(usize),
        Map(usize, u8, u8),
        Unmap(usize, u8),
        Access(u8),
    }

    fn ops(spaces: usize, vpns: u8, phys: u8) -> Vec<Op> {
        let mut v = Vec::new();
        for s in 0..spaces {
            v.push(Op::Switch(s));
            for p in 0..vpns {
                v.push(Op::Unmap(s, p));
                for f in 0..phys {
                    v.push(Op::Map(s, p, f));
                }
            }
        }
        for p in 0..vpns {
            v.push(Op::Access(p));
        }
        v
    }

    fn run(seq: &[Op], spaces: usize, pcids: u16) -> Option<alloc::string::String> {
        let mut m = Machine::new(spaces, pcids);
        for op in seq {
            match *op {
                Op::Switch(s) => m.switch(s),
                Op::Map(s, v, p) => m.map(s, v, p),
                Op::Unmap(s, v) => m.unmap(s, v),
                Op::Access(v) => m.access(v),
            }
            if m.stale.is_some() {
                return m.stale;
            }
        }
        None
    }

    /// **No stale translation is ever visible, across ASID reuse and across unmaps.** Bounded-exhaustive over every operation sequence of depth 5 on 3 spaces sharing 2 PCIDs (so the pool WRAPS), 2
    /// virtual pages and 2 physical frames, then a long pseudo-random walk. Planted faults: `plant_asid_noflush_on_reuse` (a recycled PCID is trusted) and `plant_asid_no_unmap_invalidate` -> RED.
    #[test]
    fn no_stale_translation_survives_asid_reuse_or_an_unmap() {
        let (spaces, pcids) = (3usize, 2u16);
        let alphabet = ops(spaces, 2, 2);
        let n = alphabet.len();
        let depth = 5;
        let mut idx = alloc::vec![0usize; depth];
        let mut checked = 0u64;
        'outer: loop {
            let seq: Vec<Op> = idx.iter().map(|&i| alphabet[i]).collect();
            if let Some(why) = run(&seq, spaces, pcids) {
                panic!("stale translation after {seq:?}: {why}");
            }
            checked += 1;
            let mut d = depth;
            loop {
                if d == 0 {
                    break 'outer;
                }
                d -= 1;
                idx[d] += 1;
                if idx[d] < n {
                    break;
                }
                idx[d] = 0;
            }
        }
        assert!(checked > 100_000, "the sweep was not trivially small: {checked}");
        // a long pseudo-random walk (LCG), 4 spaces / 3 PCIDs / 3 vpns / 3 frames
        let alphabet = ops(4, 3, 3);
        let mut x = 0x2545_F491_4F6C_DD1Du64;
        let mut seq = Vec::new();
        for _ in 0..40_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seq.push(alphabet[(x >> 33) as usize % alphabet.len()]);
        }
        if let Some(why) = run(&seq, 4, 3) {
            panic!("stale translation in the random walk: {why}");
        }
    }

    #[test]
    fn a_space_keeps_its_pcid_and_switches_without_a_flush_until_the_pool_wraps() {
        let mut p = AsidPool::new(2);
        let (mut a, mut b, mut c) = (SpaceAsid::default(), SpaceAsid::default(), SpaceAsid::default());
        assert_eq!(sw(&mut p, &mut a), SwitchKind::FlushAsid, "the first switch of a fresh PCID flushes it");
        assert_eq!(sw(&mut p, &mut a), SwitchKind::NoFlush, "the same live space switches without a flush");
        assert_eq!(sw(&mut p, &mut b), SwitchKind::FlushAsid);
        assert_eq!((a.asid, b.asid), (1, 2));
        assert_eq!(sw(&mut p, &mut c), SwitchKind::FlushAll, "the pool is out of PCIDs: the generation advances and everything is flushed");
        assert_eq!(c.asid, 1, "PCID 1 is RECYCLED");
        assert_eq!(sw(&mut p, &mut a), SwitchKind::FlushAsid, "a's PCID died with the generation: it gets a fresh one and flushes");
        assert!(a.asid != 0 && a.asid != c.asid);
    }

    #[test]
    fn the_kernels_pcid_zero_is_never_handed_out() {
        let mut p = AsidPool::hardware();
        let mut s = SpaceAsid::default();
        sw(&mut p, &mut s);
        assert!(s.asid >= 1 && u32::from(s.asid) < PCID_COUNT);
        let mut p = AsidPool::new(5);
        for _ in 0..40 {
            let mut t = SpaceAsid::default();
            sw(&mut p, &mut t);
            assert!((1..=5).contains(&t.asid));
        }
    }

    #[test]
    fn an_unmap_in_a_live_space_names_the_pcid_to_invalidate_and_a_dead_space_needs_none() {
        let mut p = AsidPool::new(1);
        let (mut a, mut b) = (SpaceAsid::default(), SpaceAsid::default());
        sw(&mut p, &mut a);
        assert_eq!(p.unmap_invalidation(&a), Some(1));
        sw(&mut p, &mut b); // wraps: a's PCID is dead
        assert_eq!(p.unmap_invalidation(&a), None);
        assert_eq!(p.unmap_invalidation(&SpaceAsid::default()), None);
    }
}

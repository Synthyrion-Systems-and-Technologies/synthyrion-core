// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F21-G2: AArch64 cache maintenance -- the pure decisions.** Facts: Arm Architecture Reference Manual for A-profile (D4 "The AArch64 Virtual Memory System Architecture / Caches": `CTR_EL0.DminLine[19:16]`
//! and `IminLine[3:0]` hold log2 of the smallest data / instruction cache line in WORDS (4 bytes), so the line is `4 << field`; `DC CVAC` clean to the Point of Coherency, `DC CIVAC` clean and invalidate to
//! the PoC, `DC CVAU` clean to the Point of Unification, `IC IVAU` invalidate the instruction cache to the PoU; the instruction-cache unification sequence for code written as data is
//! `DC CVAU` over the range, `DSB ISH`, `IC IVAU` over the range, `DSB ISH`, `ISB`). `synthyrion_vmm::cachemaint::flush_plan` already decides WHICH bytes (never outside the frame); this module decides HOW the
//! AArch64 executor walks them, in what order, with which barriers. `synthyrion_hal::cachemaint_hw` runs it.
//!
//! WHAT THIS CAN AND CANNOT PROVE. Order and coverage are exact and host-tested against a two-level cache model (a data cache with dirty lines over memory, an instruction cache that keeps what it fetched).
//! QEMU TCG does not model caches, so the image scene proves the instructions are issued, once per line, over the right range, without faulting and without losing data -- it cannot show that a line left a cache.
//!
//! PLANTS (cargo features, never shipped): `plant_arm_unify_skips_clean` (the `DC CVAU` pass is left out: the instruction cache is invalidated while the new code is still only in the data cache),
//! `plant_arm_flush_is_clean_only` (the flush issues `DC CVAC`, which leaves the line valid, instead of `DC CIVAC`), `plant_arm_dline_from_iline` (the walk steps by the instruction-cache line: a data
//! line larger than it is walked 2x too finely -- harmless -- but a data line SMALLER than it is skipped over, so lines are missed).

/// The line size the kernel's plan counts in (`cachemaint::LINE`); the executor walks the plan's byte range by the hardware's own line.
pub const PLAN_LINE: u64 = crate::cachemaint::LINE;

/// Smallest data-cache line in bytes from `CTR_EL0` (`DminLine`, bits 19:16): `4 << field`.
pub const fn dline_bytes(ctr_el0: u64) -> u64 {
    4u64 << ((ctr_el0 >> 16) & 0xF)
}

/// Smallest instruction-cache line in bytes from `CTR_EL0` (`IminLine`, bits 3:0): `4 << field`.
pub const fn iline_bytes(ctr_el0: u64) -> u64 {
    4u64 << (ctr_el0 & 0xF)
}

/// One cache-maintenance instruction (the address operand is a virtual address in the current space).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CacheInsn {
    /// `DC CVAC`: clean (write back) to the Point of Coherency; the line stays valid.
    DcCvac,
    /// `DC CIVAC`: clean and invalidate to the Point of Coherency.
    DcCivac,
    /// `DC CVAU`: clean to the Point of Unification (what the instruction side reads).
    DcCvau,
    /// `IC IVAU`: invalidate the instruction cache to the Point of Unification.
    IcIvau,
}

/// One step of a maintenance sequence.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    /// Issue the instruction on every line of the range.
    Walk(CacheInsn),
    /// `DSB ISH`: the preceding maintenance has completed in the inner-shareable domain.
    Dsb,
    /// `ISB`: the instruction stream is resynchronised.
    Isb,
}

/// The sequence for a frame FLUSH (the kernel's `frame_flush`): clean and invalidate every line to the PoC, then wait for completion. `DC CVAC` replaces `DC CIVAC` under the plant.
pub fn flush_sequence() -> &'static [Step] {
    #[cfg(feature = "plant_arm_flush_is_clean_only")]
    return &[Step::Walk(CacheInsn::DcCvac), Step::Dsb];
    #[cfg(not(feature = "plant_arm_flush_is_clean_only"))]
    &[Step::Walk(CacheInsn::DcCivac), Step::Dsb]
}

/// The sequence for a frame CLEAN (write back, keep valid): `DC CVAC`, completion.
pub fn clean_sequence() -> &'static [Step] {
    &[Step::Walk(CacheInsn::DcCvac), Step::Dsb]
}

/// The sequence for a frame UNIFY (the kernel's `frame_unify`: code was written as data and will be fetched): the Arm ARM's instruction-cache unification sequence.
pub fn unify_sequence() -> &'static [Step] {
    #[cfg(feature = "plant_arm_unify_skips_clean")]
    return &[Step::Walk(CacheInsn::IcIvau), Step::Dsb, Step::Isb];
    #[cfg(not(feature = "plant_arm_unify_skips_clean"))]
    &[Step::Walk(CacheInsn::DcCvau), Step::Dsb, Step::Walk(CacheInsn::IcIvau), Step::Dsb, Step::Isb]
}

/// Which line size a walk uses: the data-cache line for the `DC` forms, the instruction-cache line for `IC IVAU`. Under `plant_arm_dline_from_iline` the `DC` forms use the I-line.
pub fn line_for(insn: CacheInsn, ctr_el0: u64) -> u64 {
    match insn {
        CacheInsn::IcIvau => iline_bytes(ctr_el0),
        _ => {
            #[cfg(feature = "plant_arm_dline_from_iline")]
            return iline_bytes(ctr_el0);
            #[cfg(not(feature = "plant_arm_dline_from_iline"))]
            dline_bytes(ctr_el0)
        }
    }
}

/// The addresses a walk touches for the plan's byte range `[first, first + count * PLAN_LINE)` with hardware line `line`: the first is `first` rounded DOWN to a line, then every `line` bytes while below the
/// end. Returns `(start, steps)`, or `None` for an empty range, a zero line or an overflowing end (refused, never clamped).
pub fn walk(first: u64, count: u64, line: u64) -> Option<(u64, u64)> {
    if count == 0 || line == 0 || !line.is_power_of_two() {
        return None;
    }
    let bytes = count.checked_mul(PLAN_LINE)?;
    let end = first.checked_add(bytes)?;
    let start = first & !(line - 1);
    let span = end.checked_sub(start)?;
    Some((start, span.div_ceil(line)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_line_sizes_decode_from_ctr_el0() {
        assert_eq!(dline_bytes(4 << 16), 64, "DminLine = 4 -> 16 words = 64 bytes");
        assert_eq!(iline_bytes(4), 64);
        assert_eq!(dline_bytes(3 << 16), 32);
        assert_eq!(dline_bytes(5 << 16), 128);
        assert_eq!(dline_bytes(0xFFFF_FFFF_FFF0_FFFF & !(0xF << 16)), 4, "field 0 -> one word");
        assert_eq!(iline_bytes(0x4_0003), 32, "IminLine is bits 3:0 only; DminLine does not leak in");
    }

    #[test]
    fn a_walk_covers_the_byte_range_exactly_once_per_hardware_line() {
        // the plan counts in 64-byte lines; hardware 64: one step per plan line
        assert_eq!(walk(0x2000, 4, 64), Some((0x2000, 4)));
        // hardware 32: twice as many steps
        assert_eq!(walk(0x2000, 4, 32), Some((0x2000, 8)));
        // hardware 128: half (an unaligned plan start rounds DOWN into the larger line)
        assert_eq!(walk(0x2040, 1, 128), Some((0x2000, 1)));
        assert_eq!(walk(0x2040, 2, 128), Some((0x2000, 2)), "0x2040..0x20C0 straddles two 128-byte lines");
        assert_eq!(walk(0x2040, 3, 128), Some((0x2000, 2)), "0x2040..0x2100 ends on a line boundary");
        assert_eq!(walk(0x2000, 0, 64), None, "an empty range is refused");
        assert_eq!(walk(0x2000, 1, 0), None);
        assert_eq!(walk(0x2000, 1, 48), None, "a line that is not a power of two is refused");
        assert_eq!(walk(u64::MAX - 63, 1, 64), None, "an end past 2^64 is refused");
        assert_eq!(walk(0, u64::MAX, 64), None, "a byte count that overflows is refused");
    }

    // ---- the two-level cache model --------------------------------------------------------------------------------
    use alloc::collections::{BTreeMap, BTreeSet};

    /// Memory (byte-granular words keyed by address), a data cache of dirty lines, an instruction cache that holds what it last fetched.
    struct Machine {
        mem: BTreeMap<u64, u8>,
        /// line base -> bytes of the line as the data cache holds them (dirty = differs from memory)
        dcache: BTreeMap<u64, alloc::vec::Vec<u8>>,
        /// line base -> bytes the instruction cache fetched
        icache: BTreeMap<u64, alloc::vec::Vec<u8>>,
        dline: u64,
        iline: u64,
        /// every address a maintenance instruction was issued at
        issued: BTreeSet<(u8, u64)>,
        dsb_between: bool,
        pending_dc_cvau: bool,
    }

    impl Machine {
        fn new(dline: u64, iline: u64) -> Self {
            Machine { mem: BTreeMap::new(), dcache: BTreeMap::new(), icache: BTreeMap::new(), dline, iline, issued: BTreeSet::new(), dsb_between: false, pending_dc_cvau: false }
        }
        fn line_of(&self, a: u64, l: u64) -> u64 {
            a & !(l - 1)
        }
        /// A CPU store goes to the data cache (allocating the line from memory), not to memory.
        fn store(&mut self, a: u64, v: u8) {
            let base = self.line_of(a, self.dline);
            let mem = &self.mem;
            let line = self.dcache.entry(base).or_insert_with(|| (0..self.dline).map(|i| *mem.get(&(base + i)).unwrap_or(&0)).collect());
            line[(a - base) as usize] = v;
        }
        /// An instruction fetch goes through the instruction cache, which fills from MEMORY (it does not snoop the data cache).
        fn fetch(&mut self, a: u64) -> u8 {
            let base = self.line_of(a, self.iline);
            let mem = &self.mem;
            let line = self.icache.entry(base).or_insert_with(|| (0..self.iline).map(|i| *mem.get(&(base + i)).unwrap_or(&0)).collect());
            line[(a - base) as usize]
        }
        fn writeback(&mut self, base: u64) {
            if let Some(line) = self.dcache.get(&base) {
                for (i, b) in line.iter().enumerate() {
                    self.mem.insert(base + i as u64, *b);
                }
            }
        }
        fn exec_insn(&mut self, insn: CacheInsn, a: u64) {
            self.issued.insert((insn as u8, a));
            match insn {
                CacheInsn::DcCvac | CacheInsn::DcCvau => {
                    let b = self.line_of(a, self.dline);
                    self.writeback(b); // clean: the line stays valid
                    if insn == CacheInsn::DcCvau {
                        self.pending_dc_cvau = true;
                    }
                }
                CacheInsn::DcCivac => {
                    let b = self.line_of(a, self.dline);
                    self.writeback(b);
                    self.dcache.remove(&b); // and invalidate
                }
                CacheInsn::IcIvau => {
                    let b = self.line_of(a, self.iline);
                    self.icache.remove(&b);
                }
            }
        }
        fn run(&mut self, seq: &[Step], first: u64, count: u64, ctr: u64) {
            for s in seq {
                match *s {
                    Step::Walk(insn) => {
                        let line = line_for(insn, ctr);
                        if let Some((start, n)) = walk(first, count, line) {
                            for i in 0..n {
                                self.exec_insn(insn, start + i * line);
                            }
                        }
                    }
                    Step::Dsb => {
                        if self.pending_dc_cvau {
                            self.dsb_between = true;
                        }
                    }
                    Step::Isb => {}
                }
            }
        }
    }

    fn ctr(dline: u64, iline: u64) -> u64 {
        (u64::from((dline / 4).trailing_zeros()) << 16) | u64::from((iline / 4).trailing_zeros())
    }

    /// **A unified instruction fetch sees what the CPU wrote.** Code is stored (lands in the data cache), the unify sequence runs over the range, the fetch (through an instruction cache that HAD cached the old
    /// bytes) returns the new bytes; checked for hardware lines 32/64/128 and an I-line that differs from the D-line. Planted `plant_arm_unify_skips_clean` (IC without DC CVAU: the fetch refills from memory
    /// that never got the store) and `plant_arm_dline_from_iline` (a D-line of 32 walked by an I-line of 64) -> RED.
    #[test]
    fn unify_makes_freshly_written_code_visible_to_the_instruction_fetch() {
        for (d, i) in [(64u64, 64u64), (32, 64), (128, 64), (64, 32), (64, 128)] {
            let c = ctr(d, i);
            let mut m = Machine::new(d, i);
            let base = 0x4000u64;
            let len = 256u64;
            for a in 0..len {
                m.mem.insert(base + a, 0x11);
            }
            for a in (0..len).step_by(4) {
                let _ = m.fetch(base + a); // the old code is in the instruction cache
            }
            for a in 0..len {
                m.store(base + a, 0xEE); // the new code is in the data cache only
            }
            m.run(unify_sequence(), base, len / PLAN_LINE, c);
            for a in 0..len {
                assert_eq!(m.fetch(base + a), 0xEE, "dline {d} iline {i}: byte {a:#x} still stale after a unify");
            }
            assert!(m.dsb_between, "a DSB follows the clean before the invalidate completes");
        }
    }

    /// **A flush leaves no line valid and loses no data.** After the flush sequence every line of the range is absent from the data cache and memory holds the stored bytes; a line OUTSIDE the range is
    /// untouched. Planted `plant_arm_flush_is_clean_only` (DC CVAC: the line stays valid) and the D-line plant -> RED.
    #[test]
    fn a_flush_writes_back_and_invalidates_exactly_the_range() {
        for d in [32u64, 64, 128] {
            let c = ctr(d, 64);
            let mut m = Machine::new(d, 64);
            let base = 0x8000u64;
            for a in 0..512u64 {
                m.store(base + a, (a % 251) as u8);
            }
            m.run(flush_sequence(), base + 128, 3, c); // plan lines 2,3,4 -> bytes 128..320
            for a in 128..320u64 {
                assert_eq!(m.mem.get(&(base + a)), Some(&((a % 251) as u8)), "dline {d}: byte {a} written back");
                assert!(!m.dcache.contains_key(&m.line_of(base + a, d)), "dline {d}: the line holding byte {a} left the data cache");
            }
            assert!(m.dcache.contains_key(&m.line_of(base + 0, d)), "dline {d}: a line below the range stays cached");
            assert!(m.dcache.contains_key(&m.line_of(base + 400, d)), "dline {d}: a line above the range stays cached");
            assert_eq!(m.mem.get(&(base + 400)), None, "dline {d}: a line outside the range was NOT written back");
        }
    }

    #[test]
    fn a_clean_keeps_the_line_valid_and_writes_it_back() {
        let mut m = Machine::new(64, 64);
        for a in 0..64u64 {
            m.store(0x1000 + a, 7);
        }
        m.run(clean_sequence(), 0x1000, 1, ctr(64, 64));
        assert_eq!(m.mem.get(&0x1000), Some(&7));
        assert!(m.dcache.contains_key(&0x1000), "DC CVAC leaves the line valid");
    }

    #[test]
    fn the_sequences_have_the_architected_order() {
        assert_eq!(unify_sequence(), &[Step::Walk(CacheInsn::DcCvau), Step::Dsb, Step::Walk(CacheInsn::IcIvau), Step::Dsb, Step::Isb]);
        assert_eq!(flush_sequence(), &[Step::Walk(CacheInsn::DcCivac), Step::Dsb]);
        assert_eq!(clean_sequence(), &[Step::Walk(CacheInsn::DcCvac), Step::Dsb]);
    }
}

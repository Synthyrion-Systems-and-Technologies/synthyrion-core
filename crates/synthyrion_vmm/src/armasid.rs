// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F21-G1: AArch64 ASIDs, VMIDs and TLB invalidation -- the pure decisions.** Facts: Arm Architecture Reference Manual for A-profile (D8 "The AArch64 Virtual Memory System Architecture": ASID in
//! `TTBRn_ELx[63:48]` with `TCR_EL1.A1` choosing the register and `TCR_EL1.AS` choosing 8 or 16 bits; `ID_AA64MMFR0_EL1.ASIDBits[7:4]` = 0b0000 8-bit / 0b0010 16-bit and
//! `ID_AA64MMFR1_EL1.VMIDBits[7:4]` the same for `VTTBR_EL2[63:48]`; the TLBI operand layout `ASID[63:48] | TTL[47:44] | VA[55:12] in [43:0]`; `TLBI ASIDE1IS`, `VAE1IS`, `VMALLE1IS`,
//! `VMALLS12E1IS`, `ALLE1IS`). Nothing here is privileged: `synthyrion_hal::armtlb_hw` executes the instructions, `boot_aarch64/src/asid_scene.rs` runs them on real page tables.
//!
//! The ASID POOL is the x86 generation scheme (`crate::asid::AsidPool`, one stored copy, not a second one): a live space keeps its identifier and switches without a TLBI, a fresh one is flushed by
//! ASID, and a wrap flushes everything. What differs on ARM, and lives here: the width is read from the CPU (8 or 16 bits, never assumed), the identifier travels in the TOP of the table-base register,
//! and the invalidation is named by an instruction plus an encoded operand. An operand with the wrong field layout invalidates the wrong thing silently, so the encoding is tested field by field and
//! the model executes the ENCODED operand, not the enum.
//!
//! PLANTS (cargo features, never shipped): `plant_arm_tlbi_va_unshifted` (the VA is not shifted down by 12, so the page invalidated is not the one remapped), `plant_arm_ttbr_asid_low` (the ASID is
//! placed at bit 32, not 48), `plant_arm_asid8_unchecked` (an 8-bit pool accepts an ASID above 255: the hardware then ignores the top byte, aliasing two spaces).

use crate::asid::{AsidError, AsidPool, SpaceAsid, SwitchKind};

/// The ASID field of a table-base register (`TTBR0_EL1`, `TTBR1_EL1`, `VTTBR_EL2`): bits 63:48.
pub const TTBR_ASID_SHIFT: u32 = 48;
/// Table base address bits of a TTBR for a 4 KiB granule: bits 47:12 (bit 0 is CnP, left clear).
pub const TTBR_BADDR_MASK: u64 = 0x0000_FFFF_FFFF_F000;
/// The TLBI operand's address field: bits 43:0 hold VA[55:12].
pub const TLBI_VA_MASK: u64 = (1 << 44) - 1;

/// How many identifier bits the CPU implements (`ID_AA64MMFR0_EL1.ASIDBits` or `ID_AA64MMFR1_EL1.VMIDBits`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IdWidth {
    /// 8 bits: identifiers 1..=255 (0 is the kernel's).
    Bits8,
    /// 16 bits: identifiers 1..=65535.
    Bits16,
}

impl IdWidth {
    /// The largest identifier this width holds.
    pub const fn max(self) -> u16 {
        match self {
            IdWidth::Bits8 => 0xFF,
            IdWidth::Bits16 => 0xFFFF,
        }
    }
}

/// Why an ARM identifier operation was refused (never clamped, never widened).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArmError {
    /// The ID register field holds a value the architecture does not define: the width is unknown, so no pool is built.
    ReservedWidth,
    /// The identifier does not fit the implemented width.
    AsidTooWide,
    /// The table base is not 4 KiB aligned or does not fit bits 47:12.
    BadBase,
    /// The pool refused (generation exhausted).
    Pool(AsidError),
}

/// Decode a 4-bit `ASIDBits` / `VMIDBits` field (`0b0000` = 8 bits, `0b0010` = 16 bits; everything else is reserved and refused).
pub const fn width_from_field(field: u64) -> Result<IdWidth, ArmError> {
    match field & 0xF {
        0b0000 => Ok(IdWidth::Bits8),
        0b0010 => Ok(IdWidth::Bits16),
        _ => Err(ArmError::ReservedWidth),
    }
}

/// `ID_AA64MMFR0_EL1.ASIDBits` (bits 7:4).
pub const fn asid_width(id_aa64mmfr0: u64) -> Result<IdWidth, ArmError> {
    width_from_field(id_aa64mmfr0 >> 4)
}

/// `ID_AA64MMFR1_EL1.VMIDBits` (bits 7:4).
pub const fn vmid_width(id_aa64mmfr1: u64) -> Result<IdWidth, ArmError> {
    width_from_field(id_aa64mmfr1 >> 4)
}

/// A pool for the width the CPU has: the generation scheme over `1..=max`. Used for ASIDs and, as a second instance, for VMIDs.
pub fn pool_for(width: IdWidth) -> AsidPool {
    AsidPool::wide(width.max())
}

/// The value to write to `TTBRn_ELx` / `VTTBR_EL2`: the table base (4 KiB aligned, 47:12) with the identifier in 63:48. Refuses a base that is not a clean 4 KiB-aligned 48-bit address and an
/// identifier above the implemented width (the hardware would ignore the top byte of an 8-bit one and alias two spaces).
pub fn ttbr_value(root_pa: u64, id: u16, width: IdWidth) -> Result<u64, ArmError> {
    if root_pa & !TTBR_BADDR_MASK != 0 {
        return Err(ArmError::BadBase);
    }
    #[cfg(not(feature = "plant_arm_asid8_unchecked"))]
    if id > width.max() {
        return Err(ArmError::AsidTooWide);
    }
    #[cfg(feature = "plant_arm_asid8_unchecked")]
    let _ = width;
    #[cfg(feature = "plant_arm_ttbr_asid_low")]
    return Ok(root_pa | (u64::from(id) << 32));
    #[cfg(not(feature = "plant_arm_ttbr_asid_low"))]
    Ok(root_pa | (u64::from(id) << TTBR_ASID_SHIFT))
}

/// One TLB invalidation (all are the Inner Shareable forms: they reach every core, which the SMP shootdown of F23 relies on).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TlbOp {
    /// `TLBI ASIDE1IS, Xt`: every entry tagged with this ASID (operand: ASID in 63:48).
    AsidE1Is { asid: u16 },
    /// `TLBI VAE1IS, Xt`: the entry for this page under this ASID (operand: ASID | VA[55:12]).
    VaE1Is { asid: u16, va: u64 },
    /// `TLBI VMALLE1IS`: every stage-1 EL1&0 entry of the current VMID (an ASID pool wrap).
    VmallE1Is,
    /// `TLBI VMALLS12E1IS`: every stage-1 and stage-2 entry of the current VMID (a VMID reassigned).
    Vmalls12E1Is,
    /// `TLBI ALLE1IS`: every EL1&0 entry of every VMID (a VMID pool wrap).
    AllE1Is,
}

impl TlbOp {
    /// The register operand the instruction takes (0 for the forms that take none).
    pub fn operand(self) -> u64 {
        match self {
            TlbOp::AsidE1Is { asid } => u64::from(asid) << TTBR_ASID_SHIFT,
            TlbOp::VaE1Is { asid, va } => {
                #[cfg(feature = "plant_arm_tlbi_va_unshifted")]
                return (u64::from(asid) << TTBR_ASID_SHIFT) | (va & TLBI_VA_MASK);
                #[cfg(not(feature = "plant_arm_tlbi_va_unshifted"))]
                ((u64::from(asid) << TTBR_ASID_SHIFT) | ((va >> 12) & TLBI_VA_MASK))
            }
            _ => 0,
        }
    }
    /// The instruction's mnemonic, for log lines.
    pub fn mnemonic(self) -> &'static str {
        match self {
            TlbOp::AsidE1Is { .. } => "tlbi aside1is",
            TlbOp::VaE1Is { .. } => "tlbi vae1is",
            TlbOp::VmallE1Is => "tlbi vmalle1is",
            TlbOp::Vmalls12E1Is => "tlbi vmalls12e1is",
            TlbOp::AllE1Is => "tlbi alle1is",
        }
    }
}

/// What a switch to a space needs: the invalidation to run BEFORE the new table base is relied on (`None` = its entries are still valid) and the value for the table-base register.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ArmSwitch {
    /// The invalidation to run first, if any.
    pub tlbi: Option<TlbOp>,
    /// The value for `TTBR0_EL1`.
    pub ttbr: u64,
}

/// **The switch decision on ARM.** Asks the pool (which may refuse) and maps its answer to the instruction: a live space needs none, a fresh identifier is flushed by ASID, a wrap flushes the whole
/// stage-1 regime. A refused base or width rolls the pool and the space back: a refusal consumes nothing.
pub fn switch(pool: &mut AsidPool, space: &mut SpaceAsid, root_pa: u64, width: IdWidth) -> Result<ArmSwitch, ArmError> {
    let saved = (pool.clone(), *space);
    let kind = pool.switch_to(space).map_err(ArmError::Pool)?;
    let ttbr = match ttbr_value(root_pa, space.asid, width) {
        Ok(v) => v,
        Err(e) => {
            *pool = saved.0;
            *space = saved.1;
            return Err(e);
        }
    };
    let tlbi = match kind {
        SwitchKind::NoFlush => None,
        SwitchKind::FlushAsid => Some(TlbOp::AsidE1Is { asid: space.asid }),
        SwitchKind::FlushAll => Some(TlbOp::VmallE1Is),
    };
    Ok(ArmSwitch { tlbi, ttbr })
}

/// The invalidation a changed or removed mapping at `va` needs: the page under the space's ASID, or nothing when the space holds no live ASID (its next switch flushes).
pub fn unmap_op(pool: &AsidPool, space: &SpaceAsid, va: u64) -> Option<TlbOp> {
    pool.unmap_invalidation(space).map(|asid| TlbOp::VaE1Is { asid, va })
}

/// A VMID reassignment (the same generation scheme, stage 2): a fresh VMID flushes that VMID's stage-1-and-2 entries, a wrap flushes every VMID.
pub fn vmid_switch(pool: &mut AsidPool, guest: &mut SpaceAsid, root_pa: u64, width: IdWidth) -> Result<ArmSwitch, ArmError> {
    let s = switch(pool, guest, root_pa, width)?;
    let tlbi = s.tlbi.map(|op| match op {
        TlbOp::VmallE1Is => TlbOp::AllE1Is,
        _ => TlbOp::Vmalls12E1Is,
    });
    Ok(ArmSwitch { tlbi, ttbr: s.ttbr })
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    #[test]
    fn the_width_fields_decode_and_a_reserved_value_is_refused() {
        assert_eq!(asid_width(0x00), Ok(IdWidth::Bits8));
        assert_eq!(asid_width(0x20), Ok(IdWidth::Bits16), "ASIDBits is bits 7:4");
        assert_eq!(asid_width(0xFFFF_FF0F), Ok(IdWidth::Bits8), "other fields do not leak in");
        for bad in [1u64, 3, 4, 7, 0xF] {
            assert_eq!(asid_width(bad << 4), Err(ArmError::ReservedWidth), "field {bad:#x} is reserved");
            assert_eq!(vmid_width(bad << 4), Err(ArmError::ReservedWidth));
        }
        assert_eq!(IdWidth::Bits8.max(), 255);
        assert_eq!(IdWidth::Bits16.max(), 65535);
    }

    #[test]
    fn the_ttbr_carries_the_identifier_in_the_top_sixteen_bits_and_refuses_what_does_not_fit() {
        let v = ttbr_value(0x4000_3000, 0xAB, IdWidth::Bits8).unwrap();
        assert_eq!(v >> 48, 0xAB);
        assert_eq!(v & TTBR_BADDR_MASK, 0x4000_3000);
        assert_eq!(v & 1, 0, "CnP stays clear");
        assert_eq!(ttbr_value(0x4000_3000, 0x1234, IdWidth::Bits16).unwrap() >> 48, 0x1234);
        assert_eq!(ttbr_value(0x4000_3000, 0x100, IdWidth::Bits8), Err(ArmError::AsidTooWide), "a 9-bit ASID would alias on an 8-bit CPU");
        assert_eq!(ttbr_value(0x4000_3010, 1, IdWidth::Bits8), Err(ArmError::BadBase), "not 4 KiB aligned");
        assert_eq!(ttbr_value(0x1_0000_0000_0000, 1, IdWidth::Bits8), Err(ArmError::BadBase), "above bit 47");
    }

    #[test]
    fn the_tlbi_operands_have_the_architected_field_layout() {
        assert_eq!(TlbOp::AsidE1Is { asid: 0x5A }.operand(), 0x5Au64 << 48);
        let op = TlbOp::VaE1Is { asid: 0x5A, va: 0x4A00_1000 }.operand();
        assert_eq!(op >> 48, 0x5A, "ASID in 63:48");
        assert_eq!(op & TLBI_VA_MASK, 0x4A00_1000 >> 12, "VA[55:12] in 43:0");
        assert_eq!(op & (0xF << 44), 0, "TTL (47:44) is zero: any level");
        assert_eq!(TlbOp::VaE1Is { asid: 0, va: 1 << 55 }.operand(), 1 << 43, "VA bit 55 is operand bit 43");
        assert_eq!(TlbOp::VmallE1Is.operand(), 0);
    }

    #[test]
    fn a_switch_maps_the_pool_decision_to_the_instruction() {
        let w = IdWidth::Bits8;
        let mut p = pool_for(w);
        let (mut a, mut b) = (SpaceAsid::default(), SpaceAsid::default());
        let s = switch(&mut p, &mut a, 0x4000_0000, w).unwrap();
        assert_eq!(s.tlbi, Some(TlbOp::AsidE1Is { asid: a.asid }));
        assert_eq!(s.ttbr >> 48, u64::from(a.asid));
        assert_eq!(switch(&mut p, &mut a, 0x4000_0000, w).unwrap().tlbi, None, "a live space switches with no TLBI");
        let sb = switch(&mut p, &mut b, 0x4000_2000, w).unwrap();
        assert_ne!(a.asid, b.asid);
        assert_eq!(sb.tlbi, Some(TlbOp::AsidE1Is { asid: b.asid }));
        let mut tiny = AsidPool::wide(1);
        let (mut x, mut y) = (SpaceAsid::default(), SpaceAsid::default());
        switch(&mut tiny, &mut x, 0x4000_0000, w).unwrap();
        assert_eq!(switch(&mut tiny, &mut y, 0x4000_0000, w).unwrap().tlbi, Some(TlbOp::VmallE1Is));
    }

    #[test]
    fn a_refused_base_consumes_no_pool_slot() {
        let w = IdWidth::Bits8;
        let mut p = pool_for(w);
        let mut s = SpaceAsid::default();
        assert_eq!(switch(&mut p, &mut s, 0x4000_0010, w), Err(ArmError::BadBase));
        assert_eq!(s, SpaceAsid::default());
        let mut t = SpaceAsid::default();
        assert_eq!(switch(&mut p, &mut t, 0x4000_0000, w).unwrap().ttbr >> 48, 1, "the first ASID is still 1");
    }

    #[test]
    fn an_eight_bit_pool_never_hands_out_more_than_255_and_a_wide_one_goes_past_4095() {
        let mut p = pool_for(IdWidth::Bits8);
        let mut seen_max = 0;
        for _ in 0..600 {
            let mut s = SpaceAsid::default();
            switch(&mut p, &mut s, 0x4000_0000, IdWidth::Bits8).unwrap();
            assert!(s.asid >= 1 && s.asid <= 255);
            seen_max = seen_max.max(s.asid);
        }
        assert_eq!(seen_max, 255);
        let mut q = pool_for(IdWidth::Bits16);
        let mut top = 0;
        for _ in 0..5000 {
            let mut s = SpaceAsid::default();
            switch(&mut q, &mut s, 0x4000_0000, IdWidth::Bits16).unwrap();
            top = top.max(s.asid);
        }
        assert_eq!(top, 5000, "the x86 12-bit cap does not apply to ARM");
    }

    #[test]
    fn a_vmid_reassignment_flushes_stage_two_too() {
        let w = IdWidth::Bits8;
        let mut p = AsidPool::wide(2);
        let (mut g1, mut g2, mut g3) = (SpaceAsid::default(), SpaceAsid::default(), SpaceAsid::default());
        assert_eq!(vmid_switch(&mut p, &mut g1, 0x4000_0000, w).unwrap().tlbi, Some(TlbOp::Vmalls12E1Is));
        vmid_switch(&mut p, &mut g2, 0x4000_0000, w).unwrap();
        assert_eq!(vmid_switch(&mut p, &mut g3, 0x4000_0000, w).unwrap().tlbi, Some(TlbOp::AllE1Is), "a VMID wrap flushes every VMID");
    }

    // ---- a TLB model that executes the ENCODED operands, so a wrong field layout is a stale read ----
    struct Machine {
        pool: AsidPool,
        spaces: Vec<SpaceAsid>,
        tables: Vec<BTreeMap<u8, u8>>,
        tlb: BTreeMap<(u16, u8), u8>,
        current: Option<usize>,
        stale: Option<alloc::string::String>,
    }
    impl Machine {
        fn new(spaces: usize, max: u16) -> Self {
            Machine { pool: AsidPool::wide(max), spaces: alloc::vec![SpaceAsid::default(); spaces], tables: alloc::vec![BTreeMap::new(); spaces], tlb: BTreeMap::new(), current: None, stale: None }
        }
        /// Execute an op the way the hardware reads the OPERAND, not the enum: the ASID from bits 63:48, the page from bits 43:0 (the model's page number is the VA >> 12).
        fn exec(&mut self, op: TlbOp) {
            let opd = op.operand();
            match op {
                TlbOp::AsidE1Is { .. } => {
                    let a = (opd >> 48) as u16;
                    self.tlb.retain(|(asid, _), _| *asid != a);
                }
                TlbOp::VaE1Is { .. } => {
                    let a = (opd >> 48) as u16;
                    let vpn = (opd & TLBI_VA_MASK) as u8;
                    self.tlb.remove(&(a, vpn));
                }
                TlbOp::VmallE1Is | TlbOp::AllE1Is | TlbOp::Vmalls12E1Is => self.tlb.clear(),
            }
        }
        fn switch(&mut self, s: usize) {
            let r = switch(&mut self.pool, &mut self.spaces[s], 0x4000_0000, IdWidth::Bits8).expect("far from the boundaries");
            if let Some(op) = r.tlbi {
                self.exec(op);
            }
            assert_eq!((r.ttbr >> 48) as u16, self.spaces[s].asid, "the register carries the space's ASID");
            self.current = Some(s);
        }
        fn change(&mut self, s: usize, vpn: u8, phys: Option<u8>) {
            let had = match phys {
                Some(p) => self.tables[s].insert(vpn, p).is_some(),
                None => self.tables[s].remove(&vpn).is_some(),
            };
            if had {
                if let Some(op) = unmap_op(&self.pool, &self.spaces[s], u64::from(vpn) << 12) {
                    self.exec(op);
                }
            }
        }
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
                self.stale = Some(alloc::format!("space {s} (asid {a}) read vpn {vpn}: TLB says {got:?}, table says {truth:?}"));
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

    fn run(seq: &[Op], spaces: usize, max: u16) -> Option<alloc::string::String> {
        let mut m = Machine::new(spaces, max);
        for op in seq {
            match *op {
                Op::Switch(s) => m.switch(s),
                Op::Map(s, v, p) => m.change(s, v, Some(p)),
                Op::Unmap(s, v) => m.change(s, v, None),
                Op::Access(v) => m.access(v),
            }
            if m.stale.is_some() {
                return m.stale;
            }
        }
        None
    }

    /// **No stale translation survives ASID reuse or a remap, executing the ENCODED operands.** Every sequence of depth 5 over 3 spaces sharing 2 ASIDs (so the pool wraps), 2 pages and 2 frames,
    /// then a 40,000-step walk. Planted `plant_arm_tlbi_va_unshifted` (wrong page invalidated) and the shared pool's `plant_asid_*` -> RED.
    #[test]
    fn no_stale_translation_survives_asid_reuse_or_a_remap_through_encoded_operands() {
        let mut alphabet = Vec::new();
        for s in 0..3usize {
            alphabet.push(Op::Switch(s));
            for p in 0..2u8 {
                alphabet.push(Op::Unmap(s, p));
                for f in 0..2u8 {
                    alphabet.push(Op::Map(s, p, f));
                }
            }
        }
        for p in 0..2u8 {
            alphabet.push(Op::Access(p));
        }
        let (n, depth) = (alphabet.len(), 5usize);
        let mut idx = alloc::vec![0usize; depth];
        let mut checked = 0u64;
        'outer: loop {
            let seq: Vec<Op> = idx.iter().map(|&i| alphabet[i]).collect();
            if let Some(why) = run(&seq, 3, 2) {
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
        assert!(checked > 100_000, "not trivially small: {checked}");
        let mut x = 0x9E37_79B9_7F4A_7C15u64;
        let mut seq = Vec::new();
        for _ in 0..40_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let r = (x >> 33) as usize;
            seq.push(match r % 4 {
                0 => Op::Switch(r / 4 % 4),
                1 => Op::Map(r / 4 % 4, (r / 16 % 3) as u8, (r / 64 % 3) as u8),
                2 => Op::Unmap(r / 4 % 4, (r / 16 % 3) as u8),
                _ => Op::Access((r / 4 % 3) as u8),
            });
        }
        if let Some(why) = run(&seq, 4, 3) {
            panic!("stale translation in the random walk: {why}");
        }
    }
}

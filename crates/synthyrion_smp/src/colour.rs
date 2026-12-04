// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **LLC page colouring (TIME-PROT-1, unit 2).** The last-level cache is shared by every core and cannot be flushed per domain, so it is PARTITIONED: a physical page's *colour* is the part of its
//! page-frame number that selects the cache sets its lines can occupy (the set-index bits above the 12-bit page offset). Two pages of different colour can never evict each other. If every domain's
//! frames come only from its own colours, no domain can evict another's lines: the prime-and-probe channel through the LLC has no shared sets to work in.
//!
//! * [`colour_of`] -- the colour of a physical address for `bits` colour bits (`1 << bits` colours).
//! * [`colour_bits_from_leaf4`] -- derive the number of colour bits from CPUID leaf 4 (Deterministic Cache Parameters, Intel SDM Vol. 2A, Table 3-8, leaf 04H, p. 3-224 (PDF p. 816)): EBX[11:0]+1 line size, EBX[21:12]+1
//!   partitions, EBX[31:22]+1 ways, ECX+1 sets. The colour bits are `log2(sets * line / 4096)`.
//! * [`ColourPolicy`] -- which colours each domain owns: DISJOINT, non-empty, within range; and the decision [`ColourPolicy::allows`] the kernel asks when a frame is mapped into a domain.
//!
//! STATED LIMITS (OPEN, never hidden): (1) on a CPU whose LLC is split into hashed slices, leaf 4 may report the TOTAL set count; an over-stated colour count would let two "different" colours share
//! sets, an under-stated one is merely coarser, so the derived count is CAPPED ([`MAX_COLOUR_BITS`]) and the per-CPU report prints what it derived; the slice hash itself does not change which sets a colour covers (see [`colour_of_at`]) and is modelled in `leakage` since LLC-1 (2026-10-24); what DOES break colouring is a colour bit that is not a set-index bit, which `check_colour_bits` judges from the scene's eviction probe.
//! (2) L1/L2 are virtually or physically indexed within the page offset on most parts and are NOT partitioned by colour (they are flushed on switch, or are core-private). (3) Colouring divides the
//! cache between domains, so a domain gets `colours/domains` of the LLC: a performance cost, reported as the share.
//!
//! PLANT (`plant_timeprot_colour_off`): [`ColourPolicy::allows`] says yes to every frame, so a domain can be given frames of another domain's colours; the colour test goes RED.
use alloc::collections::BTreeMap;

/// Page size the colour bits sit above.
pub const PAGE_SHIFT: u32 = 12;
/// The lowest physical-address bit of a colour: the bit just above the page offset, where the cache's set index continues (LLC-1). PLANT (`plant_llc_wrong_bits`): 15, so the colour is taken from bits
/// ABOVE the set index of a small cache and two "different" colours share every set.
pub const fn default_colour_shift() -> u32 {
    if cfg!(feature = "plant_llc_wrong_bits") {
        15
    } else {
        PAGE_SHIFT
    }
}
/// Most colour bits used (32 colours): the conservative cap for slice-hashed LLCs (see the module doc).
pub const MAX_COLOUR_BITS: u32 = 5;

/// The colour of physical address `phys` with `bits` colour bits: `(phys >> 12) & ((1 << bits) - 1)`. `bits == 0` means one colour (colouring has nothing to separate).
pub const fn colour_of(phys: u64, bits: u32) -> u64 {
    colour_of_at(phys, default_colour_shift(), bits)
}

/// The colour of `phys` taken from the `bits` physical-address bits starting at bit `shift` (LLC-1). A colour is only a PARTITION of the cache when every one of its bits is a SET-INDEX bit of the
/// cache; the slice hash of a sliced LLC does not matter (it chooses the slice, and two lines in one slice conflict only if their set indices are equal), but a colour bit that is NOT a set-index bit
/// (a bit above the set index, or a slice-select bit when the colour count was derived from the TOTAL number of sets) lets two different colours share every set. [`check_colour_bits`] judges that from a
/// measurement.
pub const fn colour_of_at(phys: u64, shift: u32, bits: u32) -> u64 {
    if bits == 0 || bits >= 64 || shift >= 64 {
        return 0;
    }
    (phys >> shift) & ((1u64 << bits) - 1)
}

/// Colour bits from CPUID leaf 4 for the LLC sub-leaf: `ebx`, `ecx` of CPUID.(4, n). `line * sets / 4096` colours, rounded DOWN to a power of two (an under-statement is safe), capped at
/// [`MAX_COLOUR_BITS`]. Returns 0 (one colour: nothing to partition) when the cache has fewer sets than a page spans.
pub const fn colour_bits_from_leaf4(ebx: u32, ecx: u32) -> u32 {
    let line = (ebx & 0xfff) as u64 + 1;
    let sets = ecx as u64 + 1;
    let colours = (line * sets) >> PAGE_SHIFT;
    if colours < 2 {
        return 0;
    }
    let bits = 63 - colours.leading_zeros();
    if bits > MAX_COLOUR_BITS {
        MAX_COLOUR_BITS
    } else {
        bits
    }
}

/// Why a colour assignment is refused (nothing changed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColourError {
    /// The mask is empty (a domain with no colours could hold no frame).
    Empty,
    /// The mask names a colour the cache does not have (`>= 1 << bits`).
    OutOfRange,
    /// Another domain already owns one of these colours.
    Overlap { other: u64 },
}

/// The most colour bits a [`ColourPolicy`] keeps (`with_shift` clamps to it).
pub const COLOUR_BITS_CAP: u32 = 6;

/// The most domains a [`ColourPolicy`] holds a record for: `assign` refuses an empty mask and a mask that overlaps another domain's colours, so every recorded domain owns at least one colour of its own and
/// there are at most `1 << COLOUR_BITS_CAP` colours (F29-MAP: this is the capacity of the `owned` map the WCET collection row names).
pub const MAX_COLOUR_DOMAINS: usize = 64;
const _: () = assert!(MAX_COLOUR_DOMAINS == 1usize << COLOUR_BITS_CAP);

/// Which colours each domain (partition) owns.
#[derive(Clone, Debug)]
pub struct ColourPolicy {
    bits: u32,
    shift: u32,
    owned: BTreeMap<u64, u64>,
}

impl ColourPolicy {
    /// A policy with `bits` colour bits and no assignment (every frame allowed until the first domain is given colours).
    pub fn new(bits: u32) -> ColourPolicy {
        ColourPolicy::with_shift(bits, default_colour_shift())
    }
    /// A policy whose colour is `bits` bits starting at physical-address bit `shift` (LLC-1: the scene uses the bits its eviction probe measured as set-index bits).
    pub fn with_shift(bits: u32, shift: u32) -> ColourPolicy {
        ColourPolicy { bits: if bits > COLOUR_BITS_CAP { COLOUR_BITS_CAP } else { bits }, shift, owned: BTreeMap::new() }
    }
    /// The lowest physical-address bit of the colour.
    pub fn shift(&self) -> u32 {
        self.shift
    }
    /// The colour bits in use.
    pub fn bits(&self) -> u32 {
        self.bits
    }
    /// How many colours exist.
    pub fn colours(&self) -> u64 {
        1u64 << self.bits
    }
    /// Give `domain` the colours in `mask` (bit `c` = colour `c`), replacing its earlier set. Refused when the mask is empty, out of range, or overlaps ANOTHER domain's colours.
    pub fn assign(&mut self, domain: u64, mask: u64) -> Result<(), ColourError> {
        if mask == 0 {
            return Err(ColourError::Empty);
        }
        let all = if self.bits >= 6 { u64::MAX } else { (1u64 << self.colours()) - 1 };
        if mask & !all != 0 {
            return Err(ColourError::OutOfRange);
        }
        // PLANT (`plant_colour_overlap_allowed`): the overlap check is skipped, so the owner map can outgrow MAX_COLOUR_DOMAINS (the WCET collection row's capacity).
        #[cfg(not(feature = "plant_colour_overlap_allowed"))]
        if let Some((&other, _)) = self.owned.iter().find(|(&d, &m)| d != domain && m & mask != 0) {
            return Err(ColourError::Overlap { other });
        }
        self.owned.insert(domain, mask);
        Ok(())
    }
    /// The colours `domain` owns (0 = none assigned).
    pub fn mask_of(&self, domain: u64) -> u64 {
        self.owned.get(&domain).copied().unwrap_or(0)
    }
    /// Is any domain coloured? (A kernel with no assignment behaves exactly as before.)
    pub fn active(&self) -> bool {
        !self.owned.is_empty()
    }
    /// **The decision.** May a frame at physical address `phys` be mapped into `domain`? With no assignment at all: yes (colouring is off). Once ANY domain is coloured the rule is closed-world: the
    /// domain must own the frame's colour; a domain with no colours owns no frame.
    pub fn allows(&self, domain: u64, phys: u64) -> bool {
        if cfg!(feature = "plant_timeprot_colour_off") || !self.active() {
            return true;
        }
        self.mask_of(domain) >> colour_of_at(phys, self.shift, self.bits) & 1 != 0
    }
    /// The share of the LLC `domain` owns, in percent (rounded down): the performance cost of colouring, reported per domain.
    pub fn share_percent(&self, domain: u64) -> u64 {
        self.mask_of(domain).count_ones() as u64 * 100 / self.colours()
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// LLC-1 (2026-10-24): is the colour made of the cache's SET-INDEX bits? A measurement, a page walk and the CAT answer, all pure so they are tested on the host.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------

/// The lowest and the highest physical-address bit the eviction probe flips (`PROBE_LO..=PROBE_HI`).
pub const PROBE_LO: u32 = 12;
pub const PROBE_HI: u32 = 20;
/// A flip that evicts the target at most this percent of the repetitions did NOT keep the cache set; a flip that evicts at least [`EVICT_YES_PCT`] percent kept it in the same set.
pub const EVICT_NO_PCT: u32 = 20;
pub const EVICT_YES_PCT: u32 = 80;

/// One row of the eviction probe: the target line was loaded, lines equal to it in every set-index bit EXCEPT physical-address bit `bit` (which they flip) were touched in volume (more than the
/// associativity of every slice), and the target was reloaded; `evict_pct` is the percent of repetitions in which the reload was slow (the target had been evicted from the LLC).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitProbe {
    pub bit: u32,
    pub evict_pct: u32,
}

/// What the probe says about the colour the scene uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitsCheck {
    /// Every colour bit, when flipped, left the target alone (a different set): the colour partitions the cache.
    Ok,
    /// Flipping colour bit `bit` still evicts (or the result is not clearly "no"): that bit is NOT a set-index bit, so two colours differing only in it share every set. THIS is the way colouring fails.
    WrongBit { bit: u32 },
    /// The positive control (lines equal in every set-index bit) did not evict the target: the probe cannot tell an eviction from no eviction here, so it says nothing.
    NoSignal,
    /// A colour bit has no probe row (or there are no rows).
    Unmeasured,
}

/// Judge the colour of `bits` bits from `shift` against the probe. `same_pct` is the positive control (every set-index bit equal: must evict).
pub fn check_colour_bits(shift: u32, bits: u32, same_pct: u32, probe: &[BitProbe]) -> BitsCheck {
    if probe.is_empty() || bits == 0 {
        return BitsCheck::Unmeasured;
    }
    if same_pct < EVICT_YES_PCT {
        return BitsCheck::NoSignal;
    }
    for b in shift..shift + bits {
        match probe.iter().find(|r| r.bit == b) {
            None => return BitsCheck::Unmeasured,
            Some(r) if r.evict_pct > EVICT_NO_PCT => return BitsCheck::WrongBit { bit: b },
            Some(_) => {}
        }
    }
    BitsCheck::Ok
}

/// The colour the probe itself supports: starting at [`PROBE_LO`], the run of consecutive bits whose flip did NOT evict (they change the set). `None` when the control shows no signal or the lowest bit
/// already evicts. Returns `(shift, bits)`.
pub fn measured_colour_range(same_pct: u32, probe: &[BitProbe]) -> Option<(u32, u32)> {
    if same_pct < EVICT_YES_PCT {
        return None;
    }
    let mut n = 0;
    for b in PROBE_LO..=PROBE_HI {
        match probe.iter().find(|r| r.bit == b) {
            Some(r) if r.evict_pct <= EVICT_NO_PCT => n += 1,
            _ => break,
        }
    }
    if n == 0 {
        None
    } else {
        Some((PROBE_LO, n))
    }
}

/// The result of walking the 4-level x86-64 page tables for one virtual address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Walk {
    /// The physical address `va` translates to.
    pub phys: u64,
    /// The size of the page that maps it: 4 KiB, 2 MiB or 1 GiB.
    pub page_bytes: u64,
}

/// Walk the page tables rooted at `cr3` for `va` (Intel SDM Vol. 3A 4.5: PML4 -> PDPT -> PD -> PT, 9 bits each; bit 0 present, bit 7 page size at the PDPT and PD levels, address in bits 51:12).
/// `read(phys)` returns the 8-byte entry at a physical address. `None` when an entry is not present or the address is not canonical.
pub fn walk4(cr3: u64, va: u64, mut read: impl FnMut(u64) -> u64) -> Option<Walk> {
    const ADDR: u64 = 0x000f_ffff_ffff_f000;
    let top = va >> 47;
    if top != 0 && top != 0x1_ffff {
        return None;
    }
    let mut table = cr3 & ADDR;
    for (level, shift) in [(4u32, 39u32), (3, 30), (2, 21), (1, 12)] {
        let e = read(table + ((va >> shift) & 0x1ff) * 8);
        if e & 1 == 0 {
            return None;
        }
        let large = level == 3 || level == 2;
        if level == 1 || (large && e >> 7 & 1 != 0) {
            let size = 1u64 << shift;
            return Some(Walk { phys: (e & ADDR & !(size - 1)) | (va & (size - 1)), page_bytes: size });
        }
        table = e & ADDR;
    }
    None
}

/// Intel CAT (Cache Allocation Technology) for the L3: CPUID.(7,0):EBX[15] (PQE) and CPUID.(0x10,0):EBX[1] (L3 CAT), and only when the highest basic leaf reaches 0x10 (an out-of-range basic leaf
/// returns the data of the highest one on Intel, so it must not be read). `leaf10_ebx` is ignored below leaf 0x10.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cat {
    /// The highest basic leaf is below 0x10: the CPU does not enumerate resource-director leaves at all.
    NoLeaf10 { max_leaf: u32 },
    /// Leaf 7 does not set PQE.
    NoPqe,
    /// Leaf 0x10 does not list L3 CAT.
    NoL3Cat,
    /// L3 CAT is enumerated (the scene does not program it: that is the next unit if this ever prints).
    L3Cat,
}
pub const fn cat_from_cpuid(max_leaf: u32, leaf7_ebx: u32, leaf10_ebx: u32) -> Cat {
    if max_leaf < 0x10 {
        Cat::NoLeaf10 { max_leaf }
    } else if leaf7_ebx >> 15 & 1 == 0 {
        Cat::NoPqe
    } else if leaf10_ebx >> 1 & 1 == 0 {
        Cat::NoL3Cat
    } else {
        Cat::L3Cat
    }
}

/// A gap as permille of the span between an all-hit and an all-miss probe (0 when the span is empty): the unit the discriminating LLC scenarios are compared in.
pub fn permille_of_span(gap: u64, hit: u64, miss: u64) -> u64 {
    let span = miss.saturating_sub(hit);
    gap.saturating_mul(1000).checked_div(span).unwrap_or(0)
}

impl Default for ColourPolicy {
    /// No colours assigned, one colour bit count of zero, the default shift (a derived `Default` would put the shift at 0).
    fn default() -> ColourPolicy {
        ColourPolicy::new(0)
    }
}

/// How many physical-address bits above the page offset the eviction probe treats as the candidate set-index field: bits `PROBE_LO .. PROBE_LO + PROBE_FIELD_BITS` (12..=16, the five bits above the offset
/// of a 2,048-set-per-slice LLC). Flipping a bit INSIDE the field changes the set when it is a set-index bit; a bit above it is never a set bit of this cache.
pub const PROBE_FIELD_BITS: u32 = 5;

/// The pages the eviction probe touches for one row (LLC-1), as indices into `phys` (each page's physical address). `target` is the target's page; the candidates carry the target's page offset, so they
/// agree with it in every set-index bit BELOW the page and differ only as described: `Some(b)` with `b` inside the field (`PROBE_LO..PROBE_LO+PROBE_FIELD_BITS`) = the pages whose field equals the target's with
/// exactly bit `b` flipped (bits above the field free); `Some(b)` above the field = the pages whose field equals the target's and whose bit `b` differs; `None` = the positive control: the pages whose field
/// equals the target's. Only the first `limit` pages are considered (the scene keeps the probe out of its L2 sweep area).
pub fn probe_candidates(phys: &[u64], limit: usize, target: usize, b: Option<u32>) -> alloc::vec::Vec<usize> {
    let mask = (1u64 << PROBE_FIELD_BITS) - 1;
    let field = |p: u64| (p >> PROBE_LO) & mask;
    let (tp, tf) = (phys[target], field(phys[target]));
    let mut v = alloc::vec::Vec::new();
    for (p, &phys_p) in phys.iter().enumerate().take(limit) {
        if p == target {
            continue;
        }
        let cf = field(phys_p);
        let ok = match b {
            Some(b) if b < PROBE_LO + PROBE_FIELD_BITS => cf == tf ^ (1 << (b - PROBE_LO)),
            Some(b) => cf == tf && (phys_p >> b & 1) != (tp >> b & 1),
            None => cf == tf,
        };
        if ok {
            v.push(p);
        }
    }
    v
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B13 (lane X86-KERNEL): 2 MiB and 1 GiB frames -- the pure decisions.** Two questions the kernel must answer before a large frame exists or is mapped:
//!
//! 1. **RETYPE** (`retype_base`): where in an untyped region does an object of size S go? A 2 MiB / 1 GiB frame must be NATURALLY aligned (physical address a multiple of its size), so the watermark is
//!    rounded UP to the object's alignment and the padding is charged to the region (never silently given away); a region too small for padding + object is `Exhausted`.
//! 2. **MAP** (`check_map`): may this mapping `(va, pa, size, rights)` join the existing ones? It must be canonical, the virtual AND physical addresses aligned to the size, not writable-and-executable, and
//!    it must not OVERLAP any existing mapping -- in particular never one that is FROZEN (immutable executable code, KERNEL-EXEC-MAP-1): a large writable frame laid over a frozen executable page would make
//!    the code writable through the back door.
//!
//! PLANTS (cargo features of this crate, never shipped): `plant_big_misaligned_ok` (alignment unchecked), `plant_big_overlap_ok` (any overlap accepted), `plant_big_frozen_overlap_ok` (an overlap with a frozen
//! mapping accepted), `plant_big_retype_unaligned` (the retype base is not aligned up). The tests go RED on each.

/// A page size the hardware maps with one leaf entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PageSize {
    /// 4 KiB (a PT leaf).
    K4,
    /// 2 MiB (a PD leaf, PS=1).
    M2,
    /// 1 GiB (a PDPT leaf, PS=1; needs the CPU's 1 GiB page support, CPUID 0x80000001 EDX bit 26).
    G1,
}

impl PageSize {
    /// Size in bytes.
    pub const fn bytes(self) -> u64 {
        match self {
            PageSize::K4 => 1 << 12,
            PageSize::M2 => 1 << 21,
            PageSize::G1 => 1 << 30,
        }
    }
    /// The paging level of the leaf entry (1 = PT, 2 = PD, 3 = PDPT).
    pub const fn leaf_level(self) -> u8 {
        match self {
            PageSize::K4 => 1,
            PageSize::M2 => 2,
            PageSize::G1 => 3,
        }
    }
}

/// An existing or proposed mapping.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Map {
    /// Virtual address of the first byte.
    pub va: u64,
    /// Physical address of the first byte.
    pub pa: u64,
    /// The leaf size.
    pub size: PageSize,
    /// Writable.
    pub write: bool,
    /// Executable.
    pub exec: bool,
    /// Frozen: immutable executable code (KERNEL-EXEC-MAP-1); nothing may ever overlap it.
    pub frozen: bool,
}

/// Why a mapping or retype was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BigError {
    /// `va` or `pa` is not a multiple of the page size.
    Misaligned,
    /// `va` is not a canonical 48-bit address (or the range wraps).
    NotCanonical,
    /// Writable and executable.
    WriteExec,
    /// The range overlaps an existing mapping.
    Overlap,
    /// The range overlaps a FROZEN mapping.
    FrozenOverlap,
    /// The untyped region cannot hold the padding plus the object.
    Exhausted,
}

fn canonical(va: u64, len: u64) -> bool {
    let last = match va.checked_add(len - 1) {
        Some(l) => l,
        None => return false,
    };
    let ok = |a: u64| !((1 << 47)..0xFFFF_8000_0000_0000).contains(&a);
    ok(va) && ok(last) && ((va < (1 << 47)) == (last < (1 << 47)))
}

fn overlaps(a: &Map, b: &Map) -> bool {
    let (a0, a1) = (a.va, a.va.saturating_add(a.size.bytes()));
    let (b0, b1) = (b.va, b.va.saturating_add(b.size.bytes()));
    a0 < b1 && b0 < a1
}

/// The checks that need no other mapping: alignment, canonical range, W^X.
fn check_alone(new: &Map) -> Result<(), BigError> {
    let n = new.size.bytes();
    #[cfg(not(feature = "plant_big_misaligned_ok"))]
    if !new.va.is_multiple_of(n) || !new.pa.is_multiple_of(n) {
        return Err(BigError::Misaligned);
    }
    if !canonical(new.va, n) {
        return Err(BigError::NotCanonical);
    }
    if new.write && new.exec {
        return Err(BigError::WriteExec);
    }
    Ok(())
}

/// F7 step 3a: may `new` join a space whose range holds `occ` ([`crate::AddressSpace::range_occupancy`])? NO slice of every existing leaf: the answer comes from the one range. `frozen` says the
/// leaf (or a leaf directly under the child table) the range meets is FROZEN, so the refusal names it (`FrozenOverlap`). Same verdicts as [`check_map`] over the leaves that meet the range.
pub fn check_range(new: &Map, occ: &crate::Occupancy, frozen: bool) -> Result<(), BigError> {
    // F29-MAP B2: `match`, not `?` (a `?` on a Result is a call to a core Try::branch instance the WCET table would need a row for)
    match check_alone(new) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    match occ {
        crate::Occupancy::Free => Ok(()),
        crate::Occupancy::Leaf { .. } | crate::Occupancy::Children(_) | crate::Occupancy::Unreadable | crate::Occupancy::Invalid => {
            if frozen {
                #[cfg(feature = "plant_big_frozen_overlap_ok")]
                return Ok(()); // the plant: a frozen mapping is not looked at, the frame over it is ACCEPTED
                #[cfg(not(feature = "plant_big_frozen_overlap_ok"))]
                return Err(BigError::FrozenOverlap);
            }
            #[cfg(feature = "plant_big_overlap_ok")]
            return Ok(());
            #[cfg(not(feature = "plant_big_overlap_ok"))]
            Err(BigError::Overlap)
        }
    }
}

/// May `new` join `existing`? `Ok` = yes; otherwise the first reason it may not.
pub fn check_map(existing: &[Map], new: &Map) -> Result<(), BigError> {
    check_alone(new)?;
    for e in existing {
        if overlaps(e, new) {
            if e.frozen {
                #[cfg(feature = "plant_big_frozen_overlap_ok")]
                continue; // the plant: a frozen mapping is not looked at, the frame over it is ACCEPTED
                #[cfg(not(feature = "plant_big_frozen_overlap_ok"))]
                return Err(BigError::FrozenOverlap);
            }
            #[cfg(not(feature = "plant_big_overlap_ok"))]
            return Err(BigError::Overlap);
        }
    }
    Ok(())
}

/// Where an object of `size` goes in an untyped region: the region starts at physical `base`, holds `region_bytes`, and `used_bytes` of it are already charged (the watermark). Returns the object's
/// physical base and the new watermark (padding INCLUDED), or `Exhausted`.
pub fn retype_base(base: u64, region_bytes: u64, used_bytes: u64, size: PageSize) -> Result<(u64, u64), BigError> {
    let n = size.bytes();
    let at = base.checked_add(used_bytes).ok_or(BigError::Exhausted)?;
    #[cfg(feature = "plant_big_retype_unaligned")]
    let start = at; // the plant: the object lands wherever the watermark is
    #[cfg(not(feature = "plant_big_retype_unaligned"))]
    let start = at.checked_add(n - 1).ok_or(BigError::Exhausted)? / n * n;
    let end = start.checked_add(n).ok_or(BigError::Exhausted)?;
    let region_end = base.checked_add(region_bytes).ok_or(BigError::Exhausted)?;
    if end > region_end {
        return Err(BigError::Exhausted);
    }
    Ok((start, end - base))
}

#[cfg(test)]
mod tests {
    use super::*;

    const M2: u64 = 1 << 21;
    const G1: u64 = 1 << 30;

    fn m(va: u64, pa: u64, size: PageSize) -> Map {
        Map { va, pa, size, write: false, exec: false, frozen: false }
    }

    /// **A misaligned large frame is refused.** Every size, a va and a pa off by one page, off by a cache line, off by one byte. Planted fault `plant_big_misaligned_ok` -> RED.
    #[test]
    fn a_misaligned_large_frame_is_refused() {
        for (size, n) in [(PageSize::M2, M2), (PageSize::G1, G1)] {
            assert_eq!(check_map(&[], &m(4 * n, 8 * n, size)), Ok(()), "an aligned {size:?} is fine");
            for off in [1, 64, 4096, n / 2] {
                assert_eq!(check_map(&[], &m(4 * n + off, 8 * n, size)), Err(BigError::Misaligned), "va + {off} for {size:?}");
                assert_eq!(check_map(&[], &m(4 * n, 8 * n + off, size)), Err(BigError::Misaligned), "pa + {off} for {size:?}");
            }
        }
        assert_eq!(check_map(&[], &m(0x1000, 0x2000, PageSize::K4)), Ok(()));
        assert_eq!(check_map(&[], &m(0x1001, 0x2000, PageSize::K4)), Err(BigError::Misaligned));
    }

    /// **A large frame may not overlap an existing mapping.** A 4 KiB page inside the 2 MiB range, the first and the last page of it, a neighbouring 2 MiB frame (adjacent is fine), a 1 GiB frame over a
    /// 2 MiB frame. Planted fault `plant_big_overlap_ok` -> RED.
    #[test]
    fn a_large_frame_overlapping_an_existing_mapping_is_refused() {
        let base = 16 * G1;
        let existing = [m(base + 5 * 4096, 0x9000_0000, PageSize::K4)];
        assert_eq!(check_map(&existing, &m(base, 32 * M2, PageSize::M2)), Err(BigError::Overlap), "a 4 KiB page inside");
        assert_eq!(check_map(&[m(base, 0x9000_0000, PageSize::K4)], &m(base, 32 * M2, PageSize::M2)), Err(BigError::Overlap), "the first page");
        assert_eq!(check_map(&[m(base + M2 - 4096, 0x9000_0000, PageSize::K4)], &m(base, 32 * M2, PageSize::M2)), Err(BigError::Overlap), "the last page");
        assert_eq!(check_map(&[m(base + M2, 40 * M2, PageSize::M2)], &m(base, 32 * M2, PageSize::M2)), Ok(()), "the next 2 MiB frame is adjacent, not overlapping");
        assert_eq!(check_map(&[m(base + 3 * M2, 40 * M2, PageSize::M2)], &m(base, 8 * G1, PageSize::G1)), Err(BigError::Overlap), "a 1 GiB frame over a 2 MiB one");
        assert_eq!(check_map(&[], &m(base, 32 * M2, PageSize::M2)), Ok(()));
    }

    /// **A large WRITABLE frame laid over a FROZEN executable page is refused, by its own name** (KERNEL-EXEC-MAP-1: frozen code is immutable). Planted fault `plant_big_frozen_overlap_ok` -> RED (the frozen
    /// mapping is not looked at: the frame over it is ACCEPTED and the code becomes writable through the back door).
    #[test]
    fn a_large_frame_overlapping_a_frozen_executable_frame_is_refused_by_name() {
        let base = 16 * G1;
        let frozen = Map { va: base + 7 * 4096, pa: 0xA000_0000, size: PageSize::K4, write: false, exec: true, frozen: true };
        let mut big = m(base, 32 * M2, PageSize::M2);
        big.write = true;
        assert_eq!(check_map(&[frozen], &big), Err(BigError::FrozenOverlap));
        big.write = false;
        assert_eq!(check_map(&[frozen], &big), Err(BigError::FrozenOverlap), "even read-only: nothing overlaps frozen code");
        // not overlapping: fine
        big.va = base + M2;
        big.pa = 34 * M2;
        assert_eq!(check_map(&[frozen], &big), Ok(()));
    }

    #[test]
    fn write_xor_execute_and_canonical_addresses_are_enforced_for_large_frames() {
        let mut w = m(4 * G1, 8 * G1, PageSize::G1);
        w.write = true;
        w.exec = true;
        assert_eq!(check_map(&[], &w), Err(BigError::WriteExec));
        // a 1 GiB frame straddling the canonical hole
        assert_eq!(check_map(&[], &m(0x0000_7FFF_C000_0000, 0, PageSize::G1)), Ok(()), "the last canonical lower-half GiB");
        assert_eq!(check_map(&[], &m(0x0000_8000_0000_0000, 0, PageSize::G1)), Err(BigError::NotCanonical), "first address of the hole");
        assert_eq!(check_map(&[], &m(0xFFFF_8000_0000_0000, 0, PageSize::G1)), Ok(()), "the first canonical upper-half GiB");
    }

    /// **A retype of a large frame lands on its natural alignment, the padding is charged, and a region too small is Exhausted.** Planted fault `plant_big_retype_unaligned` -> RED.
    #[test]
    fn a_retype_of_a_large_frame_is_naturally_aligned_and_charges_its_padding() {
        let base = 0x4000_0000 + 4096; // a region that starts one page past a 1 GiB boundary
        // 2 MiB: rounded up to the next 2 MiB boundary
        let (at, wm) = retype_base(base, 8 * M2, 0, PageSize::M2).expect("fits");
        assert_eq!(at % M2, 0, "naturally aligned");
        assert_eq!(at, 0x4000_0000 + M2);
        assert_eq!(wm, at + M2 - base, "the watermark covers the padding AND the object");
        // a second one follows with no extra padding
        let (at2, wm2) = retype_base(base, 8 * M2, wm, PageSize::M2).expect("fits");
        assert_eq!(at2, at + M2);
        assert_eq!(wm2, at2 + M2 - base);
        // 1 GiB in a 1.5 GiB region that starts mid-way: the padding makes it not fit
        assert_eq!(retype_base(base, G1 + G1 / 2, 0, PageSize::G1), Err(BigError::Exhausted));
        // an aligned region needs no padding
        assert_eq!(retype_base(2 * G1, G1, 0, PageSize::G1), Ok((2 * G1, G1)));
        // overflow is Exhausted, not a panic
        assert_eq!(retype_base(u64::MAX - 10, 100, 5, PageSize::M2), Err(BigError::Exhausted));
    }
}

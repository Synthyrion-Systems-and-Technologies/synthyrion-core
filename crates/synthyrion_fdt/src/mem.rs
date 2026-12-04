// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Usable RAM from a memory node and a list of reserved ranges** (F24, the boot protocol on the ARM images): the parts of `ram` that no reserved range touches, aligned INWARD to the frame
//! size, at or above a floor. Pure arithmetic over `(start, length in bytes)` pairs, `checked_*` throughout: a range whose end does not fit in 64 bits is REFUSED, never clamped, so a
//! hostile or corrupt reservation can neither hide RAM nor invent it. No `unsafe`, no `alloc`.

/// Most reserved ranges the carve accepts (the kernel image, the device tree, a firmware area, a few more: a real board has well under this).
pub const MAX_RESERVED: usize = 16;

/// Why a carve was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CarveError {
    /// `align` is zero or not a power of two.
    BadAlign,
    /// A range's end (`start + length`) does not fit in 64 bits.
    Overflow,
    /// More than [`MAX_RESERVED`] reserved ranges.
    TooManyReserved,
    /// More pieces than `out` can hold.
    TooManyPieces,
}

fn up(v: u64, align: u64) -> Option<u64> {
    v.checked_add(align - 1).map(|x| x & !(align - 1))
}

/// The usable pieces `(start, length)` of `ram`, ascending, written to `out`; returns how many. A piece starts at or above `floor`, is a multiple of `align` bytes long and starts aligned, and
/// overlaps no `reserved` range. Reserved ranges may be given in any order, may overlap each other and may lie partly or wholly outside `ram`.
pub fn free_ranges(ram: (u64, u64), reserved: &[(u64, u64)], floor: u64, align: u64, out: &mut [(u64, u64)]) -> Result<usize, CarveError> {
    if align == 0 || !align.is_power_of_two() {
        return Err(CarveError::BadAlign);
    }
    if reserved.len() > MAX_RESERVED {
        return Err(CarveError::TooManyReserved);
    }
    let ram_end = ram.0.checked_add(ram.1).ok_or(CarveError::Overflow)?;
    // reserved ranges as (start, end), insertion-sorted by start in a fixed array
    let mut res = [(0u64, 0u64); MAX_RESERVED];
    let mut n = 0usize;
    for &(s, l) in reserved {
        let e = s.checked_add(l).ok_or(CarveError::Overflow)?;
        if l == 0 {
            continue; // an empty reservation reserves nothing (and must not split a piece)
        }
        let mut i = n;
        while i > 0 && res[i - 1].0 > s {
            res[i] = res[i - 1];
            i -= 1;
        }
        res[i] = (s, e);
        n += 1;
    }
    let mut count = 0usize;
    let mut emit = |s: u64, e: u64| -> Result<(), CarveError> {
        // inward alignment: start up, end down; a piece that vanishes is dropped, not an error
        let (Some(s2), e2) = (up(s, align), e & !(align - 1)) else { return Ok(()) };
        if e2 > s2 {
            let slot = out.get_mut(count).ok_or(CarveError::TooManyPieces)?;
            *slot = (s2, e2 - s2);
            count += 1;
        }
        Ok(())
    };
    let mut cursor = ram.0.max(floor);
    for &(rs, re) in &res[..n] {
        if re <= cursor || rs >= ram_end {
            continue;
        }
        if rs > cursor {
            emit(cursor, rs.min(ram_end))?;
        }
        cursor = cursor.max(re);
    }
    if cursor < ram_end {
        emit(cursor, ram_end)?;
    }
    Ok(count)
}

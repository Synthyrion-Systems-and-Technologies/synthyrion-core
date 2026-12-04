// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **B13 (lane X86-KERNEL): the cache-maintenance calls -- the pure decisions.** seL4 exposes data-cache clean / invalidate / flush and instruction-cache unify on a FRAME capability and a byte range (the ARM
//! page invocations); on x86 the same authority is `clflush`/`clflushopt` over the lines of the range (and `wbinvd`, which is privileged and never offered to a task). The arch layer executes the plan;
//! this module decides WHICH lines, and refuses everything else.
//!
//! WHY THE RANGE CHECK IS A SECURITY CHECK: `clflush` of an address the caller can READ is architecturally allowed at ring 3, so a flush is a side-channel primitive (flush+reload) against whatever
//! shares the line. The call therefore takes a frame capability and flushes ONLY lines inside that frame; a range that leaves the frame, wraps, or is empty is refused and nothing is flushed.
//!
//! PLANT (cargo feature of this crate, never shipped): `plant_cache_range_unchecked` (the range is not checked against the frame): the test goes RED.

/// The cache line size the plan rounds to (x86-64: 64 bytes; `CPUID.1:EBX[15:8] * 8` in the arch layer).
pub const LINE: u64 = 64;

/// Why a flush was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CacheError {
    /// A zero-length range.
    Empty,
    /// The range leaves the frame, or wraps.
    OutOfFrame,
}

/// The lines to flush: `count` lines starting at physical/virtual `first` (a multiple of `line`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FlushPlan {
    /// Address of the first line.
    pub first: u64,
    /// Number of lines.
    pub count: u64,
}

/// Plan the flush of bytes `[off, off + len)` of the frame at `frame_base` (`frame_len` bytes, line-aligned, a multiple of `line`): the range is widened outward to whole lines, which stay inside the frame
/// because the frame itself is line-aligned.
pub fn flush_plan(frame_base: u64, frame_len: u64, off: u64, len: u64, line: u64) -> Result<FlushPlan, CacheError> {
    if len == 0 {
        return Err(CacheError::Empty);
    }
    let end = off.checked_add(len).ok_or(CacheError::OutOfFrame)?;
    #[cfg(not(feature = "plant_cache_range_unchecked"))]
    if end > frame_len {
        return Err(CacheError::OutOfFrame);
    }
    let first = frame_base.checked_add(off).ok_or(CacheError::OutOfFrame)? / line * line;
    let last = frame_base.checked_add(end - 1).ok_or(CacheError::OutOfFrame)? / line * line;
    Ok(FlushPlan { first, count: (last - first) / line + 1 })
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: u64 = 0x20_0000;
    const LEN: u64 = 4096;

    #[test]
    fn a_range_is_widened_to_whole_lines_inside_the_frame() {
        assert_eq!(flush_plan(BASE, LEN, 0, 1, LINE), Ok(FlushPlan { first: BASE, count: 1 }));
        assert_eq!(flush_plan(BASE, LEN, 63, 2, LINE), Ok(FlushPlan { first: BASE, count: 2 }), "a range straddling a line boundary needs both lines");
        assert_eq!(flush_plan(BASE, LEN, 0, LEN, LINE), Ok(FlushPlan { first: BASE, count: 64 }), "the whole frame");
        assert_eq!(flush_plan(BASE, LEN, LEN - 1, 1, LINE), Ok(FlushPlan { first: BASE + LEN - 64, count: 1 }), "the last byte");
    }

    /// **A flush never leaves the frame it was given a capability for.** One byte past the end, a range that starts inside and ends outside, an offset beyond the frame, a wrapping range. Planted fault
    /// `plant_cache_range_unchecked` -> RED.
    #[test]
    fn a_flush_range_that_leaves_the_frame_is_refused_and_nothing_is_planned() {
        assert_eq!(flush_plan(BASE, LEN, LEN, 1, LINE), Err(CacheError::OutOfFrame), "one byte past the end");
        assert_eq!(flush_plan(BASE, LEN, LEN - 8, 16, LINE), Err(CacheError::OutOfFrame), "starts inside, ends outside");
        assert_eq!(flush_plan(BASE, LEN, 10 * LEN, 8, LINE), Err(CacheError::OutOfFrame), "an offset far beyond the frame");
        assert_eq!(flush_plan(BASE, LEN, 8, u64::MAX, LINE), Err(CacheError::OutOfFrame), "a wrapping range");
        assert_eq!(flush_plan(BASE, LEN, 0, LEN + 1, LINE), Err(CacheError::OutOfFrame));
    }

    #[test]
    fn an_empty_range_is_refused() {
        assert_eq!(flush_plan(BASE, LEN, 100, 0, LINE), Err(CacheError::Empty));
    }
}

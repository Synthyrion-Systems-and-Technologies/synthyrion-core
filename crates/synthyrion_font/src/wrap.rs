// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Wrapping a long status line over a few rows instead of clipping it at the right edge (2026-10-03, test server-NETBOOT-1).
//!
//! The owner's photo of the test server panel cut `NETWORK: UP Link { speed: 1000, full_d` off at the screen edge, losing the part of the line
//! that mattered. This is the pure arithmetic of the wrap, with no allocation: it returns BYTE ranges into the (ASCII) text, so the
//! caller slices its own string. If the text does not fit in `max_rows`, the LAST row is shortened by [`ELLIPSIS`] bytes and
//! `cut` is true, so a photograph shows that something was cut and where.

/// Rows a plan can hold.
pub const MAX_ROWS: usize = 8;
/// Bytes the last row gives up to make room for the caller's `...` when the text was cut.
pub const ELLIPSIS: usize = 3;

/// Where each row starts and ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrapPlan {
    /// `(start, end)` byte ranges, the first `n` of which are valid.
    pub rows: [(usize, usize); MAX_ROWS],
    /// How many rows are used.
    pub n: usize,
    /// The text did not fit: the last row ends `ELLIPSIS` bytes short and the caller appends `...`.
    pub cut: bool,
}

/// Plan the wrap of `len` bytes into rows of `cols` bytes, at most `max_rows` (clamped to [`MAX_ROWS`]) rows. `cols` of 0 is treated as 1.
#[must_use]
pub fn plan(len: usize, cols: usize, max_rows: usize) -> WrapPlan {
    let cols = cols.max(1);
    let max_rows = max_rows.min(MAX_ROWS);
    let mut p = WrapPlan { rows: [(0, 0); MAX_ROWS], n: 0, cut: false };
    let mut start = 0usize;
    while start < len && p.n < max_rows {
        let last_row = p.n + 1 == max_rows;
        if last_row && len - start > cols {
            let keep = cols.saturating_sub(ELLIPSIS);
            p.rows[p.n] = (start, start + keep);
            p.n += 1;
            p.cut = true;
            return p;
        }
        let end = (start + cols).min(len);
        p.rows[p.n] = (start, end);
        p.n += 1;
        start = end;
    }
    p
}

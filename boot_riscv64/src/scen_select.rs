// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! RV64-FULL-SPLIT-1 / ARM-FULL-ROWS-1: which microkernel scenarios an image runs. ONE pure function, included by the three images (`mod scen_select;` in boot_riscv64 and, by `#[path]`, boot_aarch64 and
//! boot_aarch32) and, by `#[path]`, by the host test `crates/microkernel/tests/rv64_full_split.rs`, which proves the nightly rows of each image cover every scenario exactly once.
//! `only` = SYNTHYRION_SCEN_ONLY (run just the scenarios whose name ends with it); `except` = SYNTHYRION_SCEN_EXCEPT (run all but those). Each is ONE suffix or SEVERAL joined by `|` (any of them matches).
//! Both may be set (both conditions must hold). No std, no allocation: it runs in the bare-metal image.

/// Does `name` end with any of the `|`-separated suffixes of `list`? (An empty list entry matches nothing, so a stray `|` cannot select everything.)
fn ends_with_any(name: &str, list: &str) -> bool {
    list.split('|').any(|s| !s.is_empty() && name.ends_with(s))
}

pub fn selected(name: &str, only: Option<&str>, except: Option<&str>) -> bool {
    if let Some(o) = only {
        if !ends_with_any(name, o) {
            return false;
        }
    }
    if let Some(e) = except {
        if ends_with_any(name, e) {
            return false;
        }
    }
    true
}

/// ARM-SLOTTREE-SHARD-1: the slice of the slot-tree sweep a row runs. `spec` is SYNTHYRION_SLOT_SHARD, `i/k` (1-based): the sequence space is cut by FIRST-OPERATION digit (`first_ops` of them, 16 for the slot tree),
/// shard `i` of `k` running digits `(i-1)*first_ops/k .. i*first_ops/k`, so the `k` shards are disjoint, contiguous and together exactly `0..first_ops`. No spec = the whole space `(0, first_ops)`.
/// A spec that is not `i/k` with `1 <= i <= k <= first_ops` panics (a mistyped row must fail, not run a different slice).
pub fn shard_bounds(first_ops: usize, spec: Option<&str>) -> (usize, usize) {
    let Some(s) = spec else { return (0, first_ops) };
    let mut it = s.split('/');
    let (i, k) = (parse_dec(it.next()), parse_dec(it.next()));
    assert!(it.next().is_none() && i >= 1 && k >= 1 && i <= k && k <= first_ops, "SYNTHYRION_SLOT_SHARD must be i/k with 1 <= i <= k");
    ((i - 1) * first_ops / k, i * first_ops / k)
}

fn parse_dec(t: Option<&str>) -> usize {
    let t = t.unwrap_or("");
    assert!(!t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()) && t.len() < 6, "SYNTHYRION_SLOT_SHARD must be i/k");
    t.bytes().fold(0usize, |a, b| a.saturating_mul(10).saturating_add(usize::from(b - b'0')))
}

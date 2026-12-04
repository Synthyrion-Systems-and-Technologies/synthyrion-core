// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The scrubbers' budget ceiling (F29B asked this unit to take the clamps; WCET: every `while left > 0` loop needs a source-constant ceiling). `cap_scrub` and `obj_scrub` are `pub(crate)`
//! and must not depend on `selfheal_step`'s own clamp: each clamps every slot of its `units` to `MAX_SCRUB_UNITS` before it loops.
//!
//! Why the tests are a pure function plus a scan, not a call with an unbounded budget: the host's object-memory emulation holds about 2,900 capability records, fewer than the 4,096
//! ceiling, so no host world makes an unclamped scrub walk past it (a world of 17 CNodes stops at record 2,492 with `Invalid`). The ceiling is therefore tested where it lives: the pure
//! functions that compute it (exact values; plant `plant_scrub_unclamped` returns the budget as given), and a scan that both scrubbers call them before their first loop. The loop rows in
//! `wcet_loop_bounds.tsv` are held to the source by `tests/scrub_loop_rows.rs`.
use crate::objects::objheal::obj_units_clamped;
use crate::selfheal::MAX_SCRUB_UNITS;

use super::capheal::cap_units_clamped;

/// The source of the two scrubbers.
const CAPHEAL: &str = include_str!("capheal.rs");
const OBJHEAL: &str = include_str!("../objects/objheal.rs");

/// The text of function `name` from its signature to its first `while left > 0` loop.
fn head_of(src: &str, name: &str) -> String {
    let at = src.find(&format!("fn {name}(")).unwrap_or_else(|| panic!("fn {name} not found"));
    let body = &src[at..];
    let end = body.find("while left > 0").unwrap_or_else(|| panic!("fn {name} has no `while left > 0` loop"));
    body[..end].to_string()
}

/// **Both scrubbers clamp their budget before their first loop.** Planted fault: the call is removed from either function -> RED.
#[test]
fn cap_scrub_and_obj_scrub_clamp_their_units_before_their_first_loop() {
    assert!(head_of(CAPHEAL, "cap_scrub").contains("cap_units_clamped("), "cap_scrub must clamp `units` with cap_units_clamped before its first `while left > 0`");
    assert!(head_of(OBJHEAL, "obj_scrub").contains("obj_units_clamped("), "obj_scrub must clamp `units` with obj_units_clamped before its first `while left > 0`");
}

/// **The ceiling is exactly `MAX_SCRUB_UNITS` per table.** An unbounded budget, the ceiling itself, one past it and smaller budgets come out as `min(budget, ceiling)` slot by slot.
/// Planted fault (feature `plant_scrub_unclamped`): the budget is returned as given -> RED.
#[test]
fn the_clamp_helpers_cap_every_slot_at_the_ceiling_exactly() {
    assert_eq!(MAX_SCRUB_UNITS, 4096, "F29B's constant");
    let c = MAX_SCRUB_UNITS;
    assert_eq!(cap_units_clamped([usize::MAX; 5]), [c; 5]);
    assert_eq!(cap_units_clamped([0, 1, c - 1, c, c + 1]), [0, 1, c - 1, c, c]);
    assert_eq!(cap_units_clamped([c + 1, 7, usize::MAX, 0, c]), [c, 7, c, 0, c]);
    assert_eq!(obj_units_clamped([usize::MAX; 2]), [c; 2]);
    assert_eq!(obj_units_clamped([c + 1, 3]), [c, 3]);
    assert_eq!(obj_units_clamped([c, 0]), [c, 0]);
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29-HEAL 2b-iii part B (the "Unowned" self-heal rows): `GuardedView::scrub_range` takes a CALLER-SUPPLIED `count`; the clamp `end = from.saturating_add(count).min(total)` (`total` = the table's words plus the
//! parity word) is what bounds its loop at ENTRIES + 1 = 513 steps. This is the BEHAVIOUR half of that claim (the source half is `synthyrion_vmm/tests/f29_view_loop_rows.rs`, which reads the clamp text).
//!
//! Planted fault (cargo feature, tests only, never shipped): `plant_scrub_range_no_clamp` lets the walk run five slots past the table; the test must go RED CLEANLY: the call is wrapped, so an out-of-range
//! access that PANICS is a failed assertion, not an aborted test binary.
use synthyrion_kheal::GuardedView;
use std::panic::{catch_unwind, AssertUnwindSafe};

/// However large the caller's `count`, a scrub checks exactly the slots from `from` to the end of the table and its parity word, and answers 0 (the pass is complete).
#[test]
fn scrub_range_clamps_a_caller_supplied_count_to_the_table_plus_parity() {
    let n = 8usize;
    let mut words = vec![0u64; n];
    let mut side = vec![0u32; GuardedView::<{ u64::MAX }>::sidecar_len(n)];
    let mut v = GuardedView::<{ u64::MAX }>::format(&mut words, &mut side, 7, 9).expect("a view");
    let total = v.scrub_slots();
    assert_eq!(total, n + 1, "the words and the parity word");
    for (from, count) in [(0usize, total), (0, total + 5), (0, usize::MAX), (3, usize::MAX), (3, total), (total - 1, 100), (total, 10)] {
        let r = catch_unwind(AssertUnwindSafe(|| v.scrub_range(from, count)));
        let (st, next) = r.unwrap_or_else(|_| panic!("scrub_range({from}, {count}) panicked: the count was not clamped to the table"));
        let want = total.saturating_sub(from) as u64;
        assert_eq!(st.checked, want, "scrub_range({from}, {count}) checks exactly the slots left in the table and its parity word");
        assert_eq!(st.unrepairable, 0, "scrub_range({from}, {count}) never reads a slot past the parity word");
        assert_eq!(next, 0, "a scrub that reached the end resumes from 0");
    }
    // a bounded count is honoured as asked, and resumes where it stopped
    let (st, next) = v.scrub_range(2, 3);
    assert_eq!((st.checked, next), (3, 5));
}

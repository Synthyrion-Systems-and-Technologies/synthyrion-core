// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-09-08, lane RC.
#![forbid(unsafe_code)]

//! **THE TICK DECISION, PUT IN FRONT OF A VIOLATION.**
//!
//! `boot_legacy/kernel_legacy/src/main.rs`'s `schedule()` cannot be tested: it is an `extern "C"` symbol
//! the timer ISR calls with a raw `rsp` and whose return value is loaded straight into `rsp`, inside a
//! bare-metal binary with no host test target. Every scheduling decision it made was therefore decided
//! inline, from data it built itself, with no way to hand it a violating input — the
//! verdict-unreachable-through-its-own-inputs shape. `synthyrion_task::rr` is that decision extracted; this
//! file is the violating input.
//!
//! **WHAT WOULD MAKE THESE CHECKS FAIL IF THE CODE WERE WRONG** — stated per test, because a fixture
//! that is the degenerate case proves nothing. In particular `next_runnable` is NEVER exercised with a
//! table whose only dead slot is the one immediately after `cur`: in that shape "skip the dead" and
//! "advance by one, twice" are indistinguishable, and so is "advance by one" when nothing is dead.

use synthyrion_task::rr;

// ── PREEMPTION MUST NOT DEPEND ON PRIVILEGE ─────────────────────────────────────────────────────────

/// THE RING-3 PREEMPTION PROPERTY. A scheduler that declines to preempt CPL 3 turns every user process
/// into a run-to-completion call — the exact defect scheduled userland exists to remove. The privilege
/// level is a PARAMETER of `preempts` precisely so that policy is expressible, and therefore refutable:
/// plant `if outgoing_cpl == 3 { return false }` in `crates/synthyrion_task/src/lib.rs` and this convicts.
#[test]
fn preemption_is_blind_to_the_privilege_level_it_interrupted() {
    for &on in &[true, false] {
        for &n in &[0usize, 1, 2, 3, 4, 8, 64] {
            let at_ring0 = rr::preempts(0, on, n);
            for cpl in 0u8..=3 {
                assert_eq!(
                    rr::preempts(cpl, on, n),
                    at_ring0,
                    "preempts() changed its answer for CPL {cpl} (sched_on={on}, task_count={n}): a \
                     ring-3 process that cannot be preempted runs to completion"
                );
            }
        }
    }
}

/// The positive control for the test above: `preempts` is not a constant. If it always answered the
/// same thing, the blindness test would pass over a function that decides nothing.
#[test]
fn preempts_actually_discriminates_on_the_things_it_is_allowed_to_see() {
    assert!(rr::preempts(3, true, 2), "armed, two tasks: must switch");
    assert!(!rr::preempts(3, false, 2), "preemption disarmed: must not switch");
    assert!(!rr::preempts(3, true, 1), "one task: nothing to switch to");
    assert!(!rr::preempts(0, true, 0), "no tasks at all");
    assert!(rr::preempts(0, true, 4));
}

// ── ROUND-ROBIN OVER A TABLE WITH HOLES ─────────────────────────────────────────────────────────────

/// A dead slot must be SKIPPED. The fixture puts the dead slot in the MIDDLE (index 2 of 4) and starts
/// at index 1, so the correct answer (3) differs from `(cur + 1) % n` (2) — the two are distinguishable
/// here, which they are not in a table with no holes.
#[test]
fn a_dead_slot_in_the_middle_is_skipped_not_stepped_onto() {
    let runnable = [true, true, false, true];
    assert_eq!(rr::next_runnable(1, 4, &runnable), 3);
}

/// Two adjacent dead slots, so a policy that skipped exactly one would land on a dead task.
#[test]
fn two_adjacent_dead_slots_are_both_skipped() {
    let runnable = [true, true, false, false, true];
    assert_eq!(rr::next_runnable(1, 5, &runnable), 4);
}

/// Wrap-around: from the last slot, past a dead slot 0-adjacent neighbour, back to the front.
#[test]
fn the_rotation_wraps_past_the_end() {
    let runnable = [true, false, true, true];
    assert_eq!(rr::next_runnable(3, 4, &runnable), 0);
}

/// A live slot never yields itself while another live slot exists — otherwise "round robin" would be
/// "keep running whoever is running", which is run-to-completion by another name.
#[test]
fn a_running_task_does_not_pick_itself_when_a_peer_is_runnable() {
    let runnable = [true, true, true, true];
    for cur in 0..4 {
        let next = rr::next_runnable(cur, 4, &runnable);
        assert_ne!(next, cur, "slot {cur} re-elected itself with three runnable peers");
    }
}

/// When it is the ONLY runnable slot it does pick itself — the single-task case, which is the one
/// place self-election is correct.
#[test]
fn the_last_runnable_slot_keeps_the_cpu() {
    let runnable = [false, false, true, false];
    assert_eq!(rr::next_runnable(2, 4, &runnable), 2);
}

/// Every user process has exited: the resident kernel task (slot 0) takes the CPU back. A scheduler
/// that returned a dead slot's parked `rsp` here would resume a process that already called exit.
#[test]
fn everything_dead_falls_back_to_slot_zero() {
    let runnable = [false, false, false, false];
    assert_eq!(rr::next_runnable(2, 4, &runnable), 0);
}

/// A count larger than the table must be clamped rather than indexed. This is interrupt-context code:
/// a panic here is a triple fault, not a backtrace.
#[test]
fn a_count_beyond_the_table_is_clamped_not_indexed() {
    let runnable = [true, true];
    assert_eq!(rr::next_runnable(0, 64, &runnable), 1);
    assert_eq!(rr::next_runnable(1, 64, &runnable), 0);
    assert_eq!(rr::next_runnable(9, 64, &runnable), 0, "an out-of-range cur must not index");
    assert_eq!(rr::next_runnable(0, 0, &runnable), 0);
    assert_eq!(rr::next_runnable(0, 1, &[]), 0);
}

/// The whole rotation, walked: with slot 2 dead the cycle must be 0 -> 1 -> 3 -> 0 and must never
/// visit 2. A test that only ever asked for ONE step could not see a policy that stalls on the second.
#[test]
fn the_full_cycle_visits_every_live_slot_and_no_dead_one() {
    let runnable = [true, true, false, true];
    let mut cur = 0usize;
    let mut seen = alloc_seen();
    for _ in 0..12 {
        cur = rr::next_runnable(cur, 4, &runnable);
        assert!(runnable[cur], "the rotation landed on dead slot {cur}");
        seen[cur] += 1;
    }
    assert_eq!(seen, [4, 4, 0, 4], "the rotation was not fair over the live slots: {seen:?}");
}

fn alloc_seen() -> [u32; 4] {
    [0; 4]
}

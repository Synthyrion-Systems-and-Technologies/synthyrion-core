// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE FIRST TESTS ANY OF THIS LOGIC HAS EVER HAD.**
//!
//! It ran in `boot_uefi/src/session.rs`, in a `no_std` UEFI binary with its own `[workspace]` root
//! that a host `cargo test` never compiles, reading a global static for its only input. Nothing
//! could put a value in front of it. Every fixture below is chosen against one question — *what
//! configuration would make this pass if the code were wrong?* — because five separate defects in
//! this tree survived a passing suite whose every fixture was the degenerate case.

use super::*;

/// The numbers from the real session, so the fixtures are the machine's and not mine.
mod real {
    /// The arena the UEFI desktop session installs.
    pub(super) const CAPACITY: usize = 1024 * 1024;
    /// The reserve kept so the stop can be PRINTED rather than allocated into.
    pub(super) const FLOOR: usize = 64 * 1024;
    /// The one-time start-up canvases, before a single frame is composed.
    pub(super) const STARTUP: usize = 160 * 1024;
    /// The measured steady-state cost of one composed frame.
    pub(super) const PER_FRAME: usize = 464;
}

/// Arena use after `frames` steady-state frames, on top of the one-time start-up allocation.
fn used_after(frames: u64) -> usize {
    real::STARTUP + real::PER_FRAME * frames as usize
}

// ── THE DEFECT THIS TYPE WAS WRITTEN FOR ─────────────────────────────────────────────────────────

/// **A rate contaminated by a one-off is not a rate — and this is that contamination, reproduced.**
///
/// # What configuration would make this pass if `rebase` were wrong?
///
/// A uniform fixture would. If every byte the arena ever handed out arrived at a constant rate,
/// `rebase` would be indistinguishable from a no-op and this test would pass with its body deleted.
/// So the fixture is the one the session actually has: **160 KiB of one-time start-up canvas** and
/// then 464 bytes a frame. Against that shape a missing re-base is not a rounding error — the
/// first half below shows the estimate climbing by more than a hundredfold as the constant
/// amortizes away, which is the 264 -> 524 -> 779 -> 3297 signature recorded on `rebase` itself.
#[test]
fn a_baseline_taken_before_a_one_off_allocation_reports_a_rate_that_is_not_a_rate() {
    // ── the contaminated baseline: taken at zero, BEFORE the start-up canvases ────────────────────
    let mut dirty = ArenaWatch::new(0);
    let mut climbing: Vec<usize> = Vec::new();
    for k in [1u64, 10, 100, 1000] {
        while dirty.frames() < k {
            dirty.count_frame();
        }
        let used = used_after(k);
        climbing.push(dirty.per_frame(used).expect("frames were counted, so a rate is reported"));
    }
    assert!(
        climbing[0] > 100 * climbing[3],
        "the contaminated reading must be visibly, grossly wrong at low frame counts — it is the \
         whole reason `rebase` exists: {climbing:?}"
    );
    assert!(
        climbing.windows(2).all(|w| w[0] > w[1]),
        "it converges DOWNWARD toward the true rate as the one-off amortizes, which is the same \
         defect the frames-left estimate showed climbing upward: {climbing:?}"
    );
    assert!(
        climbing[3] > real::PER_FRAME,
        "and even after a thousand frames it has not arrived: {} vs {}",
        climbing[3],
        real::PER_FRAME
    );

    // ── the same arena, re-based after start-up: the rate is the truth at EVERY frame count ──────
    let mut clean = ArenaWatch::new(0);
    clean.rebase(real::STARTUP);
    for k in [1u64, 10, 100, 1000] {
        while clean.frames() < k {
            clean.count_frame();
        }
        assert_eq!(
            clean.per_frame(used_after(k)),
            Some(real::PER_FRAME),
            "after a re-base the measured rate must be the steady-state cost at k={k} frames, not \
             a number that converges toward it"
        );
    }
}

/// A re-base MID-SESSION restarts the frame count too, not only the byte baseline.
///
/// Forgetting `frames_at_base` divides fresh bytes by every frame ever composed, which understates
/// the rate — the failure that lets a session march confidently into an exhausted arena. The
/// fixture makes the two divisors differ by 100x so no rounding can hide it.
#[test]
fn rebasing_restarts_the_frame_count_and_not_only_the_byte_baseline() {
    let mut w = ArenaWatch::new(0);
    for _ in 0..100 {
        w.count_frame();
    }
    // 100 frames at 464 B, then a window opens and allocates a 40 KiB content canvas.
    let after_first_run = real::PER_FRAME * 100;
    let after_window = after_first_run + 40 * 1024;
    w.rebase(after_window);
    w.count_frame();
    assert_eq!(
        w.per_frame(after_window + real::PER_FRAME),
        Some(real::PER_FRAME),
        "one frame since the re-base costs one frame's bytes; dividing by 101 would report 4"
    );
    assert_eq!(w.frames(), 101, "the lifetime frame count is a different number and it is kept");
}

// ── THE BOUNDARY, WHICH IS WHERE `<` AND `<=` PART COMPANY ───────────────────────────────────────

/// **Landing EXACTLY on the floor stops.** The floor is a reserve to be kept, so spending down to
/// it has already spent everything spendable.
///
/// A fixture one byte below the floor passes against both `<` and `<=` and proves nothing. This one
/// sits the headroom precisely on it, which is the only reading that separates them.
#[test]
fn headroom_exactly_at_the_floor_stops_and_one_byte_above_it_does_not() {
    let at_floor = real::CAPACITY - real::FLOOR;
    let mut w = ArenaWatch::new(0);
    w.count_frame();
    match w.decide(at_floor, real::CAPACITY, real::FLOOR) {
        Repaint::Stop(r) => {
            assert_eq!(r.headroom, real::FLOOR, "the report carries the reading, not a conclusion");
            assert_eq!(r.floor, real::FLOOR);
            assert_eq!(r.frames, 1);
        }
        other => panic!("headroom exactly at the floor must stop, got {other:?}"),
    }

    let mut w2 = ArenaWatch::new(0);
    assert_eq!(
        w2.decide(at_floor - 1, real::CAPACITY, real::FLOOR),
        Repaint::Allow,
        "one byte of spendable headroom is still spendable, or the session stops a frame early \
         forever"
    );
}

/// **The stop LATCHES, and it reports itself exactly once.**
///
/// The second half is the one that catches a re-derived answer: after the stop it hands the watch
/// a capacity ten times larger, a reading no bump arena can ever produce. A `decide` that simply
/// recomputed would happily resume into an arena it had already condemned.
#[test]
fn the_stop_latches_and_announces_itself_once() {
    let mut w = ArenaWatch::new(0);
    w.count_frame();
    assert!(!w.stopped(), "a fresh watch has not latched");

    assert!(
        matches!(w.decide(real::CAPACITY, real::CAPACITY, real::FLOOR), Repaint::Stop(_)),
        "an exhausted arena stops"
    );
    assert!(w.stopped());
    assert_eq!(
        w.decide(real::CAPACITY, real::CAPACITY, real::FLOOR),
        Repaint::AlreadyStopped,
        "the reason is printed once; the refusal is permanent"
    );
    assert_eq!(
        w.decide(0, real::CAPACITY * 10, real::FLOOR),
        Repaint::AlreadyStopped,
        "an empty arena ten times the size must NOT un-stop it — headroom only falls, and a \
         recomputed verdict is one slip away from resuming into exhaustion"
    );
}

// ── THE DIVISIONS, EACH OF WHICH HAS A ZERO IN IT ────────────────────────────────────────────────

/// No frame composed yet is **not** a rate of zero, and the two lead a caller to opposite actions.
#[test]
fn no_frame_yet_is_an_unknown_rate_and_not_a_free_one() {
    let w = ArenaWatch::new(real::STARTUP);
    assert_eq!(w.per_frame(real::STARTUP + 5_000), None, "no frames counted, so no rate exists");
    assert_eq!(
        w.frames_left(real::STARTUP + 5_000, real::CAPACITY, real::FLOOR),
        None,
        "and no frame budget can be derived from a rate that has not been measured"
    );
}

/// **A measured rate of zero is an unmeasured one, not an infinite budget.**
///
/// Frames are composed and the arena reading does not move — which really happens when every frame
/// reuses already-allocated canvases. Dividing by it is a panic in the middle of a compositor; the
/// honest answer is that nothing is known.
#[test]
fn a_zero_rate_yields_no_estimate_rather_than_a_division_by_zero() {
    let mut w = ArenaWatch::new(real::STARTUP);
    for _ in 0..50 {
        w.count_frame();
    }
    assert_eq!(w.per_frame(real::STARTUP), Some(0), "the rate really is zero and it is reported");
    assert_eq!(
        w.frames_left(real::STARTUP, real::CAPACITY, real::FLOOR),
        None,
        "but no frame budget follows from it — this call divides by the rate"
    );
}

/// Headroom already **below** the floor affords zero further frames — never a wrapped enormous one.
///
/// `headroom - floor` is the subtraction that underflows, and `usize` underflow is not a small
/// error: it is `usize::MAX`, which reads as an unlimited budget at exactly the moment there is
/// none. The fixture puts the arena 8 KiB past the floor so the difference is genuinely negative.
#[test]
fn headroom_beneath_the_floor_affords_no_frames_rather_than_wrapping() {
    let mut w = ArenaWatch::new(0);
    w.count_frame();
    let used = real::CAPACITY - real::FLOOR + 8 * 1024;
    assert_eq!(
        w.per_frame(used),
        Some(used),
        "one frame, so the whole reading is attributed to it"
    );
    assert_eq!(
        w.frames_left(used, real::CAPACITY, real::FLOOR),
        Some(0),
        "past the floor the budget is zero, and anything huge here is an underflow"
    );
}

/// An over-committed arena reports **zero** headroom, not `usize::MAX`.
///
/// `used > capacity` should be impossible, which is exactly why nothing would have caught the wrap
/// if it happened: the reading that means *"stop now"* would be the one that reads as *"unlimited"*.
#[test]
fn an_over_committed_arena_reports_no_headroom_at_all() {
    assert_eq!(headroom(1024, 2048), 0, "a wrap here inverts the meaning of the reading");
    assert_eq!(headroom(1024, 1024), 0);
    assert_eq!(headroom(1024, 1), 1023);

    let mut w = ArenaWatch::new(0);
    w.count_frame();
    assert!(
        matches!(w.decide(2048, 1024, 0), Repaint::Stop(_)),
        "and with a zero floor an over-committed arena must still stop"
    );
}

/// The arena reading going BACKWARDS does not manufacture a rate out of a wrap.
///
/// A bump allocator cannot un-allocate, so this is a reading that should never occur — and a
/// subtraction that wrapped on it would report a rate of about `usize::MAX`, which propagates
/// straight into `frames_left` as zero and silently stops a healthy session.
#[test]
fn a_reading_that_moves_backwards_reports_no_cost_rather_than_a_wrapped_one() {
    let mut w = ArenaWatch::new(500_000);
    w.count_frame();
    assert_eq!(w.per_frame(400_000), Some(0), "backwards is 0 bytes consumed, never a wrap");
}

// ── THE POSITIVE CONTROL ─────────────────────────────────────────────────────────────────────────

/// **A watch that simply always refused would satisfy every stop test above.** This forbids it.
///
/// The real session's numbers, in sequence: an arena at start-up, ten composed frames, and a budget
/// that must come back as a live, plausible, non-zero count of frames still affordable.
#[test]
fn a_healthy_session_is_allowed_and_gets_a_real_frame_budget() {
    let mut w = ArenaWatch::new(0);
    w.rebase(real::STARTUP);
    for _ in 0..10 {
        w.count_frame();
    }
    let used = used_after(10);

    assert_eq!(w.decide(used, real::CAPACITY, real::FLOOR), Repaint::Allow, "this arena is fine");
    assert!(!w.stopped(), "and nothing latched");
    assert_eq!(w.per_frame(used), Some(real::PER_FRAME));

    let left = w.frames_left(used, real::CAPACITY, real::FLOOR).expect("a rate is known");
    let expected = (real::CAPACITY - used - real::FLOOR) / real::PER_FRAME;
    assert_eq!(left, expected, "the budget is the arithmetic, stated once");
    assert!(left > 1_000, "and it is a usable session rather than a token non-zero: {left}");
}

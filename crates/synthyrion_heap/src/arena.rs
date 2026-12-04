// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A BUMP ARENA'S EXHAUSTION POLICY, AS ARITHMETIC OVER READINGS THE CALLER TAKES.**
//!
//! # Why this is here and not in the boot image where it ran
//!
//! This logic ran only inside `boot_uefi/src/session.rs`, a `no_std` UEFI binary in its own
//! workspace which a host `cargo test` never compiles. It could not be tested there — not because
//! anybody chose not to, but because every method read `HEAP.used()`, a global static in that
//! binary, so there was no seam at which a test could say *"suppose the arena had handed out this
//! much"*. `boot_uefi` and `boot_legacy/kernel_legacy` between them carried **zero** `#[test]`.
//!
//! The repair is NOT a second copy. A tested crate that is not the shipping code is the worst
//! defect this estate has recorded — the tested copy was wrong in three of four places while the
//! untested shipping one was right. `boot_uefi/src/session.rs` calls straight into this; the arena
//! reading it used to take implicitly is now the `used` argument, and nothing else moved.
//!
//! # What is here, and what is deliberately NOT
//!
//! Here: the arithmetic and the decision. Not here: the `writeln!`. [`ArenaWatch::decide`] returns
//! a [`Repaint`] carrying every number the message needs, and the caller formats it. A method that
//! decided AND printed is the shape this estate calls *a verdict no input can change* — found
//! twelve times — because the print is exactly what makes it un-callable from a test.
//!
//! `#[inline]` on every item, and that is a measured requirement rather than a habit: on the
//! constrained boot profile, lifting a function out of the image costs **+176 B** without it and
//! **-8 B** with it.

/// Bytes an arena of `capacity` has left, given how much it has HANDED OUT.
///
/// A bump allocator reports what it has issued, never what is free, so the subtraction lives here
/// once instead of at every call site. **Saturating**: an arena that has over-committed reports
/// zero headroom rather than wrapping to `usize::MAX`, and the wrap is the reading that would let a
/// caller compose frames forever at precisely the moment it must not.
#[inline]
pub fn headroom(capacity: usize, used: usize) -> usize {
    capacity.saturating_sub(used)
}

/// What the caller should do about the next frame, with the numbers behind it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Repaint {
    /// Compose it.
    Allow,
    /// The floor has just been reached. **Returned exactly once**, so the caller prints its reason
    /// once without having to keep a flag of its own alongside this one.
    Stop(StopReport),
    /// The floor was reached on an earlier call. Refuse again; say nothing again.
    AlreadyStopped,
}

/// Every figure the refusal message needs, so the formatting can live where the serial port does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StopReport {
    /// Bytes left when the stop was decided.
    pub headroom: usize,
    /// The reserve that must not be spent.
    pub floor: usize,
    /// Frames composed before the stop.
    pub frames: u64,
    /// The measured per-frame cost, or 0 when no rate has been established.
    pub per_frame: usize,
}

/// Measures what one frame really costs a bump arena, and stops the session repainting **before**
/// the arena runs out instead of letting the allocator panic.
///
/// # Why a measurement and not a constant
///
/// The per-frame residual is whatever the compositor allocates, which depends on how many windows
/// are open and how long their titles are. A number written here would be a guess that goes stale
/// the first time the compositor changes. Two arena readings and a frame count are the arithmetic
/// itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArenaWatch {
    used_at_base: usize,
    frames_at_base: u64,
    frames: u64,
    stopped: bool,
}

impl ArenaWatch {
    /// Start watching, taking the arena's current reading as the baseline.
    #[inline]
    pub fn new(used: usize) -> ArenaWatch {
        ArenaWatch { used_at_base: used, frames_at_base: 0, frames: 0, stopped: false }
    }

    /// Re-base the rate: from here on, per-frame cost is measured against `used` RIGHT NOW.
    ///
    /// # A rate contaminated by a one-off is not a rate, and this was measured getting it wrong
    ///
    /// The first version of this took its baseline before the start-up documents were allocated, so
    /// the first frames' "cost" carried ~160 KiB of one-time canvas with them. The signature was
    /// unmistakable once printed: the frames-left estimate climbed **264 -> 524 -> 779 -> ... ->
    /// 3297** across a single run, converging upward as the constant amortized away. Every one of
    /// those numbers was wrong, and the steady-state truth — visible only by SUBTRACTING two
    /// consecutive arena readings by hand — was about **464 bytes a frame**: a different order of
    /// magnitude, and a different answer to whether a person can use this for an hour.
    ///
    /// So the baseline is re-taken after start-up and after every window opened mid-session, each
    /// of which allocates a content canvas that is not a frame cost.
    #[inline]
    pub fn rebase(&mut self, used: usize) {
        self.used_at_base = used;
        self.frames_at_base = self.frames;
    }

    /// Frames composed since this watch began.
    #[inline]
    pub fn frames(&self) -> u64 {
        self.frames
    }

    /// One more frame has been composed.
    #[inline]
    pub fn count_frame(&mut self) {
        self.frames = self.frames.saturating_add(1);
    }

    /// Bytes the arena gives out per frame, measured since the last re-base.
    ///
    /// `None` until at least one frame has been composed since then — **not `Some(0)`**, because
    /// *"no rate has been established"* and *"this costs nothing per frame"* lead a caller to
    /// opposite actions, and dividing by the second of them is the panic this whole type exists to
    /// prevent.
    #[inline]
    pub fn per_frame(&self, used: usize) -> Option<usize> {
        let n = self.frames.saturating_sub(self.frames_at_base);
        if n == 0 {
            return None;
        }
        // `n as usize` could truncate to 0 on a narrow target; `checked_div` makes that a `None`, not a division by zero.
        used.saturating_sub(self.used_at_base).checked_div(n as usize)
    }

    /// How many more frames the arena affords at the measured rate, keeping `floor` bytes in hand.
    ///
    /// `None` when no rate is known **or when the measured rate is zero**. A zero rate is not an
    /// infinite budget, it is an unmeasured one, and the alternative to this filter is a division
    /// by zero in the middle of a compositor.
    #[inline]
    pub fn frames_left(&self, used: usize, capacity: usize, floor: usize) -> Option<usize> {
        let rate = self.per_frame(used)?;
        if rate == 0 {
            return None;
        }
        headroom(capacity, used).saturating_sub(floor).checked_div(rate)
    }

    /// **May another frame be composed?**
    ///
    /// The stop LATCHES. Once refused, this keeps refusing whatever the arena later reads, because
    /// a bump allocator has no `dealloc`: headroom can only fall, so a design that re-derived the
    /// answer on every call would be one arithmetic slip away from resuming into an exhausted
    /// arena. The latch is also what makes *"print the reason exactly once"* a property of this
    /// type rather than a flag the caller has to keep correctly beside it.
    ///
    /// The comparison is `<=`, not `<`: the floor is a reserve to be KEPT, so landing exactly on it
    /// has already spent everything that was ever spendable.
    #[inline]
    pub fn decide(&mut self, used: usize, capacity: usize, floor: usize) -> Repaint {
        if self.stopped {
            return Repaint::AlreadyStopped;
        }
        let left = headroom(capacity, used);
        if left <= floor {
            self.stopped = true;
            return Repaint::Stop(StopReport {
                headroom: left,
                floor,
                frames: self.frames,
                per_frame: self.per_frame(used).unwrap_or(0),
            });
        }
        Repaint::Allow
    }

    /// Has this watch latched into refusal?
    #[inline]
    pub fn stopped(&self) -> bool {
        self.stopped
    }
}

#[cfg(test)]
#[path = "arena_tests.rs"]
mod tests;

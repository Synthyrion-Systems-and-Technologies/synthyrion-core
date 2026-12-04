// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! THE KERNEL'S DEPENDENCY-FREE DECISION FUNCTIONS -- K21 (kani-class harnesses for the kernel tree).
//!
//! Moved here verbatim from `lib.rs` (the stride scheduler's pure core) and `space.rs` (the mapping-overlap
//! predicate) on 2026-10-08, lane KERNEL-MATH, and re-exported at the crate root so every caller's path is
//! unchanged. The reason is mechanical and is the whole point: the first-party model checker
//! (`synthyrion_prover`) compiles ONE file with `rustc --crate-type=lib`, so it can only reach kernel code that
//! stands alone. This file therefore names nothing from the rest of the crate -- no `crate::`, no `use` --
//! and must stay that way; `synthyrion_kmath::mc` model-checks it as a validator register row.
//!
//! Everything here is pure, `no_std`, no alloc, no unsafe, and callable from a timer ISR.
#![forbid(unsafe_code)]

/// Stride numerator — a task's per-run pass increment is `STRIDE1 / weight`, so a 2× weight advances half as
/// fast and therefore runs twice as often. Large enough that integer division keeps proportions accurate.
pub const STRIDE1: u64 = 1 << 20;

/// The pure stride decision: given `(pass, weight, runnable)` per candidate, return the index of the runnable
/// candidate with the smallest virtual `pass` (ties → lowest index). This is the ONE place the proportional-
/// share choice is made — [`Kernel::schedule_weighted`] uses it, and a bare-metal preemptive driver can call
/// it from a timer ISR through a hook, so the scheduling policy is provably identical in both. Pure + no_std +
/// no alloc + no unsafe, so it is exhaustively testable and safe to invoke from an interrupt.
pub fn stride_next(candidates: &[(u64, u64, bool)]) -> Option<usize> {
    let mut best: Option<(u64, usize)> = None; // (pass, index)
    for (i, &(pass, _weight, runnable)) in candidates.iter().enumerate() {
        if runnable {
            match best {
                Some((p, _)) if pass >= p => {}
                _ => best = Some((pass, i)),
            }
        }
    }
    best.map(|(_, i)| i)
}

/// Advance a task's virtual pass after it runs one quantum: `pass += STRIDE1 / weight`. The companion to
/// [`stride_next`] — a preemptive driver calls this on the task it just scheduled to keep the shares fair.
pub fn stride_advance(pass: u64, weight: u64) -> u64 {
    // A zero weight is clamped to 1 exactly as `weight.max(1)` did, but through `NonZeroU64`, so the
    // division has NO zero-divisor path at all -- K21: the first-party model checker proves this function
    // panic-free in this form, and reported a `Possible` panic for the `max(1)` form it could not see past.
    //
    // A weight ABOVE `STRIDE1` is clamped to `STRIDE1` (a stride of 1). Unclamped, `STRIDE1 / weight` is 0 for every weight past 2^20: the task's pass
    // would never advance and a newcomer would start AT `vtime`, which is exactly the crash-loop starvation the spawn rule exists to prevent
    // (found by PROOF-VERUS, `lemma_spawn_lead`, 2026-10-20). The kernel also rejects such weights at its API boundary; this clamp makes the pure
    // function total, so its proof needs no precondition on the weight.
    let w = core::num::NonZeroU64::new(weight.min(STRIDE1)).unwrap_or(core::num::NonZeroU64::MIN);
    pass.saturating_add(STRIDE1 / w)
}

/// **THE JOIN RULE** -- the pass a task carries when it (re)enters the stride competition: on spawn, on a
/// wake from blocked, on an IPC delivery that makes it runnable. `vtime` is the system virtual time, the
/// pass of the task most recently dispatched by stride (the minimum runnable pass at that moment).
///
/// Stride scheduling as published (Waldspurger & Weihl, MIT/LCS/TM-528, 1995) keeps a GLOBAL pass and
/// starts a joining client from it. A client that kept its old, small pass is the minimum for as long as
/// it takes to catch up, and runs EXCLUSIVELY for that whole time. Measured on this kernel before this
/// rule existed (lane KERNEL-MATH, 2026-10-08, `synthyrion_kmath`): two weight-1 tasks ran N quanta, then a third
/// spawned with `pass: 0` ran N/2 CONSECUTIVE quanta, and a task blocked for N quanta then woken ran N+1
/// consecutive quanta -- 500 and 1001 at N = 1000. The starvation window grew with UPTIME, so no task had a
/// bounded wait: time partitioning and scheduler liveness both failed. Clamping to `vtime` bounds a
/// joiner's lead to one stride, which is what `synthyrion_kmath::sched` proves over every state of its domain.
///
/// Pure, `no_std`, no alloc, no unsafe -- callable from the same timer ISR as [`stride_next`].
pub fn stride_join(pass: u64, vtime: u64) -> u64 {
    pass.max(vtime)
}

/// **THE SPAWN RULE** -- the pass a NEWLY SPAWNED (or newly placed) task of `weight` starts with: ONE STRIDE
/// AHEAD of the virtual time it joins, as a new client joins at the global pass plus its remaining stride in
/// Waldspurger & Weihl's stride scheduling (MIT/LCS/TM-528, 1995).
///
/// KERNEL-MATH-3, KM6-D4 (2026-10-09). This was `stride_join(0, vtime)` -- a newcomer AT `vtime`. A newcomer
/// at `vtime` is the minimum, runs, and leaves `vtime` where it was (`vtime = max(vtime, pass)`, and its pass
/// WAS `vtime`); if it then exits and is respawned -- a crash loop under a restarting supervisor -- the next
/// newcomer does the same, forever. MEASURED by the fairness layer (`synthyrion_kmath::live`, a fair lasso: spawn,
/// dispatch the newcomer, exit) and on the real kernel: a waiting task ran 0 quanta in 1,000 restarts. One
/// stride ahead, every restart that runs advances `vtime` by the newcomer's stride, so a waiting task's lead
/// shrinks to nothing in a bounded number of restarts. Pure, `no_std`, no alloc, no unsafe.
pub fn stride_spawn_pass(vtime: u64, weight: u64) -> u64 {
    stride_advance(stride_join(0, vtime), weight)
}

/// **THE MAPPING-OVERLAP PREDICATE** — do `[a, a+alen)` and `[b, b+blen)` share any address?
///
/// Extracted from the `MapMemory` arm as a pure function so the property that arm depends on can be
/// stated and *proven* rather than sampled: an overlapping map is refused, and the refusal is only as
/// good as this test. `saturating_add` is deliberate — a length that would wrap past `u64::MAX`
/// saturates to the top of the space rather than wrapping to a low address, because a wrapped end
/// would make an overlapping region test as disjoint. That is the exact shape of an integer bug that
/// turns a containment check into a hole.
///
/// Symmetric by construction (`a < b_end && b < a_end` is invariant under swapping the pairs), which
/// is checked exhaustively at tier 4 and symbolically over the whole 64-bit word at tier 5.
pub fn regions_overlap(a: u64, alen: u64, b: u64, blen: u64) -> bool {
    // An EMPTY region overlaps nothing. Without the two length tests a zero-length region lying strictly inside a non-empty one
    // reported an overlap (`a < b_end && b < a` holds for `alen == 0`): found by the first outside-tool run (Kani) on kernel code,
    // 2026-10-19. No kernel code calls this predicate (the map path rejects `len == 0` and queries the real page table), so the
    // wrong answer was not reachable from the kernel, but the predicate is public and its documented property was false.
    alen != 0 && blen != 0 && a < b.saturating_add(blen) && b < a.saturating_add(alen)
}

// ── TIME PARTITIONING (KERNEL-MATH-1 item 2, MIL-SPEC-FIRST-1) ───────────────────────────────────────────
//
// Until 2026-10-08 the core scheduled TASKS only: a partition's CPU share was the sum of its tasks' weights,
// so a partition could take time from every other partition just by holding more runnable tasks. The
// separation-kernel answer (the ARINC 653 / MILS shape) is a fixed cyclic schedule of WINDOWS -- the
// "major frame" -- in which only the window's own partition may run, and a window whose partition has
// nothing runnable stays IDLE: unused time is never donated, so no partition's timing can be observed or
// consumed by another. The decision is one pure function so it is the SAME in the kernel method and a
// timer ISR, and so `synthyrion_kmath::tpart` can drive it over every state of its domain.

/// One window of a cyclic partition schedule: `partition` (an address-space root) owns `ticks` ticks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    pub partition: u64,
    pub ticks: u64,
}

/// One dispatch candidate, in task-id order. `rt_deadline` is `Some(absolute deadline)` for an admitted
/// real-time task.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub partition: u64,
    pub pass: u64,
    pub weight: u64,
    pub runnable: bool,
    pub rt_deadline: Option<u64>,
}

/// The major frame: the sum of every window's ticks (saturating). 0 for an empty schedule.
pub fn major_frame(schedule: &[Window]) -> u64 {
    let mut total: u64 = 0;
    for w in schedule {
        total = total.saturating_add(w.ticks);
    }
    total
}

/// The partition whose window contains `tick` (the schedule repeats every major frame); `None` for an
/// empty or zero-length schedule.
pub fn window_at(schedule: &[Window], tick: u64) -> Option<u64> {
    let frame = major_frame(schedule);
    let mut offset = tick.checked_rem(frame)?;
    for w in schedule {
        // `checked_sub` is `None` exactly when `offset < w.ticks` -- the same decision as the guard it
        // replaced (KERNEL-MATH-2, 2026-10-09), written so no overflow-check block exists at all: the
        // first-party model checker proves this loop panic-free by induction (`synthyrion_kmath::loops`), which it
        // could not do while the guard and the subtraction read a loop-carried local it leaves unconstrained.
        match offset.checked_sub(w.ticks) {
            None => return Some(w.partition),
            Some(rest) => offset = rest,
        }
    }
    None
}

/// **THE PARTITIONED DISPATCH DECISION.** Only candidates of the partition owning `tick` are eligible;
/// among them an admitted real-time task runs first (earliest deadline, ties to the lower index), else the
/// best-effort task with the smallest pass (ties to the lower index). If the window's partition has nothing
/// runnable the answer is `None` -- the core idles rather than lend the window to another partition.
pub fn partition_next(schedule: &[Window], tick: u64, candidates: &[Candidate]) -> Option<usize> {
    let owner = window_at(schedule, tick)?;
    let mut best_rt: Option<(u64, usize)> = None;
    let mut best_be: Option<(u64, usize)> = None;
    for (i, c) in candidates.iter().enumerate() {
        let eligible = c.runnable && c.partition == owner;
        if !eligible {
            continue;
        }
        match c.rt_deadline {
            Some(d) => match best_rt {
                Some((bd, _)) if d >= bd => {}
                _ => best_rt = Some((d, i)),
            },
            None => match best_be {
                Some((bp, _)) if c.pass >= bp => {}
                _ => best_be = Some((c.pass, i)),
            },
        }
    }
    best_rt.or(best_be).map(|(_, i)| i)
}

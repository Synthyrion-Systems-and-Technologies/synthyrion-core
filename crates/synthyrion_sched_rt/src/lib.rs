// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — hard real-time scheduler (`synthyrion_sched_rt`).
//!
//! Phase 1.1 of `SYNTHYRION_FORKC_ROADMAP.md`, and the reason it is first: **timing behaviour is
//! inherited**. Every service built above a scheduler acquires that scheduler's guarantees, so a
//! system assembled on a fair-share scheduler cannot later be made hard real-time without rebuilding
//! what was assembled. Doing this first costs nothing; doing it last costs everything above it.
//!
//! # Why the existing scheduler was disqualifying, not merely suboptimal
//!
//! `microkernel`'s stride scheduler is *proportional-share*: it divides CPU fairly by weight and is
//! the correct choice for a workstation. It has no concept of a deadline, so it cannot answer the
//! only question that matters here — "will this task always finish in time?" Fair sharing actively
//! works against real-time: it will happily delay a task with 2 ms to live in order to give a
//! background job its fair turn. "Usually fast" is not a weaker version of "never late"; it is a
//! different property.
//!
//! # Proofs before runtime, not instead of it
//!
//! The defining feature of a hard real-time system is that schedulability is decided BEFORE
//! execution. [`rms_schedulable`] and [`edf_schedulable`] are offline admission tests: a task set
//! that fails them is refused at admission rather than accepted and allowed to miss deadlines in
//! flight. A runtime heuristic that copes well under load is not a substitute — it tells you about
//! the loads you tried, and says nothing about the one you did not.
//!
//! Both policies are provided because they trade differently, and the choice is not obvious:
//!   * **RMS** — fixed priority by period, simple, predictable under overload (the highest-priority
//!     task keeps meeting its deadline while lower ones fail first). Its Liu-Layland bound admits
//!     only ~69.3% utilisation as n grows, so processor capacity is deliberately left unused.
//!   * **EDF** — dynamic priority by absolute deadline, optimal for uniprocessors, admits up to 100%
//!     utilisation. Its weakness is the failure mode: under overload EDF can suffer a *domino
//!     effect* where missing one deadline cascades, and which task fails is hard to predict. For
//!     flight control, predictable degradation often beats higher utilisation.
//!
//! # Priority inversion is the classic way this goes wrong in the field
//!
//! A high-priority task blocking on a resource held by a low-priority task can be delayed
//! indefinitely by unrelated medium-priority tasks that preempt the holder. The delay is unbounded,
//! so every schedulability proof above is void. This is not hypothetical: it is what nearly lost
//! Mars Pathfinder in 1997. [`PriorityInheritance`] bounds it by temporarily raising the holder to
//! the waiter's priority, which is tested here against an explicit inversion scenario.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

pub mod sporadic;

use alloc::vec::Vec;

/// **What backs a task's declared `wcet`.**
///
/// # Why this is a field and not a comment
///
/// This crate's admission tests are its entire argument: a task set that fails them is refused, and a
/// task set that passes them is promised its deadlines. Both consume [`RtTask::wcet`], and until this
/// type existed nothing recorded where that number came from. The doc said "must be a measured or
/// analysed BOUND, never an average" and *nothing checked it* — so the scheduler was performing hard
/// real-time admission control on numbers whose provenance was a comment.
///
/// A comment cannot be compared against anything. A name can: `synthyrion_wcet` analyses the named function
/// over real MIR, and `synthyrion_wcet::admits_named` compares the declared value against the result. That
/// makes the claim **refutable**, which is the difference between a check and a formality.
///
/// The unit travels with the name for the same reason. `period`, `deadline` and `wcet` share one
/// caller-defined tick unit; an analysis produces a number in whatever unit its cost model used. If
/// those differ the comparison is meaningless, and `admits_in` refuses it rather than answering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WcetBasis {
    /// The declared `wcet` claims to bound `function`, measured in `unit`.
    ///
    /// `function` must name something an analysis can find. A name that resolves to nothing is
    /// **blocking** in `synthyrion_wcet`, not merely unverified: it reads as backed on every report while
    /// being backed by nothing, which is strictly worse than declaring no basis at all.
    Analysed { function: &'static str, unit: &'static str },
    /// The value is **not a claim about any code**: an admission-algebra vector, used to exercise the
    /// arithmetic of [`rms_schedulable`], [`edf_schedulable`] and [`shed_to_fit`].
    ///
    /// Legitimate in a proof and never legitimate in a running system, which is exactly the
    /// distinction [`admit_for_execution`] enforces. Keeping the escape hatch *named* is deliberate:
    /// `grep -c unbacked` over the tree is the audit, and it is one command.
    Unbacked,
}

impl WcetBasis {
    pub fn is_backed(&self) -> bool {
        matches!(self, WcetBasis::Analysed { .. })
    }
    /// The function this basis claims to bound, if any.
    pub fn function(&self) -> Option<&'static str> {
        match self {
            WcetBasis::Analysed { function, .. } => Some(function),
            WcetBasis::Unbacked => None,
        }
    }
    pub fn unit(&self) -> Option<&'static str> {
        match self {
            WcetBasis::Analysed { unit, .. } => Some(unit),
            WcetBasis::Unbacked => None,
        }
    }
}

/// A periodic real-time task.
///
/// All times share one caller-defined tick unit. Integers throughout, deliberately: floating point
/// does not reproduce bit-for-bit across ISAs and optimisation levels, so a schedulability proof
/// computed in floats can disagree between the analysis host and the target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RtTask {
    pub id: u32,
    /// How often the task is released.
    pub period: u64,
    /// Worst-case execution time. Must be a measured or analysed BOUND, never an average —
    /// scheduling on averages guarantees deadline misses on the tail. See [`RtTask::basis`], which is
    /// what makes that sentence checkable instead of aspirational.
    pub wcet: u64,
    /// Relative deadline. Usually equals `period`; a shorter one is permitted and tightens analysis.
    pub deadline: u64,
    /// Criticality, used for overload shedding rather than for ordering.
    pub critical: bool,
    /// Where [`RtTask::wcet`] came from. There is no default: every construction states it.
    pub basis: WcetBasis,
}

impl RtTask {
    /// A task whose `wcet` claims to bound `function`, in `unit`.
    ///
    /// The unit must be the same one `period` and `deadline` are in — utilisation is `wcet/period`,
    /// and a ratio of two different units is not a ratio.
    pub fn bounding(id: u32, period: u64, wcet: u64, function: &'static str, unit: &'static str) -> Self {
        Self {
            id,
            period,
            wcet,
            deadline: period,
            critical: false,
            basis: WcetBasis::Analysed { function, unit },
        }
    }
    /// A task whose `wcet` bounds nothing — an admission-algebra vector.
    ///
    /// Refused by [`admit_for_execution`], so it cannot reach a running system by accident.
    pub fn unbacked(id: u32, period: u64, wcet: u64) -> Self {
        Self { id, period, wcet, deadline: period, critical: false, basis: WcetBasis::Unbacked }
    }
    pub fn with_deadline(mut self, deadline: u64) -> Self {
        self.deadline = deadline;
        self
    }
    pub fn critical(mut self) -> Self {
        self.critical = true;
        self
    }
    /// Utilisation as a permille (0..=1000), avoiding floating point.
    pub fn utilisation_permille(&self) -> u64 {
        // `period` is read ONCE, so the zero test and the divisor are visibly the same value: the
        // first-party model checker (`synthyrion_kmath`) proves the division's zero check unreachable from
        // that, where two separate reads of `self.period` were two unrelated values to it
        // (KERNEL-MATH-4, 2026-10-10; same semantics -- `&self` cannot change between the reads).
        let period = self.period;
        if period == 0 {
            return u64::MAX;
        }
        self.wcet.saturating_mul(1000) / period
    }
}

/// Why a task set was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unschedulable {
    /// Total demand exceeds capacity — no policy can help.
    OverUtilised { permille: u64 },
    /// Within capacity but fails this policy's sufficient bound.
    ExceedsBound { permille: u64, bound_permille: u64 },
    /// A task cannot meet its own deadline even alone.
    ImpossibleTask { id: u32 },
    /// Zero period, or deadline longer than period.
    Malformed { id: u32 },
    /// The task's `wcet` bounds nothing analysable, so admitting it would be arithmetic over a number
    /// with no provenance. Only [`admit_for_execution`] raises this — the pure algebra of
    /// [`rms_schedulable`] and [`edf_schedulable`] is a statement about numbers and stays usable on
    /// hypothetical ones.
    UnbackedWcet { id: u32 },
}

/// Total utilisation of a task set, in permille.
pub fn total_utilisation_permille(tasks: &[RtTask]) -> u64 {
    tasks.iter().map(|t| t.utilisation_permille()).sum()
}

/// # Two passes, and the order is the diagnostic
///
/// Malformation is checked across the WHOLE set before impossibility is checked anywhere. That is not
/// stylistic — the two are different classes of error and they send the reader to different places.
///
/// A malformed task (`period == 0`, `deadline == 0`, `deadline > period`) is **not a task**. It is a
/// config typo. An impossible task (`wcet > deadline`) is a perfectly well-formed task that has been
/// asked to do too much: a sizing decision.
///
/// The single-pass version returned whichever came first *by position*, so a set containing both would
/// report `ImpossibleTask` for task 1 while task 4 held a `deadline` of zero. Whoever read that would go
/// and resize a workload, re-run, and only then be told the config was broken — two round trips, and a
/// real risk of concluding the machine is over-subscribed when nothing was ever wrong with the load.
///
/// Found by `kernel`'s tier-4 P1 at seed 44: four tasks, of which one is malformed and three are
/// impossible. The proof asserted the class ordering; the implementation ordered by position.
fn validate(tasks: &[RtTask]) -> Result<(), Unschedulable> {
    // Pass 1: is every entry actually a task?
    for t in tasks {
        if t.period == 0 || t.deadline == 0 || t.deadline > t.period {
            return Err(Unschedulable::Malformed { id: t.id });
        }
    }
    // Pass 2: only now, can each task meet its own deadline running alone?
    for t in tasks {
        if t.wcet > t.deadline {
            return Err(Unschedulable::ImpossibleTask { id: t.id });
        }
    }
    Ok(())
}

/// Liu & Layland bound for `n` tasks, in permille: `n * (2^(1/n) - 1)`.
///
/// Precomputed rather than derived, because computing it needs an n-th root and this must not use
/// floating point (see [`RtTask`]). Values are the standard published ones, floored to stay
/// conservative — a bound rounded UP would admit a task set that is not actually schedulable.
pub fn liu_layland_bound_permille(n: usize) -> u64 {
    match n {
        0 => 1000,
        1 => 1000,
        2 => 828,
        3 => 779,
        4 => 756,
        5 => 743,
        6 => 734,
        7 => 728,
        8 => 724,
        9 => 720,
        10 => 717,
        // Converges to ln(2) from above; using the limit for larger n stays conservative.
        _ => 693,
    }
}

/// Rate-monotonic admission test (sufficient, not necessary).
///
/// A set failing this may still be schedulable — the bound is pessimistic — but a set PASSING it is
/// guaranteed schedulable, which is the direction that matters for admission. Being refused a
/// workload that would have fitted is an acceptable cost; accepting one that does not fit is not.
pub fn rms_schedulable(tasks: &[RtTask]) -> Result<(), Unschedulable> {
    validate(tasks)?;
    let u = total_utilisation_permille(tasks);
    if u > 1000 {
        return Err(Unschedulable::OverUtilised { permille: u });
    }
    let bound = liu_layland_bound_permille(tasks.len());
    if u > bound {
        return Err(Unschedulable::ExceedsBound { permille: u, bound_permille: bound });
    }
    Ok(())
}

/// EDF admission test — exact for uniprocessors when deadlines equal periods.
///
/// EDF is optimal: if any policy can schedule the set, EDF can. That is why its bound is the full
/// 100% rather than Liu-Layland's ~69.3%.
pub fn edf_schedulable(tasks: &[RtTask]) -> Result<(), Unschedulable> {
    validate(tasks)?;
    let u = total_utilisation_permille(tasks);
    if u > 1000 {
        return Err(Unschedulable::OverUtilised { permille: u });
    }
    Ok(())
}

/// **Admit a task set for actual execution.**
///
/// The difference from [`rms_schedulable`] / [`edf_schedulable`] is the difference between a theorem
/// and a deployment. Those two answer a question about numbers — *given these WCETs, does the set
/// fit?* — and that question is worth answering about hypothetical numbers, which is why proofs use
/// them freely.
///
/// This one answers *may this set be run?*, and the honest answer is no whenever a WCET bounds
/// nothing. The basis is checked **before** the policy test, in its own pass, for the reason
/// [`validate`] separates its two passes: an unbacked WCET is not a sizing problem, and reporting it
/// as `ExceedsBound` would send the reader to resize a workload that was never the fault.
// SUPERSEDED 2026-09-13 (tier lane 3): this line was an `synthyrion-mediation` argued marker (untagged). `mediation` no longer enumerates `admit_for_execution` (measured: absent from its 2026-09-13 run), so the marker governed no site -- and left live it would acquit whatever the matcher reports here NEXT, argued against a body it was not written about. Superseded, not deleted; the argument as written: NAME MATCH ONLY on the verb `exec` -- this starts nothing. It is a schedulability PREDICATE over a task set that answers `may this set be run?` and returns Result<(), Unschedulable>; it holds no entry point, no stack and no CPU, and the caller that acts on a positive answer is the site that must hold the token
pub fn admit_for_execution(tasks: &[RtTask], policy: Policy) -> Result<(), Unschedulable> {
    for t in tasks {
        if !t.basis.is_backed() {
            return Err(Unschedulable::UnbackedWcet { id: t.id });
        }
    }
    match policy {
        Policy::RateMonotonic => rms_schedulable(tasks),
        Policy::Edf => edf_schedulable(tasks),
    }
}

/// Which policy the scheduler runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Policy {
    /// Fixed priority by period. Predictable under overload.
    RateMonotonic,
    /// Dynamic priority by absolute deadline. Higher utilisation, less predictable overload.
    Edf,
}

/// A task ready to run at some instant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ready {
    pub id: u32,
    pub period: u64,
    /// Absolute deadline of the current release.
    pub absolute_deadline: u64,
    /// Effective priority — raised while holding a resource a higher-priority task wants.
    pub inherited_from: Option<u32>,
}

/// Pick the task to run.
///
/// RMS orders by shortest PERIOD (a fixed property); EDF by earliest ABSOLUTE DEADLINE (which
/// changes each release). Ties break on id so the choice is deterministic — an arbitrary tie-break
/// would make execution unreproducible, and reproducibility is the point of this whole layer.
pub fn pick(policy: Policy, ready: &[Ready]) -> Option<u32> {
    match policy {
        Policy::RateMonotonic => ready.iter().min_by_key(|r| (r.period, r.id)).map(|r| r.id),
        Policy::Edf => ready.iter().min_by_key(|r| (r.absolute_deadline, r.id)).map(|r| r.id),
    }
}

/// Bounds priority inversion by raising a resource holder to its waiter's priority.
///
/// Without this, a high-priority task blocked on a low-priority holder can be delayed for an
/// unbounded time by medium-priority tasks that preempt the holder — which voids every
/// schedulability proof above. Mars Pathfinder is the canonical example.
#[derive(Clone, Debug, Default)]
pub struct PriorityInheritance {
    /// (resource, holder task, holder's base priority).
    held: Vec<(u32, u32, u64)>,
    /// (task, effective priority) for tasks currently boosted.
    boosted: Vec<(u32, u64)>,
    /// (task, resource) — which resource each blocked task is waiting for. Needed to propagate a boost
    /// TRANSITIVELY down a lock chain (L holds A; M holds B, waits on A; H waits on B → L must be boosted too).
    waiting: Vec<(u32, u32)>,
}

impl PriorityInheritance {
    pub fn new() -> Self {
        Self::default()
    }

    /// Record that `task` (base priority `prio`, lower value = more urgent) holds `resource`. Acquiring the
    /// resource clears the task's wait edge (it is no longer blocked).
    pub fn acquire(&mut self, resource: u32, task: u32, prio: u64) {
        self.waiting.retain(|(t, r)| !(*t == task && *r == resource));
        self.held.push((resource, task, prio));
    }

    /// The task `waiter` (priority `waiter_prio`) blocks on `resource`. Returns the direct holder. The
    /// waiter's urgency is propagated TRANSITIVELY down the lock chain: the direct holder is boosted, and if
    /// that holder is itself blocked on another resource, that resource's holder is boosted too, and so on —
    /// so no task anywhere in the chain can be preempted by something between the waiter's priority and its
    /// own, which is the unbounded priority-inversion delay being prevented.
    pub fn block_on(&mut self, resource: u32, waiter: u32, waiter_prio: u64) -> Option<u32> {
        // record the wait edge (one resource per waiting task)
        self.waiting.retain(|(t, _)| *t != waiter);
        self.waiting.push((waiter, resource));

        let direct = self.held.iter().find(|(r, _, _)| *r == resource).map(|(_, h, _)| *h)?;
        // walk down the chain of holders, boosting each to waiter_prio.
        let mut current_res = resource;
        for _ in 0..64 {
            // cycle/length guard
            let Some(holder) = self.held.iter().find(|(r, _, _)| *r == current_res).map(|(_, h, _)| *h)
            else {
                break;
            };
            match self.boosted.iter_mut().find(|(t, _)| *t == holder) {
                Some((_, p)) if waiter_prio < *p => *p = waiter_prio,
                Some(_) => {}
                None => self.boosted.push((holder, waiter_prio)),
            }
            // does this holder itself wait on another resource? follow the chain.
            match self.waiting.iter().find(|(t, _)| *t == holder).map(|(_, r)| *r) {
                Some(next) if next != current_res => current_res = next,
                _ => break,
            }
        }
        Some(direct)
    }

    /// Effective priority — the boosted value while holding a contended resource.
    pub fn effective_priority(&self, task: u32, base: u64) -> u64 {
        self.boosted
            .iter()
            .find(|(t, _)| *t == task)
            .map(|(_, p)| core::cmp::min(*p, base))
            .unwrap_or(base)
    }

    /// Release a resource; the holder drops back to base once it holds nothing contended.
    pub fn release(&mut self, resource: u32, task: u32) {
        self.held.retain(|(r, t, _)| !(*r == resource && *t == task));
        self.waiting.retain(|(t, _)| *t != task);
        if !self.held.iter().any(|(_, t, _)| *t == task) {
            self.boosted.retain(|(t, _)| *t != task);
        }
    }
}

/// A deadline or budget violation. Detection is mandatory: a missed deadline that goes unreported is
/// a silent failure in a system whose entire purpose is timing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// Ran past its absolute deadline.
    DeadlineMissed { id: u32, deadline: u64, finished: u64 },
    /// Consumed more than its declared WCET — the analysis input was wrong, so every proof that
    /// used it is now suspect.
    WcetOverrun { id: u32, declared: u64, actual: u64 },
}

/// Check a completed job against its contract.
pub fn check_completion(task: &RtTask, released_at: u64, finished_at: u64, consumed: u64) -> Option<Violation> {
    if consumed > task.wcet {
        return Some(Violation::WcetOverrun { id: task.id, declared: task.wcet, actual: consumed });
    }
    // `saturating_add`, not `+` -- DEFECT KM7-D1 (KERNEL-MATH-4, 2026-10-10), found by the first-party
    // model checker once it could read which way an overflow check goes. `released_at + task.deadline`
    // overflowed for a release time near the end of the u64 clock: a PANIC in a debug kernel, and in
    // release a WRAPPED, tiny absolute deadline, so a job that finished on time was reported
    // `DeadlineMissed` (and the reported deadline was nonsense). A deadline past the end of
    // representable time cannot be missed; saturating at `u64::MAX` says exactly that.
    let abs = released_at.saturating_add(task.deadline);
    if finished_at > abs {
        return Some(Violation::DeadlineMissed { id: task.id, deadline: abs, finished: finished_at });
    }
    None
}

/// Under overload, shed non-critical tasks until the set is admissible.
///
/// Returns the retained set. Critical tasks are never shed: the point of declaring criticality is
/// that flight control keeps its CPU while telemetry loses its own. Sheds the largest non-critical
/// consumer first, since that recovers capacity fastest.
pub fn shed_to_fit(tasks: &[RtTask], policy: Policy) -> Vec<RtTask> {
    let mut kept: Vec<RtTask> = tasks.to_vec();
    let admissible = |ts: &[RtTask]| match policy {
        Policy::RateMonotonic => rms_schedulable(ts).is_ok(),
        Policy::Edf => edf_schedulable(ts).is_ok(),
    };
    while !admissible(&kept) {
        let victim = kept
            .iter()
            .filter(|t| !t.critical)
            .max_by_key(|t| (t.utilisation_permille(), t.id))
            .map(|t| t.id);
        match victim {
            Some(id) => kept.retain(|t| t.id != id),
            // Only critical tasks remain and they still do not fit: this is a design fault, not an
            // overload. Returning them lets the caller see the impossible set rather than an empty one.
            None => break,
        }
    }
    kept
}

#[cfg(test)]
mod tests {
    use super::*;

    // ---------------------------------------------- admission proofs ----

    #[test]
    fn a_comfortable_task_set_is_admitted_by_both_policies() {
        let ts = [RtTask::unbacked(1, 100, 20), RtTask::unbacked(2, 200, 40), RtTask::unbacked(3, 400, 40)];
        assert_eq!(total_utilisation_permille(&ts), 500);
        assert_eq!(rms_schedulable(&ts), Ok(()));
        assert_eq!(edf_schedulable(&ts), Ok(()));
    }

    #[test]
    fn edf_admits_utilisation_that_rms_refuses() {
        // THE trade-off, made concrete. 90% utilisation: EDF takes it, RMS refuses because
        // Liu-Layland only guarantees ~75.6% for four tasks. RMS is not wrong — its bound is
        // sufficient, not necessary — but it deliberately leaves capacity unused for predictability.
        let ts = [
            RtTask::unbacked(1, 100, 30),  // 300
            RtTask::unbacked(2, 200, 60),  // 300
            RtTask::unbacked(3, 400, 120), // 300
        ];
        assert_eq!(total_utilisation_permille(&ts), 900);
        assert_eq!(edf_schedulable(&ts), Ok(()));
        assert_eq!(
            rms_schedulable(&ts),
            Err(Unschedulable::ExceedsBound { permille: 900, bound_permille: 779 })
        );
    }

    #[test]
    fn over_one_hundred_percent_is_refused_by_every_policy() {
        // No scheduling policy creates CPU time.
        let ts = [RtTask::unbacked(1, 100, 60), RtTask::unbacked(2, 100, 60)];
        assert_eq!(edf_schedulable(&ts), Err(Unschedulable::OverUtilised { permille: 1200 }));
        assert_eq!(rms_schedulable(&ts), Err(Unschedulable::OverUtilised { permille: 1200 }));
    }

    #[test]
    fn a_task_that_cannot_meet_its_own_deadline_is_rejected() {
        // Catching this at admission beats discovering it in flight.
        let ts = [RtTask::unbacked(1, 100, 150)];
        assert_eq!(rms_schedulable(&ts), Err(Unschedulable::ImpossibleTask { id: 1 }));
    }

    #[test]
    fn malformed_tasks_are_rejected() {
        assert_eq!(rms_schedulable(&[RtTask::unbacked(1, 0, 10)]), Err(Unschedulable::Malformed { id: 1 }));
        let bad = RtTask::unbacked(2, 100, 10).with_deadline(200); // deadline beyond period
        assert_eq!(rms_schedulable(&[bad]), Err(Unschedulable::Malformed { id: 2 }));
    }

    #[test]
    fn the_liu_layland_bound_decreases_toward_ln2() {
        // Sanity on the table: more tasks means less guaranteed utilisation, converging on ~0.693.
        let mut prev = 1001;
        for n in 1..=10 {
            let b = liu_layland_bound_permille(n);
            assert!(b <= prev, "bound must not increase at n={n}");
            prev = b;
        }
        assert_eq!(liu_layland_bound_permille(50), 693);
    }

    // ---------------------------------------------- dispatch ----

    fn ready(id: u32, period: u64, abs: u64) -> Ready {
        Ready { id, period, absolute_deadline: abs, inherited_from: None }
    }

    #[test]
    fn rms_runs_the_shortest_period_and_edf_the_nearest_deadline() {
        // The same instant, two policies, two answers — which is the whole distinction.
        let r = [ready(1, 100, 900), ready(2, 500, 200)];
        assert_eq!(pick(Policy::RateMonotonic, &r), Some(1), "shortest period");
        assert_eq!(pick(Policy::Edf, &r), Some(2), "nearest deadline");
    }

    #[test]
    fn dispatch_is_deterministic_on_ties() {
        // An arbitrary tie-break would make execution unreproducible, and reproducibility is the
        // point of this layer.
        let r = [ready(7, 100, 500), ready(3, 100, 500)];
        assert_eq!(pick(Policy::RateMonotonic, &r), Some(3));
        assert_eq!(pick(Policy::Edf, &r), Some(3));
    }

    #[test]
    fn an_empty_ready_set_runs_nothing() {
        assert_eq!(pick(Policy::Edf, &[]), None);
    }

    // ---------------------------------------------- priority inversion ----

    #[test]
    fn priority_inheritance_bounds_the_pathfinder_scenario() {
        // Low(prio 30) holds a resource. High(prio 1) blocks on it. Without inheritance, Medium
        // (prio 10) preempts Low indefinitely and High waits for an unbounded time — voiding every
        // proof above. With inheritance Low runs at priority 1, so Medium cannot preempt it.
        let mut pi = PriorityInheritance::new();
        pi.acquire(100, 3, 30); // task 3 (low) holds resource 100
        assert_eq!(pi.effective_priority(3, 30), 30, "no contention yet");

        let holder = pi.block_on(100, 1, 1); // task 1 (high) blocks
        assert_eq!(holder, Some(3));
        assert_eq!(pi.effective_priority(3, 30), 1, "holder is boosted to the waiter's priority");

        // Medium priority 10 can no longer preempt the holder.
        assert!(pi.effective_priority(3, 30) < 10);

        pi.release(100, 3);
        assert_eq!(pi.effective_priority(3, 30), 30, "priority returns to base after release");
    }

    #[test]
    fn a_less_urgent_waiter_does_not_lower_an_existing_boost() {
        // Otherwise a second, weaker waiter would undo the protection the first one established.
        let mut pi = PriorityInheritance::new();
        pi.acquire(1, 9, 50);
        pi.block_on(1, 2, 2);
        pi.block_on(1, 20, 20);
        assert_eq!(pi.effective_priority(9, 50), 2, "keeps the most urgent boost");
    }

    #[test]
    fn blocking_on_a_free_resource_finds_no_holder() {
        let mut pi = PriorityInheritance::new();
        assert_eq!(pi.block_on(42, 1, 1), None);
    }

    // ---------------------------------------------- violations ----

    #[test]
    fn a_missed_deadline_is_detected() {
        let t = RtTask::unbacked(1, 100, 40);
        assert_eq!(check_completion(&t, 0, 90, 40), None, "finished in time");
        assert_eq!(
            check_completion(&t, 0, 130, 40),
            Some(Violation::DeadlineMissed { id: 1, deadline: 100, finished: 130 })
        );
    }

    /// KM7-D1: a release time near the end of the u64 clock. Before the fix the absolute deadline
    /// overflowed -- a panic here (debug), a wrapped deadline and a FALSE `DeadlineMissed` in release.
    #[test]
    fn a_deadline_past_the_end_of_the_clock_is_never_missed() {
        let t = RtTask::unbacked(1, 100, 40);
        let late_release = u64::MAX - 10;
        assert_eq!(check_completion(&t, late_release, u64::MAX, 40), None, "finished before a deadline that saturates");
        assert_eq!(check_completion(&t, late_release, late_release + 5, 40), None);
        // The ordinary case is unchanged.
        assert_eq!(
            check_completion(&t, 0, 130, 40),
            Some(Violation::DeadlineMissed { id: 1, deadline: 100, finished: 130 })
        );
    }

    #[test]
    fn a_wcet_overrun_is_detected_and_outranks_the_deadline_check() {
        // An overrun means the analysis INPUT was wrong, so every proof that consumed it is suspect
        // — a more serious finding than one late job, and reported ahead of it.
        let t = RtTask::unbacked(1, 100, 40);
        assert_eq!(
            check_completion(&t, 0, 200, 55),
            Some(Violation::WcetOverrun { id: 1, declared: 40, actual: 55 })
        );
    }

    // ---------------------------------------------- overload shedding ----

    #[test]
    fn overload_sheds_non_critical_work_and_keeps_flight_control() {
        // The point of declaring criticality: telemetry loses its CPU, flight control does not.
        let ts = [
            RtTask::unbacked(1, 100, 50).critical(),   // 50% — flight control
            RtTask::unbacked(2, 100, 40),              // 40% — telemetry
            RtTask::unbacked(3, 100, 30),              // 30% — analytics
        ];
        assert_eq!(total_utilisation_permille(&ts), 1200);
        let kept = shed_to_fit(&ts, Policy::Edf);
        assert!(kept.iter().any(|t| t.id == 1), "critical task must survive");
        assert!(edf_schedulable(&kept).is_ok(), "the retained set must actually fit");
        assert!(kept.len() < ts.len());
    }

    #[test]
    fn an_impossible_critical_set_is_returned_rather_than_emptied() {
        // If only critical tasks remain and they still do not fit, that is a DESIGN fault. Returning
        // them lets the caller see the impossible set instead of a silently empty schedule.
        let ts = [
            RtTask::unbacked(1, 100, 70).critical(),
            RtTask::unbacked(2, 100, 60).critical(),
        ];
        let kept = shed_to_fit(&ts, Policy::Edf);
        assert_eq!(kept.len(), 2, "critical tasks are never shed");
        assert!(edf_schedulable(&kept).is_err(), "and the caller can see it still does not fit");
    }

    #[test]
    fn priority_inheritance_propagates_transitively_down_a_lock_chain() {
        // L(low,30) holds A; M(mid,20) holds B and blocks on A; H(high,1) blocks on B.
        // H's urgency must reach L transitively, or a task at prio 10 could preempt L and stall H unboundedly.
        let mut pi = PriorityInheritance::new();
        pi.acquire(1, 30, 30); // task 30 (Low) holds resource 1 (A)
        pi.acquire(2, 20, 20); // task 20 (Mid) holds resource 2 (B)
        pi.block_on(1, 20, 20); // Mid blocks on A (held by Low) -> Low boosted to 20
        assert_eq!(pi.effective_priority(30, 30), 20);
        // now High blocks on B (held by Mid). Mid boosts to 1 AND the boost propagates to Low (Mid waits on A).
        pi.block_on(2, 300, 1);
        assert_eq!(pi.effective_priority(20, 20), 1, "direct holder Mid boosted");
        assert_eq!(pi.effective_priority(30, 30), 1, "TRANSITIVE: Low boosted through the chain too");
        // a prio-10 task can preempt neither
        assert!(pi.effective_priority(30, 30) < 10 && pi.effective_priority(20, 20) < 10);
    }

}

// ── TIER 4 PROOF: RMS Schedulability Checker ────────────────────────────────────────────────────
#[cfg(test)]
mod tier4_proofs {
    use super::*;

    #[test]
    fn proof_rms_rejects_sum_utilisation_over_100_percent() {
        // RMS's Liu-Layland utilisation bound (for n tasks) is < 100%; a task set exceeding it must be
        // rejected. This proof enumerates task sets near the bound and verifies the checker matches theory.
        // For 1 task: bound is 100%. For 2: 82.8%. For 3: 77.9%.
        
        // 1 task at 100% — valid.
        let t1 = [RtTask::unbacked(1, 10, 10)];
        assert!(
            rms_schedulable(&t1).is_ok(),
            "single task at 100% util must be schedulable"
        );

        // 2 tasks at 83% — slightly above bound, should fail.
        let t2 = [
            RtTask::unbacked(1, 10, 8),  // 80% of period
            RtTask::unbacked(2, 10, 3),  // 30% of period = 110% total
        ];
        assert!(
            rms_schedulable(&t2).is_err(),
            "two tasks at 110% combined utilisation must be rejected"
        );

        // 2 tasks at 82% — at the bound, should pass.
        let t3 = [
            RtTask::unbacked(1, 100, 41),  // 41% of period
            RtTask::unbacked(2, 100, 41),  // 41% of period = 82% total
        ];
        assert!(
            rms_schedulable(&t3).is_ok(),
            "two tasks at 82% combined utilisation should be schedulable"
        );
    }

    #[test]
    fn proof_rms_respects_deadline_less_than_period() {
        // RMS assumes deadline ≤ period. A task with deadline > period violates the model.
        let bad = RtTask::unbacked(1, 10, 5).with_deadline(15);
        let ts = [bad];
        assert!(
            rms_schedulable(&ts).is_err(),
            "RMS must reject tasks with deadline > period"
        );
    }

    #[test]
    fn proof_edf_accepts_higher_utilisation_than_rms() {
        // EDF is optimal for uniprocessors and admits higher utilisation than RMS (which tops out ~69%).
        // Task set at ~80% utilisation: RMS will reject it (exceeds Liu-Layland bound for n=3),
        // but EDF should accept it (80% < 100%, so EDF is valid).
        let t = [
            RtTask::unbacked(1, 10, 4),  // 40%
            RtTask::unbacked(2, 20, 8),  // 40%
            RtTask::unbacked(3, 100, 5), // 5% (total 85% — exceeds RMS n=3 bound of ~77.9%)
        ];
        let util = total_utilisation_permille(&t);
        // If this exceeds RMS bound but stays <= 100%, EDF should accept while RMS rejects.
        let rms_ok = rms_schedulable(&t).is_ok();
        let edf_ok = edf_schedulable(&t).is_ok();
        assert!(
            !rms_ok && edf_ok,
            "a task set at high util ({}) should fail RMS but pass EDF (rms_ok={}, edf_ok={})",
            util, rms_ok, edf_ok
        );
    }

    #[test]
    fn proof_critical_task_has_implicit_deadline() {
        // A task marked critical() inherits deadline = period. Verify it's treated as such.
        let t = RtTask::unbacked(1, 100, 50).critical();
        // The critical task has period=100, deadline=100. It should be schedulable on its own.
        let ts = [t];
        assert!(rms_schedulable(&ts).is_ok(), "critical task with deadline=period must be schedulable");
    }
}

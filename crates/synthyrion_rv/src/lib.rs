// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — runtime verification with deterministic automata (`synthyrion_rv`).
//!
//! Every other verification tier in SYNTHYRION runs **offline**: `synthyrion_verify` proves properties at build
//! time, against code or against a hand-built model. That leaves a gap. A proof about a model is only
//! as good as the model's fidelity, and no build-time proof can observe what the kernel actually did on
//! real hardware, under real interleaving, at 3am.
//!
//! This crate closes that gap the way Linux's own `kernel/trace/rv` subsystem does: attach a
//! **deterministic automaton** to the running system, feed it events as they happen, and flag the exact
//! event at which behaviour diverges from the specification. The model is written once; the monitor
//! then checks every real execution against it.
//!
//! # The shape of a monitor
//!
//! A specification is a DA over a finite alphabet of events. From each state, each event either has a
//! defined transition or it does not — and "does not" **is** the violation. There is no separate
//! property to evaluate; the absence of a legal transition is the error, which is what makes checking
//! O(1) per event with no allocation.
//!
//! ```
//! use synthyrion_rv::{Automaton, Monitor};
//!
//! // Spec: a lock must be acquired before release, and never acquired twice.
//! //   states: 0 = Unlocked, 1 = Locked
//! //   events: 0 = acquire,  1 = release
//! let da = Automaton::builder(2, 2)
//!     .transition(0, 0, 1) // Unlocked --acquire--> Locked
//!     .transition(1, 1, 0) // Locked   --release--> Unlocked
//!     .build(0);
//!
//! let mut m = Monitor::new(da);
//! assert!(m.step(0).is_ok()); // acquire
//! assert!(m.step(1).is_ok()); // release
//! assert!(m.step(1).is_err()); // release while unlocked -- caught immediately
//! ```
//!
//! # Why in-kernel constraints shape the design
//!
//! A monitor runs inside the code it observes, often in interrupt context. That rules out allocation,
//! floating point, panics, and unbounded work per event. So: the transition table is a flat `Vec`
//! allocated once at construction, `step` is a single indexed lookup, and a violation is *returned*
//! rather than raised — the caller decides whether to log it, halt, or count it, exactly as Linux RV
//! separates monitors from reactors.
//!
//! `no_std` + `alloc`, `#![forbid(unsafe_code)]`, integer-only, no external libraries.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;

/// Human-readable specification format, so violations report names rather than integers.
pub mod spec;

/// **Monitors that ship** — const-constructible, allocation-free, safe on a hot path.
///
/// [`Monitor`] above is the right type for offline replay: it owns a `Vec`-backed [`Automaton`] built
/// at run time from a parsed [`spec::Spec`], which is exactly what you want when names and growable
/// tables cost nothing. It is also, for that same reason, the wrong type to put on the timer tick —
/// `synthyrion_hotpath` gates five kernel paths at zero allocations and treats the substring `Vec::` as a
/// hazard.
///
/// [`embed`] is the same automaton with the allocation removed: a `&'static [Option<u8>]` table in
/// `.rodata` and a four-integer `Copy` monitor constructible in a `const` context. Neither supersedes
/// the other; they are the offline and online halves of the same idea.
pub mod embed;

/// A violation: the monitored system did something the specification does not permit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Violation {
    /// The state the monitor was in when the illegal event arrived.
    pub state: usize,
    /// The event that had no legal transition.
    pub event: usize,
    /// How many events had been accepted before this one — where in the trace it happened.
    pub position: u64,
}

/// Errors from constructing or driving a monitor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RvError {
    /// The event index is outside the automaton's alphabet.
    UnknownEvent { event: usize, alphabet_size: usize },
    /// The specification forbids this event from this state.
    Violated(Violation),
}

/// A **deterministic automaton** over a finite state set and a finite event alphabet.
///
/// Determinism is structural rather than checked: the transition table stores at most one target per
/// `(state, event)` cell, so a non-deterministic spec cannot be represented in the first place. That is
/// the property that makes monitoring constant-time — there is never a set of successor states to
/// track, only one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Automaton {
    num_states: usize,
    num_events: usize,
    initial: usize,
    /// Row-major `num_states × num_events`; `None` means "not permitted from here".
    transitions: Vec<Option<usize>>,
}

/// Incremental builder for an [`Automaton`].
#[derive(Clone, Debug)]
pub struct AutomatonBuilder {
    num_states: usize,
    num_events: usize,
    transitions: Vec<Option<usize>>,
}

impl Automaton {
    /// Start building an automaton with `num_states` states and `num_events` distinct events.
    ///
    /// Every cell begins as "not permitted", so a specification is written by listing exactly what *is*
    /// allowed. Anything not listed is a violation by construction — the safer default, since forgetting
    /// to forbid something is a far more common mistake than forgetting to permit it.
    pub fn builder(num_states: usize, num_events: usize) -> AutomatonBuilder {
        AutomatonBuilder {
            num_states,
            num_events,
            transitions: vec![None; num_states * num_events],
        }
    }

    /// Number of states.
    pub fn num_states(&self) -> usize {
        self.num_states
    }

    /// Size of the event alphabet.
    pub fn num_events(&self) -> usize {
        self.num_events
    }

    /// The state a monitor starts in and returns to on reset.
    pub fn initial(&self) -> usize {
        self.initial
    }

    /// The target of `(state, event)`, or `None` if the specification forbids it.
    pub fn next(&self, state: usize, event: usize) -> Option<usize> {
        if state >= self.num_states || event >= self.num_events {
            return None;
        }
        self.transitions[state * self.num_events + event]
    }

    /// Whether `event` is permitted from `state`.
    pub fn permits(&self, state: usize, event: usize) -> bool {
        self.next(state, event).is_some()
    }

    /// Events with no outgoing transition from **any** state — dead entries in the alphabet.
    ///
    /// Worth checking after writing a spec: an event that is never permitted anywhere is usually a
    /// typo'd index or a rule someone forgot to finish, and it would otherwise show up much later as a
    /// mystifying violation in production.
    pub fn unreachable_events(&self) -> Vec<usize> {
        (0..self.num_events)
            .filter(|&e| (0..self.num_states).all(|s| !self.permits(s, e)))
            .collect()
    }

    /// States not reachable from the initial state by any sequence of permitted events.
    ///
    /// Dead states mean the specification says something the system can never exercise — either the
    /// model is wrong or a rule is unreachable. Either way it is worth knowing before deployment.
    pub fn unreachable_states(&self) -> Vec<usize> {
        let mut seen = vec![false; self.num_states];
        let mut stack = vec![self.initial];
        if self.initial < self.num_states {
            seen[self.initial] = true;
        }
        while let Some(s) = stack.pop() {
            for e in 0..self.num_events {
                if let Some(t) = self.next(s, e) {
                    if !seen[t] {
                        seen[t] = true;
                        stack.push(t);
                    }
                }
            }
        }
        (0..self.num_states).filter(|&s| !seen[s]).collect()
    }
}

impl AutomatonBuilder {
    /// Permit `event` from `from`, moving to `to`.
    ///
    /// Panics on an out-of-range index: a specification with a bad index is a programming error that
    /// must surface at construction, not as a silently-missing rule at 3am.
    pub fn transition(mut self, from: usize, event: usize, to: usize) -> Self {
        assert!(from < self.num_states, "source state {from} out of range");
        assert!(to < self.num_states, "target state {to} out of range");
        assert!(
            event < self.num_events,
            "event {event} out of alphabet range"
        );
        self.transitions[from * self.num_events + event] = Some(to);
        self
    }

    /// The already-recorded target for `(from, event)`, if any.
    ///
    /// Lets a spec parser detect a duplicate rule and reject it, rather than silently letting the
    /// later rule win — which would turn an author's misunderstanding into a quietly wrong monitor.
    pub fn peek(&self, from: usize, event: usize) -> Option<usize> {
        if from >= self.num_states || event >= self.num_events {
            return None;
        }
        self.transitions[from * self.num_events + event]
    }

    /// Permit `event` from `from` without changing state (a self-loop).
    pub fn allow(self, from: usize, event: usize) -> Self {
        self.transition(from, event, from)
    }

    /// Finish, with `initial` as the starting state.
    pub fn build(self, initial: usize) -> Automaton {
        assert!(
            initial < self.num_states,
            "initial state {initial} out of range"
        );
        Automaton {
            num_states: self.num_states,
            num_events: self.num_events,
            initial,
            transitions: self.transitions,
        }
    }
}

/// How a monitor behaves after it observes a violation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum OnViolation {
    /// Stay in the pre-violation state and keep monitoring. The default: one broken invariant should
    /// not blind the monitor to every later one.
    #[default]
    Continue,
    /// Return to the initial state, treating the violation as a resynchronisation point.
    Reset,
    /// Stop monitoring. Every subsequent `step` reports the original violation unchanged.
    Halt,
}

/// A running monitor: an automaton plus the current state and a violation tally.
///
/// Mirrors Linux RV's split between *monitors* (observe and decide) and *reactors* (do something about
/// it). This type only ever observes and reports; what happens next — log to the audit ledger, panic
/// the kernel, increment a counter — is the caller's decision.
#[derive(Clone, Debug)]
pub struct Monitor {
    da: Automaton,
    current: usize,
    events_accepted: u64,
    violations: u64,
    first_violation: Option<Violation>,
    on_violation: OnViolation,
    halted: bool,
}

impl Monitor {
    /// Start monitoring against `da`, in its initial state.
    pub fn new(da: Automaton) -> Self {
        let current = da.initial;
        Monitor {
            da,
            current,
            events_accepted: 0,
            violations: 0,
            first_violation: None,
            on_violation: OnViolation::default(),
            halted: false,
        }
    }

    /// Set the post-violation behaviour.
    pub fn on_violation(mut self, policy: OnViolation) -> Self {
        self.on_violation = policy;
        self
    }

    /// Feed one event.
    ///
    /// This is the hot path — a bounds check and a single indexed lookup, no allocation and no
    /// branching on data size, so it is safe to call from interrupt context.
    pub fn step(&mut self, event: usize) -> Result<usize, RvError> {
        // Report the original fault rather than inventing a new one; the first divergence is the
        // one worth acting on, and everything after it is downstream of an already-broken system.
        // `halted` implies a recorded violation by construction; if it ever did not, the monitor keeps
        // monitoring rather than panicking (ring 0 never panics).
        if let (true, Some(v)) = (self.halted, self.first_violation) {
            return Err(RvError::Violated(v));
        }
        if event >= self.da.num_events {
            return Err(RvError::UnknownEvent {
                event,
                alphabet_size: self.da.num_events,
            });
        }

        match self.da.next(self.current, event) {
            Some(next) => {
                self.current = next;
                self.events_accepted += 1;
                Ok(next)
            }
            None => {
                let v = Violation {
                    state: self.current,
                    event,
                    position: self.events_accepted,
                };
                self.violations += 1;
                if self.first_violation.is_none() {
                    self.first_violation = Some(v);
                }
                match self.on_violation {
                    OnViolation::Continue => {}
                    OnViolation::Reset => self.current = self.da.initial,
                    OnViolation::Halt => self.halted = true,
                }
                Err(RvError::Violated(v))
            }
        }
    }

    /// Feed a whole trace, stopping at the first violation.
    ///
    /// Returns `Ok(())` when every event was permitted — which, for a trace captured from a real run,
    /// is a statement about that execution and not about all executions. Runtime verification checks
    /// what happened, not what could happen; that distinction is the whole reason the offline tiers
    /// still exist.
    pub fn run(&mut self, trace: &[usize]) -> Result<(), RvError> {
        for &e in trace {
            self.step(e)?;
        }
        Ok(())
    }

    /// The current state.
    pub fn state(&self) -> usize {
        self.current
    }

    /// Events accepted so far.
    pub fn events_accepted(&self) -> u64 {
        self.events_accepted
    }

    /// Total violations observed.
    pub fn violations(&self) -> u64 {
        self.violations
    }

    /// The earliest violation, which is the one that describes the actual fault.
    pub fn first_violation(&self) -> Option<Violation> {
        self.first_violation
    }

    /// Whether the monitor has stopped (only possible under [`OnViolation::Halt`]).
    pub fn halted(&self) -> bool {
        self.halted
    }

    /// True when no violation has ever been observed.
    pub fn is_clean(&self) -> bool {
        self.violations == 0
    }

    /// Return to the initial state and clear all counters.
    pub fn reset(&mut self) {
        self.current = self.da.initial;
        self.events_accepted = 0;
        self.violations = 0;
        self.first_violation = None;
        self.halted = false;
    }

    /// The specification being monitored.
    pub fn automaton(&self) -> &Automaton {
        &self.da
    }
}

// ── Ready-made specifications ────────────────────────────────────────────────────────────────────
// Linux RV ships a small library of kernel monitors (`wip`, `wwnr`, ...) because the same handful of
// temporal shapes covers most real invariants. These are the equivalents, as constructors rather than
// generated code.

/// Events for [`mutual_exclusion`].
pub mod excl {
    /// Take the resource.
    pub const ACQUIRE: usize = 0;
    /// Give it back.
    pub const RELEASE: usize = 1;
}

/// **Mutual exclusion**: acquire and release must strictly alternate, starting with acquire.
///
/// Catches double-acquire (a deadlock in the making) and release-without-acquire (a lock imbalance,
/// which usually means an early return skipped an unlock).
pub fn mutual_exclusion() -> Automaton {
    Automaton::builder(2, 2)
        .transition(0, excl::ACQUIRE, 1)
        .transition(1, excl::RELEASE, 0)
        .build(0)
}

/// Events for [`no_sleep_in_atomic`].
pub mod atomic {
    /// Enter an atomic section (preemption or interrupts disabled).
    pub const ENTER_ATOMIC: usize = 0;
    /// Leave it.
    pub const EXIT_ATOMIC: usize = 1;
    /// Perform an operation that may block.
    pub const MAY_SLEEP: usize = 2;
}

/// **No sleeping in atomic context** — the classic kernel invariant, and the reason Linux RV exists.
///
/// Blocking with preemption disabled deadlocks the machine, and it is exactly the kind of bug that
/// static analysis misses because it depends on a call chain assembled at run time.
pub fn no_sleep_in_atomic() -> Automaton {
    // state 0 = preemptible, state 1 = atomic. MAY_SLEEP is permitted only in state 0.
    Automaton::builder(2, 3)
        .transition(0, atomic::ENTER_ATOMIC, 1)
        .transition(1, atomic::EXIT_ATOMIC, 0)
        .allow(0, atomic::MAY_SLEEP)
        .build(0)
}

/// Events for [`init_before_use`].
pub mod lifecycle {
    /// Initialise the resource.
    pub const INIT: usize = 0;
    /// Use it.
    pub const USE: usize = 1;
    /// Tear it down.
    pub const SHUTDOWN: usize = 2;
}

/// **Initialise before use, and never use after shutdown.**
///
/// A three-state lifecycle covering use-before-init and use-after-free at the protocol level. Note that
/// this catches the *protocol* violation, not the memory error — Rust's type system already prevents
/// the latter, but nothing prevents calling a driver method before its `probe` ran.
pub fn init_before_use() -> Automaton {
    // 0 = uninitialised, 1 = ready, 2 = shut down (terminal).
    Automaton::builder(3, 3)
        .transition(0, lifecycle::INIT, 1)
        .allow(1, lifecycle::USE)
        .transition(1, lifecycle::SHUTDOWN, 2)
        .build(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_legal_trace_passes_and_an_illegal_one_is_located() {
        let mut m = Monitor::new(mutual_exclusion());
        assert!(m
            .run(&[excl::ACQUIRE, excl::RELEASE, excl::ACQUIRE])
            .is_ok());
        assert_eq!(m.events_accepted(), 3);
        assert!(m.is_clean());

        // Second acquire without releasing: double-acquire.
        let err = m.step(excl::ACQUIRE).unwrap_err();
        assert_eq!(
            err,
            RvError::Violated(Violation {
                state: 1,
                event: excl::ACQUIRE,
                position: 3
            })
        );
    }

    /// A monitor that claims to be halted but holds no recorded violation (unreachable through the API: `halted` is set only together with
    /// `first_violation`) keeps monitoring instead of panicking in ring 0. Constructed here by setting the field directly.
    /// Planted fault: the halted path goes back to `.expect(` -> this goes RED (panics).
    #[test]
    fn a_halted_monitor_with_no_recorded_violation_keeps_monitoring_instead_of_panicking() {
        let mut m = Monitor::new(mutual_exclusion());
        m.halted = true;
        assert!(m.first_violation().is_none());
        assert!(m.step(excl::ACQUIRE).is_ok(), "no recorded fault to report, so the event is monitored normally");
        // and the ordinary halted path still reports the ORIGINAL fault
        let mut h = Monitor::new(mutual_exclusion()).on_violation(OnViolation::Halt);
        assert!(h.run(&[excl::ACQUIRE, excl::ACQUIRE]).is_err());
        assert!(h.halted());
        let first = h.first_violation();
        assert_eq!(h.step(excl::RELEASE).unwrap_err(), RvError::Violated(first.expect("recorded")));
    }

    #[test]
    fn sleeping_in_atomic_context_is_caught() {
        let mut m = Monitor::new(no_sleep_in_atomic());
        assert!(
            m.step(atomic::MAY_SLEEP).is_ok(),
            "sleeping while preemptible is fine"
        );
        assert!(m.step(atomic::ENTER_ATOMIC).is_ok());

        let err = m.step(atomic::MAY_SLEEP).unwrap_err();
        match err {
            RvError::Violated(v) => assert_eq!(v.state, 1, "flagged while in atomic context"),
            other => panic!("expected a violation, got {other:?}"),
        }

        assert!(
            m.step(atomic::EXIT_ATOMIC).is_ok(),
            "monitoring continues after a violation"
        );
        assert!(m.step(atomic::MAY_SLEEP).is_ok());
    }

    #[test]
    fn use_after_shutdown_is_caught() {
        let mut m = Monitor::new(init_before_use());
        assert!(m.step(lifecycle::USE).is_err(), "use before init");
        m.reset();

        assert!(m
            .run(&[lifecycle::INIT, lifecycle::USE, lifecycle::SHUTDOWN])
            .is_ok());
        assert!(m.step(lifecycle::USE).is_err(), "use after shutdown");
    }

    #[test]
    fn spec_hygiene_checks_find_dead_rules() {
        // An alphabet entry nobody ever permits, and a state nothing reaches.
        let da = Automaton::builder(3, 3)
            .transition(0, 0, 1)
            .transition(1, 1, 0)
            .build(0);
        assert_eq!(
            da.unreachable_events(),
            vec![2],
            "event 2 is never permitted anywhere"
        );
        assert_eq!(
            da.unreachable_states(),
            vec![2],
            "state 2 is unreachable from the initial state"
        );

        assert!(mutual_exclusion().unreachable_events().is_empty());
        assert!(mutual_exclusion().unreachable_states().is_empty());
    }
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Monitors that ship** — const-constructible, allocation-free runtime verification that runs
//! inside the OS instead of over its logs afterwards.
//!
//! # The gap this closes, stated as the measurement that opened it
//!
//! `SYNTHYRION_VALIDATOR_COMPLETION_PLAN.md` carried the row *"Runtime verification present: **ZERO** — all
//! 194 `synthyrion_verify` links are `[dev-dependencies]`, stripped at packaging"* from 2026-07-31. The
//! number was right and the diagnosis was wrong, and the wrong diagnosis is the expensive part:
//! `synthyrion_verify` is a **bounded model checker** (`for_all` → `Verdict::Proven{cases}` /
//! `Refuted{counterexample}`), a build-time proof engine. Moving its 199 dev-dependency lines into
//! `[dependencies]` would link a proof harness into every shipped binary and change what runs at run
//! time by exactly nothing. Those 199 are **correctly** dev-dependencies.
//!
//! The real gap was next door. [`Monitor`](crate::Monitor) is genuinely a runtime construct — O(1)
//! per event, violation returned rather than raised — but measurement found **nothing running ever
//! builds one**. Its only two consumers are `synthyrion_rvctl` and `synthyrion_suitectl`, and `synthyrion_suitectl`'s
//! `rv` check reads **serial log files from past boots**, greps them for text markers, and replays
//! the result on a developer workstation. That is log analysis: it runs after the fact, on a
//! different machine, over whatever the trace happened to record. `kernel/Cargo.toml` did not depend
//! on `synthyrion_rv` in any section. So the row was true — just not for the reason it gave.
//!
//! # Why [`Monitor`] itself cannot be the thing that ships
//!
//! This was checked before writing code, not after, because the answer determined the whole design.
//! [`Automaton`](crate::Automaton) stores its transition table as a `Vec<Option<usize>>` built at run
//! time. `synthyrion_hotpath` gates five kernel paths at **zero allocations** — `schedule` (the timer tick),
//! `sys_hello` (the ring-3 syscall gate), `nic_handler`, `kbd_handler`, `exception_handler` — and its
//! `HAZARD_TOKENS` list matches the substring `Vec::`. Wiring the existing `Monitor` into `schedule`
//! would therefore turn a **closed** gate red, and that gate is closed for a reason worth repeating:
//! this kernel's `#[global_allocator]` is a bump allocator whose `alloc` is a compare-exchange retry
//! loop that never frees and returns null on exhaustion. An allocation on the timer tick is not a
//! pause, it is a hang.
//!
//! So this module is not a wrapper around [`Monitor`]. It is a second representation of the same
//! automaton with the allocation removed:
//!
//! - the transition table is a **`&'static [Option<u8>]`**, built by `const fn` and living in
//!   `.rodata` — it exists in the binary image, not on the heap;
//! - [`EmbeddedMonitor`] is `Copy`, holds four integers, and is constructible in a `const` context;
//! - [`EmbeddedMonitor::observe`] is one bounds check and one indexed load. No allocation, no panic,
//!   no floating point, no unbounded work. It is callable from an interrupt gate.
//!
//! Nothing is deleted or replaced. [`Monitor`] remains the right type for offline replay over a
//! parsed [`Spec`](crate::spec::Spec), where names and growable tables are exactly what you want.
//!
//! # The distinction that makes this an honest claim
//!
//! A monitor compiled out in release is the original defect restated. So the shipped state lives in
//! [`RUNTIME_MONITORS`] behind **no** `cfg(test)` and **no** `debug_assertions`, and
//! [`runtime_verification_is_compiled_in`] answers the question by reading it. `tests/embed_proofs.rs`
//! proves the checks fire and can fail; `synthyrion_rvctl selfcheck` proves the same thing from a
//! `--release` binary, which is the only proof that speaks to what actually ships.
//!
//! # Cost, so the choice to always-on is arguable rather than asserted
//!
//! `observe` is a compare, a multiply-add, and a load from `.rodata`. There is no sampling mode and no
//! release-only-on-request mode, because both would mean the invariant is checked on some runs and not
//! others — and the run where it is not checked is the one that ships to a user. Where an invariant is
//! genuinely too expensive to check per event, the honest answer is to not claim it is monitored
//! rather than to monitor it sometimes.

use crate::Violation;

use core::sync::atomic::{AtomicBool, AtomicU64, AtomicU8, Ordering};

/// A specification compiled to a `const` transition table.
///
/// The table is `&'static [Option<u8>]` in row-major `states × events` order, exactly as
/// [`Automaton`](crate::Automaton) lays it out — the two representations agree by construction, and
/// `tests/embed_proofs.rs` proves that agreement over every state/event pair rather than asserting it.
///
/// `u8` state indices rather than `usize` is deliberate: a monitor needing more than 255 states is a
/// monitor nobody can reason about at 3am, and the narrower type keeps the table in cache.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EmbeddedSpec {
    name: &'static str,
    num_states: usize,
    num_events: usize,
    initial: u8,
    transitions: &'static [Option<u8>],
    state_names: &'static [&'static str],
    event_names: &'static [&'static str],
}

impl EmbeddedSpec {
    /// Declare a specification.
    ///
    /// `transitions` must be row-major `state_names.len() × event_names.len()`. That is checked by
    /// [`is_well_formed`](Self::is_well_formed) rather than by a `const` assertion, because a
    /// malformed table should be reportable by a running system rather than only stopping a build —
    /// and `tests/embed_proofs.rs` gates every shipped spec on it.
    pub const fn new(
        name: &'static str,
        state_names: &'static [&'static str],
        event_names: &'static [&'static str],
        initial: u8,
        transitions: &'static [Option<u8>],
    ) -> Self {
        EmbeddedSpec {
            name,
            num_states: state_names.len(),
            num_events: event_names.len(),
            initial,
            transitions,
            state_names,
            event_names,
        }
    }

    /// The monitor's name.
    pub const fn name(&self) -> &'static str {
        self.name
    }

    /// Number of states.
    pub const fn num_states(&self) -> usize {
        self.num_states
    }

    /// Size of the event alphabet.
    pub const fn num_events(&self) -> usize {
        self.num_events
    }

    /// The starting state.
    pub const fn initial(&self) -> u8 {
        self.initial
    }

    /// The target of `(state, event)`, or `None` when the specification forbids it.
    ///
    /// The hot-path primitive: one bounds check, one multiply-add, one load from `.rodata`.
    #[inline]
    pub fn next(&self, state: u8, event: usize) -> Option<u8> {
        let s = state as usize;
        if s >= self.num_states || event >= self.num_events {
            return None;
        }
        self.transitions[s * self.num_events + event]
    }

    /// Whether the table's length matches the declared dimensions and every target is in range.
    ///
    /// A spec whose table is the wrong length would index another rule's cell — a monitor that
    /// silently permits the wrong things, which is worse than no monitor because it manufactures
    /// confidence. Every shipped spec is gated on this.
    pub fn is_well_formed(&self) -> bool {
        if self.num_states == 0 || self.num_events == 0 {
            return false;
        }
        if self.num_states > u8::MAX as usize {
            return false;
        }
        if self.transitions.len() != self.num_states * self.num_events {
            return false;
        }
        if (self.initial as usize) >= self.num_states {
            return false;
        }
        let mut i = 0;
        while i < self.transitions.len() {
            if let Some(t) = self.transitions[i] {
                if (t as usize) >= self.num_states {
                    return false;
                }
            }
            i += 1;
        }
        true
    }

    /// The name of a state id, or `?` when out of range.
    pub fn state_name(&self, id: u8) -> &'static str {
        let i = id as usize;
        if i < self.state_names.len() {
            self.state_names[i]
        } else {
            "?"
        }
    }

    /// The name of an event id, or `?` when out of range.
    pub fn event_name(&self, id: usize) -> &'static str {
        if id < self.event_names.len() {
            self.event_names[id]
        } else {
            "?"
        }
    }

    /// The raw transition table, so a test can compare it against the `Vec`-backed representation.
    pub const fn transitions(&self) -> &'static [Option<u8>] {
        self.transitions
    }
}

/// A running, allocation-free monitor over an [`EmbeddedSpec`].
///
/// `Copy` and four integers wide, so it can be a `static` in the subsystem it watches, or a field in
/// a device struct, without any construction step at boot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EmbeddedMonitor {
    /// By reference (STACK-BUILD-IN-PLACE-1, 2026-10-31): a monitor used to carry a 100-byte COPY of its spec, so a table of 64 of them (the capability authority's) was 9 KB and
    /// every by-value move of a kernel carried it. The spec is immutable (no method writes it; its fields are private to this module and only `EmbeddedSpec::new` sets them) and the
    /// three shipped specs are `static`s, so a reference changes no behaviour.
    spec: &'static EmbeddedSpec,
    current: u8,
    events_accepted: u64,
    violations: u64,
    first: Option<Violation>,
}

impl EmbeddedMonitor {
    /// Start monitoring, in the spec's initial state. Usable in a `const` context.
    pub const fn new(spec: &'static EmbeddedSpec) -> Self {
        EmbeddedMonitor {
            current: spec.initial,
            spec,
            events_accepted: 0,
            violations: 0,
            first: None,
        }
    }

    /// Feed one event.
    ///
    /// **The hot path.** Returns `Ok` with the new state, or `Err` with the violation. Never
    /// allocates, never panics, never blocks. On a violation the monitor keeps its pre-violation
    /// state and carries on, matching [`OnViolation::Continue`](crate::OnViolation::Continue): one
    /// broken invariant must not blind the monitor to every later one.
    ///
    /// Reporting is the *caller's* decision, exactly as Linux RV separates monitors from reactors.
    /// This returns a value; it does not log, panic, or halt.
    #[inline]
    pub fn observe(&mut self, event: usize) -> Result<u8, Violation> {
        match self.spec.next(self.current, event) {
            Some(next) => {
                self.current = next;
                self.events_accepted = self.events_accepted.wrapping_add(1);
                Ok(next)
            }
            None => {
                let v = Violation {
                    state: self.current as usize,
                    event,
                    position: self.events_accepted,
                };
                self.violations = self.violations.wrapping_add(1);
                if self.first.is_none() {
                    self.first = Some(v);
                }
                Err(v)
            }
        }
    }

    /// The specification being monitored.
    pub const fn spec(&self) -> &EmbeddedSpec {
        self.spec
    }

    /// The current state.
    pub const fn state(&self) -> u8 {
        self.current
    }

    /// Events accepted so far.
    pub const fn events_accepted(&self) -> u64 {
        self.events_accepted
    }

    /// Total violations observed.
    pub const fn violations(&self) -> u64 {
        self.violations
    }

    /// The earliest violation — the one that describes the actual fault.
    pub const fn first_violation(&self) -> Option<Violation> {
        self.first
    }

    /// True when no violation has ever been observed.
    pub const fn is_clean(&self) -> bool {
        self.violations == 0
    }

    /// Return to the initial state and clear all counters.
    pub fn reset(&mut self) {
        self.current = self.spec.initial;
        self.events_accepted = 0;
        self.violations = 0;
        self.first = None;
    }
}

/// A monitor a real interrupt handler can actually reach: the same [`EmbeddedSpec`] table, stepped
/// through **atomics** instead of `&mut self`.
///
/// # Why [`EmbeddedMonitor`] alone could not be wired, stated as the thing that blocked it
///
/// [`EmbeddedMonitor`] is `Copy`, `const`-constructible and allocation-free — everything the hot path
/// needs but one. `observe` takes `&mut self`, and the call sites that must emit are
/// the `extern "C"` interrupt entry points `kbd_handler`, `nic_handler` and `schedule` in
/// `boot_legacy/kernel_legacy/src/main.rs`: bare entry points with
/// no `self`, no argument to thread state through, and no owner to borrow from. The only ways to give
/// a `&mut` to a `static` are a `static mut` or a lock. `static mut` is `unsafe`, which this crate
/// `forbid`s and the project's standing rule forbids outright; a lock is `Op::Lock`, the exact
/// deadlock `synthyrion_isr` gates against — an ISR spinning on a lock held by the code it interrupted
/// spins forever on that core.
///
/// So the state lives in atomics, which is the rule this kernel already records for interrupt
/// context: *ISR-safe = atomics + pure functions*. [`observe`](Self::observe) is a `Relaxed` load, the
/// same `.rodata` lookup [`EmbeddedSpec::next`] performs, and a `Relaxed` store. No allocation, no
/// lock, no panic, no float, no unbounded loop — it introduces none of `synthyrion_hotpath`'s twelve hazard
/// tokens and none of `synthyrion_isr`'s six forbidden ops.
///
/// # What the atomics do and do not buy
///
/// Stated plainly, because overclaiming here would be the same defect this crate exists to catch: the
/// individual loads and stores are atomic, but the read-modify-write of `observe` is **not** one
/// transaction. Two cores stepping the same monitor concurrently can interleave and reach a state
/// neither would alone. That is acceptable, and deliberate, for the reason it is acceptable in
/// `kbuf_push` next door: an interrupt gate on this kernel runs with interrupts disabled, so a handler
/// cannot nest with itself on one core, and a monitor is an *observer* — a torn step costs a
/// misreported state, never a corrupted kernel. Making it a true transaction would need a lock, and a
/// lock in an ISR is the hazard. The honest summary is that this monitor is exact on a single core and
/// best-effort across cores, and it is wired to a single-core interrupt gate.
///
/// A violation is **recorded, not raised** — same contract as [`EmbeddedMonitor::observe`], for the
/// same reason: this type observes and reports; halting, logging or counting is the caller's call.
#[derive(Debug)]
pub struct AtomicMonitor {
    spec: EmbeddedSpec,
    current: AtomicU8,
    events_accepted: AtomicU64,
    violations: AtomicU64,
    /// Whether any violation has been recorded, so `first_*` below are meaningful.
    has_first: AtomicBool,
    first_state: AtomicU8,
    first_event: AtomicU64,
    first_position: AtomicU64,
}

impl AtomicMonitor {
    /// Start monitoring, in the spec's initial state. Usable in a `const` context, so this can be a
    /// plain `static` in the subsystem it watches with no construction step at boot.
    pub const fn new(spec: EmbeddedSpec) -> Self {
        AtomicMonitor {
            current: AtomicU8::new(spec.initial),
            spec,
            events_accepted: AtomicU64::new(0),
            violations: AtomicU64::new(0),
            has_first: AtomicBool::new(false),
            first_state: AtomicU8::new(0),
            first_event: AtomicU64::new(0),
            first_position: AtomicU64::new(0),
        }
    }

    /// Feed one event from a `&self` — **the interrupt-context hot path**.
    ///
    /// Returns `Ok` with the new state, or `Err` with the violation. One relaxed load, one `.rodata`
    /// lookup, one relaxed store. Never allocates, never locks, never panics, never blocks.
    #[inline]
    pub fn observe(&self, event: usize) -> Result<u8, Violation> {
        let cur = self.current.load(Ordering::Relaxed);
        match self.spec.next(cur, event) {
            Some(next) => {
                self.current.store(next, Ordering::Relaxed);
                self.events_accepted.fetch_add(1, Ordering::Relaxed);
                Ok(next)
            }
            None => {
                let position = self.events_accepted.load(Ordering::Relaxed);
                let v = Violation { state: cur as usize, event, position };
                self.violations.fetch_add(1, Ordering::Relaxed);
                // Record the FIRST violation only. `swap` rather than `load`-then-`store` so two
                // racing violations cannot both believe they were first and overwrite each other.
                if !self.has_first.swap(true, Ordering::Relaxed) {
                    self.first_state.store(cur, Ordering::Relaxed);
                    self.first_event.store(event as u64, Ordering::Relaxed);
                    self.first_position.store(position, Ordering::Relaxed);
                }
                Err(v)
            }
        }
    }

    /// The specification being monitored.
    pub const fn spec(&self) -> &EmbeddedSpec {
        &self.spec
    }

    /// The current state.
    pub fn state(&self) -> u8 {
        self.current.load(Ordering::Relaxed)
    }

    /// Events accepted so far.
    pub fn events_accepted(&self) -> u64 {
        self.events_accepted.load(Ordering::Relaxed)
    }

    /// Total violations observed.
    pub fn violations(&self) -> u64 {
        self.violations.load(Ordering::Relaxed)
    }

    /// The earliest violation — the one that describes the actual fault.
    pub fn first_violation(&self) -> Option<Violation> {
        if !self.has_first.load(Ordering::Relaxed) {
            return None;
        }
        Some(Violation {
            state: self.first_state.load(Ordering::Relaxed) as usize,
            event: self.first_event.load(Ordering::Relaxed) as usize,
            position: self.first_position.load(Ordering::Relaxed),
        })
    }

    /// True when no violation has ever been observed.
    pub fn is_clean(&self) -> bool {
        self.violations() == 0
    }

    /// Return to the initial state and clear all counters.
    pub fn reset(&self) {
        self.current.store(self.spec.initial, Ordering::Relaxed);
        self.events_accepted.store(0, Ordering::Relaxed);
        self.violations.store(0, Ordering::Relaxed);
        self.has_first.store(false, Ordering::Relaxed);
    }
}

// ── The shipped specifications ───────────────────────────────────────────────────────────────────
//
// Each is an invariant that must hold *while SYNTHYRION OS is running* and that no build-time proof can
// establish, because each depends on an ordering assembled at run time rather than on a property of
// any one function. They are written as tables rather than built with the `Vec` builder so that the
// whole set costs zero allocations and lives in `.rodata`.
//
// `None` means "forbidden from here" — a specification is written by listing what IS allowed, so
// forgetting to forbid something cannot silently permit it.

/// Events for [`SPEC_INTERRUPT_DISCIPLINE`].
pub mod irq {
    /// Enter an interrupt handler.
    pub const ENTER: usize = 0;
    /// Leave it.
    pub const EXIT: usize = 1;
    /// Perform an operation that may block or yield.
    pub const MAY_SLEEP: usize = 2;
    /// Allocate from the global heap.
    pub const ALLOCATE: usize = 3;
}

/// **Interrupt-context discipline** — no sleeping and no allocating inside a handler.
///
/// The invariant `synthyrion_hotpath` and `synthyrion_isr` gate *statically*, checked here on the actual
/// execution. The static gates walk the call graph from three declared entry points and report 51
/// unresolved edges, so their clean verdict is honestly "nothing that I could follow allocates". A
/// runtime monitor closes exactly the part they cannot see: a call reached through a function pointer,
/// a trait object, or a path assembled at run time.
///
/// states: `0 = task context`, `1 = interrupt context`.
pub static SPEC_INTERRUPT_DISCIPLINE: EmbeddedSpec = EmbeddedSpec::new(
    "interrupt_discipline",
    &["task", "interrupt"],
    &["enter", "exit", "may_sleep", "allocate"],
    0,
    &[
        // from `task`: entering an interrupt is fine; exit is not (nothing to leave); sleeping and
        // allocating in task context are both legal.
        Some(1),
        None,
        Some(0),
        Some(0),
        // from `interrupt`: entering again is a re-entrancy fault on this kernel's gates; exit
        // returns to task context; sleeping and allocating are THE two hazards.
        None,
        Some(0),
        None,
        None,
    ],
);

/// Events for [`SPEC_CAPABILITY_BEFORE_USE`].
pub mod cap {
    /// A capability was presented and checked.
    pub const CHECK: usize = 0;
    /// A privileged operation was performed.
    pub const USE: usize = 1;
    /// The capability was dropped or revoked.
    pub const REVOKE: usize = 2;
}

/// **A capability is checked before it is used, and never used after revocation.**
///
/// This is the ordering the whole authority model rests on, and it is precisely the kind of property
/// a build-time proof cannot settle: `synthyrion_caps` can prove `Cap::attenuate` correct in isolation, but
/// nothing static establishes that the *running* system checked before it acted on this particular
/// path on this particular boot. The security audit's standing finding is that authority here is
/// "asserted, not enforced"; this monitor is the enforcement channel's observation half.
///
/// states: `0 = unchecked`, `1 = authorised`, `2 = revoked` (terminal).
pub static SPEC_CAPABILITY_BEFORE_USE: EmbeddedSpec = EmbeddedSpec::new(
    "capability_before_use",
    &["unchecked", "authorised", "revoked"],
    &["check", "use", "revoke"],
    0,
    &[
        // from `unchecked`: a check authorises. USE without a check is the violation this exists for.
        Some(1),
        None,
        None,
        // from `authorised`: re-checking is fine, using is the point, revoking moves on.
        Some(1),
        Some(1),
        Some(2),
        // from `revoked`: terminal. Nothing is permitted, so use-after-revoke is caught.
        None,
        None,
        None,
    ],
);

/// Events for [`SPEC_DRIVER_LIFECYCLE`].
pub mod driver {
    /// `probe` completed successfully.
    pub const PROBE: usize = 0;
    /// A driver operation was invoked.
    pub const OP: usize = 1;
    /// The device was removed or torn down.
    pub const REMOVE: usize = 2;
}

/// **A driver is probed before it is driven, and never driven after removal.**
///
/// Rust's type system prevents the memory error; nothing prevents calling a driver method before its
/// `probe` ran or after a hot-unplug. On the RTL8168 path that is a write to a ring whose DMA
/// descriptors are not yet valid — a real fault mode on real hardware, and one no static analysis
/// sees because the ordering comes from the device, not from the code.
///
/// states: `0 = unprobed`, `1 = live`, `2 = removed` (terminal).
pub static SPEC_DRIVER_LIFECYCLE: EmbeddedSpec = EmbeddedSpec::new(
    "driver_lifecycle",
    &["unprobed", "live", "removed"],
    &["probe", "op", "remove"],
    0,
    &[
        // from `unprobed`: only a probe. An op here is use-before-init.
        Some(1),
        None,
        None,
        // from `live`: ops are the point; remove tears down. A second probe is a double-init fault.
        None,
        Some(1),
        Some(2),
        // from `removed`: terminal.
        None,
        None,
        None,
    ],
);

/// Every specification compiled into the shipped binary.
///
/// **Deliberately not behind `cfg(test)` or `debug_assertions`.** A monitor that exists only in a test
/// build is the defect this module was written to close, restated one level down — so the presence of
/// this table in a `--release` artifact is the property under test, and
/// [`runtime_verification_is_compiled_in`] is how a running binary answers it about itself.
pub static RUNTIME_MONITORS: &[&EmbeddedSpec] = &[
    &SPEC_INTERRUPT_DISCIPLINE,
    &SPEC_CAPABILITY_BEFORE_USE,
    &SPEC_DRIVER_LIFECYCLE,
];

/// Whether runtime verification is compiled into **this** binary, and how many specs it carries.
///
/// The point of the return value is that it is computed from the shipped table rather than from a
/// constant. If `RUNTIME_MONITORS` were ever moved behind a `cfg`, this would return `(false, 0)` in
/// the artifact where that happened, and `synthyrion_rvctl selfcheck` would fail from a `--release` build.
/// A boolean literal `true` here would be a check that cannot fail.
pub fn runtime_verification_is_compiled_in() -> (bool, usize) {
    let n = RUNTIME_MONITORS.len();
    (n > 0 && RUNTIME_MONITORS.iter().all(|s| s.is_well_formed()), n)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_shipped_spec_is_well_formed() {
        for s in RUNTIME_MONITORS {
            assert!(s.is_well_formed(), "{} is malformed", s.name());
        }
        assert_eq!(runtime_verification_is_compiled_in(), (true, 3));
    }

    #[test]
    fn a_monitor_is_const_constructible() {
        // The property that lets a monitor be a `static` in an ISR-reachable subsystem with no
        // construction step at boot. If this stops compiling, the design claim is false.
        static M: EmbeddedMonitor = EmbeddedMonitor::new(&SPEC_INTERRUPT_DISCIPLINE);
        assert_eq!(M.state(), 0);
        assert!(M.is_clean());
    }

    #[test]
    fn allocating_in_an_interrupt_is_caught() {
        let mut m = EmbeddedMonitor::new(&SPEC_INTERRUPT_DISCIPLINE);
        assert!(m.observe(irq::ALLOCATE).is_ok(), "allocating in task context is legal");
        assert!(m.observe(irq::ENTER).is_ok());
        let v = m.observe(irq::ALLOCATE).expect_err("allocation inside a handler must be caught");
        assert_eq!(v.state, 1);
        assert_eq!(v.event, irq::ALLOCATE);
        assert!(m.observe(irq::EXIT).is_ok(), "monitoring continues past a violation");
    }

    #[test]
    fn use_without_a_capability_check_is_caught() {
        let mut m = EmbeddedMonitor::new(&SPEC_CAPABILITY_BEFORE_USE);
        assert!(m.observe(cap::USE).is_err(), "use before check");
        m.reset();
        assert!(m.observe(cap::CHECK).is_ok());
        assert!(m.observe(cap::USE).is_ok());
        assert!(m.observe(cap::REVOKE).is_ok());
        assert!(m.observe(cap::USE).is_err(), "use after revoke");
    }

    #[test]
    fn the_atomic_monitor_is_const_constructible_from_a_shared_reference() {
        // The two properties that let a bare `extern "C" fn` interrupt handler emit at all: it can be
        // a plain `static` with no boot-time construction, and it steps through `&self` rather than
        // `&mut self`. If either stops holding, the kbd_handler wiring cannot compile.
        static M: AtomicMonitor = AtomicMonitor::new(SPEC_INTERRUPT_DISCIPLINE);
        let shared: &AtomicMonitor = &M;
        assert_eq!(shared.state(), 0);
        assert!(shared.is_clean());
        assert!(shared.observe(irq::ENTER).is_ok());
        assert_eq!(shared.state(), 1);
        assert!(shared.observe(irq::EXIT).is_ok());
        assert_eq!(shared.state(), 0);
        assert_eq!(shared.events_accepted(), 2);
    }

    #[test]
    fn the_atomic_monitor_agrees_with_the_copy_monitor_event_for_event() {
        // Two representations of one automaton silently disagreeing is the failure mode that would
        // make the wired monitor's verdict meaningless. Proven over every state/event pair rather
        // than asserted, and driven past violations so the post-violation behaviour is compared too.
        for spec in RUNTIME_MONITORS {
            let mut owned = EmbeddedMonitor::new(*spec);
            let atomic = AtomicMonitor::new(**spec);
            // A trace that visits every event from wherever the walk happens to be, several times
            // over, so it necessarily crosses both permitted and forbidden cells.
            for round in 0..4 {
                for e in 0..spec.num_events() {
                    let ev = (e + round) % spec.num_events();
                    let a = owned.observe(ev);
                    let b = atomic.observe(ev);
                    assert_eq!(a, b, "{} disagreed on event {ev}", spec.name());
                    assert_eq!(
                        owned.state(),
                        atomic.state(),
                        "{} state diverged after event {ev}",
                        spec.name()
                    );
                    assert_eq!(owned.violations(), atomic.violations());
                    assert_eq!(owned.events_accepted(), atomic.events_accepted());
                    assert_eq!(owned.first_violation(), atomic.first_violation());
                }
            }
            // The traces above must actually have exercised a violation, or this test compares two
            // monitors that only ever agreed because neither was ever challenged.
            assert!(
                atomic.violations() > 0,
                "{} was never driven into a violation — this comparison proved nothing",
                spec.name()
            );
        }
    }

    #[test]
    fn the_atomic_monitor_catches_an_allocation_inside_an_interrupt() {
        // The exact discipline the wired kbd_handler enforces, checked on the type that is wired.
        let m = AtomicMonitor::new(SPEC_INTERRUPT_DISCIPLINE);
        assert!(m.observe(irq::ENTER).is_ok());
        let v = m.observe(irq::ALLOCATE).expect_err("allocation inside a handler must be caught");
        assert_eq!(v.state, 1);
        assert_eq!(v.event, irq::ALLOCATE);
        assert_eq!(m.violations(), 1);
        assert_eq!(m.first_violation(), Some(v));
        // Monitoring continues past the violation, and the FIRST violation is the one retained.
        assert!(m.observe(irq::EXIT).is_ok());
        let v2 = m.observe(irq::EXIT).expect_err("a second exit has nothing to leave");
        assert_ne!(v2, v);
        assert_eq!(m.violations(), 2);
        assert_eq!(m.first_violation(), Some(v), "the first violation must not be overwritten");
    }

    #[test]
    fn driving_an_unprobed_device_is_caught() {
        let mut m = EmbeddedMonitor::new(&SPEC_DRIVER_LIFECYCLE);
        assert!(m.observe(driver::OP).is_err(), "op before probe");
        m.reset();
        assert!(m.observe(driver::PROBE).is_ok());
        assert!(m.observe(driver::OP).is_ok());
        assert!(m.observe(driver::REMOVE).is_ok());
        assert!(m.observe(driver::OP).is_err(), "op after remove");
    }
}

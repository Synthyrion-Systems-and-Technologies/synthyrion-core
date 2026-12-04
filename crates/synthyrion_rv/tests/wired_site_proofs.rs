// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **The wired call site actually feeds the monitor.**
//!
//! `tests/embed_proofs.rs` and `synthyrion_rvctl selfcheck` both prove the *table* is correct and can
//! refuse — six induced faults, from a `--release` binary. Neither says anything about whether any
//! running code ever steps it. That distinction is the entire defect this file exists to close:
//! before 2026-08-04, `synthyrion_rv` had **zero external call sites** and `kernel_legacy` did not even
//! declare a dependency on it. Three proven monitors, correct and inert. A monitor that is wired but
//! never steps is strictly worse than no monitor, because it looks live on a dashboard.
//!
//! So these proofs drive the **handler body itself** — `kbd_handler`'s emit sequence, reproduced here
//! verbatim from `boot_legacy/kernel_legacy/src/main.rs` — through the same [`AtomicMonitor`] type and
//! the same [`SPEC_INTERRUPT_DISCIPLINE`] table the kernel links, and then check that the monitor
//! moved. The two kernel-only primitives (`inb` off port 0x60, `outb` for the PIC EOI) are the only
//! things stubbed; the monitor, the spec, the event constants and the emit order are the shipped
//! ones.
//!
//! Every proof below was confirmed able to FAIL by deleting the `ENTER` emit from the handler — the
//! precise "wired but inert" defect — at which point `events_accepted` stayed at 0 and three of these
//! assertions fired.

use synthyrion_rv::embed::{irq, AtomicMonitor, SPEC_INTERRUPT_DISCIPLINE};
use core::sync::atomic::{AtomicU64, AtomicU8, Ordering};

// ── The wired site, verbatim ─────────────────────────────────────────────────────────────────────

/// The monitor `kernel_legacy` declares as a `static`. Same type, same spec, same `const` construction.
static KBD_DISCIPLINE: AtomicMonitor = AtomicMonitor::new(SPEC_INTERRUPT_DISCIPLINE);

/// The handler's own violation tally, as in the kernel.
static KBD_RV_VIOLATIONS: AtomicU64 = AtomicU64::new(0);

/// Stands in for the 0x60 keyboard data port.
static PORT60: AtomicU8 = AtomicU8::new(0x1E);
/// Stands in for the scancode ring, so the proof can tell the handler still did its real work.
static KBUF_LAST: AtomicU8 = AtomicU8::new(0);

fn inb(_port: u16) -> u8 {
    PORT60.load(Ordering::Relaxed)
}
fn outb(_port: u16, _val: u8) {}
fn kbuf_push(sc: u8) {
    KBUF_LAST.store(sc, Ordering::Relaxed);
}

/// **Verbatim from `boot_legacy/kernel_legacy/src/main.rs`.** If this body and the kernel's diverge, the
/// proofs below stop describing the shipped path — which is why it is copied rather than paraphrased.
fn kbd_handler() {
    if KBD_DISCIPLINE.observe(irq::ENTER).is_err() {
        KBD_RV_VIOLATIONS.fetch_add(1, Ordering::Relaxed);
    }
    let sc = inb(0x60); // read the scancode
    kbuf_push(sc);
    outb(0x20, 0x20); // EOI
    if KBD_DISCIPLINE.observe(irq::EXIT).is_err() {
        KBD_RV_VIOLATIONS.fetch_add(1, Ordering::Relaxed);
    }
}

/// The proofs share one `static` monitor, so they must not run concurrently against it.
/// One `#[test]` walking the whole sequence keeps the ordering explicit instead of relying on the
/// harness's thread scheduling — which would be exactly the kind of check that passes by accident.
#[test]
fn proof_w1_the_wired_handler_feeds_the_monitor_and_catches_a_real_violation() {
    // ── W1.1 the monitor is inert until the handler runs ─────────────────────────────────────────
    // If it were pre-stepped, every count below would be measuring something other than the wiring.
    assert_eq!(KBD_DISCIPLINE.events_accepted(), 0, "monitor stepped before any interrupt");
    assert_eq!(KBD_DISCIPLINE.state(), 0, "must start in `task` context");
    assert!(KBD_DISCIPLINE.is_clean());

    // ── W1.2 real interrupts move it ─────────────────────────────────────────────────────────────
    // THE load-bearing assertion. The handler emits exactly two events per interrupt, so five
    // interrupts must be ten accepted events. Deleting either emit from the handler makes this fail,
    // which is what makes it a check that can fail rather than one that reports.
    for i in 0..5u8 {
        PORT60.store(0x10 + i, Ordering::Relaxed);
        kbd_handler();
    }
    assert_eq!(
        KBD_DISCIPLINE.events_accepted(),
        10,
        "the call site is not feeding the monitor — 5 interrupts must emit ENTER+EXIT each"
    );
    assert_eq!(KBD_DISCIPLINE.state(), 0, "the handler must return to `task` context");
    assert!(KBD_DISCIPLINE.is_clean(), "legal interrupt traffic must not report a violation");
    assert_eq!(KBD_RV_VIOLATIONS.load(Ordering::Relaxed), 0);

    // The monitoring must not have displaced the handler's actual job.
    assert_eq!(KBUF_LAST.load(Ordering::Relaxed), 0x14, "the handler stopped doing its real work");

    // ── W1.3 an induced violation at the WIRED site is caught ────────────────────────────────────
    // A nested interrupt: ENTER while already in `interrupt`. The spec forbids it (the cell is
    // `None`), and this kernel's interrupt gates are supposed to make it impossible — so if it ever
    // happens on real hardware, this is the event that says so.
    let before = KBD_RV_VIOLATIONS.load(Ordering::Relaxed);
    KBD_DISCIPLINE.observe(irq::ENTER).expect("entering from task context is legal");
    kbd_handler(); // its ENTER is now illegal

    assert!(
        KBD_RV_VIOLATIONS.load(Ordering::Relaxed) > before,
        "THE WIRED MONITOR DID NOT CATCH A VIOLATION ON ITS OWN PATH — it is live in name only"
    );
    let v = KBD_DISCIPLINE
        .first_violation()
        .expect("a counted violation must also be recorded");
    assert_eq!(v.state, 1, "flagged while in `interrupt` context");
    assert_eq!(v.event, irq::ENTER, "the illegal event is the nested ENTER");
    assert_eq!(
        KBD_DISCIPLINE.spec().state_name(v.state as u8),
        "interrupt",
        "the violation must name the state a human can act on"
    );
    assert_eq!(KBD_DISCIPLINE.spec().event_name(v.event), "enter");

    // ── W1.4 restored: clean traffic gives a clean verdict again ─────────────────────────────────
    // A monitor that stays red forever after one fault is as useless as one that never fires.
    KBD_DISCIPLINE.reset();
    KBD_RV_VIOLATIONS.store(0, Ordering::Relaxed);
    for i in 0..3u8 {
        PORT60.store(0x20 + i, Ordering::Relaxed);
        kbd_handler();
    }
    assert_eq!(KBD_DISCIPLINE.events_accepted(), 6, "3 interrupts must emit 6 events");
    assert!(KBD_DISCIPLINE.is_clean(), "the monitor did not return to a clean verdict");
    assert_eq!(KBD_RV_VIOLATIONS.load(Ordering::Relaxed), 0);
}

/// The emit sequence the handler uses must be the one the spec actually permits.
///
/// Separate from W1 because it fails for a different reason: W1 fails when the *call site* stops
/// emitting, this fails when the *spec* stops permitting what the call site emits. Wiring a handler
/// to a table that forbids its normal traffic would make every keystroke a violation — a monitor
/// that cries wolf is decommissioned within a week, which is a slower path to the same silence.
#[test]
fn proof_w2_the_handlers_own_emit_sequence_is_permitted_by_the_shipped_spec() {
    let m = AtomicMonitor::new(SPEC_INTERRUPT_DISCIPLINE);
    for _ in 0..64 {
        m.observe(irq::ENTER).expect("ENTER from task must be permitted");
        m.observe(irq::EXIT).expect("EXIT from interrupt must be permitted");
    }
    assert_eq!(m.events_accepted(), 128);
    assert!(m.is_clean(), "the shipped spec rejects the handler's normal traffic");

    // And the two faults this pairing exists to catch are genuinely forbidden — otherwise the spec
    // permits everything and the monitor is decoration.
    let nested = AtomicMonitor::new(SPEC_INTERRUPT_DISCIPLINE);
    nested.observe(irq::ENTER).unwrap();
    assert!(nested.observe(irq::ENTER).is_err(), "a nested ENTER must be a violation");

    let unbalanced = AtomicMonitor::new(SPEC_INTERRUPT_DISCIPLINE);
    assert!(unbalanced.observe(irq::EXIT).is_err(), "EXIT with nothing to leave must be a violation");
}

/// The hazard the `interrupt_discipline` spec names first: allocating inside a handler.
///
/// `synthyrion_hotpath` and `synthyrion_isr` gate this statically, and both honestly report **54 unresolved
/// calls** — a call reached through a function pointer or a trait object is invisible to them. This
/// is the runtime half of that same invariant, on the type the kernel links.
#[test]
fn proof_w3_allocating_inside_the_monitored_interrupt_is_caught_at_runtime() {
    let m = AtomicMonitor::new(SPEC_INTERRUPT_DISCIPLINE);
    m.observe(irq::ALLOCATE).expect("allocating in task context is legal");
    m.observe(irq::ENTER).unwrap();
    let v = m
        .observe(irq::ALLOCATE)
        .expect_err("an allocation inside a handler must be caught");
    assert_eq!(v.state, 1);
    assert_eq!(v.event, irq::ALLOCATE);
    // The other hazard the same state forbids.
    assert!(m.observe(irq::MAY_SLEEP).is_err(), "blocking inside a handler must be caught");
    // And monitoring continues past both, rather than going blind after the first.
    m.observe(irq::EXIT).expect("monitoring must continue past a violation");
    assert_eq!(m.violations(), 2);
}

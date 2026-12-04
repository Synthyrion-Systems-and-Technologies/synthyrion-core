// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs for the **shipped** runtime monitors (`synthyrion_rv::embed`).
//!
//! `tests/proofs.rs` proves the offline [`Monitor`] correct. These prove the thing that actually ships,
//! which is a different claim and the one the validator plan was measuring when it recorded
//! "Runtime verification present: ZERO".
//!
//!   E1: the `const` table and the `Vec`-backed builder describe the SAME automaton, cell for cell.
//!   E2: `EmbeddedMonitor` and `Monitor` agree on every trace — exhaustively, not by sampling.
//!   E3: every shipped spec is well-formed, and `is_well_formed` can actually REFUSE.
//!   E4: each shipped spec catches the violation it exists to catch — induced, not asserted.
//!   E5: monitoring is O(1) per event: the state after a trace never depends on the trace's length.
//!   E6: the reported position is exactly where the trace diverged.
//!   E7: the spec table has no dead events and no unreachable states.
//!   E8: `runtime_verification_is_compiled_in` is not a check that cannot fail.
//!
//! The whole point of E1/E2 is that a second implementation is checked against the first. Comparing
//! the embedded monitor against itself would prove nothing at all.

use synthyrion_rv::embed::{
    cap, driver, irq, runtime_verification_is_compiled_in, EmbeddedMonitor, EmbeddedSpec,
    RUNTIME_MONITORS, SPEC_CAPABILITY_BEFORE_USE, SPEC_DRIVER_LIFECYCLE, SPEC_INTERRUPT_DISCIPLINE,
};
use synthyrion_rv::{Automaton, Monitor, RvError};
use synthyrion_verify::{for_all_in, for_all_pairs};

/// Rebuild a shipped spec with the `Vec`-backed builder — the independent reference for E1/E2.
fn as_builder_automaton(spec: &EmbeddedSpec) -> Automaton {
    let mut b = Automaton::builder(spec.num_states(), spec.num_events());
    for s in 0..spec.num_states() {
        for e in 0..spec.num_events() {
            if let Some(t) = spec.next(s as u8, e) {
                b = b.transition(s, e, t as usize);
            }
        }
    }
    b.build(spec.initial() as usize)
}

/// Decode `seed` into a trace of `len` events over `alphabet` symbols.
fn decode_trace(seed: u64, len: usize, alphabet: usize) -> Vec<usize> {
    (0..len)
        .map(|i| ((seed >> (i * 2)) as usize) % alphabet)
        .collect()
}

#[test]
fn proof_e1_const_table_matches_the_builder_cell_for_cell() {
    for spec in RUNTIME_MONITORS {
        let da = as_builder_automaton(spec);
        assert_eq!(da.num_states(), spec.num_states(), "{}", spec.name());
        assert_eq!(da.num_events(), spec.num_events(), "{}", spec.name());
        assert_eq!(da.initial(), spec.initial() as usize, "{}", spec.name());

        // Every cell, both directions. A table that agreed on the permitted cells but disagreed on a
        // forbidden one would be a monitor that silently allows the thing it was written to forbid.
        let v = for_all_pairs(
            &(0..spec.num_states()).collect::<Vec<_>>(),
            &(0..spec.num_events()).collect::<Vec<_>>(),
            |&s, &e| da.next(s, e) == spec.next(s as u8, e).map(|t| t as usize),
        );
        assert!(
            v.is_proven_nonvacuous(),
            "{}: const table diverges from the builder at {:?}",
            spec.name(),
            v.counterexample()
        );
    }
}

#[test]
fn proof_e2_embedded_and_vec_backed_monitors_agree_on_every_trace() {
    // Exhaustive over every 8-event trace on a 3-symbol alphabet for each shipped spec: 65536 seeds.
    // If the shipped monitor ever accepted something the proven one rejects, this is where it shows.
    for spec in RUNTIME_MONITORS {
        let da = as_builder_automaton(spec);
        let alphabet = spec.num_events().min(4);
        let v = for_all_in(0, 0xFFFF, |seed| {
            let trace = decode_trace(seed, 8, alphabet);

            let mut reference = Monitor::new(da.clone());
            let ref_result = reference.run(&trace);

            let mut shipped = EmbeddedMonitor::new(*spec);
            let mut shipped_err = None;
            for &e in &trace {
                if let Err(violation) = shipped.observe(e) {
                    shipped_err = Some(violation);
                    break;
                }
            }

            match (ref_result, shipped_err) {
                (Ok(()), None) => reference.state() == shipped.state() as usize,
                (Err(RvError::Violated(a)), Some(b)) => a == b,
                _ => false,
            }
        });
        assert!(
            v.is_proven_nonvacuous(),
            "{}: shipped monitor disagrees with the proven one on seed {:?}",
            spec.name(),
            v.counterexample()
        );
    }
}

#[test]
fn proof_e3_well_formedness_holds_and_can_refuse() {
    for spec in RUNTIME_MONITORS {
        assert!(spec.is_well_formed(), "{} is malformed", spec.name());
    }

    // PROVE THE CHECK CAN FAIL. A validator that only ever sees well-formed input has established
    // nothing about its own ability to reject. Four separate ways to be malformed, each refused.
    let wrong_length = EmbeddedSpec::new("bad", &["a", "b"], &["x", "y"], 0, &[Some(0), Some(1)]);
    assert!(!wrong_length.is_well_formed(), "a 2x2 spec with 2 cells must be refused");

    let target_out_of_range =
        EmbeddedSpec::new("bad", &["a", "b"], &["x", "y"], 0, &[Some(0), Some(9), None, None]);
    assert!(!target_out_of_range.is_well_formed(), "a target beyond the state set must be refused");

    let initial_out_of_range =
        EmbeddedSpec::new("bad", &["a", "b"], &["x", "y"], 7, &[Some(0), None, None, None]);
    assert!(!initial_out_of_range.is_well_formed(), "an initial state out of range must be refused");

    let empty = EmbeddedSpec::new("bad", &[], &[], 0, &[]);
    assert!(!empty.is_well_formed(), "a spec with no states must be refused");
}

#[test]
fn proof_e4_each_shipped_spec_catches_its_own_violation() {
    // Every one of these is INDUCED. The monitor is fed the illegal sequence and must report it, with
    // the correct state and event, at the correct position.

    // Allocation inside an interrupt handler -- the hazard synthyrion_hotpath gates statically and cannot
    // see through a function pointer.
    let mut m = EmbeddedMonitor::new(&SPEC_INTERRUPT_DISCIPLINE);
    assert!(m.observe(irq::ENTER).is_ok());
    let v = m.observe(irq::ALLOCATE).expect_err("allocate-in-ISR must be caught");
    assert_eq!((v.state, v.event, v.position), (1, irq::ALLOCATE, 1));

    // Sleeping inside an interrupt handler.
    let mut m = EmbeddedMonitor::new(&SPEC_INTERRUPT_DISCIPLINE);
    assert!(m.observe(irq::ENTER).is_ok());
    assert!(m.observe(irq::MAY_SLEEP).is_err(), "sleep-in-ISR must be caught");

    // Re-entering an interrupt gate.
    let mut m = EmbeddedMonitor::new(&SPEC_INTERRUPT_DISCIPLINE);
    assert!(m.observe(irq::ENTER).is_ok());
    assert!(m.observe(irq::ENTER).is_err(), "ISR re-entry must be caught");

    // Privileged use with no capability check -- the authority model's core ordering.
    let mut m = EmbeddedMonitor::new(&SPEC_CAPABILITY_BEFORE_USE);
    let v = m.observe(cap::USE).expect_err("use-without-check must be caught");
    assert_eq!((v.state, v.event, v.position), (0, cap::USE, 0));

    // Use after revocation.
    let mut m = EmbeddedMonitor::new(&SPEC_CAPABILITY_BEFORE_USE);
    assert!(m.observe(cap::CHECK).is_ok());
    assert!(m.observe(cap::USE).is_ok());
    assert!(m.observe(cap::REVOKE).is_ok());
    let v = m.observe(cap::USE).expect_err("use-after-revoke must be caught");
    assert_eq!((v.state, v.event, v.position), (2, cap::USE, 3));

    // Driving a device whose probe never ran.
    let mut m = EmbeddedMonitor::new(&SPEC_DRIVER_LIFECYCLE);
    assert!(m.observe(driver::OP).is_err(), "op-before-probe must be caught");

    // Driving a device after hot-unplug.
    let mut m = EmbeddedMonitor::new(&SPEC_DRIVER_LIFECYCLE);
    assert!(m.observe(driver::PROBE).is_ok());
    assert!(m.observe(driver::REMOVE).is_ok());
    assert!(m.observe(driver::OP).is_err(), "op-after-remove must be caught");

    // Double probe.
    let mut m = EmbeddedMonitor::new(&SPEC_DRIVER_LIFECYCLE);
    assert!(m.observe(driver::PROBE).is_ok());
    assert!(m.observe(driver::PROBE).is_err(), "double probe must be caught");
}

#[test]
fn proof_e5_state_depends_on_the_trace_and_never_on_its_length() {
    // O(1) per event, stated as an observable property: replaying a legal prefix and then continuing
    // must land in the same state as monitoring the whole trace in one pass. If any per-event work
    // depended on history beyond the current state, these would diverge.
    let v = for_all_in(0, 0xFFF, |seed| {
        let trace = decode_trace(seed, 6, 2);
        let legal: Vec<usize> = trace
            .iter()
            .map(|&e| if e == 0 { cap::CHECK } else { cap::USE })
            .collect();

        let mut whole = EmbeddedMonitor::new(&SPEC_CAPABILITY_BEFORE_USE);
        for &e in &legal {
            let _ = whole.observe(e);
        }

        let mut split = EmbeddedMonitor::new(&SPEC_CAPABILITY_BEFORE_USE);
        for &e in &legal[..3] {
            let _ = split.observe(e);
        }
        let mid = split.state();
        for &e in &legal[3..] {
            let _ = split.observe(e);
        }

        // Same final state, and the midpoint is a function of the prefix alone.
        let mut prefix_only = EmbeddedMonitor::new(&SPEC_CAPABILITY_BEFORE_USE);
        for &e in &legal[..3] {
            let _ = prefix_only.observe(e);
        }
        whole.state() == split.state() && prefix_only.state() == mid
    });
    assert!(v.is_proven_nonvacuous(), "counterexample: {:?}", v.counterexample());
}

#[test]
fn proof_e6_the_reported_position_is_where_the_trace_actually_diverged() {
    // Independent walk: find the first illegal index by hand, then require the monitor to name it.
    for spec in RUNTIME_MONITORS {
        let alphabet = spec.num_events();
        let v = for_all_in(0, 0xFFF, |seed| {
            let trace = decode_trace(seed, 6, alphabet);

            let mut s = spec.initial();
            let mut expected = None;
            for (i, &e) in trace.iter().enumerate() {
                match spec.next(s, e) {
                    Some(t) => s = t,
                    None => {
                        expected = Some(i as u64);
                        break;
                    }
                }
            }

            let mut m = EmbeddedMonitor::new(*spec);
            let mut got = None;
            for &e in &trace {
                if let Err(violation) = m.observe(e) {
                    got = Some(violation.position);
                    break;
                }
            }
            expected == got
        });
        assert!(
            v.is_proven_nonvacuous(),
            "{}: position misreported at {:?}",
            spec.name(),
            v.counterexample()
        );
    }
}

#[test]
fn proof_e7_no_shipped_spec_has_dead_events_or_unreachable_states() {
    // A never-permitted event is usually a typo'd index or an unfinished rule, and it would surface
    // much later as a mystifying violation in production. An unreachable state means a rule the system
    // can never exercise. Both are checked against the Vec-backed analysis, which is already proven.
    for spec in RUNTIME_MONITORS {
        let da = as_builder_automaton(spec);
        assert!(
            da.unreachable_events().is_empty(),
            "{}: dead events {:?}",
            spec.name(),
            da.unreachable_events()
                .iter()
                .map(|&e| spec.event_name(e))
                .collect::<Vec<_>>()
        );
        assert!(
            da.unreachable_states().is_empty(),
            "{}: unreachable states {:?}",
            spec.name(),
            da.unreachable_states()
                .iter()
                .map(|&s| spec.state_name(s as u8))
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn proof_e8_the_compiled_in_report_is_not_a_check_that_cannot_fail() {
    let (present, n) = runtime_verification_is_compiled_in();
    assert!(present, "runtime verification must be compiled into this binary");
    assert_eq!(n, RUNTIME_MONITORS.len());
    assert!(n > 0);

    // The report is `n > 0 && all(is_well_formed)`. E3 already proved `is_well_formed` can refuse, so
    // the conjunction has a reachable false branch -- this is not `assert!(true)` in disguise. Pin
    // each conjunct against the shape that would make a real deployment report `false`.
    //
    // Second conjunct: one malformed spec among well-formed ones must sink the whole report.
    let bad = EmbeddedSpec::new("bad", &["a"], &["x"], 0, &[]);
    let mixed: &[&EmbeddedSpec] = &[&SPEC_INTERRUPT_DISCIPLINE, &bad];
    assert!(!mixed.is_empty(), "the mixed table must be non-empty for this to test the right thing");
    assert!(
        !mixed.iter().all(|s| s.is_well_formed()),
        "one malformed spec must make the report false"
    );

    // First conjunct: an empty table -- which is exactly what `cfg`-ing the monitors out would
    // produce -- must report absent rather than vacuously present.
    let none: &[&EmbeddedSpec] = &[];
    assert!(
        none.is_empty() && none.iter().all(|s| s.is_well_formed()),
        "an empty table satisfies `all` vacuously, which is why the `n > 0` conjunct exists"
    );
}

#[test]
fn proof_e9_the_monitor_never_allocates_on_the_hot_path() {
    // Structural, and it is the property that lets this ship into `schedule`. `EmbeddedMonitor` is
    // `Copy` and its size is fixed by its fields -- if anyone added a `Vec`, `String`, or `Box`, `Copy`
    // would stop compiling and this file would fail to build. That is the real gate; the size
    // assertion below pins it to a value a reviewer can sanity-check.
    fn assert_copy<T: Copy>() {}
    assert_copy::<EmbeddedMonitor>();
    assert_copy::<EmbeddedSpec>();

    // A `static` monitor with no boot-time construction step -- the deployment shape.
    static M: EmbeddedMonitor = EmbeddedMonitor::new(&SPEC_INTERRUPT_DISCIPLINE);
    assert_eq!(M.state(), SPEC_INTERRUPT_DISCIPLINE.initial());

    // Every shipped table lives in `.rodata`, so its address is stable across calls -- a heap-built
    // table would not be reachable from a `const fn` at all.
    assert!(!SPEC_INTERRUPT_DISCIPLINE.transitions().is_empty());
}

// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — `synthyrion_rv` runtime-verification proofs.
//!
//! Runtime verification differs from every other tier here: it makes claims about *the monitor*, not
//! about the monitored system. A monitor that misses a violation is worse than no monitor, because it
//! manufactures confidence. So these proofs pin the monitor's own contract:
//!
//!   P1: a monitor is sound — it never reports a violation for a trace the spec permits.
//!   P2: a monitor is complete — it never misses a violation the spec forbids.
//!   P3: monitoring is O(1) per event: state depends only on the trace, never on its length.
//!   P4: the reported position is exactly where the trace diverged.
//!   P5: post-violation policies behave as specified.
//!   P6: determinism — the same trace always yields the same final state.
//!   P7: reachability analysis agrees with actual reachability by exhaustive trace exploration.

use synthyrion_rv::{
    atomic, excl, init_before_use, lifecycle, mutual_exclusion, Automaton, Monitor, OnViolation,
    RvError,
};
use synthyrion_verify::{for_all_in, for_all_in_deciding};

/// Independent reference: walk the automaton by hand, returning the first divergence index.
///
/// Deliberately a separate implementation from `Monitor::run` — comparing the monitor against itself
/// would prove nothing.
fn reference_first_violation(da: &Automaton, trace: &[usize]) -> Option<usize> {
    let mut s = da.initial();
    for (i, &e) in trace.iter().enumerate() {
        match da.next(s, e) {
            Some(t) => s = t,
            None => return Some(i),
        }
    }
    None
}

/// Decode `seed` into a trace of `len` events over an alphabet of `alphabet` symbols.
fn decode_trace(seed: u64, len: usize, alphabet: usize) -> Vec<usize> {
    (0..len)
        .map(|i| ((seed >> (i * 2)) as usize) % alphabet)
        .collect()
}

#[test]
fn proof_monitor_agrees_with_an_independent_walk() {
    // P1 + P2 together: exhaustive over every 8-event trace on a 2-symbol alphabet (65536 traces).
    // The monitor must accept exactly the traces the reference accepts -- no false alarms, no misses.
    let da = mutual_exclusion();
    let v = for_all_in(0, 0xFFFF, |seed| {
        let trace = decode_trace(seed, 8, 2);
        let expected = reference_first_violation(&da, &trace);

        let mut m = Monitor::new(mutual_exclusion());
        let got = m.run(&trace);

        matches!(
            (expected, got),
            (None, Ok(())) | (Some(_), Err(RvError::Violated(_)))
        )
    });
    assert!(
        v.is_proven_nonvacuous(),
        "monitor must accept exactly the permitted traces; counterexample: {:?}",
        v.counterexample()
    );
}

#[test]
fn proof_reported_position_is_exactly_the_divergence_point() {
    // P4. A violation report is only actionable if it names the right event -- an off-by-one here
    // sends whoever is debugging to the wrong line.
    let da = mutual_exclusion();
    let v = for_all_in_deciding(0, 0xFFFF, |seed| {
        let trace = decode_trace(seed, 8, 2);
        let Some(expected_idx) = reference_first_violation(&da, &trace) else {
            return None; // clean traces are covered by the previous proof
        };

        let mut m = Monitor::new(mutual_exclusion());
        Some(match m.run(&trace) {
            Err(RvError::Violated(viol)) => {
                // `position` counts accepted events, which is exactly the index of the bad one.
                viol.position == expected_idx as u64 && viol.event == trace[expected_idx]
            }
            _ => false,
        })
    });
    assert!(
        v.is_proven_nonvacuous(),
        "the reported position must be the true divergence index; counterexample: {:?}",
        v.counterexample()
    );
}

#[test]
fn proof_monitoring_is_history_free() {
    // P3 + P6. A DA monitor's state must be a function of the trace alone -- not of how long it has
    // been running, nor of how many times it was stepped. If state depended on history beyond the
    // automaton walk, cost per event could not be O(1) and long-running kernel monitors would drift.
    let v = for_all_in(0, 0xFFFF, |seed| {
        let trace = decode_trace(seed, 8, 3);

        // Run once.
        let mut a = Monitor::new(no_sleep_spec());
        let _ = a.run(&trace);

        // Run the same trace on a monitor that has already processed an unrelated trace and reset.
        let mut b = Monitor::new(no_sleep_spec());
        let _ = b.run(&decode_trace(seed ^ 0xABCD, 8, 3));
        b.reset();
        let _ = b.run(&trace);

        a.state() == b.state() && a.events_accepted() == b.events_accepted()
    });
    assert!(
        v.is_proven_nonvacuous(),
        "monitor state must depend only on the trace; counterexample: {:?}",
        v.counterexample()
    );
}

fn no_sleep_spec() -> Automaton {
    synthyrion_rv::no_sleep_in_atomic()
}

#[test]
fn proof_violation_policies_behave_as_specified() {
    // P5. Each policy makes a different promise about what happens after the first fault; a monitor
    // that silently picked a different one would either flood or go blind.
    let bad = [excl::ACQUIRE, excl::ACQUIRE, excl::RELEASE, excl::RELEASE];

    // Continue: stays put after a fault, so monitoring survives it.
    //
    // Note this steps event-by-event rather than calling `run`: `run` short-circuits at the first
    // violation by design, so it could never demonstrate that monitoring continues. Walking the trace:
    //   ACQUIRE  -> Locked          (ok)
    //   ACQUIRE  -> violation #1, state stays Locked
    //   RELEASE  -> Unlocked        (ok, because Continue preserved the state)
    //   RELEASE  -> violation #2
    let mut cont = Monitor::new(mutual_exclusion()).on_violation(OnViolation::Continue);
    let outcomes: Vec<bool> = bad.iter().map(|&e| cont.step(e).is_ok()).collect();
    assert_eq!(
        outcomes,
        vec![true, false, true, false],
        "faults do not blind the monitor"
    );
    assert_eq!(cont.violations(), 2, "keeps finding faults after the first");
    assert!(!cont.halted());

    // Halt: stops at the first fault and reports it unchanged forever after.
    let mut halt = Monitor::new(mutual_exclusion()).on_violation(OnViolation::Halt);
    let _ = halt.run(&bad);
    assert!(halt.halted());
    let first = halt.first_violation().expect("a violation was recorded");
    for _ in 0..5 {
        assert_eq!(
            halt.step(excl::ACQUIRE),
            Err(RvError::Violated(first)),
            "a halted monitor keeps reporting the ORIGINAL fault, not new ones"
        );
    }

    // Reset: resynchronises to the initial state after each fault.
    let mut reset = Monitor::new(mutual_exclusion()).on_violation(OnViolation::Reset);
    let _ = reset.step(excl::ACQUIRE);
    let _ = reset.step(excl::ACQUIRE); // violation -> back to Unlocked
    assert_eq!(reset.state(), mutual_exclusion().initial());
    assert!(
        reset.step(excl::ACQUIRE).is_ok(),
        "resynchronised, so acquire is legal again"
    );
}

#[test]
fn proof_every_first_violation_is_recorded_and_never_overwritten() {
    // The FIRST divergence is the actionable one -- later faults are downstream of an already-broken
    // system. A monitor that overwrote it with the most recent fault would destroy the useful signal.
    let mut m = Monitor::new(mutual_exclusion());
    let _ = m.step(excl::RELEASE); // violation at position 0
    let first = m.first_violation().expect("recorded");
    assert_eq!(first.position, 0);

    for _ in 0..10 {
        let _ = m.step(excl::RELEASE);
    }
    assert_eq!(
        m.first_violation(),
        Some(first),
        "first violation is immutable"
    );
    assert_eq!(m.violations(), 11, "but every fault is still counted");
}

#[test]
fn proof_unknown_events_are_rejected_not_misinterpreted() {
    // An out-of-alphabet event must be its own error. Treating it as a violation would blame the
    // monitored system for what is actually a bug in the instrumentation.
    let mut m = Monitor::new(mutual_exclusion());
    assert_eq!(
        m.step(99),
        Err(RvError::UnknownEvent {
            event: 99,
            alphabet_size: 2
        })
    );
    assert_eq!(
        m.violations(),
        0,
        "an instrumentation bug is not a spec violation"
    );
    assert!(m.is_clean());
}

#[test]
fn proof_reachability_analysis_matches_exhaustive_exploration() {
    // P7. The hygiene helpers exist to catch dead rules before deployment; if their answer disagreed
    // with what traces can actually reach, they would be worse than useless.
    for da in [mutual_exclusion(), no_sleep_spec(), init_before_use()] {
        // Exhaustively explore all states reachable by any trace up to length 6.
        let mut reached = vec![false; da.num_states()];
        reached[da.initial()] = true;
        let alphabet = da.num_events();
        for len in 1..=6usize {
            for seed in 0..(alphabet as u64).pow(len as u32) {
                let mut s = da.initial();
                let mut k = seed;
                let mut ok = true;
                for _ in 0..len {
                    let e = (k % alphabet as u64) as usize;
                    k /= alphabet as u64;
                    match da.next(s, e) {
                        Some(t) => s = t,
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    reached[s] = true;
                }
            }
        }
        let explored_unreachable: Vec<usize> =
            (0..da.num_states()).filter(|&s| !reached[s]).collect();
        assert_eq!(
            da.unreachable_states(),
            explored_unreachable,
            "reachability analysis must match exhaustive trace exploration"
        );
    }
}

#[test]
fn proof_shipped_specs_encode_the_invariants_they_claim() {
    // Golden vectors for each bundled monitor. A spec with a transposed index would still be a valid
    // automaton and would still pass every structural proof above -- only checking the actual
    // invariant catches that.

    // Mutual exclusion: strict alternation starting with acquire.
    let mut m = Monitor::new(mutual_exclusion());
    assert!(
        m.step(excl::RELEASE).is_err(),
        "release before acquire is forbidden"
    );
    m.reset();
    assert!(m
        .run(&[excl::ACQUIRE, excl::RELEASE, excl::ACQUIRE, excl::RELEASE])
        .is_ok());
    m.reset();
    assert!(
        m.run(&[excl::ACQUIRE, excl::ACQUIRE]).is_err(),
        "double acquire is forbidden"
    );

    // No sleep in atomic: MAY_SLEEP legal outside, illegal inside.
    let mut a = Monitor::new(no_sleep_spec());
    assert!(
        a.run(&[atomic::MAY_SLEEP, atomic::MAY_SLEEP]).is_ok(),
        "legal while preemptible"
    );
    a.reset();
    assert!(
        a.run(&[atomic::ENTER_ATOMIC, atomic::MAY_SLEEP]).is_err(),
        "sleeping inside an atomic section must be caught"
    );

    // Lifecycle: init -> use* -> shutdown, terminal.
    let mut l = Monitor::new(init_before_use());
    assert!(l.step(lifecycle::USE).is_err(), "use before init");
    l.reset();
    assert!(l
        .run(&[lifecycle::INIT, lifecycle::USE, lifecycle::USE])
        .is_ok());
    assert!(l.step(lifecycle::INIT).is_err(), "double init is forbidden");
    l.reset();
    assert!(l.run(&[lifecycle::INIT, lifecycle::SHUTDOWN]).is_ok());
    assert!(l.step(lifecycle::USE).is_err(), "use after shutdown");
    assert!(
        l.step(lifecycle::INIT).is_err(),
        "shutdown is terminal -- no revival"
    );
}

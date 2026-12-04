// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `src/lib.rs` is an INNER
// attribute and reaches none of it.
#![forbid(unsafe_code)]

//! Tier-3 grouping: the crate's pieces used TOGETHER the way an author uses them — a specification
//! written as TEXT, parsed by [`spec::parse`], monitored by [`Monitor`] under each
//! [`OnViolation`] policy, reported through [`Spec::describe`] / [`Spec::encode_trace`], and the
//! same parsed table carried into the allocation-free [`embed::EmbeddedMonitor`].
//!
//! # The independent oracle
//!
//! A bounded semaphore of capacity `k` is a spec whose language has a closed form that owes nothing
//! to this crate: a running count that starts at 0, rises on `acquire`, falls on `release`, and is
//! violated exactly when it would leave `0..=k`. The spec text is generated with its states listed
//! in REVERSE (so the initial state is not state 0), its rules interleaved out of order, and with
//! whole-line and trailing comments — every choice a hand-written spec may make. Every trace over
//! {acquire, release} of length 0..=10 is run for k = 1..=4 (8,188 traces) and each step is checked
//! against the counter: the returned state, the violation's state/event/position, the describe text,
//! and the monitor's totals.
//!
//! `tests/proofs.rs` checks a monitor against a walk of the SAME automaton and `embed_proofs.rs` the
//! two monitors against each other; neither starts from spec text or checks a verdict against
//! something outside the automaton.

use synthyrion_rv::embed::{EmbeddedMonitor, EmbeddedSpec};
use synthyrion_rv::spec::{self, Spec};
use synthyrion_rv::{Monitor, OnViolation, RvError, Violation};

const MAX_LEN: usize = 10;
const EVENTS: [&str; 2] = ["acquire", "release"];

/// Spec text for a capacity-`k` semaphore, and the 1-based line of its last line.
fn semaphore_text(k: usize) -> String {
    let mut t = String::new();
    t.push_str(&format!("# bounded semaphore, capacity {k}\n"));
    t.push_str(&format!("name: sem{k}\n\n"));
    t.push_str("events: acquire release\n");
    let states: Vec<String> = (0..=k).rev().map(|c| format!("held{c}")).collect();
    t.push_str(&format!("states: {}   # reverse order: the initial state is NOT first\n", states.join(" ")));
    t.push_str("initial: held0\n\n");
    for c in (0..k).rev() {
        t.push_str(&format!("held{} -release-> held{c}   # give one back\n", c + 1));
    }
    for c in 0..k {
        t.push_str(&format!("   held{c}   -acquire->   held{}\n", c + 1));
    }
    t
}

/// The counter the spec describes: `Some(next count)` or `None` for a forbidden event.
fn oracle(c: usize, k: usize, event: usize) -> Option<usize> {
    if event == 0 {
        (c < k).then_some(c + 1)
    } else {
        c.checked_sub(1)
    }
}

/// Every trace over the two events, as event ids, lengths 0..=MAX_LEN.
fn traces() -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for len in 0..=MAX_LEN {
        for bits in 0u32..(1 << len) {
            out.push((0..len).map(|i| ((bits >> i) & 1) as usize).collect());
        }
    }
    out
}

fn parsed(k: usize) -> Spec {
    let s = spec::parse(&semaphore_text(k)).unwrap_or_else(|e| panic!("k {k}: spec refused: {e:?}"));
    assert_eq!(s.name, format!("sem{k}"));
    for c in 0..=k {
        // Listed in reverse, so `held c` is id k - c — computed from the text's own order.
        assert_eq!(s.state_id(&format!("held{c}")), Some(k - c), "k {k}: state id of held{c}");
    }
    assert_eq!(s.automaton.initial(), k, "k {k}: the declared initial state, not state 0");
    assert!(s.automaton.unreachable_states().is_empty(), "k {k}: every count is reachable");
    assert!(s.automaton.unreachable_events().is_empty(), "k {k}: both events are live");
    s
}

#[test]
fn a_semaphore_written_as_text_monitors_every_trace_exactly_as_its_counter() {
    let all = traces();
    let mut steps = 0usize;
    let mut violating_traces = 0usize;
    for k in 1..=4 {
        let s = parsed(k);
        for ids in &all {
            let names: Vec<&str> = ids.iter().map(|&e| EVENTS[e]).collect();
            assert_eq!(s.encode_trace(&names).as_ref(), Ok(ids), "k {k}: encode_trace of {names:?}");
            let mut m = Monitor::new(s.automaton.clone());
            let (mut c, mut accepted, mut violations, mut first) = (0usize, 0u64, 0u64, None);
            for (i, &e) in ids.iter().enumerate() {
                steps += 1;
                let got = m.step(e);
                match oracle(c, k, e) {
                    Some(n) => {
                        assert_eq!(got, Ok(k - n), "k {k} trace {names:?} step {i}: permitted");
                        c = n;
                        accepted += 1;
                    }
                    None => {
                        let v = Violation { state: k - c, event: e, position: accepted };
                        assert_eq!(got, Err(RvError::Violated(v)), "k {k} trace {names:?} step {i}");
                        assert_eq!(
                            s.describe(&v),
                            format!(
                                "event '{}' is not permitted in state 'held{c}' (at event #{accepted})",
                                names[i]
                            ),
                            "k {k} trace {names:?} step {i}: the report names the real fault"
                        );
                        violations += 1;
                        first.get_or_insert(v);
                    }
                }
            }
            violating_traces += usize::from(violations > 0);
            assert_eq!(m.state(), k - c, "k {k} trace {names:?}: final state");
            assert_eq!(m.events_accepted(), accepted, "k {k} trace {names:?}: accepted");
            assert_eq!(m.violations(), violations, "k {k} trace {names:?}: violations");
            assert_eq!(m.first_violation(), first, "k {k} trace {names:?}: first violation");
            assert_eq!(m.is_clean(), violations == 0);
        }
    }
    println!("{} traces x 4 capacities, {steps} steps, {violating_traces} violating", all.len());
    assert_eq!(all.len(), 2047);
    assert!(violating_traces > 0 && violating_traces < 4 * all.len(), "both verdicts must occur");
}

#[test]
fn reset_and_halt_policies_follow_the_counter_after_a_violation() {
    let all = traces();
    for k in 1..=4 {
        let s = parsed(k);
        for ids in &all {
            // RESET: a violation resynchronises to the initial state (count 0).
            let mut m = Monitor::new(s.automaton.clone()).on_violation(OnViolation::Reset);
            let mut c = 0usize;
            for &e in ids {
                match (oracle(c, k, e), m.step(e)) {
                    (Some(n), Ok(st)) => {
                        assert_eq!(st, k - n);
                        c = n;
                    }
                    (None, Err(RvError::Violated(_))) => c = 0,
                    (want, got) => panic!("k {k} {ids:?} Reset: oracle {want:?}, monitor {got:?}"),
                }
                assert_eq!(m.state(), k - c, "k {k} {ids:?} Reset: state after each event");
            }
            // HALT: after the first violation every event reports that same violation, and nothing
            // more is accepted.
            let mut m = Monitor::new(s.automaton.clone()).on_violation(OnViolation::Halt);
            let (mut c, mut accepted, mut first): (usize, u64, Option<Violation>) = (0, 0, None);
            for &e in ids {
                let got = m.step(e);
                if let Some(f) = first {
                    assert_eq!(got, Err(RvError::Violated(f)), "k {k} {ids:?} Halt repeats the first");
                    continue;
                }
                match oracle(c, k, e) {
                    Some(n) => {
                        assert_eq!(got, Ok(k - n));
                        c = n;
                        accepted += 1;
                    }
                    None => {
                        let v = Violation { state: k - c, event: e, position: accepted };
                        assert_eq!(got, Err(RvError::Violated(v)));
                        first = Some(v);
                    }
                }
            }
            assert_eq!(m.halted(), first.is_some(), "k {k} {ids:?}: halted iff violated");
            assert_eq!(m.events_accepted(), accepted, "k {k} {ids:?}: Halt stops accepting");
        }
    }
}

#[test]
fn the_parsed_table_carried_into_the_const_monitor_keeps_the_counters_verdicts() {
    let all = traces();
    for k in 1..=4 {
        let s = parsed(k);
        let a = &s.automaton;
        let table: Vec<Option<u8>> = (0..a.num_states())
            .flat_map(|st| (0..a.num_events()).map(move |e| (st, e)))
            .map(|(st, e)| a.next(st, e).map(|t| u8::try_from(t).expect("small spec")))
            .collect();
        let leak = |v: &[String]| -> &'static [&'static str] {
            Box::leak(v.iter().map(|x| &*Box::leak(x.clone().into_boxed_str())).collect::<Vec<_>>().into_boxed_slice())
        };
        let es = EmbeddedSpec::new(
            Box::leak(s.name.clone().into_boxed_str()),
            leak(&s.states),
            leak(&s.events),
            u8::try_from(a.initial()).expect("small spec"),
            Box::leak(table.into_boxed_slice()),
        );
        let es: &'static EmbeddedSpec = Box::leak(Box::new(es)); // a monitor borrows its spec for 'static; a test-built spec is leaked
        assert!(es.is_well_formed(), "k {k}: the carried table is well formed");
        assert_eq!(es.state_name(es.initial()), "held0");
        for ids in &all {
            let mut m = EmbeddedMonitor::new(es);
            let (mut c, mut accepted) = (0usize, 0u64);
            for &e in ids {
                match oracle(c, k, e) {
                    Some(n) => {
                        assert_eq!(m.observe(e), Ok((k - n) as u8), "k {k} {ids:?}");
                        c = n;
                        accepted += 1;
                    }
                    None => assert_eq!(
                        m.observe(e),
                        Err(Violation { state: k - c, event: e, position: accepted }),
                        "k {k} {ids:?}"
                    ),
                }
            }
            assert_eq!(es.state_name(m.state()), format!("held{c}"), "k {k} {ids:?}: named state");
        }
    }
}

#[test]
fn spec_text_errors_name_the_line_and_unknown_names_are_refused() {
    for k in 1..=4 {
        let mut text = semaphore_text(k);
        text.push_str("held0 -acquire-> held0\n");
        let line = text.lines().count();
        let err = spec::parse(&text).expect_err("a second rule for (held0, acquire) is refused");
        assert_eq!(err.line, line, "k {k}: the duplicate is reported at the line it is on");
        assert!(err.message.contains("'held0' on 'acquire'"), "k {k}: {}", err.message);

        let s = parsed(k);
        let refused = s.encode_trace(&["acquire", "unlock", "release"]).expect_err("unknown name");
        assert!(refused.contains("'unlock'"), "k {k}: names the unknown event: {refused}");
    }
}

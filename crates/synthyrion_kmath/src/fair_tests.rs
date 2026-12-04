// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Unit tests of the temporal / fairness layer on hand-built graphs whose answers are known, so a `Holds`
//! from the kernel targets means the checker CAN say `Violated` (and says it for the right reason).
use super::*;

/// A tiny labelled graph: `(from, action, to)` triples over states `0..n`, initial state 0.
fn graph(n: u8, edges: &[(u8, u32, u8)]) -> TemporalGraph<u8> {
    let e = edges.to_vec();
    TemporalGraph::explore_temporal(vec![0u8], move |&s| e.iter().filter(|x| x.0 == s).map(|x| (x.1, x.2)).collect(), n as usize + 1)
        .expect("tiny graph")
}

const A: u32 = 0;
const B: u32 = 1;
const IDLE: u32 = 2;

/// The reported lasso is a REAL run of the graph: the prefix starts at an initial node and follows real
/// edges, the cycle follows real edges and returns to its entry.
fn assert_real_lasso(g: &TemporalGraph<u8>, l: &LassoTrace) {
    let follows = |steps: &[(usize, u32)], start: usize| -> usize {
        let mut at = start;
        for &(from, a) in steps {
            assert_eq!(from, at, "a step must start where the last ended");
            at = g.edges[from].iter().find(|&&(x, _)| x == a).map(|&(_, w)| w).expect("a real edge");
        }
        at
    };
    let start = l.prefix.first().map(|s| s.0).unwrap_or(l.entry);
    assert!(g.initial.contains(&start));
    assert_eq!(follows(&l.prefix, start), l.entry);
    assert!(!l.cycle.is_empty(), "a lasso has a cycle");
    assert_eq!(follows(&l.cycle, l.entry), l.entry, "the cycle closes");
}

/// `[]<> A` fails with no fairness (the run can idle at 0 forever) and holds under `WF(A)`: A is enabled
/// at 0 continuously along the idle loop, so the idle loop is unfair.
#[test]
fn weak_fairness_rules_out_an_idle_loop_that_keeps_the_action_enabled() {
    let g = graph(2, &[(0, A, 1), (1, B, 0), (0, IDLE, 0)]);
    let good = |_: &u8, a: u32, _: &u8| a == A;
    match always_eventually(&g, &good, &[]) {
        LivenessOutcome::Violated(l) => {
            assert_real_lasso(&g, &l);
            assert!(l.cycle.iter().all(|&(_, a)| a == IDLE), "{l:?}");
        }
        other => panic!("{other:?}"),
    }
    assert!(matches!(always_eventually(&g, &good, &[FairnessConstraint::Weak(action_set(&[A]))]), LivenessOutcome::Holds { .. }));
}

/// The textbook separation of weak and strong fairness: A is enabled at 0 but not at 1, and the run can
/// alternate 0 -> 1 -> 0 forever. Weak fairness does not force A (it is not CONTINUOUSLY enabled); strong
/// fairness does (it is enabled infinitely often).
#[test]
fn strong_fairness_forces_an_action_enabled_infinitely_often_weak_does_not() {
    let g = graph(3, &[(0, IDLE, 1), (1, B, 0), (0, A, 2), (2, IDLE, 2)]);
    let reached = |s: &u8| *s == 2;
    match eventually(&g, &reached, &[FairnessConstraint::Weak(action_set(&[A]))]) {
        LivenessOutcome::Violated(l) => assert_real_lasso(&g, &l),
        other => panic!("weak fairness must NOT force A here: {other:?}"),
    }
    assert!(matches!(eventually(&g, &reached, &[FairnessConstraint::Strong(action_set(&[A]))]), LivenessOutcome::Holds { .. }));
}

/// Persistence: "while stuck, eventually released". Released by an edge, or by leaving the stuck states.
#[test]
fn never_stuck_forever_counts_leaving_the_obligation_as_discharging_it() {
    // 0 = stuck; A releases (0 -> 1); B leaves the obligation without release (0 -> 2, 2 not stuck); IDLE loops.
    let g = graph(3, &[(0, IDLE, 0), (0, A, 1), (0, B, 2), (1, IDLE, 1), (2, IDLE, 2), (2, IDLE, 0)]);
    let stuck = |s: &u8| *s == 0;
    let release = |_: &u8, a: u32, _: &u8| a == A;
    assert!(matches!(never_stuck_forever(&g, &stuck, &release, &[]), LivenessOutcome::Violated(_)));
    // Weak fairness of IDLE does not help (IDLE is what loops); WF(A) does.
    assert!(matches!(never_stuck_forever(&g, &stuck, &release, &[FairnessConstraint::Weak(action_set(&[IDLE]))]), LivenessOutcome::Violated(_)));
    assert!(matches!(never_stuck_forever(&g, &stuck, &release, &[FairnessConstraint::Weak(action_set(&[A]))]), LivenessOutcome::Holds { .. }));
}

/// A goal no fair run can avoid holds; an unreachable goal is violated, and the counterexample avoids it.
#[test]
fn eventually_holds_for_an_unavoidable_goal_and_fails_for_an_unreachable_one() {
    let g = graph(3, &[(0, A, 1), (1, A, 2), (2, IDLE, 2)]);
    assert!(matches!(eventually(&g, &|s: &u8| *s == 2, &[]), LivenessOutcome::Holds { .. }));
    match eventually(&g, &|s: &u8| *s == 9, &[]) {
        LivenessOutcome::Violated(l) => assert_real_lasso(&g, &l),
        other => panic!("{other:?}"),
    }
}

/// Exploration past the cap is refused, never a partial graph read as complete.
#[test]
fn exploration_past_the_cap_is_incomplete() {
    let r = TemporalGraph::explore_temporal(vec![0u32], |&s| vec![(A, s + 1)], 50);
    assert_eq!(r.map(|g| g.states.len()), Err(50));
}

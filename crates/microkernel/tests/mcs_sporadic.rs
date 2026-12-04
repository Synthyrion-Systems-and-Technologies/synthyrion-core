// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE SPORADIC REFILL QUEUE IN THE KERNEL'S SCHEDULING CONTEXTS** (F10 MCS 3/n, lane B0-FS, 2026-10-23). The kernel used to meter an ALIGNED window: `budget` dispatches in each window
//! `[k * period, (k + 1) * period)`, the whole budget back when the window number changed. A task that spends its budget at the end of one window and again at the start of the next
//! runs `2 * budget` inside a span of about one `period`, which voids any real-time analysis that assumed "at most `budget` in any `period`". A context now holds the proved sporadic
//! refill queue (`synthyrion_sched_rt::sporadic::Refills`): time a dispatch spends comes back ONE PERIOD AFTER IT WAS SPENT. These tests drive the real kernel's dispatch paths, the kernel
//! clock, a donated context and the self-heal guard, and measure what a context actually runs.
//!
//! Each test names the planted faults that turn it RED (`90_support/parity/sel4test/plants_mcs3.py`; the line carries `SYNTHYRION-PROBE-PLANTED`); the first is the aligned window itself.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::SysResult;
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::{Dispatch, Kernel, Received};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.mcs.sporadic.01synt.microkernel.mcs.sporadic.01")
}

fn bind(k: &mut Kernel, auth: &SealedCap, task: u64, budget: u64, period: u64) -> u64 {
    let sc = k.create_sched_context(auth, budget, period).expect("a scheduling context");
    k.bind_sched_context(&sc, &k.sealed_task_cap(task, Rights::WRITE)).expect("bound");
    k.sched_context_of_task(task).expect("the task runs on it")
}

fn who_runs(d: Dispatch) -> Option<u64> {
    match d {
        Dispatch::BestEffort(id) | Dispatch::RealTime(id) => Some(id),
        Dispatch::Idle => None,
    }
}

/// A small deterministic generator (SplitMix64): the sweep is reproducible without a dependency.
fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// **In ANY interval of `period` ticks a context runs at most its budget, and is not starved.** A task that always wants to run is bound to a context; the kernel clock advances by 0, 1
/// or 2 ticks between dispatch attempts (0 means several dispatches in one tick), over many periods, for a grid of `(budget, period)` that includes budgets above the queue's capacity
/// (so the queue fills and merges). Every dispatch is recorded with the clock it ran at; for EVERY dispatch the number of dispatches in the `period` ticks ending at it is at most the
/// budget (a sliding window, not an aligned one), and over the whole run the context ran at least `budget` times per `period + budget + 1` ticks that elapsed, less one (it is throttled, not starved).
/// Planted faults: the spent time returns at the next ALIGNED window boundary (the old behaviour: the sliding window is violated); the charge is not stored back; the charge is made at
/// time 0 whatever the clock says; the clock does not advance; a new context's budget is released only after one period.
#[test]
fn in_any_period_a_context_runs_at_most_its_budget_and_is_not_starved() {
    let mut seed = 0x5C4D_0003u64;
    for (budget, period) in [(2u64, 5u64), (1, 4), (3, 3), (4, 10), (9, 16), (10, 12), (12, 12)] {
        for _round in 0..40 {
            let mut k = kernel();
            let t = k.spawn();
            let auth = k.sealed_schedule_cap(Rights::WRITE);
            bind(&mut k, &auth, t, budget, period);
            let mut times: Vec<u64> = Vec::new();
            let mut now = 0u64;
            for _ in 0..(60 * period) {
                if who_runs(k.schedule_2tier()) == Some(t) {
                    times.push(now);
                }
                let jump = next(&mut seed) % 3;
                k.sched_context_advance(jump);
                now += jump;
            }
            for (i, &ti) in times.iter().enumerate() {
                let in_window = times[..=i].iter().filter(|&&x| x + period > ti).count() as u64;
                assert!(in_window <= budget, "budget={budget} period={period}: {in_window} dispatches in the {period} ticks ending at tick {ti} (times {times:?})");
            }
            // Each unit of budget cycles (spent, returned one period later, used at the next attempt) in at most `period + budget + 1` ticks: attempts are at most 2 ticks apart and there is one attempt per step, so the units of one budget are spent one after another.
            let floor = budget * (now / (period + budget + 1)).saturating_sub(1);
            assert!(times.len() as u64 >= floor, "budget={budget} period={period}: only {} dispatches in {now} ticks, at least {floor} expected (starved)", times.len());
        }
    }
}

/// **The boundary burst the aligned window allowed is refused.** Budget 2 per period 5; the task spends both ticks at 3 and 4, just before the boundary at 5. An aligned window gave the
/// whole budget back at 5 (four dispatches in ticks 3 to 6); the sporadic rule returns tick 3's time at 8 and tick 4's at 9. So: nothing at 5, 6 or 7, one at 8, one at 9, and then nothing
/// until 13. Planted faults: as above, the aligned boundary (this goes RED at tick 5); the clock does not advance.
#[test]
fn the_boundary_burst_the_aligned_window_allowed_is_refused() {
    let mut k = kernel();
    let t = k.spawn();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    bind(&mut k, &auth, t, 2, 5);
    k.sched_context_advance(3);
    assert_eq!(who_runs(k.schedule_2tier()), Some(t), "tick 3: the first tick of the budget");
    k.sched_context_advance(1);
    assert_eq!(who_runs(k.schedule_2tier()), Some(t), "tick 4: the second");
    assert_eq!(who_runs(k.schedule_2tier()), None, "tick 4: the budget is spent");
    for tick in 5..8u64 {
        k.sched_context_advance(1);
        assert_eq!(who_runs(k.schedule_2tier()), None, "tick {tick}: the aligned window refilled here; the sporadic rule returns tick 3's time at 8");
    }
    k.sched_context_advance(1);
    assert_eq!(who_runs(k.schedule_2tier()), Some(t), "tick 8: the tick spent at 3 is back");
    assert_eq!(who_runs(k.schedule_2tier()), None, "tick 8: only that one");
    k.sched_context_advance(1);
    assert_eq!(who_runs(k.schedule_2tier()), Some(t), "tick 9: the tick spent at 4 is back");
    assert_eq!(who_runs(k.schedule_2tier()), None);
    for tick in 10..13u64 {
        k.sched_context_advance(1);
        assert_eq!(who_runs(k.schedule_2tier()), None, "tick {tick}: the ticks spent at 8 and 9 return at 13 and 14");
    }
    k.sched_context_advance(1);
    assert_eq!(who_runs(k.schedule_2tier()), Some(t), "tick 13");
}

/// **A server serving a call on its client's donated context obeys the same rule.** The client's context (budget 2 per 5) is donated to a passive server; the server is dispatched at 3 and
/// 4, is idle at 5, 6 and 7 and runs again at 8: the charge goes to the context the server runs on, with the sporadic return. Planted fault: the aligned boundary.
#[test]
fn a_donated_context_obeys_the_sporadic_rule_too() {
    let mut k = kernel();
    let (c, s) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    bind(&mut k, &auth, c, 2, 5);
    assert_eq!(k.set_task_passive(&auth, s, true), SysResult::Ok(0));
    let ep = k.sealed_endpoint_cap(s, Rights::WRITE);
    k.sched_context_advance(3);
    assert_eq!(k.call(c, &ep, 1, &[]), SysResult::Ok(0));
    assert_eq!(who_runs(k.schedule_2tier()), Some(s), "tick 3");
    k.sched_context_advance(1);
    assert_eq!(who_runs(k.schedule_2tier()), Some(s), "tick 4");
    for tick in 5..8u64 {
        k.sched_context_advance(1);
        assert_eq!(who_runs(k.schedule_2tier()), None, "tick {tick}: the client's budget returns at 8, not at the window boundary");
    }
    k.sched_context_advance(1);
    assert_eq!(who_runs(k.schedule_2tier()), Some(s), "tick 8");
    let r = k.receive(s, &k.sealed_endpoint_cap(s, Rights::READ));
    assert!(matches!(r, Ok(Received::Call { .. })), "the call is still there to serve: {r:?}");
}

/// **A corrupt scheduling context grants no time, and the repaired one runs again.** A flipped word in the refill queue (the record's guarded child list) makes the record disagree with its
/// guarded copy: until the scrubber repairs it the task runs on a budget nobody can trust, so it is not dispatched (it used to run UNTHROTTLED while the record did not read). After the scrub
/// the queue is whole and the task runs. Planted fault: a context that does not read grants time (fail open).
#[test]
fn a_corrupt_context_grants_no_time_and_the_repaired_one_runs_again() {
    let mut k = kernel();
    let t = k.spawn();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sid = bind(&mut k, &auth, t, 3, 10);
    assert_eq!(who_runs(k.schedule_2tier()), Some(t), "healthy: it runs");
    let before = k.selfheal_sc_view(sid);
    assert!(before.is_some());
    assert!(k.selfheal_inject_sc_working(sid, 8, 5), "a bit of the first stored word of the refill queue");
    assert!(k.selfheal_sc_view(sid).is_none(), "the record no longer reads");
    for _ in 0..3 {
        assert_eq!(who_runs(k.schedule_2tier()), None, "a context that does not read grants no time");
    }
    for _ in 0..3 {
        k.selfheal_step(8192);
    }
    assert_eq!(k.selfheal_sc_view(sid), before, "the scrubber restored the record, queue included");
    assert_eq!(who_runs(k.schedule_2tier()), Some(t), "repaired: it runs again");
}
